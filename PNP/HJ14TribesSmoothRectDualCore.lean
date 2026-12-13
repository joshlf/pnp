/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import PNP.JY12SmoothRectSDPTTheorem
import PNP.CommunicationComplexityClassesCore

/-!
# Smooth-Rectangle Lower Bound & Strong Direct Product Theorem for `Tribes` (`HJ14` §3 + `Cor 1.2`)

Formalizes Prahladh Harsha and Rahul Jain, *"A Strong Direct Product Theorem for the Tribes
Function via the Smooth-Rectangle Bound"*, *FSTTCS 2013*
(`https://doi.org/10.4230/LIPIcs.FSTTCS.2013.141`, full version
`https://doi.org/10.48550/arXiv.1302.0275`), wired directly to the general two-way public-coin
Smooth-Rectangle SDPT in `PNP.JY12SmoothRectSDPTTheorem`
(`https://doi.org/10.48550/arXiv.1209.0263`) and the live communication classes
`HasRandCCCost`, `HasBPPCost`, `HasN0Cost`, and `HasN1Cost`:

1. **`Tribes_n` & Explicit `MonoRectCover` Upper Bounds:**
   Defines `TribesInput r`, `tribesFn r` on `n = (2 r + 1)^2` bits, and `tribesDirectProd r t`,
   proving `HasN0Cost (tribesFn r) (4 * r + 2)` (`N⁰ = O(√n)`) and
   `HasN1Cost (tribesFn r) ((2 * r + 1) * (Nat.log 2 (2 * r + 1) + 1))` (`N¹ = O(√n log n)`).
2. **Harsha–Jain Distribution `μ`, Involutions `swapAB`/`swapLK`, & `(U₀, U₁, U₂)` Partition:**
   Constructs `NonSpecPart r`, `TribesCond r`, the exact Alice/Bob involution `swapAB`, the exact
   `l_j ↔ k_j` involution `swapLK`, the conditional product distributions `condAlice`/`condBob`,
   the mixture distribution `tribesDist r`, and exact weights `μ(U₂) = β² / 16`,
   `μ(U₁) = 6 β² / 16`, `μ(U₀) = 1 - 7 β² / 16` where `β = (r + 2) / (r + 1)`.
3. **Stirling-Free `Claim 3.3` (`[HJ14-E1]`), Cut-and-Paste `Claim 3.4` (`[HJ14-E2]`),
   `d_j`-Averaged `Claim 3.5`, & `Lemma 3.1`:**
   Uses `Nat.sum_range_choose` (`C(r, r / 2) * (r + 1) ≥ 2 ^ r`), `LRT22.binEntropy_half_sub_le`
   (`1 - H₂(99 / 200) ≥ 1 / 20000`), and `Real.log_le_sub_one_of_pos` for `δ = 1 / 10^9` and all
   even `r ≥ 2^36`, proving `0.99 μ(U₁ ∩ W) ≤ (16 / (3 · 0.99²)) μ(U₂ ∩ W) + (16 / 0.99²) μ(U₀ ∩ W)
   + 2^{-δ n / 2 + 4}` (`D = 16000000 / 2910897 < 6`).
4. **Exponential `srec^1_ε(Tribes_n) ≥ 2^{γ n}`, `srec` vs. `rec` Separation, `Thm 1.1` & `Cor 1.2`:**
   Constructs the explicit dual witness `(λ, φ)` proving `hj14_thm3_2_tribes_srec_exp` on both
   `srecDualObj` and `srecDualOpt`, `hj14_srec_vs_rec_exponential_separation`,
   `hj14_thm1_1_tribes_randCC_and_bpp_lb` (wired to `HasRandCCCost` and `HasBPPCost` via
   `majority_amp_two_pow`), and `hj14_cor1_2_tribes_sdpt` (wired to `HasRandCCCost` via
   `hj14_thm2_4_srecDual_sdpt`).
-/

set_option autoImplicit false

namespace PNP.HJ14TribesSmoothRectDualCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore (ProbDist unifProbDist mapProbDist probEvent expect)
open PNP.LRT22EntropyAndInfoTheoryCore
open PNP.Dinur23HellingerAndMissingElementCore
open PNP.KLLRX12ZeroCommRelaxedPartCore (Rect rectMem)
open PNP.JY12SmoothRectRejectionCore
open PNP.JY12SmoothRectSDPTTheorem
open PNP.RandomizedQueryAndCommCore (FinDist RandCommProtocol HasRandCCCost)
open PNP.CommunicationComplexityClassesCore (BoolRect MonoRectCover HasN0Cost HasN1Cost
  PubRandProtocol countFin HasBPPCost majority_amp_two_pow majorityProtocol majorityProtocol_eval
  majorityProtocol_ccCost_le finPowEquiv)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)

/-! ## Section 1: `Tribes` Function, Direct Product, & `MonoRectCover` Upper Bounds -/
section TribesDefsAndCovers

private theorem ite_congr_iff {α : Type*} {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b c d : α} (h : p ↔ q) (ha : a = c) (hb : b = d) :
    @ite α p dp a b = @ite α q dq c d := by
  by_cases hp : p
  · simp only [hp, h.mp hp, ↓reduceIte, ha]
  · simp only [hp, mt h.mpr hp, ↓reduceIte, hb]

private theorem ite_of_true {α : Type*} {p : Prop} {d : Decidable p} {a b : α} (h : p) :
    @ite α p d a b = a := by
  cases d with | isTrue _ => rfl | isFalse hn => exact absurd h hn

private theorem ite_of_false {α : Type*} {p : Prop} {d : Decidable p} {a b : α} (h : ¬ p) :
    @ite α p d a b = b := by
  cases d with | isTrue hp => exact absurd hp h | isFalse _ => rfl

/-- Block-structured `n = (2 r + 1)²`-bit input type for `Tribes_n` (`HJ14` §3):
`2 r + 1` blocks of `2 r + 1` bits each. -/
abbrev TribesInput (r : ℕ) : Type := Fin (2 * r + 1) → Fin (2 * r + 1) → Bool

/-- Two-party `Tribes_n` function on `n = (2 r + 1)²` bits:
`AND_{j ∈ [2r+1]} OR_{i ∈ [2r+1]} (x_{j, i} ∧ y_{j, i})`. -/
def tribesFn (r : ℕ) (x y : TribesInput r) : Bool :=
  decide (∀ j : Fin (2 * r + 1), ∃ i : Fin (2 * r + 1), x j i && y j i)

/-- `t`-fold direct product `Tribes_n^{(t)}` (`HJ14` Corollary 1.2). -/
abbrev tribesDirectProd (r t : ℕ) : (Fin t → TribesInput r) → (Fin t → TribesInput r) → (Fin t → Bool) :=
  fnDirectProd t (tribesFn r)

/-- Explicit `0`-monochromatic rectangle cover of `Tribes_n` of size `(2 r + 1) * 2 ^ (2 r + 1)`:
each rectangle fixes a failing block `j` and Alice's row `row`, accepting Bob inputs disjoint
from `row` in block `j`. -/
noncomputable def tribesZeroCover (r : ℕ) : MonoRectCover (tribesFn r) false where
  rects :=
    let idx := (List.finRange (2 * r + 1)).flatMap fun j =>
      (Finset.univ : Finset (Fin (2 * r + 1) → Bool)).toList.map fun row => (j, row)
    idx.map fun p =>
      { A := fun x => decide (x p.1 = p.2)
        B := fun y => decide (∀ i : Fin (2 * r + 1), !(p.2 i && y p.1 i)) }
  mono := by
    intro R hR x y hmem
    obtain ⟨⟨j, row⟩, _, rfl⟩ := List.mem_map.mp hR
    simp only [BoolRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hmem
    unfold tribesFn; simp only [decide_eq_false_iff_not, not_forall, not_exists]
    refine ⟨j, fun i => ?_⟩
    have hi := hmem.2 i; rw [hmem.1]
    cases hr : row i <;> cases hy : y j i <;> simp_all
  covers := by
    intro x y hf
    unfold tribesFn at hf; simp only [decide_eq_false_iff_not, not_forall, not_exists] at hf
    obtain ⟨j, hj⟩ := hf
    refine ⟨{ A := fun x' => decide (x' j = x j)
              B := fun y' => decide (∀ i : Fin (2 * r + 1), !(x j i && y' j i)) }, ?_, ?_⟩
    · refine List.mem_map.mpr ⟨(j, x j), List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_map.mpr ⟨x j, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩⟩, rfl⟩
    · simp only [BoolRect.mem, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨trivial, fun i => by simp [hj i]⟩

/-- Exact cardinality `(2 r + 1) * 2 ^ (2 r + 1)` of `tribesZeroCover r`. -/
theorem tribesZeroCover_size (r : ℕ) : (tribesZeroCover r).size = (2 * r + 1) * 2 ^ (2 * r + 1) := by
  unfold MonoRectCover.size tribesZeroCover
  simp only [List.length_map, List.length_flatMap, Finset.length_toList,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]

/-- **`N⁰(Tribes_n) ≤ 4 r + 2 = O(√n)` (`tribes_hasN0Cost`):**
Explicit co-nondeterministic `O(√n)` communication upper bound for `Tribes_n`. -/
theorem tribes_hasN0Cost (r : ℕ) : HasN0Cost (tribesFn r) (4 * r + 2) := by
  refine ⟨tribesZeroCover r, ?_⟩
  rw [tribesZeroCover_size]
  have hlt : 2 * r + 1 ≤ 2 ^ (2 * r + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  calc (2 * r + 1) * 2 ^ (2 * r + 1)
      ≤ 2 ^ (2 * r + 1) * 2 ^ (2 * r + 1) := Nat.mul_le_mul_right _ hlt
    _ = 2 ^ (4 * r + 2) := by rw [← Nat.pow_add]; congr 1; omega

/-- Explicit `1`-monochromatic rectangle cover of `Tribes_n` of size `(2 r + 1) ^ (2 r + 1)`:
each rectangle picks one witness index `w j` per block `j` where `x j (w j) = y j (w j) = true`. -/
noncomputable def tribesOneCover (r : ℕ) : MonoRectCover (tribesFn r) true where
  rects := (Finset.univ : Finset (Fin (2 * r + 1) → Fin (2 * r + 1))).toList.map fun w =>
    { A := fun x => decide (∀ j : Fin (2 * r + 1), x j (w j) = true)
      B := fun y => decide (∀ j : Fin (2 * r + 1), y j (w j) = true) }
  mono := by
    intro R hR x y hmem
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hR
    simp only [BoolRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hmem
    unfold tribesFn; simp only [decide_eq_true_eq]
    exact fun j => ⟨w j, by simp [hmem.1 j, hmem.2 j]⟩
  covers := by
    intro x y ht
    unfold tribesFn at ht; simp only [decide_eq_true_eq] at ht
    classical
    let w : Fin (2 * r + 1) → Fin (2 * r + 1) := fun j => (ht j).choose
    refine ⟨{ A := fun x' => decide (∀ j, x' j (w j) = true)
              B := fun y' => decide (∀ j, y' j (w j) = true) }, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ w), rfl⟩
    · simp only [BoolRect.mem, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun j => (Bool.and_eq_true _ _ |>.mp (ht j).choose_spec).1,
             fun j => (Bool.and_eq_true _ _ |>.mp (ht j).choose_spec).2⟩

/-- Exact cardinality `(2 r + 1) ^ (2 r + 1)` of `tribesOneCover r`. -/
theorem tribesOneCover_size (r : ℕ) : (tribesOneCover r).size = (2 * r + 1) ^ (2 * r + 1) := by
  unfold MonoRectCover.size tribesOneCover
  simp only [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- **`N¹(Tribes_n) ≤ (2 r + 1) * (⌊log₂(2 r + 1)⌋ + 1) = O(√n log n)` (`tribes_hasN1Cost`):**
Explicit nondeterministic `O(√n log n)` communication upper bound for `Tribes_n`. -/
theorem tribes_hasN1Cost (r : ℕ) : HasN1Cost (tribesFn r) ((2 * r + 1) * (Nat.log 2 (2 * r + 1) + 1)) := by
  refine ⟨tribesOneCover r, ?_⟩
  rw [tribesOneCover_size, Nat.pow_mul']
  exact Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (2 * r + 1))) _

/-- Every `b`-monochromatic cover of size `M > 0` yields a `b`-monochromatic rectangle of
`μ`-probability at least `μ(f⁻¹(b)) / M` under any distribution `μ` (proving `rec^b_0 ≤ M`). -/
theorem monoRectCover_heavy_rect {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {b : Bool} (C : MonoRectCover f b) (hsz : 0 < C.size) (μ : ProbDist (X × Y)) :
    ∃ W : Rect X Y, (∀ xy, rectMem W xy → f xy.1 xy.2 = b) ∧
      evProb μ (fun xy => f xy.1 xy.2 = b) / (C.size : ℝ) ≤ evProb μ (rectMem W) := by
  classical
  let toRect : BoolRect X Y → Rect X Y := fun R =>
    (Finset.univ.filter fun x => R.A x = true, Finset.univ.filter fun y => R.B y = true)
  have hmem : ∀ (R : BoolRect X Y) xy, rectMem (toRect R) xy ↔ R.mem xy.1 xy.2 = true := fun R xy => by
    simp [toRect, rectMem, BoolRect.mem]
  have hsum_ge : evProb μ (fun xy => f xy.1 xy.2 = b) ≤ (C.rects.map fun R => evProb μ (rectMem (toRect R))).sum := by
    have haux : ∀ (L : List (BoolRect X Y)) (xy : X × Y),
        (if ∃ R ∈ L, R.mem xy.1 xy.2 = true then μ.p xy else 0) ≤
        (L.map fun R => if rectMem (toRect R) xy then μ.p xy else 0).sum := fun L xy => by
      induction L with
      | nil => simp
      | cons R rest ih =>
          simp only [List.map_cons, List.sum_cons, List.mem_cons]
          by_cases hR : R.mem xy.1 xy.2 = true
          · rw [(ite_eq_left_iff.mpr fun hn => absurd (⟨R, Or.inl rfl, hR⟩) hn),
              (ite_eq_left_iff.mpr fun hn => absurd ((hmem R xy).mpr hR) hn)]
            have hnn : 0 ≤ (rest.map fun R' => if rectMem (toRect R') xy then μ.p xy else 0).sum :=
              List.sum_nonneg fun v hv => by
                obtain ⟨R', _, rfl⟩ := List.mem_map.mp hv; split_ifs; exact μ.nonneg xy; exact le_rfl
            linarith
          · rw [(ite_eq_right_iff.mpr fun hp => absurd ((hmem R xy).mp hp) hR), zero_add]
            have hiff : (∃ R' : BoolRect X Y, (R' = R ∨ R' ∈ rest) ∧ R'.mem xy.1 xy.2 = true) ↔
                ∃ R' ∈ rest, R'.mem xy.1 xy.2 = true :=
              ⟨fun ⟨R', h1, h2⟩ => h1.elim (fun heq => absurd (heq ▸ h2) hR) fun hr => ⟨R', hr, h2⟩,
               fun ⟨R', hr, h2⟩ => ⟨R', Or.inr hr, h2⟩⟩
            by_cases hex' : ∃ R' ∈ rest, R'.mem xy.1 xy.2 = true
            · rw [ite_of_true (hiff.mpr hex')]
              rw [ite_of_true hex'] at ih; exact ih
            · rw [ite_of_false (mt hiff.mp hex')]
              rw [ite_of_false hex'] at ih; exact ih
    have hswap : ∀ L : List (BoolRect X Y),
        (L.map fun R => evProb μ (rectMem (toRect R))).sum =
        ∑ xy : X × Y, (L.map fun R => if rectMem (toRect R) xy then μ.p xy else 0).sum := fun L => by
      induction L with
      | nil => simp
      | cons R rest ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          rw [evProb_eq_probEvent]; unfold probEvent; rw [← Finset.sum_add_distrib]
    rw [hswap, evProb_eq_probEvent]; unfold probEvent
    refine Finset.sum_le_sum fun xy _ => ?_
    by_cases hf : f xy.1 xy.2 = b
    · obtain ⟨R, hR, hm⟩ := C.covers xy.1 xy.2 hf
      calc (if f xy.1 xy.2 = b then μ.p xy else 0) = μ.p xy := by simp [hf]
        _ = (if ∃ R ∈ C.rects, R.mem xy.1 xy.2 = true then μ.p xy else 0) := by
            symm; exact (ite_eq_left_iff.mpr fun hn => absurd ⟨R, hR, hm⟩ hn)
        _ ≤ _ := haux C.rects xy
    · simp only [hf, ↓reduceIte]
      exact List.sum_nonneg fun v hv => by
        obtain ⟨R', _, rfl⟩ := List.mem_map.mp hv; split_ifs; exact μ.nonneg xy; exact le_rfl
  have hex : ∃ R ∈ C.rects, evProb μ (fun xy => f xy.1 xy.2 = b) / (C.size : ℝ) ≤ evProb μ (rectMem (toRect R)) := by
    by_contra hall; push Not at hall
    have hlt : ∀ L : List (BoolRect X Y), L ≠ [] →
        (∀ R ∈ L, evProb μ (rectMem (toRect R)) < evProb μ (fun xy => f xy.1 xy.2 = b) / (C.size : ℝ)) →
        (L.map fun R => evProb μ (rectMem (toRect R))).sum <
        (L.length : ℝ) * (evProb μ (fun xy => f xy.1 xy.2 = b) / (C.size : ℝ)) := fun L => by
      induction L with
      | nil => intro hne; exact (hne rfl).elim
      | cons R rest ih =>
          intro _ hltR; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          cases rest with
          | nil => simpa using hltR R List.mem_cons_self
          | cons R2 rest2 =>
              have h1 := hltR R List.mem_cons_self
              have h2 := ih (List.cons_ne_nil _ _) fun x hx => hltR x (List.mem_cons_of_mem _ hx)
              linarith
    have hne : C.rects ≠ [] := List.ne_nil_of_length_pos hsz
    have hstrict := hlt C.rects hne hall
    have hsz_pos : (0 : ℝ) < (C.size : ℝ) := Nat.cast_pos.mpr hsz
    have hmul : (C.rects.length : ℝ) * (evProb μ (fun xy => f xy.1 xy.2 = b) / (C.size : ℝ)) =
        evProb μ (fun xy => f xy.1 xy.2 = b) := by
      change (C.size : ℝ) * (evProb μ (fun xy => f xy.1 xy.2 = b) / (C.size : ℝ)) = _
      field_simp [ne_of_gt hsz_pos]
    linarith
  obtain ⟨R, hR, hge⟩ := hex
  exact ⟨toRect R, fun xy hm => C.mono R hR xy.1 xy.2 ((hmem R xy).mp hm), hge⟩

/-- Amplification bridge from `CommunicationComplexityClassesCore.HasBPPCost` (`ε = 1/3`)
to `RandomizedQueryAndCommCore.HasRandCCCost` at `ε = 1 / 1024 < 1 / 1000` (`120`-fold majority). -/
theorem hasBPPCost_to_hasRandCCCost_1024 {X Y : Type} {f : X → Y → Bool} {c : ℕ}
    (h : HasBPPCost f c) : HasRandCCCost f (1 / 1024 : ℝ) (120 * c) := by
  classical
  obtain ⟨π, hcost, herr⟩ := h
  let R' : ℕ := π.R ^ 120
  have hR'pos : 0 < R' := Nat.pow_pos π.hR
  let e : Fin R' ≃ (Fin 120 → Fin π.R) := finPowEquiv π.R 120
  let prot' : Fin R' → DetCommProtocol X Y Bool := fun idx =>
    majorityProtocol 60 (fun j : Fin 120 => π.prot (e idx j))
  let P : RandCommProtocol X Y Bool :=
    ⟨(List.finRange R').map fun idx => ((R' : ℝ)⁻¹, prot' idx),
     fun e' he' => by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp he'; positivity,
     by
       rw [List.map_map]
       change ((List.finRange R').map fun _ => (R' : ℝ)⁻¹).sum = 1
       rw [List.map_const', List.sum_replicate, nsmul_eq_mul, List.length_finRange,
         mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hR'pos))]⟩
  refine ⟨P, ?_, fun x y => ?_⟩
  · unfold PNP.RandomizedQueryAndCommCore.RandCommProtocol.cost
    have haux : ∀ L : List (ℝ × DetCommProtocol X Y Bool),
        (∀ a ∈ L, a.2.ccCost ≤ 120 * c) → L.foldr (fun e acc => max e.2.ccCost acc) 0 ≤ 120 * c := fun L => by
      induction L with
      | nil => intro _; exact Nat.zero_le _
      | cons a rest ih =>
          intro hall
          exact max_le (hall a List.mem_cons_self) (ih fun u hu => hall u (List.mem_cons_of_mem _ hu))
    refine haux P.entries fun a ha => ?_
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp ha
    exact majorityProtocol_ccCost_le 60 _ fun j => (π.cost_le (e idx j)).trans hcost
  · let bad : Fin π.R → Bool := fun r => (π.prot r).eval x y != f x y
    have hamp := majority_amp_two_pow bad (herr x y) 10
    have hR'_real : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'pos
    have herr_eq : P.fnErrProb f x y =
        ((Finset.univ.filter fun idx : Fin R' => (prot' idx).eval x y ≠ f x y).card : ℝ) / (R' : ℝ) := by
      unfold PNP.RandomizedQueryAndCommCore.RandCommProtocol.fnErrProb
        PNP.RandomizedQueryAndCommCore.FinDist.expect
      dsimp only [P]; rw [List.map_map]
      refine (congrArg List.sum (List.map_congr_left fun idx _ => by
        dsimp only [Function.comp])).trans ?_
      have hsum_fin : ∀ (g : Fin R' → ℝ), ((List.finRange R').map g).sum = ∑ idx : Fin R', g idx := fun g => by
        have hperm : (Finset.univ : Finset (Fin R')).toList.Perm (List.finRange R') :=
          (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr fun i => by
            simp [List.mem_finRange]
        exact (hperm.map g).sum_eq.symm.trans (Finset.sum_map_toList Finset.univ g)
      rw [hsum_fin, ← Finset.mul_sum, div_eq_inv_mul]; congr 1
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun idx _ => by by_cases hEq : (prot' idx).eval x y = f x y <;> simp [hEq]
    have hcard_le : (Finset.univ.filter fun idx : Fin R' => (prot' idx).eval x y ≠ f x y).card ≤
        (Finset.univ.filter fun r : Fin 120 → Fin π.R =>
          60 ≤ (Finset.univ.filter fun j : Fin 120 => bad (r j) = true).card).card := by
      rw [← Finset.card_image_of_injective _ e.injective]
      refine Finset.card_le_card fun r hr => ?_
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hr
      have hne := (Finset.mem_filter.mp hidx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [prot'] at hne; rw [majorityProtocol_eval] at hne
      cases hf : f x y
      · simp only [hf, ne_eq, decide_eq_false_iff_not, not_not] at hne
        refine hne.trans (Finset.card_le_card fun j hj => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, hf] at hj ⊢
        simp [hj]
      · simp only [hf, ne_eq, decide_eq_true_eq, not_le] at hne
        have hcomp : (Finset.univ.filter fun j : Fin 120 => (π.prot (e idx j)).eval x y = true).card +
            (Finset.univ.filter fun j : Fin 120 => bad (e idx j) = true).card = 120 := by
          have hd : Disjoint (Finset.univ.filter fun j : Fin 120 => (π.prot (e idx j)).eval x y = true)
              (Finset.univ.filter fun j : Fin 120 => bad (e idx j) = true) :=
            Finset.disjoint_filter.mpr fun j _ ht hb => by simp [bad, hf, ht] at hb
          have hu : (Finset.univ.filter fun j : Fin 120 => (π.prot (e idx j)).eval x y = true) ∪
              (Finset.univ.filter fun j : Fin 120 => bad (e idx j) = true) = Finset.univ := by
            ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, bad, hf]
            cases (π.prot (e idx j)).eval x y <;> simp
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        omega
    rw [herr_eq, div_le_iff₀ hR'_real]
    have hnat : 1024 * (Finset.univ.filter fun idx : Fin R' => (prot' idx).eval x y ≠ f x y).card ≤ R' :=
      (Nat.mul_le_mul_left 1024 hcard_le).trans hamp
    have hreal : (1024 : ℝ) * ((Finset.univ.filter fun idx : Fin R' => (prot' idx).eval x y ≠ f x y).card : ℝ) ≤
        (R' : ℝ) := by exact_mod_cast hnat
    linarith

end TribesDefsAndCovers

/-! ## Section 2: Harsha–Jain Distribution `μ`, Involutions `swapAB`/`swapLK`, & `(U₀, U₁, U₂)` -/
section HarshaJainDistribution

open Classical

/-- Non-special block partition `(tA, l)` of `Fin (2 r + 1)` with `|tA| = r` and `l ∉ tA`;
Bob's set `tB` is uniquely determined as `univ \ (tA ∪ {l})`. -/
@[ext] structure NonSpecPart (r : ℕ) where
  -- Alice's `r`-element subset in the block.
  tA : Finset (Fin (2 * r + 1))
  -- Designated common index `l` outside `tA`.
  l : Fin (2 * r + 1)
  -- Cardinality invariant `|tA| = r`.
  card_tA : tA.card = r
  -- Disjointness invariant `l ∉ tA`.
  l_notMem : l ∉ tA

/-- Bob's complementary `r`-element subset `tB = univ \ insert l tA` for a `NonSpecPart r`. -/
def NonSpecPart.tB {r : ℕ} (p : NonSpecPart r) : Finset (Fin (2 * r + 1)) :=
  Finset.univ \ insert p.l p.tA

/-- Cardinality `|p.tB| = r`. -/
theorem NonSpecPart.card_tB {r : ℕ} (p : NonSpecPart r) : p.tB.card = r := by
  unfold NonSpecPart.tB
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_insert_of_notMem p.l_notMem,
    p.card_tA, Finset.card_univ, Fintype.card_fin]
  omega

/-- `p.l ∉ p.tB`. -/
theorem NonSpecPart.l_notMem_tB {r : ℕ} (p : NonSpecPart r) : p.l ∉ p.tB := by
  simp [NonSpecPart.tB]

/-- Disjointness `p.tA ∩ p.tB = ∅`. -/
theorem NonSpecPart.disjoint_tA_tB {r : ℕ} (p : NonSpecPart r) : Disjoint p.tA p.tB :=
  Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_of_mem ha)

/-- Swapping `tA` and `tB` in a non-special block partition is an involution. -/
def NonSpecPart.swap {r : ℕ} (p : NonSpecPart r) : NonSpecPart r :=
  ⟨p.tB, p.l, p.card_tB, p.l_notMem_tB⟩

/-- `p.swap.tB = p.tA`. -/
theorem NonSpecPart.swap_tB {r : ℕ} (p : NonSpecPart r) : p.swap.tB = p.tA := by
  ext u; simp only [NonSpecPart.swap, NonSpecPart.tB, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_insert, not_or]
  by_cases hu : u ∈ p.tA
  · exact iff_of_true ⟨fun h => p.l_notMem (h ▸ hu), fun h => h.2 hu⟩ hu
  · by_cases hl : u = p.l
    · exact iff_of_false (fun h => h.1 hl) hu
    · exact iff_of_false (fun h => h.2 ⟨hl, hu⟩) hu

/-- `p.swap.swap = p`. -/
theorem NonSpecPart.swap_swap {r : ℕ} (p : NonSpecPart r) : p.swap.swap = p :=
  NonSpecPart.ext p.swap_tB rfl

-- `Fintype` instance on `NonSpecPart r`.
noncomputable instance instFintypeNonSpecPart (r : ℕ) : Fintype (NonSpecPart r) :=
  Fintype.ofEquiv { p : Finset (Fin (2 * r + 1)) × Fin (2 * r + 1) // p.1.card = r ∧ p.2 ∉ p.1 }
    ⟨fun ⟨⟨tA, l⟩, hc, hl⟩ => ⟨tA, l, hc, hl⟩, fun p => ⟨⟨p.tA, p.l⟩, p.card_tA, p.l_notMem⟩,
     fun ⟨⟨_, _⟩, _, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩

/-- `Nonempty` instance on `NonSpecPart r`. -/
instance instNonemptyNonSpecPart (r : ℕ) : Nonempty (NonSpecPart r) :=
  ⟨⟨Finset.univ.filter fun u : Fin (2 * r + 1) => u.1 < r, ⟨r, by omega⟩, by
    have hcard : (Finset.univ.filter fun u : Fin (2 * r + 1) => u.1 < r).card = r := by
      have hfilt : (Finset.univ.filter fun u : Fin (2 * r + 1) => u.1 < r) =
          Finset.univ.image (fun i : Fin r => (⟨i.1, by omega⟩ : Fin (2 * r + 1))) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨u.1, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
      exact (congrArg Finset.card hfilt).trans <| by
        rw [Finset.card_image_of_injective Finset.univ
          (f := fun i : Fin r => (⟨i.1, by omega⟩ : Fin (2 * r + 1)))
          (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)), Finset.card_univ, Fintype.card_fin]
    exact hcard, by simp⟩⟩

/-- Harsha–Jain conditioning variable `T` (`HJ14` §3): special block index `j`, Alice's per-block
partition `nonSpec : Fin (2 r + 1) → NonSpecPart r`, special intersection index `k ∈ (nonSpec j).tA`,
and special excluded index `d ∈ (nonSpec j).tB`. -/
@[ext] structure TribesCond (r : ℕ) where
  -- Special block index `j ∈ Fin (2 r + 1)`.
  j : Fin (2 * r + 1)
  -- Per-block `(tA_i, l_i)` view (`i = j` gives `(tA_j, l_j)`).
  nonSpec : Fin (2 * r + 1) → NonSpecPart r
  -- Special index `k_j ∈ tA_j`.
  k : Fin (2 * r + 1)
  -- Excluded index `d_j ∈ (nonSpec j).tB` (so `tB_j = insert k ((nonSpec j).tB.erase d)`).
  d : Fin (2 * r + 1)
  -- Membership `k ∈ (nonSpec j).tA`.
  hk : k ∈ (nonSpec j).tA
  -- Membership `d ∈ (nonSpec j).tB`.
  hd : d ∈ (nonSpec j).tB

/-- Alice's `r`-element subset `tA_i` in block `i`. -/
def TribesCond.tA {r : ℕ} (t : TribesCond r) (i : Fin (2 * r + 1)) : Finset (Fin (2 * r + 1)) :=
  (t.nonSpec i).tA

/-- Common index `l_i` in block `i`. -/
def TribesCond.l {r : ℕ} (t : TribesCond r) (i : Fin (2 * r + 1)) : Fin (2 * r + 1) :=
  (t.nonSpec i).l

/-- Bob's `r`-element subset `tB_i` in block `i`: `(nonSpec i).tB` for `i ≠ j`, and
`insert t.k ((nonSpec j).tB.erase t.d)` for `i = j`. -/
def TribesCond.tB {r : ℕ} (t : TribesCond r) (i : Fin (2 * r + 1)) : Finset (Fin (2 * r + 1)) :=
  if i = t.j then insert t.k ((t.nonSpec t.j).tB.erase t.d) else (t.nonSpec i).tB

/-- `|t.tB i| = r` for every block `i`. -/
theorem TribesCond.card_tB {r : ℕ} (t : TribesCond r) (i : Fin (2 * r + 1)) : (t.tB i).card = r := by
  unfold TribesCond.tB; split_ifs with h
  · have hkn : t.k ∉ (t.nonSpec t.j).tB.erase t.d := fun hm =>
      Finset.disjoint_left.mp (t.nonSpec t.j).disjoint_tA_tB t.hk (Finset.mem_of_mem_erase hm)
    rw [Finset.card_insert_of_notMem hkn, Finset.card_erase_of_mem t.hd, (t.nonSpec t.j).card_tB]
    have hpos : 0 < r := by
      have := Finset.card_pos.mpr ⟨t.k, t.hk⟩; rw [(t.nonSpec t.j).card_tA] at this; omega
    omega
  · exact (t.nonSpec i).card_tB

/-- `t.l i ∉ t.tB i` for every block `i`. -/
theorem TribesCond.l_notMem_tB {r : ℕ} (t : TribesCond r) (i : Fin (2 * r + 1)) : t.l i ∉ t.tB i := by
  unfold TribesCond.tB TribesCond.l; split_ifs with h
  · subst h; simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨fun heq => (t.nonSpec t.j).l_notMem (heq ▸ t.hk), fun _ hm => (t.nonSpec t.j).l_notMem_tB hm⟩
  · exact (t.nonSpec i).l_notMem_tB

/-- `t.tA t.j ∩ t.tB t.j = {t.k}` in the special block `j`. -/
theorem TribesCond.inter_spec {r : ℕ} (t : TribesCond r) : t.tA t.j ∩ t.tB t.j = {t.k} := by
  ext u; simp only [TribesCond.tA, TribesCond.tB, ↓reduceIte, Finset.mem_inter, Finset.mem_insert,
    Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨ha, rfl | ⟨_, hb⟩⟩
    · rfl
    · exact (Finset.disjoint_left.mp (t.nonSpec t.j).disjoint_tA_tB ha hb).elim
  · rintro rfl; exact ⟨t.hk, Or.inl rfl⟩

-- `Fintype` instance on `TribesCond r`.
noncomputable instance instFintypeTribesCond (r : ℕ) : Fintype (TribesCond r) :=
  Fintype.ofEquiv
    { p : Fin (2 * r + 1) × (Fin (2 * r + 1) → NonSpecPart r) × Fin (2 * r + 1) × Fin (2 * r + 1) //
      p.2.2.1 ∈ (p.2.1 p.1).tA ∧ p.2.2.2 ∈ (p.2.1 p.1).tB }
    ⟨fun ⟨⟨j, ns, k, d⟩, hk, hd⟩ => ⟨j, ns, k, d, hk, hd⟩,
     fun t => ⟨⟨t.j, t.nonSpec, t.k, t.d⟩, t.hk, t.hd⟩,
     fun ⟨⟨_, _, _, _⟩, _, _⟩ => rfl, fun ⟨_, _, _, _, _, _⟩ => rfl⟩

/-- `Nonempty` instance on `TribesCond r` whenever `1 ≤ r`. -/
theorem tribesCond_nonempty {r : ℕ} (hr : 1 ≤ r) : Nonempty (TribesCond r) := by
  let p0 : NonSpecPart r := Classical.arbitrary (NonSpecPart r)
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [p0.card_tA]; omega)
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by rw [p0.card_tB]; omega)
  exact ⟨⟨0, fun _ => p0, k, d, hk, hd⟩⟩

/-- Exact Alice-Bob symmetry involution `swapAB : TribesCond r → TribesCond r` exchanging
`tA i` and `tB i` across all blocks while fixing `j, l, k, d`. -/
def TribesCond.swapAB {r : ℕ} (t : TribesCond r) : TribesCond r where
  j := t.j
  nonSpec := fun i => ⟨t.tB i, t.l i, t.card_tB i, t.l_notMem_tB i⟩
  k := t.k
  d := t.d
  hk := by simp [TribesCond.tB]
  hd := by
    simp only [NonSpecPart.tB, TribesCond.tB, TribesCond.l, ↓reduceIte, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨fun heq => (t.nonSpec t.j).l_notMem_tB (heq ▸ t.hd),
      fun heq => Finset.disjoint_left.mp (t.nonSpec t.j).disjoint_tA_tB (heq ▸ t.hk) t.hd,
      fun h => h.1 rfl⟩

/-- `t.swapAB.tB i = t.tA i` for every block `i`. -/
theorem TribesCond.swapAB_tB {r : ℕ} (t : TribesCond r) (i : Fin (2 * r + 1)) :
    t.swapAB.tB i = t.tA i := by
  ext u; unfold TribesCond.tB TribesCond.swapAB TribesCond.tA TribesCond.l
  by_cases hij : i = t.j
  · subst hij
    simp only [↓reduceIte, NonSpecPart.tB, TribesCond.tB, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
    constructor
    · rintro (rfl | ⟨hud, hnl, hnk, hnb⟩)
      · exact t.hk
      · by_contra hna
        exact hnb ⟨hud, hnl, hna⟩
    · intro ha
      by_cases huk : u = t.k
      · exact Or.inl huk
      · refine Or.inr ⟨fun hud => Finset.disjoint_left.mp (t.nonSpec t.j).disjoint_tA_tB ha (hud ▸ t.hd),
          fun hnl => (t.nonSpec t.j).l_notMem (hnl ▸ ha), huk, fun hb => hb.2.2 ha⟩
  · simp only [hij, ↓reduceIte, NonSpecPart.tB, TribesCond.tB]
    simpa [NonSpecPart.swap, NonSpecPart.tB] using Finset.ext_iff.mp (t.nonSpec i).swap_tB u

/-- `t.swapAB.swapAB = t`. -/
theorem TribesCond.swapAB_swapAB {r : ℕ} (t : TribesCond r) : t.swapAB.swapAB = t := by
  ext i u
  · rfl
  · exact Finset.ext_iff.mp (t.swapAB_tB i) u
  · rfl
  · rfl
  · rfl

/-- Exact `l_j ↔ k_j` involution `swapLK : TribesCond r → TribesCond r` (`t'` in `HJ14` §3.1)
preserving `tA_j ∪ {l_j}` and `tB_j ∪ {l_j}` identically. -/
def TribesCond.swapLK {r : ℕ} (t : TribesCond r) : TribesCond r where
  j := t.j
  nonSpec := fun i =>
    if i = t.j then
      ⟨insert (t.l t.j) ((t.tA t.j).erase t.k), t.k, by
        have hln : t.l t.j ∉ (t.tA t.j).erase t.k := fun hm => (t.nonSpec t.j).l_notMem (Finset.mem_of_mem_erase hm)
        unfold TribesCond.tA TribesCond.l at hln ⊢
        rw [Finset.card_insert_of_notMem hln, Finset.card_erase_of_mem t.hk, (t.nonSpec t.j).card_tA]
        have hpos := Finset.card_pos.mpr ⟨t.k, t.hk⟩; rw [(t.nonSpec t.j).card_tA] at hpos; omega,
       by
        unfold TribesCond.tA TribesCond.l
        simp [show t.k ≠ (t.nonSpec t.j).l from fun h => (t.nonSpec t.j).l_notMem (h ▸ t.hk)]⟩
    else t.nonSpec i
  k := t.l t.j
  d := t.d
  hk := by simp
  hd := by
    simp only [↓reduceIte, NonSpecPart.tB, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨fun heq => Finset.disjoint_left.mp (t.nonSpec t.j).disjoint_tA_tB t.hk (heq ▸ t.hd),
      fun heq => by unfold TribesCond.l at heq; exact (t.nonSpec t.j).l_notMem_tB (heq ▸ t.hd),
      fun _ ha => Finset.disjoint_left.mp (t.nonSpec t.j).disjoint_tA_tB ha t.hd⟩

/-- `swapLK` preserves Alice's support `insert (t.l i) (t.tA i)` for every block `i`. -/
theorem TribesCond.swapLK_supportA {r : ℕ} (t : TribesCond r) (i : Fin (2 * r + 1)) :
    insert (t.swapLK.l i) (t.swapLK.tA i) = insert (t.l i) (t.tA i) := by
  ext u; unfold TribesCond.swapLK TribesCond.l TribesCond.tA; by_cases h : i = t.j
  · subst h; simp only [↓reduceIte, Finset.mem_insert, Finset.mem_erase]
    exact ⟨by rintro (rfl | rfl | ⟨_, ha⟩); exact Or.inr t.hk; exact Or.inl rfl; exact Or.inr ha,
           by
             rintro (rfl | ha); exact Or.inr (Or.inl rfl); by_cases huk : u = t.k; exact Or.inl huk
             exact Or.inr (Or.inr ⟨huk, ha⟩)⟩
  · simp only [h, ↓reduceIte]

/-- `swapLK` preserves Bob's support `insert (t.l i) (t.tB i)` for every block `i`. -/
theorem TribesCond.swapLK_supportB {r : ℕ} (t : TribesCond r) (i : Fin (2 * r + 1)) :
    insert (t.swapLK.l i) (t.swapLK.tB i) = insert (t.l i) (t.tB i) := by
  ext u; unfold TribesCond.swapLK TribesCond.l TribesCond.tB; by_cases h : i = t.j
  · subst h
    simp only [↓reduceIte, NonSpecPart.tB, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_or, not_and]
    constructor
    · rintro (rfl | rfl | ⟨hud, hnk, hnl, hna⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hud, hnl, fun ha => hna hnk ha⟩)
    · rintro (rfl | rfl | ⟨hud, hnl, hna⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · by_cases huk : u = t.k
        · exact Or.inl huk
        · exact Or.inr (Or.inr ⟨hud, huk, hnl, fun _ ha => hna ha⟩)
  · simp only [h, ↓reduceIte]

/-- `t.swapLK.swapLK = t`. -/
theorem TribesCond.swapLK_swapLK {r : ℕ} (t : TribesCond r) : t.swapLK.swapLK = t := by
  refine TribesCond.ext rfl (funext fun i => ?_) ?_ rfl
  · by_cases h : i = t.j
    · subst h; refine NonSpecPart.ext ?_ (by simp [TribesCond.swapLK, TribesCond.l])
      ext u; simp only [TribesCond.swapLK, TribesCond.tA, TribesCond.l, ↓reduceIte, Finset.mem_insert, Finset.mem_erase]
      exact ⟨by rintro (rfl | ⟨hnl, rfl | ⟨_, ha⟩⟩); exact t.hk; exact (hnl rfl).elim; exact ha,
             fun ha => by
               by_cases huk : u = t.k; exact Or.inl huk
               exact Or.inr ⟨fun h => (t.nonSpec t.j).l_notMem (h ▸ ha), Or.inr ⟨huk, ha⟩⟩⟩
    · simp only [TribesCond.swapLK, h, ↓reduceIte]
  · simp [TribesCond.swapLK, TribesCond.l]

/-- Boolean row `row : Fin m → Bool` supported inside `S` with exact Hamming weight `w`. -/
def IsBlockRow {m : ℕ} (S : Finset (Fin m)) (w : ℕ) (row : Fin m → Bool) : Prop :=
  (Finset.univ.filter fun u => row u = true) ⊆ S ∧ (Finset.univ.filter fun u => row u = true).card = w

/-- Exact cardinality of `{ row : Fin m → Bool | IsBlockRow S w row }` equals `Nat.choose S.card w`. -/
theorem card_isBlockRow {m : ℕ} (S : Finset (Fin m)) (w : ℕ) :
    (Finset.univ.filter fun row : Fin m → Bool => IsBlockRow S w row).card = Nat.choose S.card w := by
  rw [← Finset.card_powersetCard w S]
  refine Finset.card_bij (fun row _ => Finset.univ.filter fun u => row u = true)
    (fun row h => Finset.mem_powersetCard.mpr (Finset.mem_filter.mp h).2)
    (fun r₁ _ r₂ _ heq => funext fun u => by
      have hu := Finset.ext_iff.mp heq u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      cases h1 : r₁ u <;> cases h2 : r₂ u <;> simp [h1, h2] at hu ⊢)
    (fun A hA => ⟨fun u => decide (u ∈ A),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        unfold IsBlockRow
        have hsub : (Finset.univ.filter fun u : Fin m => decide (u ∈ A) = true) = A := by ext u; simp
        rw [hsub]; exact Finset.mem_powersetCard.mp hA⟩,
      by ext u; simp⟩)

/-- Valid Alice input `x : TribesInput r` given `t : TribesCond r`:
for `i ≠ j`, `x i (t.l i) = true` and `r / 2` ones inside `t.tA i`;
for `i = j`, `r / 2 + 1` ones inside `insert (t.l j) (t.tA j)`. -/
def ValidAlice {r : ℕ} (t : TribesCond r) (x : TribesInput r) : Prop :=
  (∀ i, i ≠ t.j → x i (t.l i) = true ∧ IsBlockRow (t.tA i) (r / 2) (fun u => if u = t.l i then false else x i u)) ∧
  IsBlockRow (insert (t.l t.j) (t.tA t.j)) (r / 2 + 1) (x t.j)

/-- Valid Bob input `y : TribesInput r` given `t : TribesCond r` (identical to `ValidAlice t.swapAB`). -/
def ValidBob {r : ℕ} (t : TribesCond r) (y : TribesInput r) : Prop :=
  ValidAlice t.swapAB y

/-- Exact count of valid rows in a non-special block equals `Nat.choose r (r / 2)`. -/
theorem card_nonSpecRow {r : ℕ} (S : Finset (Fin (2 * r + 1))) (l : Fin (2 * r + 1))
    (hS : S.card = r) (hl : l ∉ S) :
    (Finset.univ.filter fun row : Fin (2 * r + 1) → Bool =>
      row l = true ∧ IsBlockRow S (r / 2) (fun u => if u = l then false else row u)).card =
      Nat.choose r (r / 2) := by
  have hch : Nat.choose r (r / 2) = Nat.choose S.card (r / 2) := by rw [hS]
  rw [hch, ← card_isBlockRow S (r / 2)]
  refine Finset.card_bij (fun row _ => fun u => if u = l then false else row u)
    (fun row h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩)
    (fun r₁ h1 r₂ h2 heq => funext fun u => by
      by_cases hul : u = l
      · subst hul; exact (Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm
      · simpa [hul] using congrFun heq u)
    (fun row h => ⟨fun u => if u = l then true else row u,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by
        have hrl : row l = false := by
          by_contra hne; have ht : row l = true := by cases h' : row l <;> simp_all
          exact hl ((Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ht⟩))
        have heq : (fun u => if u = l then false else if u = l then true else row u) = row :=
          funext fun u => by by_cases hul : u = l <;> simp [hul, hrl]
        rw [heq]; exact (Finset.mem_filter.mp h).2⟩,
      funext fun u => by
        have hrl : row l = false := by
          by_contra hne; have ht : row l = true := by cases h' : row l <;> simp_all
          exact hl ((Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ht⟩))
        by_cases hul : u = l <;> simp [hul, hrl]⟩)

/-- Exact cardinality of `{ x | ValidAlice t x }` equals `C(r, r / 2)^(2 r) * C(r + 1, r / 2 + 1)`. -/
theorem card_validAlice {r : ℕ} (t : TribesCond r) :
    (Finset.univ.filter fun x : TribesInput r => ValidAlice t x).card =
      Nat.choose r (r / 2) ^ (2 * r) * Nat.choose (r + 1) (r / 2 + 1) := by
  let P : Fin (2 * r + 1) → (Fin (2 * r + 1) → Bool) → Prop := fun i row =>
    if i = t.j then IsBlockRow (insert (t.l t.j) (t.tA t.j)) (r / 2 + 1) row
    else row (t.l i) = true ∧ IsBlockRow (t.tA i) (r / 2) (fun u => if u = t.l i then false else row u)
  have heq : (Finset.univ.filter fun x : TribesInput r => ValidAlice t x) =
      Fintype.piFinset fun i => Finset.univ.filter (P i) := by
    ext x; rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, ValidAlice, P]
    constructor
    · rintro ⟨h1, h2⟩ i; split_ifs with h; exact h ▸ h2; exact h1 i h
    · intro h; exact ⟨fun i hi => by simpa [hi] using h i, by simpa using h t.j⟩
  rw [heq, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t.j), mul_comm]
  have hj : (Finset.univ.filter (P t.j)).card = Nat.choose (r + 1) (r / 2 + 1) := by
    simp only [P, ↓reduceIte, card_isBlockRow]; unfold TribesCond.l TribesCond.tA
    rw [Finset.card_insert_of_notMem (t.nonSpec t.j).l_notMem, (t.nonSpec t.j).card_tA]
  have hrest : ∀ i ∈ Finset.univ.erase t.j, (Finset.univ.filter (P i)).card = Nat.choose r (r / 2) := fun i hi => by
    have hne : i ≠ t.j := (Finset.mem_erase.mp hi).1
    simp only [P, hne, ↓reduceIte]
    exact card_nonSpecRow (t.tA i) (t.l i) (t.nonSpec i).card_tA (t.nonSpec i).l_notMem
  rw [hj, Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ t.j),
    Finset.card_univ, Fintype.card_fin]
  simp

/-- Positivity of `{ x | ValidAlice t x }.card`. -/
theorem card_validAlice_pos {r : ℕ} (t : TribesCond r) :
    0 < (Finset.univ.filter fun x : TribesInput r => ValidAlice t x).card := by
  rw [card_validAlice]
  exact Nat.mul_pos (Nat.pow_pos (Nat.choose_pos (Nat.div_le_self r 2)))
    (Nat.choose_pos (by omega))

/-- Conditional Alice distribution `condAlice t : ProbDist (TribesInput r)` (uniform over `ValidAlice t`). -/
noncomputable def condAlice {r : ℕ} (t : TribesCond r) : ProbDist (TribesInput r) where
  p x := if ValidAlice t x then ((Finset.univ.filter fun x' : TribesInput r => ValidAlice t x').card : ℝ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt (card_validAlice_pos t)))]

/-- Conditional Bob distribution `condBob t := condAlice t.swapAB`. -/
noncomputable def condBob {r : ℕ} (t : TribesCond r) : ProbDist (TribesInput r) :=
  condAlice t.swapAB

/-- `ValidAlice` is invariant under `swapLK` (`t'`). -/
theorem validAlice_swapLK_iff {r : ℕ} (t : TribesCond r) (x : TribesInput r) :
    ValidAlice t.swapLK x ↔ ValidAlice t x := by
  unfold ValidAlice
  have h1 : ∀ i, i ≠ t.j → (t.swapLK.l i = t.l i ∧ t.swapLK.tA i = t.tA i) := fun i hi => by
    simp [TribesCond.swapLK, TribesCond.l, TribesCond.tA, hi]
  have hj : t.swapLK.j = t.j := rfl
  constructor
  · rintro ⟨ha, hb⟩; refine ⟨fun i hi => by simpa [(h1 i hi).1, (h1 i hi).2] using ha i hi, ?_⟩
    rw [hj, t.swapLK_supportA t.j] at hb; exact hb
  · rintro ⟨ha, hb⟩; refine ⟨fun i hi => by simpa [(h1 i hi).1, (h1 i hi).2] using ha i hi, ?_⟩
    rw [hj, t.swapLK_supportA t.j]; exact hb

/-- `condAlice t.swapLK = condAlice t`. -/
theorem condAlice_swapLK {r : ℕ} (t : TribesCond r) : condAlice t.swapLK = condAlice t := by
  ext x; unfold condAlice; dsimp only
  simp_rw [validAlice_swapLK_iff t]

/-- `condBob t.swapLK = condBob t`. -/
theorem condBob_swapLK {r : ℕ} (t : TribesCond r) : condBob t.swapLK = condBob t := by
  ext y; unfold condBob condAlice; dsimp only
  have hiff : ∀ y', ValidAlice t.swapLK.swapAB y' ↔ ValidAlice t.swapAB y' := fun y' => by
    unfold ValidAlice
    have h1 : ∀ i, i ≠ t.j → (t.swapLK.swapAB.l i = t.swapAB.l i ∧ t.swapLK.swapAB.tA i = t.swapAB.tA i) :=
      fun i hi => by simp [TribesCond.swapLK, TribesCond.swapAB, TribesCond.l, TribesCond.tA, TribesCond.tB, hi]
    have h2 : insert (t.swapLK.swapAB.l t.j) (t.swapLK.swapAB.tA t.j) =
        insert (t.swapAB.l t.j) (t.swapAB.tA t.j) := by
      simpa [TribesCond.swapAB, TribesCond.tA, TribesCond.l] using t.swapLK_supportB t.j
    have hj1 : t.swapLK.swapAB.j = t.j := rfl
    have hj2 : t.swapAB.j = t.j := rfl
    constructor
    · rintro ⟨ha, hb⟩; refine ⟨fun i hi => by simpa [(h1 i hi).1, (h1 i hi).2] using ha i hi, ?_⟩
      rw [hj1, h2] at hb; exact hj2.symm ▸ hb
    · rintro ⟨ha, hb⟩; refine ⟨fun i hi => by simpa [(h1 i hi).1, (h1 i hi).2] using ha i hi, ?_⟩
      rw [hj1, h2]; exact hj2 ▸ hb
  simp_rw [hiff]

/-- Conditional product distribution `condDist t := prodProbDist (condAlice t) (condBob t)`. -/
noncomputable def condDist {r : ℕ} (t : TribesCond r) : ProbDist (TribesInput r × TribesInput r) :=
  prodProbDist (condAlice t) (condBob t)

/-- Any `(x, y)` in the support of `condDist t` satisfies `ValidAlice t x ∧ ValidBob t y`. -/
theorem condDist_ne_zero_valid {r : ℕ} (t : TribesCond r) {xy : TribesInput r × TribesInput r}
    (hne : (condDist t).p xy ≠ 0) : ValidAlice t xy.1 ∧ ValidBob t xy.2 := by
  unfold condDist prodProbDist condBob condAlice at hne; dsimp only at hne
  refine ⟨by by_contra h; rw [ite_of_false h, zero_mul] at hne; exact hne rfl,
          by by_contra h; unfold ValidBob at h; rw [ite_of_false h, mul_zero] at hne; exact hne rfl⟩

/-- Harsha–Jain mixture distribution `tribesDist r` (`μ` in `HJ14` §3):
uniform over `t : TribesCond r`, then `(X, Y) ~ condDist t`. -/
noncomputable def tribesDist {r : ℕ} (hr : 1 ≤ r) : ProbDist (TribesInput r × TribesInput r) :=
  haveI : Nonempty (TribesCond r) := tribesCond_nonempty hr
  { p xy := ((Fintype.card (TribesCond r) : ℝ)⁻¹) * ∑ t : TribesCond r, (condDist t).p xy
    nonneg xy := mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => (condDist t).nonneg xy)
    sum_one := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [(condDist _).sum_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)) }

/-- Mixture expectation identity `evProb (tribesDist hr) E = E_{t ~ Unif}[evProb (condDist t) E]`. -/
theorem evProb_tribesDist_eq {r : ℕ} (hr : 1 ≤ r) (E : TribesInput r × TribesInput r → Prop) :
    evProb (tribesDist hr) E =
      ((Fintype.card (TribesCond r) : ℝ)⁻¹) * ∑ t : TribesCond r, evProb (condDist t) E := by
  simp_rw [evProb_eq_probEvent]; unfold probEvent tribesDist; dsimp only
  simp_rw [show ∀ xy, (if E xy then ((Fintype.card (TribesCond r) : ℝ)⁻¹) * ∑ t : TribesCond r,
      (condDist t).p xy else 0) =
    ((Fintype.card (TribesCond r) : ℝ)⁻¹) * ∑ t : TribesCond r, if E xy then (condDist t).p xy else 0 from fun xy => by
      by_cases h : E xy <;> simp [h]]
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- Number of coordinate-wise `1`-intersections between `x` and `y` across all `n = (2 r + 1)²` bits. -/
def interCount {r : ℕ} (x y : TribesInput r) : ℕ :=
  ∑ j : Fin (2 * r + 1), (Finset.univ.filter fun i : Fin (2 * r + 1) => x j i && y j i).card

/-- `U₀ / U₁ / U₂` support-layer partition (`HJ14` §3): `TribesLayer r i (x, y)` holds iff `(x, y)`
lies in `supp(μ)` and has exactly `2 r + i` intersections (`i ∈ {0, 1, 2}`). -/
def TribesLayer {r : ℕ} (hr : 1 ≤ r) (i : ℕ) (xy : TribesInput r × TribesInput r) : Prop :=
  0 < (tribesDist hr).p xy ∧ interCount xy.1 xy.2 = 2 * r + i

/-- On any `(x, y)` in the support of `condDist t`, every non-special block `i ≠ t.j` has unique
intersection `{t.l i}` and the special block `t.j` intersects only within `{t.l t.j, t.k}`. -/
theorem interCount_of_valid {r : ℕ} (t : TribesCond r) {x y : TribesInput r}
    (hx : ValidAlice t x) (hy : ValidBob t y) :
    interCount x y = 2 * r +
      (if x t.j (t.l t.j) && y t.j (t.l t.j) then 1 else 0) +
      (if x t.j t.k && y t.j t.k then 1 else 0) := by
  have hnon : ∀ i, i ≠ t.j → (Finset.univ.filter fun u : Fin (2 * r + 1) => x i u && y i u) = {t.l i} := fun i hi => by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Bool.and_eq_true]
    have hxi := hx.1 i hi; have hyi := hy.1 i hi
    simp only [TribesCond.swapAB, TribesCond.l, TribesCond.tA, TribesCond.tB, hi, ↓reduceIte] at hyi
    constructor
    · rintro ⟨hxu, hyu⟩; by_contra hne
      have ha : u ∈ t.tA i := hxi.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [hne, hxu]⟩)
      have hne' : u ≠ (t.nonSpec i).l := hne
      have hb : u ∈ (t.nonSpec i).tB := hyi.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [hne', hyu]⟩)
      exact Finset.disjoint_left.mp (t.nonSpec i).disjoint_tA_tB ha hb
    · rintro rfl; exact ⟨hxi.1, hyi.1⟩
  have hspec : (Finset.univ.filter fun u : Fin (2 * r + 1) => x t.j u && y t.j u) ⊆ {t.l t.j, t.k} := fun u hu => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hu
    have ha : u ∈ insert (t.l t.j) (t.tA t.j) := hx.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.1⟩)
    have hb : u ∈ insert (t.l t.j) (t.tB t.j) := by
      have := hy.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.2⟩)
      simpa [TribesCond.swapAB, TribesCond.l, TribesCond.tA] using this
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact Finset.mem_insert_self _ _
      · have hk : u = t.k := Finset.mem_singleton.mp (t.inter_spec ▸ Finset.mem_inter.mpr ⟨ha', hb'⟩)
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hk)
  have hkl : t.l t.j ≠ t.k := fun h => by unfold TribesCond.l at h; exact (t.nonSpec t.j).l_notMem (h ▸ t.hk)
  have hspec_card : (Finset.univ.filter fun u : Fin (2 * r + 1) => x t.j u && y t.j u).card =
      (if x t.j (t.l t.j) && y t.j (t.l t.j) then 1 else 0) + (if x t.j t.k && y t.j t.k then 1 else 0) := by
    rw [show (Finset.univ.filter fun u => x t.j u && y t.j u) =
        ({t.l t.j, t.k} : Finset _).filter fun u => x t.j u && y t.j u by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨hspec (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩), h⟩, fun h => h.2⟩]
    rw [Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp [hkl]
  unfold interCount
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t.j), hspec_card]
  have hrest : ∑ i ∈ Finset.univ.erase t.j, (Finset.univ.filter fun u => x i u && y i u).card = 2 * r := by
    rw [Finset.sum_congr rfl fun i hi => by rw [hnon i (Finset.mem_erase.mp hi).1, Finset.card_singleton],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t.j), Finset.card_univ, Fintype.card_fin]
    simp
  omega

/-- Every `U₀` input has `tribesFn r x y = false`, and every `U₁ ∪ U₂` input has `tribesFn r x y = true`. -/
theorem tribesFn_on_layers {r : ℕ} (hr : 1 ≤ r) {xy : TribesInput r × TribesInput r} :
    (TribesLayer hr 0 xy → tribesFn r xy.1 xy.2 = false) ∧
    (TribesLayer hr 1 xy → tribesFn r xy.1 xy.2 = true) ∧
    (TribesLayer hr 2 xy → tribesFn r xy.1 xy.2 = true) := by
  have hex_t : ∀ i, TribesLayer hr i xy → ∃ t : TribesCond r, ValidAlice t xy.1 ∧ ValidBob t xy.2 := fun i ⟨hpos,
      _⟩ => by
    unfold tribesDist at hpos; dsimp only at hpos
    have hsum_pos : 0 < ∑ t : TribesCond r, (condDist t).p xy :=
      (mul_pos_iff_of_pos_left (by have := tribesCond_nonempty hr; positivity)).mp hpos
    obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
    exact ⟨t, condDist_ne_zero_valid t ht⟩
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · obtain ⟨t, hx, hy⟩ := hex_t 0 h0
    have hc := interCount_of_valid t hx hy; rw [h0.2] at hc
    have hnl : (xy.1 t.j (t.l t.j) && xy.2 t.j (t.l t.j)) = false := by
      cases h : xy.1 t.j (t.l t.j) && xy.2 t.j (t.l t.j); rfl; simp [h] at hc; omega
    have hnk : (xy.1 t.j t.k && xy.2 t.j t.k) = false := by
      cases h : xy.1 t.j t.k && xy.2 t.j t.k; rfl; simp [h] at hc; omega
    unfold tribesFn; simp only [decide_eq_false_iff_not, not_forall, not_exists]
    refine ⟨t.j, fun u => ?_⟩
    by_contra hu
    have ha : u ∈ insert (t.l t.j) (t.tA t.j) := hx.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        (Bool.and_eq_true _ _ |>.mp hu).1⟩)
    have hb : u ∈ insert (t.l t.j) (t.tB t.j) := by
      have := hy.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Bool.and_eq_true _ _ |>.mp hu).2⟩)
      simpa [TribesCond.swapAB, TribesCond.l, TribesCond.tA] using this
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rw [hu] at hnl; cases hnl
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · rw [hu] at hnl; cases hnl
      · have hk : u = t.k := Finset.mem_singleton.mp (t.inter_spec ▸ Finset.mem_inter.mpr ⟨ha', hb'⟩)
        subst hk; rw [hu] at hnk; cases hnk
  · obtain ⟨t, hx, hy⟩ := hex_t 1 h1
    have hc := interCount_of_valid t hx hy; rw [h1.2] at hc
    unfold tribesFn; simp only [decide_eq_true_eq]; intro i
    by_cases hij : i = t.j
    · subst hij
      by_cases hl : (xy.1 t.j (t.l t.j) && xy.2 t.j (t.l t.j)) = true
      · exact ⟨t.l t.j, hl⟩
      · have hk : (xy.1 t.j t.k && xy.2 t.j t.k) = true := by
          cases h' : xy.1 t.j t.k && xy.2 t.j t.k; simp [hl, h'] at hc; rfl
        exact ⟨t.k, hk⟩
    · refine ⟨t.l i, Bool.and_eq_true _ _ |>.mpr ⟨(hx.1 i hij).1, ?_⟩⟩
      simpa [TribesCond.swapAB, TribesCond.l] using (hy.1 i hij).1
  · obtain ⟨t, hx, hy⟩ := hex_t 2 h2
    have hc := interCount_of_valid t hx hy; rw [h2.2] at hc
    unfold tribesFn; simp only [decide_eq_true_eq]; intro i
    by_cases hij : i = t.j
    · subst hij
      have hl : (xy.1 t.j (t.l t.j) && xy.2 t.j (t.l t.j)) = true := by
        cases h' : xy.1 t.j (t.l t.j) && xy.2 t.j (t.l t.j)
        · simp [h'] at hc; split_ifs at hc; omega
        · rfl
      exact ⟨t.l t.j, hl⟩
    · refine ⟨t.l i, Bool.and_eq_true _ _ |>.mpr ⟨(hx.1 i hij).1, ?_⟩⟩
      simpa [TribesCond.swapAB, TribesCond.l] using (hy.1 i hij).1

/-- Harsha–Jain parameter `β(r) = (r + 2) / (r + 1)` (`HJ14` §3). -/
noncomputable def tribesBeta (r : ℕ) : ℝ := ((r : ℝ) + 2) / ((r : ℝ) + 1)

/-- Elementary bounds `1 < tribesBeta r ≤ 4 / 3` for all `r ≥ 2`. -/
theorem tribesBeta_bounds {r : ℕ} (hr : 2 ≤ r) : 1 < tribesBeta r ∧ tribesBeta r ≤ 4 / 3 := by
  unfold tribesBeta; have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  refine ⟨by rw [one_lt_div (by linarith)]; linarith, by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith⟩

/-- Exact binomial identities for even `r = 2 h` (`h ≥ 1`):
`C(r, h) / C(r + 1, h + 1) = β / 2` and `C(r - 1, h - 1) / C(r + 1, h + 1) = C(r - 1, h) / C(r + 1, h + 1) = β / 4`. -/
theorem tribes_choose_ratios {h : ℕ} (hh : 1 ≤ h) :
    let r := 2 * h
    (Nat.choose r h : ℝ) / (Nat.choose (r + 1) (h + 1) : ℝ) = tribesBeta r / 2 ∧
    (Nat.choose (r - 1) (h - 1) : ℝ) / (Nat.choose (r + 1) (h + 1) : ℝ) = tribesBeta r / 4 ∧
    (Nat.choose (r - 1) h : ℝ) / (Nat.choose (r + 1) (h + 1) : ℝ) = tribesBeta r / 4 := by
  intro r
  have hc1 : (r + 1) * Nat.choose r h = (h + 1) * Nat.choose (r + 1) (h + 1) := by
    have := Nat.add_one_mul_choose_eq r h; linarith
  have hc2 : r * Nat.choose (r - 1) (h - 1) = h * Nat.choose r h := by
    have := Nat.add_one_mul_choose_eq (r - 1) (h - 1)
    rw [show r - 1 + 1 = r by omega, show h - 1 + 1 = h by omega] at this; linarith
  have hsym : Nat.choose (r - 1) h = Nat.choose (r - 1) (h - 1) := by
    rw [← Nat.choose_symm (by omega : h ≤ r - 1)]; congr 1; omega
  have hpos : (0 : ℝ) < (Nat.choose (r + 1) (h + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc1r : ((r : ℝ) + 1) * (Nat.choose r h : ℝ) = ((h : ℝ) + 1) * (Nat.choose (r + 1) (h + 1) : ℝ) := by
    exact_mod_cast hc1
  have hc2r : (r : ℝ) * (Nat.choose (r - 1) (h - 1) : ℝ) = (h : ℝ) * (Nat.choose r h : ℝ) := by
    exact_mod_cast hc2
  have hr2h : (r : ℝ) = 2 * (h : ℝ) := by dsimp only [r]; push_cast; ring
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have h1 : (Nat.choose r h : ℝ) / (Nat.choose (r + 1) (h + 1) : ℝ) = tribesBeta r / 2 := by
    unfold tribesBeta; rw [div_eq_iff (ne_of_gt hpos)]
    have hmul : ((r : ℝ) + 1) * (Nat.choose r h : ℝ) =
        ((r : ℝ) + 1) * (((r : ℝ) + 2) / ((r : ℝ) + 1) / 2 * (Nat.choose (r + 1) (h + 1) : ℝ)) := by
      have : ((r : ℝ) + 1) * (((r : ℝ) + 2) / ((r : ℝ) + 1) / 2) = (h : ℝ) + 1 := by
        rw [hr2h]; field_simp [show 2 * (h : ℝ) + 1 ≠ 0 by linarith]
      rw [← mul_assoc, this, hc1r]
    exact mul_left_cancel₀ (show (r : ℝ) + 1 ≠ 0 by linarith) hmul
  have hhalf : (Nat.choose (r - 1) (h - 1) : ℝ) = (Nat.choose r h : ℝ) / 2 := by
    have : (2 * (h : ℝ)) * (Nat.choose (r - 1) (h - 1) : ℝ) = (h : ℝ) * (Nat.choose r h : ℝ) := hr2h ▸ hc2r
    nlinarith
  have h2 : (Nat.choose (r - 1) (h - 1) : ℝ) / (Nat.choose (r + 1) (h + 1) : ℝ) = tribesBeta r / 4 := by
    rw [hhalf, div_div, mul_comm 2, ← div_div, h1]; ring
  exact ⟨h1, h2, hsym ▸ h2⟩

/-- Exact special-block marginal probabilities under `condAlice t` for even `r = 2 h` (`h ≥ 1`):
`Pr[X_{l_j} = 1] = β / 2` and `Pr[X_{l_j} = a, X_{k_j} = b] = β / 4` for `(a, b) ∈ {(1,1), (1,0), (0,1)}`. -/
theorem condAlice_spec_marginals {h : ℕ} (hh : 1 ≤ h) (t : TribesCond (2 * h)) :
    evProb (condAlice t) (fun x => x t.j (t.l t.j) = true) = tribesBeta (2 * h) / 2 ∧
    evProb (condAlice t) (fun x => x t.j (t.l t.j) = true ∧ x t.j t.k = true) = tribesBeta (2 * h) / 4 ∧
    evProb (condAlice t) (fun x => x t.j (t.l t.j) = true ∧ x t.j t.k = false) = tribesBeta (2 * h) / 4 ∧
    evProb (condAlice t) (fun x => x t.j (t.l t.j) = false ∧ x t.j t.k = true) = tribesBeta (2 * h) / 4 := by
  let r := 2 * h
  have hrat := tribes_choose_ratios hh
  have hfac : ∀ (Q : (Fin (2 * (2 * h) + 1) → Bool) → Prop),
      evProb (condAlice t) (fun x => Q (x t.j)) =
      ((Finset.univ.filter fun row => IsBlockRow (insert (t.l t.j) (t.tA t.j)) (h + 1) row ∧ Q row).card : ℝ) /
      (Nat.choose (2 * h + 1) (h + 1) : ℝ) := fun Q => by
    rw [evProb_eq_probEvent]; unfold probEvent condAlice; dsimp only
    have hsum : (∑ x : TribesInput (2 * h), if Q (x t.j) then if ValidAlice t x then
        ((Finset.univ.filter fun x' : TribesInput (2 * h) => ValidAlice t x').card : ℝ)⁻¹ else 0 else 0) =
        ((Finset.univ.filter fun x : TribesInput (2 * h) => ValidAlice t x ∧ Q (x t.j)).card : ℝ) /
        ((Finset.univ.filter fun x' : TribesInput (2 * h) => ValidAlice t x').card : ℝ) := by
      set c : ℝ := ((Finset.univ.filter fun x' : TribesInput (2 * h) => ValidAlice t x').card : ℝ)⁻¹
      rw [div_eq_mul_inv]; change _ = _ * c
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]; simp only [Nat.cast_one]
      rw [Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by
        by_cases h1 : Q (x t.j) <;> by_cases h2 : ValidAlice t x <;> simp [h1, h2]
    rw [hsum]
    let P : Fin (2 * (2 * h) + 1) → (Fin (2 * (2 * h) + 1) → Bool) → Prop := fun i row =>
      if i = t.j then IsBlockRow (insert (t.l t.j) (t.tA t.j)) (h + 1) row ∧ Q row
      else row (t.l i) = true ∧ IsBlockRow (t.tA i) h (fun u => if u = t.l i then false else row u)
    have hfilt : (Finset.univ.filter fun x : TribesInput (2 * h) => ValidAlice t x ∧ Q (x t.j)) =
        Fintype.piFinset fun i => Finset.univ.filter (P i) := by
      ext x; rw [Finset.mem_filter, Fintype.mem_piFinset]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, ValidAlice, P, show 2 * h / 2 = h by omega]
      constructor
      · rintro ⟨⟨h1, h2⟩, hQ⟩ i; split_ifs with hi; exact ⟨hi ▸ h2, hi ▸ hQ⟩; exact h1 i hi
      · intro hall; have hj := hall t.j; simp only [↓reduceIte] at hj
        exact ⟨⟨fun i hi => by simpa [hi] using hall i, hj.1⟩, hj.2⟩
    have hnum_card : (Finset.univ.filter fun x : TribesInput (2 * h) => ValidAlice t x ∧ Q (x t.j)).card =
        Nat.choose (2 * h) h ^ (2 * (2 * h)) *
          (Finset.univ.filter fun row => IsBlockRow (insert (t.l t.j) (t.tA t.j)) (h + 1) row ∧ Q row).card := by
      rw [hfilt, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t.j), mul_comm]
      have hrest : ∀ i ∈ Finset.univ.erase t.j, (Finset.univ.filter (P i)).card = Nat.choose (2 * h) h := fun i hi => by
        have hne : i ≠ t.j := (Finset.mem_erase.mp hi).1
        simp only [P, hne, ↓reduceIte]
        simpa [show 2 * h / 2 =
            h by omega] using card_nonSpecRow (t.tA i) (t.l i) (t.nonSpec i).card_tA (t.nonSpec i).l_notMem
      rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ t.j),
        Finset.card_univ, Fintype.card_fin]
      simp [P]
    rw [hnum_card, card_validAlice, show 2 * h / 2 = h by omega]; push_cast
    have hch_pos : (Nat.choose (2 * h) h : ℝ) ^ (2 * (2 * h)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega))))
    exact mul_div_mul_left _ _ hch_pos
  have hkl : t.k ≠ t.l t.j := fun heq => by unfold TribesCond.l at heq; exact (t.nonSpec t.j).l_notMem (heq ▸ t.hk)
  have hS_l : (Finset.univ.filter fun row => IsBlockRow (insert (t.l t.j) (t.tA t.j)) (h + 1) row ∧ row (t.l t.j) =
      true).card =
      Nat.choose (2 * h) h := by
    have hch : Nat.choose (2 * h) h = Nat.choose (t.tA t.j).card h := by rw [TribesCond.tA, (t.nonSpec t.j).card_tA]
    rw [hch, ← card_isBlockRow (t.tA t.j) h]
    refine Finset.card_bij (fun row _ => fun u => if u = t.l t.j then false else row u)
      (fun row hrow => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (fun r₁ h1 r₂ h2 heq => funext fun u => by
        by_cases hu : u = t.l t.j
        · subst hu; exact (Finset.mem_filter.mp h1).2.2.trans (Finset.mem_filter.mp h2).2.2.symm
        · simpa [hu] using congrFun heq u)
      (fun row hrow => ⟨fun u => if u = t.l t.j then true else row u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
          by simp⟩,
        funext fun u => by
          have hrl : row (t.l t.j) = false := by
            by_contra hne; have ht : row (t.l t.j) = true := by cases h' : row (t.l t.j) <;> simp_all
            exact (t.nonSpec t.j).l_notMem ((Finset.mem_filter.mp hrow).2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ht⟩))
          by_cases hu : u = t.l t.j <;> simp [hu, hrl]⟩)
    · obtain ⟨⟨hsub, hcard⟩, hl⟩ := (Finset.mem_filter.mp hrow).2
      have hset : (Finset.univ.filter fun u => (if u = t.l t.j then false else row u) = true) =
          (Finset.univ.filter fun u => row u = true).erase (t.l t.j) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hu : u = t.l t.j <;> simp [hu]
      unfold IsBlockRow; rw [hset]
      refine ⟨fun u hu => ?_, by
        have hmem_l : t.l t.j ∈ Finset.univ.filter (fun u => row u = true) := by simp [hl]
        rw [Finset.card_erase_of_mem hmem_l, hcard]; omega⟩
      have hmem := hsub (Finset.mem_of_mem_erase hu)
      exact (Finset.mem_insert.mp hmem).resolve_left (Finset.ne_of_mem_erase hu)
    · obtain ⟨hsub, hcard⟩ := (Finset.mem_filter.mp hrow).2
      have hset : (Finset.univ.filter fun u => (if u = t.l t.j then true else row u) = true) =
          insert (t.l t.j) (Finset.univ.filter fun u => row u = true) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hu : u = t.l t.j <;> simp [hu]
      unfold IsBlockRow; rw [hset]
      refine ⟨Finset.insert_subset_insert _ hsub, ?_⟩
      have hnot_l : t.l t.j ∉ Finset.univ.filter (fun u => row u = true) :=
        fun hm => (t.nonSpec t.j).l_notMem (hsub hm)
      rw [Finset.card_insert_of_notMem hnot_l, hcard]
  have hS_pair : ∀ (a b : Bool) (w : ℕ), w = (if a then 1 else 0) + (if b then 1 else 0) → w ≤ h + 1 →
      (Finset.univ.filter fun row => IsBlockRow (insert (t.l t.j) (t.tA t.j)) (h + 1) row ∧
        row (t.l t.j) = a ∧ row t.k = b).card = Nat.choose (r - 1) (h + 1 - w) := fun a b w hw hle => by
    let T0 := (t.tA t.j).erase t.k
    have hT0 : T0.card = 2 * h - 1 := by
      dsimp only [T0]; unfold TribesCond.tA; rw [Finset.card_erase_of_mem t.hk, (t.nonSpec t.j).card_tA]
    have hln : t.l t.j ∉ T0 := fun hm => (t.nonSpec t.j).l_notMem (Finset.mem_of_mem_erase hm)
    have hkn : t.k ∉ T0 := Finset.notMem_erase _ _
    have hch : Nat.choose (2 * h - 1) (h + 1 - w) = Nat.choose T0.card (h + 1 - w) := by rw [hT0]
    rw [hch, ← card_isBlockRow T0 (h + 1 - w)]
    refine Finset.card_bij (fun row _ => fun u => if u = t.l t.j ∨ u = t.k then false else row u)
      (fun row hrow => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (fun r₁ h1 r₂ h2 heq => funext fun u => by
        by_cases hu1 : u = t.l t.j
        · subst hu1; exact (Finset.mem_filter.mp h1).2.2.1.trans (Finset.mem_filter.mp h2).2.2.1.symm
        · by_cases hu2 : u = t.k
          · subst hu2; exact (Finset.mem_filter.mp h1).2.2.2.trans (Finset.mem_filter.mp h2).2.2.2.symm
          · simpa [hu1, hu2] using congrFun heq u)
      (fun row hrow => ⟨fun u => if u = t.l t.j then a else if u = t.k then b else row u,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp, by simp [hkl]⟩,
        funext fun u => by
          obtain ⟨hsub, _⟩ := (Finset.mem_filter.mp hrow).2
          have hrl : row (t.l t.j) = false := by
            by_contra hne; have ht : row (t.l t.j) = true := by cases h' : row (t.l t.j) <;> simp_all
            exact hln (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
          have hrk : row t.k = false := by
            by_contra hne; have ht : row t.k = true := by cases h' : row t.k <;> simp_all
            exact hkn (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
          by_cases hu1 : u = t.l t.j
          · simp [hu1, hrl]
          · by_cases hu2 : u = t.k <;> simp [hu1, hu2, hrk]⟩)
    · obtain ⟨⟨hsub, hcard⟩, ha, hb⟩ := (Finset.mem_filter.mp hrow).2
      have hset : (Finset.univ.filter fun u => (if u = t.l t.j ∨ u = t.k then false else row u) = true) =
          ((Finset.univ.filter fun u => row u = true).erase (t.l t.j)).erase t.k := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hu1 : u = t.l t.j <;> by_cases hu2 : u = t.k <;> simp [hu1, hu2]
      unfold IsBlockRow; rw [hset]
      refine ⟨fun u hu => Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hu,
        (Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)))).resolve_left
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu))⟩, ?_⟩
      cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
      · rw [Finset.erase_eq_of_notMem (by simp [hb]), Finset.erase_eq_of_notMem (by simp [ha]), hcard]; omega
      · rw [Finset.card_erase_of_mem (by simp [hkl, hb]), Finset.erase_eq_of_notMem (by simp [ha]), hcard]; omega
      · rw [Finset.erase_eq_of_notMem (by simp [hb]), Finset.card_erase_of_mem (by simp [ha]), hcard]; omega
      · rw [Finset.card_erase_of_mem (by simp [hkl, hb]), Finset.card_erase_of_mem (by simp [ha]), hcard]; omega
    · obtain ⟨hsub, hcard⟩ := (Finset.mem_filter.mp hrow).2
      have hrl : row (t.l t.j) = false := by
        by_contra hne; have ht : row (t.l t.j) = true := by cases h' : row (t.l t.j) <;> simp_all
        exact hln (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
      have hrk : row t.k = false := by
        by_contra hne; have ht : row t.k = true := by cases h' : row t.k <;> simp_all
        exact hkn (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
      refine ⟨fun u hu => ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        by_cases hu1 : u = t.l t.j
        · subst hu1; exact Finset.mem_insert_self _ _
        · by_cases hu2 : u = t.k
          · subst hu2; exact Finset.mem_insert_of_mem t.hk
          · simp only [hu1, hu2, ↓reduceIte] at hu
            exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hu⟩)))
      · have hdis : Disjoint (Finset.univ.filter fun u => row u = true) ({t.l t.j, t.k} : Finset _) :=
          Finset.disjoint_right.mpr fun u hu hm => by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hln (hsub hm)
            · exact hkn (hsub ((Finset.mem_singleton.mp hu') ▸ hm))
        have hset : (Finset.univ.filter fun u => (if u = t.l t.j then a else if u = t.k then b else row u) = true) =
            (Finset.univ.filter fun u => row u = true) ∪
            ((if a then {t.l t.j} else ∅) ∪ (if b then {t.k} else ∅)) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases hu1 : u = t.l t.j
          · subst hu1; cases a <;> cases b <;> simp [hrl, hkl.symm]
          · by_cases hu2 : u = t.k
            · subst hu2; cases a <;> cases b <;> simp [hrk, hkl]
            · cases a <;> cases b <;> simp [hu1, hu2]
        rw [hset, Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right
          (fun u hu => by cases a <;> cases b <;> simp_all) hdis), hcard]
        cases a <;> cases b <;> simp [hkl.symm] at hw ⊢ <;> omega
  have hfc : ∀ (P : (Fin (2 * (2 * h) + 1) → Bool) → Prop) {d1 d2 : DecidablePred P},
      (@Finset.filter _ P d1 Finset.univ).card = (@Finset.filter _ P d2 Finset.univ).card :=
    fun P {d1 d2} => congrArg Finset.card (@Finset.filter_congr _ P P d1 d2 Finset.univ fun _ _ => Iff.rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfac (fun row => row (t.l t.j) = true), (hfc _).trans hS_l]; exact hrat.1
  · rw [hfac (fun row => row (t.l t.j) = true ∧ row t.k = true),
      (hfc _).trans (hS_pair true true 2 rfl (by omega))]
    simpa [show h + 1 - 2 = h - 1 by omega] using hrat.2.1
  · rw [hfac (fun row => row (t.l t.j) = true ∧ row t.k = false),
      (hfc _).trans (hS_pair true false 1 rfl (by omega))]
    simpa [show h + 1 - 1 = h by omega] using hrat.2.2
  · rw [hfac (fun row => row (t.l t.j) = false ∧ row t.k = true),
      (hfc _).trans (hS_pair false true 1 rfl (by omega))]
    simpa [show h + 1 - 1 = h by omega] using hrat.2.2

/-- Symmetric Bob marginal probabilities under `condBob t` (immediate from `condAlice_spec_marginals t.swapAB`). -/
theorem condBob_spec_marginals {h : ℕ} (hh : 1 ≤ h) (t : TribesCond (2 * h)) :
    evProb (condBob t) (fun y => y t.j (t.l t.j) = true) = tribesBeta (2 * h) / 2 ∧
    evProb (condBob t) (fun y => y t.j (t.l t.j) = true ∧ y t.j t.k = true) = tribesBeta (2 * h) / 4 ∧
    evProb (condBob t) (fun y => y t.j (t.l t.j) = true ∧ y t.j t.k = false) = tribesBeta (2 * h) / 4 ∧
    evProb (condBob t) (fun y => y t.j (t.l t.j) = false ∧ y t.j t.k = true) = tribesBeta (2 * h) / 4 :=
  condAlice_spec_marginals hh t.swapAB

/-- Product-event probability factorization under `condDist t`. -/
theorem evProb_condDist_prod {r : ℕ} (t : TribesCond r) (EA EB : TribesInput r → Prop) :
    evProb (condDist t) (fun xy => EA xy.1 ∧ EB xy.2) = evProb (condAlice t) EA * evProb (condBob t) EB := by
  simp_rw [evProb_eq_probEvent]; unfold probEvent condDist prodProbDist; dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : EA x <;> by_cases h2 : EB y <;> simp [h1, h2]

/-- Exact weights of `(U₀, U₁, U₂)` under `tribesDist` (`HJ14` §3):
`μ(U₂) = β² / 16`, `μ(U₁) = 6 β² / 16`, `μ(U₀) = 1 - 7 β² / 16`. -/
theorem tribesDist_layer_weights {h : ℕ} (hh : 1 ≤ h) :
    let hr : 1 ≤ 2 * h := by omega
    evProb (tribesDist hr) (TribesLayer hr 2) = tribesBeta (2 * h) ^ 2 / 16 ∧
    evProb (tribesDist hr) (TribesLayer hr 1) = 6 * tribesBeta (2 * h) ^ 2 / 16 ∧
    evProb (tribesDist hr) (TribesLayer hr 0) = 1 - 7 * tribesBeta (2 * h) ^ 2 / 16 := by
  intro hr
  have : Nonempty (TribesCond (2 * h)) := tribesCond_nonempty hr
  have hcond_weights : ∀ t : TribesCond (2 * h),
      evProb (condDist t) (TribesLayer hr 2) = tribesBeta (2 * h) ^ 2 / 16 ∧
      evProb (condDist t) (TribesLayer hr 1) = 6 * tribesBeta (2 * h) ^ 2 / 16 ∧
      evProb (condDist t) (TribesLayer hr 0) = 1 - 7 * tribesBeta (2 * h) ^ 2 / 16 := fun t => by
    have hA := condAlice_spec_marginals hh t; have hB := condBob_spec_marginals hh t
    have hpos_of : ∀ xy, 0 < (condDist t).p xy → 0 < (tribesDist hr).p xy := fun xy hp => by
      unfold tribesDist; dsimp only
      refine mul_pos (by positivity) (lt_of_lt_of_le hp (Finset.single_le_sum (fun t' _ => (condDist t').nonneg xy)
        (Finset.mem_univ t)))
    have hvalid_of : ∀ xy, 0 < (condDist t).p xy → ValidAlice t xy.1 ∧ ValidBob t xy.2 :=
      fun xy hp => condDist_ne_zero_valid t (ne_of_gt hp)
    have hcell : ∀ a1 b1 a2 b2 : Bool,
        evProb (condDist t) (fun xy => xy.1 t.j (t.l t.j) = a1 ∧ xy.1 t.j t.k = b1 ∧
          xy.2 t.j (t.l t.j) = a2 ∧ xy.2 t.j t.k = b2) =
        evProb (condAlice t) (fun x => x t.j (t.l t.j) = a1 ∧ x t.j t.k = b1) *
        evProb (condBob t) (fun y => y t.j (t.l t.j) = a2 ∧ y t.j t.k = b2) := fun a1 b1 a2 b2 => by
      simpa [and_assoc] using evProb_condDist_prod t (fun x => x t.j (t.l t.j) = a1 ∧ x t.j t.k = b1)
        (fun y => y t.j (t.l t.j) = a2 ∧ y t.j t.k = b2)
    have hU2 : evProb (condDist t) (TribesLayer hr 2) = tribesBeta (2 * h) ^ 2 / 16 := by
      have heq : evProb (condDist t) (TribesLayer hr 2) =
          evProb (condDist t) (fun xy => xy.1 t.j (t.l t.j) = true ∧ xy.1 t.j t.k = true ∧
            xy.2 t.j (t.l t.j) = true ∧ xy.2 t.j t.k = true) := by
        simp_rw [evProb_eq_probEvent]; unfold probEvent; refine Finset.sum_congr rfl fun xy _ => ?_
        rcases ((condDist t).nonneg xy).eq_or_lt with h0 | hp
        · simp [← h0]
        · obtain ⟨hx, hy⟩ := hvalid_of xy hp; have hc := interCount_of_valid t hx hy
          have hiff : TribesLayer hr 2 xy ↔ xy.1 t.j (t.l t.j) = true ∧ xy.1 t.j t.k = true ∧
              xy.2 t.j (t.l t.j) = true ∧ xy.2 t.j t.k = true := by
            unfold TribesLayer; simp only [hpos_of xy hp, true_and, hc]
            cases xy.1 t.j (t.l t.j) <;> cases xy.1 t.j t.k <;> cases xy.2 t.j (t.l t.j) <;> cases xy.2 t.j t.k <;>
              (simp; try omega)
          by_cases hL : TribesLayer hr 2 xy
          · rw [ite_eq_left_iff.mpr fun hn => absurd hL hn, ite_eq_left_iff.mpr fun hn => absurd (hiff.mp hL) hn]
          · rw [ite_eq_right_iff.mpr fun hp' => absurd hp' hL, ite_eq_right_iff.mpr fun hp' => absurd (hiff.mpr hp') hL]
      rw [heq, hcell, hA.2.1, hB.2.1]; ring
    have hU1 : evProb (condDist t) (TribesLayer hr 1) = 6 * tribesBeta (2 * h) ^ 2 / 16 := by
      let c1 : TribesInput (2 * h) × TribesInput (2 * h) → Prop := fun xy =>
        xy.1 t.j (t.l t.j) = true ∧ xy.1 t.j t.k = true ∧ xy.2 t.j (t.l t.j) = true ∧ xy.2 t.j t.k = false
      let c2 : TribesInput (2 * h) × TribesInput (2 * h) → Prop := fun xy =>
        xy.1 t.j (t.l t.j) = true ∧ xy.1 t.j t.k = false ∧ xy.2 t.j (t.l t.j) = true ∧ xy.2 t.j t.k = true
      let c3 : TribesInput (2 * h) × TribesInput (2 * h) → Prop := fun xy =>
        xy.1 t.j (t.l t.j) = true ∧ xy.1 t.j t.k = false ∧ xy.2 t.j (t.l t.j) = true ∧ xy.2 t.j t.k = false
      let c4 : TribesInput (2 * h) × TribesInput (2 * h) → Prop := fun xy =>
        xy.1 t.j (t.l t.j) = true ∧ xy.1 t.j t.k = true ∧ xy.2 t.j (t.l t.j) = false ∧ xy.2 t.j t.k = true
      let c5 : TribesInput (2 * h) × TribesInput (2 * h) → Prop := fun xy =>
        xy.1 t.j (t.l t.j) = false ∧ xy.1 t.j t.k = true ∧ xy.2 t.j (t.l t.j) = true ∧ xy.2 t.j t.k = true
      let c6 : TribesInput (2 * h) × TribesInput (2 * h) → Prop := fun xy =>
        xy.1 t.j (t.l t.j) = false ∧ xy.1 t.j t.k = true ∧ xy.2 t.j (t.l t.j) = false ∧ xy.2 t.j t.k = true
      have hsum : evProb (condDist t) (TribesLayer hr 1) =
          evProb (condDist t) c1 + evProb (condDist t) c2 + evProb (condDist t) c3 +
          evProb (condDist t) c4 + evProb (condDist t) c5 + evProb (condDist t) c6 := by
        simp_rw [evProb_eq_probEvent]; unfold probEvent
        simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun xy _ => ?_
        rcases ((condDist t).nonneg xy).eq_or_lt with h0 | hp
        · simp [← h0]
        · obtain ⟨hx, hy⟩ := hvalid_of xy hp; have hc := interCount_of_valid t hx hy
          unfold TribesLayer c1 c2 c3 c4 c5 c6; simp only [hpos_of xy hp, true_and, hc]
          rcases Bool.eq_false_or_eq_true (xy.1 t.j (t.l t.j)) with hb1 | hb1 <;>
            rcases Bool.eq_false_or_eq_true (xy.1 t.j t.k) with hb2 | hb2 <;>
            rcases Bool.eq_false_or_eq_true (xy.2 t.j (t.l t.j)) with hb3 | hb3 <;>
            rcases Bool.eq_false_or_eq_true (xy.2 t.j t.k) with hb4 | hb4 <;>
            (simp [hb1, hb2, hb3, hb4]; try omega)
      rw [hsum]; dsimp only [c1, c2, c3, c4, c5, c6]
      rw [hcell, hcell, hcell, hcell, hcell, hcell,
        hA.2.1, hA.2.2.1, hA.2.2.2, hB.2.1, hB.2.2.1, hB.2.2.2]; ring
    have hU0 : evProb (condDist t) (TribesLayer hr 0) = 1 - 7 * tribesBeta (2 * h) ^ 2 / 16 := by
      have htot : evProb (condDist t) (TribesLayer hr 0) + evProb (condDist t) (TribesLayer hr 1) +
          evProb (condDist t) (TribesLayer hr 2) = 1 := by
        simp_rw [evProb_eq_probEvent]; unfold probEvent
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← (condDist t).sum_one]
        refine Finset.sum_congr rfl fun xy _ => ?_
        rcases ((condDist t).nonneg xy).eq_or_lt with h0 | hp
        · simp [← h0]
        · obtain ⟨hx, hy⟩ := hvalid_of xy hp; have hc := interCount_of_valid t hx hy
          unfold TribesLayer; simp only [hpos_of xy hp, true_and, hc]
          generalize hb1 : xy.1 t.j (t.l t.j) = b1, hb2 : xy.1 t.j t.k = b2,
            hb3 : xy.2 t.j (t.l t.j) = b3, hb4 : xy.2 t.j t.k = b4
          cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> (simp; try omega)
      linarith
    exact ⟨hU2, hU1, hU0⟩
  have havg : ∀ c : ℝ, ((Fintype.card (TribesCond (2 * h)) : ℝ)⁻¹) * ∑ _ : TribesCond (2 * h), c = c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)), one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [evProb_tribesDist_eq hr]; simp_rw [(hcond_weights _).1]; exact havg _
  · rw [evProb_tribesDist_eq hr]; simp_rw [(hcond_weights _).2.1]; exact havg _
  · rw [evProb_tribesDist_eq hr]; simp_rw [(hcond_weights _).2.2]; exact havg _

end HarshaJainDistribution

/-! ## Section 3: Stirling-Free `Claim 3.3`, Cut-and-Paste `Claim 3.4`, `Claim 3.5`, & `Lemma 3.1` -/
section CutAndPasteCore

open Classical

/-- Harsha–Jain entropy exponent constant `δ = 1 / 10^9` (`[HJ14-E1]`). -/
noncomputable def hj14Delta : ℝ := 1 / 1000000000

/-- **`[HJ14-E1]` Stirling-Free Central Binomial Lower Bound:**
`C(r, r / 2) * (r + 1) ≥ 2 ^ r` for every `r : ℕ`, giving `log₂ C(r, r / 2) ≥ r - log₂(r + 1)`. -/
theorem central_choose_mul_succ_ge_two_pow (r : ℕ) : 2 ^ r ≤ (r + 1) * Nat.choose r (r / 2) := by
  rw [← Nat.sum_range_choose r]
  calc ∑ k ∈ Finset.range (r + 1), Nat.choose r k
      ≤ ∑ _ ∈ Finset.range (r + 1), Nat.choose r (r / 2) :=
        Finset.sum_le_sum fun k _ => Nat.choose_le_middle k r
    _ = (r + 1) * Nat.choose r (r / 2) := by simp

/-- **`[HJ14-E1]` Elementary `log₂(r + 1) / r` Bound:**
For every `r ≥ 2^36`, `Real.logb 2 (r + 1) / r ≤ 1 / 10^9`. -/
theorem logb2_succ_div_le {r : ℕ} (hr : 2 ^ 36 ≤ r) :
    Real.logb 2 ((r : ℝ) + 1) / (r : ℝ) ≤ hj14Delta := by
  have hr_r : (2 : ℝ) ^ (36 : ℕ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h; linarith
  have hscale : (r : ℝ) + 1 = (2 : ℝ) ^ (36 : ℕ) * (((r : ℝ) + 1) / (2 : ℝ) ^ (36 : ℕ)) := by field_simp
  have hlog_le : Real.log ((r : ℝ) + 1) ≤ 36 * Real.log 2 + ((r : ℝ) + 1) / (2 : ℝ) ^ (36 : ℕ) - 1 := by
    rw [hscale, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hsub := Real.log_le_sub_one_of_pos (show 0 < ((r : ℝ) + 1) / (2 : ℝ) ^ (36 : ℕ) by positivity)
    push_cast; linarith
  have hlogb_le : Real.logb 2 ((r : ℝ) + 1) ≤ 36 + 2 * (((r : ℝ) + 1) / (2 : ℝ) ^ (36 : ℕ)) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have h1 : 36 * Real.log 2 + ((r : ℝ) + 1) / (2 : ℝ) ^ (36 : ℕ) - 1 ≤
        36 * Real.log 2 + ((r : ℝ) + 1) / (2 : ℝ) ^ (36 : ℕ) := by linarith
    have h2 : ((r : ℝ) + 1) / (2 : ℝ) ^ (36 : ℕ) ≤ 2 * (((r : ℝ) + 1) / (2 : ℝ) ^ (36 : ℕ)) * Real.log 2 := by
      have hp : 0 ≤ ((r : ℝ) + 1) / (2 : ℝ) ^ (36 : ℕ) := by positivity
      nlinarith
    linarith
  unfold hj14Delta; rw [div_le_iff₀ hr_pos]
  have hnum : (36 : ℝ) + 2 * (((r : ℝ) + 1) / (2 : ℝ) ^ (36 : ℕ)) ≤ (1 / 1000000000 : ℝ) * (r : ℝ) := by
    have h236 : (2 : ℝ) ^ (36 : ℕ) = 68719476736 := by norm_num
    rw [h236] at hr_r ⊢; linarith
  linarith

/-- Subadditivity of Shannon entropy `entropy2` across coordinates `Fin k → α`. -/
theorem entropy2_pi_le_sum {α : Type*} [Fintype α] :
    ∀ (k : ℕ) (P : ProbDist (Fin k → α)),
      entropy2 P ≤ ∑ i : Fin k, entropy2 (mapProbDist (fun v => v i) P)
  | 0, P => by
      have h0 : entropy2 P = 0 := by
        unfold entropy2
        have huniq : ∀ v : Fin 0 → α, v = Fin.elim0 := fun v => funext fun i => i.elim0
        have hp1 : P.p Fin.elim0 = 1 := by
          have hs := P.sum_one
          rw [Finset.sum_eq_single_of_mem Fin.elim0 (Finset.mem_univ _) fun v _ hne => (hne (huniq v)).elim] at hs
          exact hs
        rw [Finset.sum_eq_single_of_mem Fin.elim0 (Finset.mem_univ _) fun v _ hne => (hne (huniq v)).elim, hp1]
        simp
      simp [h0]
  | k + 1, P => by
      let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
        ⟨fun v => (v 0, fun i => v i.succ), fun p => Fin.cons p.1 p.2,
         fun v => funext fun i => Fin.cases rfl (fun _ => rfl) i,
         fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)⟩
      have hH_eq : entropy2 (mapProbDist e P) = entropy2 P := by
        unfold entropy2; rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hp : (mapProbDist e P).p (e v) = P.p v :=
          (Finset.sum_eq_single_of_mem v (Finset.mem_univ _) fun v' _ hne => by
            simp [show e v' ≠ e v from fun h => hne (e.injective h)]).trans (by simp)
        rw [hp]
      have hsub : entropy2 (mapProbDist e P) ≤
          entropy2 (fstMarginal (mapProbDist e P)) + entropy2 (sndMarginal (mapProbDist e P)) := by
        have hmi := mutualInfo2_nonneg (mapProbDist e P)
        have h1 := mutualInfo2_eq_entropy2_sub_condEntropy2 (mapProbDist e P)
        -- `entropy2 J = entropy2 (snd J) + condEntropy2 J`
        have hchain : entropy2 (mapProbDist e P) =
            entropy2 (sndMarginal (mapProbDist e P)) + condEntropy2 (mapProbDist e P) := by
          set J := mapProbDist e P
          unfold entropy2 condEntropy2
          conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
          conv_rhs => rhs; rw [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          rcases ((sndMarginal J).nonneg b).eq_or_lt with h0 | hb
          · have hJ0 : ∀ a, J.p (a, b) = 0 := fun a => le_antisymm ((le_sndMarginal J a b).trans
                h0.symm.le) (J.nonneg _)
            simp only [← h0, hJ0, zero_mul, zero_div, neg_zero, Finset.sum_const_zero, add_zero]
          · have hsplit : -((sndMarginal J).p b * Real.logb 2 ((sndMarginal J).p b)) =
                ∑ a : α, -(J.p (a, b) * Real.logb 2 ((sndMarginal J).p b)) := by
              rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; rfl
            rw [hsplit, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
            rcases (J.nonneg (a, b)).eq_or_lt with h0 | hab
            · simp [← h0]
            · rw [Real.logb_div (ne_of_gt hab) (ne_of_gt hb)]; ring
        linarith
      have h0 : fstMarginal (mapProbDist e P) = mapProbDist (fun v => v 0) P := by
        ext a; unfold fstMarginal mapProbDist; dsimp only; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v 0 = a
        · exact (Finset.sum_eq_single_of_mem (fun i => v i.succ) (Finset.mem_univ _) fun _ _ hne => by
            simp [e, Prod.ext_iff, hne.symm]).trans (by simp [e, hv])
        · simp only [hv, ↓reduceIte]; exact Finset.sum_eq_zero fun _ _ => by simp [e, hv]
      have hsnd_i : ∀ i : Fin k, mapProbDist (fun w : Fin k → α => w i) (sndMarginal (mapProbDist e P)) =
          mapProbDist (fun v : Fin (k + 1) → α => v i.succ) P := fun i => by
        ext a; unfold sndMarginal mapProbDist; dsimp only
        simp_rw [show ∀ w : Fin k → α, (if w i = a then ∑ x : α, ∑ v : Fin (k + 1) → α,
            if e v = (x, w) then P.p v else 0 else 0) =
            ∑ x : α, ∑ v : Fin (k + 1) → α, if e v = (x, w) ∧ w i = a then P.p v else 0 from fun w => by
          by_cases h : w i = a <;> simp [h]]
        have hsw : (∑ w : Fin k → α, ∑ x : α, ∑ v : Fin (k + 1) → α, if e v = (x, w) ∧ w i = a then P.p v else 0) =
            ∑ v : Fin (k + 1) → α, ∑ x : α, ∑ w : Fin k → α, if e v = (x, w) ∧ w i = a then P.p v else 0 := by
          refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
          exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
        rw [hsw]; refine Finset.sum_congr rfl fun v _ => ?_
        refine (Finset.sum_eq_single_of_mem (v 0) (Finset.mem_univ _) fun _ _ hne =>
          Finset.sum_eq_zero fun _ _ => by simp [e, Prod.ext_iff, hne.symm]).trans ?_
        exact (Finset.sum_eq_single_of_mem (fun l => v l.succ) (Finset.mem_univ _) fun _ _ hne => by
          simp [e, Prod.ext_iff, hne.symm]).trans (by simp [e])
      have hih := entropy2_pi_le_sum k (sndMarginal (mapProbDist e P))
      simp_rw [hsnd_i] at hih; rw [Fin.sum_univ_succ, ← h0]; linarith

/-- Binary-entropy bridge: for any `P : ProbDist Bool`, `entropy2 P = binEntropy (P.p true)`. -/
theorem entropy2_bool_eq_binEntropy (P : ProbDist Bool) : entropy2 P = binEntropy (P.p true) := by
  have hsum : P.p true + P.p false = 1 := by simpa [Fintype.sum_bool] using P.sum_one
  have hfalse : P.p false = 1 - P.p true := by linarith
  unfold entropy2 binEntropy PNP.LRT22EntropyAndInfoTheoryCore.negMulLog2 PNP.LRT22EntropyAndInfoTheoryCore.log2
  rw [Fintype.sum_bool, hfalse]
  rcases (P.nonneg true).eq_or_lt with ht0 | ht <;>
    rcases (show 0 ≤ 1 - P.p true by linarith [P.nonneg false]).eq_or_lt with hf0 | hf
  · simp [← ht0]
  · simp [← ht0]
  · have hp1 : P.p true = 1 := by linarith
    simp [hp1]
  · simp [not_le.mpr ht, not_le.mpr hf, Real.logb]; ring

/-- Conditional probabilities `R(t, 1)`, `R(t, a, b)`, `C(t, 1)`, `C(t, a, b)` (`HJ14` §3.1) for rectangle `W = A × B`.
  -/
noncomputable def R1 {r : ℕ} (A : Finset (TribesInput r)) (t : TribesCond r) : ℝ :=
  evProb (condAlice t) (fun x => x ∈ A ∧ x t.j (t.l t.j) = true) /
  evProb (condAlice t) (fun x => x t.j (t.l t.j) = true)

/-- Conditional Alice probability `R(t, a, b) = Pr[X ∈ A | T = t, X_{l_j} = a, X_{k_j} = b]`. -/
noncomputable def Rab {r : ℕ} (A : Finset (TribesInput r)) (t : TribesCond r) (a b : Bool) : ℝ :=
  evProb (condAlice t) (fun x => x ∈ A ∧ x t.j (t.l t.j) = a ∧ x t.j t.k = b) /
  evProb (condAlice t) (fun x => x t.j (t.l t.j) = a ∧ x t.j t.k = b)

/-- Conditional Bob probability `C(t, 1) = Pr[Y ∈ B | T = t, Y_{l_j} = 1]`. -/
noncomputable def C1 {r : ℕ} (B : Finset (TribesInput r)) (t : TribesCond r) : ℝ :=
  R1 B t.swapAB

/-- Conditional Bob probability `C(t, a, b) = Pr[Y ∈ B | T = t, Y_{l_j} = a, Y_{k_j} = b]`. -/
noncomputable def Cab {r : ℕ} (B : Finset (TribesInput r)) (t : TribesCond r) (a b : Bool) : ℝ :=
  Rab B t.swapAB a b

/-- `BAD_A(t)` predicate (`HJ14` §3.1): `min{R(t, 1, 1), R(t, 1, 0)} < 0.99 R(t, 1) - 2^{-δ n}`. -/
def BadA {r : ℕ} (A : Finset (TribesInput r)) (t : TribesCond r) : Prop :=
  min (Rab A t true true) (Rab A t true false) < (99 / 100 : ℝ) * R1 A t - (2 : ℝ) ^ (-(hj14Delta * ((2 * r +
      1) ^ 2 : ℝ)))

/-- `BAD_B(t) := BadA B t.swapAB`. -/
def BadB {r : ℕ} (B : Finset (TribesInput r)) (t : TribesCond r) : Prop :=
  BadA B t.swapAB

/-- `ρ_l(t)` and `ρ_k(t)` (`HJ14` §3.1) for `W = (A, B)`. -/
noncomputable def rhoL {r : ℕ} (hr : 1 ≤ r) (W : Rect (TribesInput r) (TribesInput r)) (t : TribesCond r) : ℝ :=
  evProb (condDist t) (fun xy => xy.1 t.j (t.l t.j) = true ∧ xy.2 t.j (t.l t.j) = true ∧
    rectMem W xy ∧ TribesLayer hr 1 xy)

/-- `ρ_k(t) = Pr[X_{k_j} = Y_{k_j} = 1, (X, Y) ∈ W ∩ U₁ | T = t]`. -/
noncomputable def rhoK {r : ℕ} (hr : 1 ≤ r) (W : Rect (TribesInput r) (TribesInput r)) (t : TribesCond r) : ℝ :=
  evProb (condDist t) (fun xy => xy.1 t.j t.k = true ∧ xy.2 t.j t.k = true ∧
    rectMem W xy ∧ TribesLayer hr 1 xy)

/-- `BAD(t)` predicate (`HJ14` Eq. 3.1) with `ρ_l` / `ρ_k` 3-way split. -/
def BadT {r : ℕ} (hr : 1 ≤ r) (W : Rect (TribesInput r) (TribesInput r)) (t : TribesCond r) : Prop :=
  if (3 / 4 : ℝ) * evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr 1 xy) < rhoL hr W t then
    BadA W.1 t ∨ BadB W.2 t
  else if (3 / 4 : ℝ) * evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr 1 xy) < rhoK hr W t then
    BadA W.1 t.swapLK ∨ BadB W.2 t.swapLK
  else
    BadA W.1 t ∨ BadB W.2 t ∨ BadA W.1 t.swapLK ∨ BadB W.2 t.swapLK

/-- Basic bounds `0 ≤ R1 ≤ 1`, `0 ≤ Rab ≤ 1`, and `R1 = (Rab 1 1 + Rab 1 0) / 2` for even `r = 2 h`. -/
theorem R1_Rab_basic {h : ℕ} (hh : 1 ≤ h) (A : Finset (TribesInput (2 * h))) (t : TribesCond (2 * h)) :
    (0 ≤ R1 A t ∧ R1 A t ≤ 1) ∧
    (∀ a b, 0 ≤ Rab A t a b ∧ Rab A t a b ≤ 1) ∧
    R1 A t = (Rab A t true true + Rab A t true false) / 2 ∧
    Rab A t.swapLK true true = Rab A t true true ∧
    Rab A t.swapLK true false = Rab A t false true := by
  have hM := condAlice_spec_marginals hh t
  have hβ_pos : 0 < tribesBeta (2 * h) := by unfold tribesBeta; positivity
  refine ⟨⟨div_nonneg (evProb_nonneg _ _) (evProb_nonneg _ _), ?_⟩, fun a b =>
      ⟨div_nonneg (evProb_nonneg _ _) (evProb_nonneg _ _), ?_⟩, ?_, ?_, ?_⟩
  · exact (div_le_one (by rw [hM.1]; positivity)).mpr (evProb_mono _ fun _ h => h.2)
  · rcases (evProb_nonneg (condAlice t) (fun x => x t.j (t.l t.j) = a ∧ x t.j t.k = b)).eq_or_lt with h0 | hp
    · unfold Rab; rw [← h0, div_zero]; norm_num
    · exact (div_le_one hp).mpr (evProb_mono _ fun _ h => h.2)
  · unfold R1 Rab; rw [hM.1, hM.2.1, hM.2.2.1]
    have hsplit : evProb (condAlice t) (fun x => x ∈ A ∧ x t.j (t.l t.j) = true) =
        evProb (condAlice t) (fun x => x ∈ A ∧ x t.j (t.l t.j) = true ∧ x t.j t.k = true) +
        evProb (condAlice t) (fun x => x ∈ A ∧ x t.j (t.l t.j) = true ∧ x t.j t.k = false) := by
      simp_rw [evProb_eq_probEvent]; unfold probEvent; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by
        by_cases h1 : x ∈ A <;> by_cases h2 : x t.j (t.l t.j) = true <;> cases h3 : x t.j t.k <;> simp [h1, h2, h3]
    rw [hsplit]; field_simp [ne_of_gt hβ_pos]; ring
  · unfold Rab; rw [condAlice_swapLK]
    have hl : t.swapLK.l t.swapLK.j = t.k := by simp [TribesCond.swapLK, TribesCond.l]
    have hk : t.swapLK.k = t.l t.j := rfl
    have hj : t.swapLK.j = t.j := rfl
    rw [hl, hj, hk]
    congr 1 <;> exact evProb_congr _ fun x => by tauto
  · unfold Rab; rw [condAlice_swapLK]
    have hl : t.swapLK.l t.swapLK.j = t.k := by simp [TribesCond.swapLK, TribesCond.l]
    have hk : t.swapLK.k = t.l t.j := rfl
    have hj : t.swapLK.j = t.j := rfl
    rw [hl, hj, hk]
    congr 1 <;> exact evProb_congr _ fun x => by tauto

/-- View-dependent Alice uniform distribution `aliceViewDist vA` (equal to `(X | T = t, X_{l_j} = 1)`
for every `t` with `t.nonSpec = vA`, strictly independent of `(j, k, d)`!). -/
def ValidAliceView {r : ℕ} (vA : Fin (2 * r + 1) → NonSpecPart r) (x : TribesInput r) : Prop :=
  ∀ i : Fin (2 * r + 1), x i (vA i).l = true ∧ IsBlockRow (vA i).tA (r / 2) (fun u => if u =
      (vA i).l then false else x i u)

/-- Exact count of `ValidAliceView vA` equals `C(r, r / 2)^(2 r + 1)`. -/
theorem card_validAliceView {r : ℕ} (vA : Fin (2 * r + 1) → NonSpecPart r) :
    (Finset.univ.filter fun x : TribesInput r => ValidAliceView vA x).card = Nat.choose r (r / 2) ^ (2 * r + 1) := by
  have heq : (Finset.univ.filter fun x : TribesInput r => ValidAliceView vA x) =
      Fintype.piFinset fun i => Finset.univ.filter fun row : Fin (2 * r + 1) → Bool =>
        row (vA i).l = true ∧ IsBlockRow (vA i).tA (r / 2) (fun u => if u = (vA i).l then false else row u) := by
    ext x; simp [ValidAliceView]
  rw [heq, Fintype.card_piFinset]
  rw [Finset.prod_congr rfl fun i _ => card_nonSpecRow (vA i).tA (vA i).l (vA i).card_tA (vA i).l_notMem,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Uniform distribution `aliceViewDist vA` over `ValidAliceView vA`. -/
noncomputable def aliceViewDist {r : ℕ} (vA : Fin (2 * r + 1) → NonSpecPart r) : ProbDist (TribesInput r) where
  p x := if ValidAliceView vA x then ((Nat.choose r (r / 2) ^ (2 * r + 1) : ℕ) : ℝ)⁻¹ else 0
  nonneg _ := by split_ifs <;> positivity
  sum_one := by
    simp only [← Finset.sum_filter, card_validAliceView, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.pow_pos (Nat.choose_pos (Nat.div_le_self r 2)))))

/-- Exact identity: `ValidAlice t x ∧ x t.j (t.l t.j) = true ↔ ValidAliceView t.nonSpec x`! -/
theorem validAlice_and_l_iff_view {r : ℕ} (t : TribesCond r) (x : TribesInput r) :
    (ValidAlice t x ∧ x t.j (t.l t.j) = true) ↔ ValidAliceView t.nonSpec x := by
  constructor
  · rintro ⟨⟨h1, hsub, hcard⟩, hl⟩ i
    by_cases hij : i = t.j
    · subst hij; refine ⟨hl, ?_⟩
      have hset : (Finset.univ.filter fun u => (if u = (t.nonSpec t.j).l then false else x t.j u) = true) =
          (Finset.univ.filter fun u => x t.j u = true).erase (t.l t.j) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, TribesCond.l]
        by_cases hu : u = (t.nonSpec t.j).l <;> simp [hu]
      unfold IsBlockRow; rw [hset]
      refine ⟨fun u hu => (Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hu))).resolve_left
          (Finset.ne_of_mem_erase hu),
        by
          have hmem_l : t.l t.j ∈ Finset.univ.filter (fun u => x t.j u = true) := by simp [hl]
          rw [Finset.card_erase_of_mem hmem_l, hcard]; omega⟩
    · exact h1 i hij
  · intro hv; refine ⟨⟨fun i _ => hv i, ?_⟩, (hv t.j).1⟩
    obtain ⟨hl, hsub, hcard⟩ := hv t.j
    have hset : (Finset.univ.filter fun u => x t.j u = true) =
        insert (t.l t.j) (Finset.univ.filter fun u => (if u = (t.nonSpec t.j).l then false else x t.j u) = true) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, TribesCond.l]
      by_cases hu : u = (t.nonSpec t.j).l
      · subst hu; simp [hl]
      · simp [hu]
    unfold IsBlockRow; rw [hset]
    refine ⟨Finset.insert_subset_insert _ hsub, ?_⟩
    have hnot_l : t.l t.j ∉ Finset.univ.filter (fun u => (if u = (t.nonSpec t.j).l then false else x t.j u) =
        true) := by
      simp [TribesCond.l]
    rw [Finset.card_insert_of_notMem hnot_l, hcard]

/-- `R1 A t` depends ONLY on `t.nonSpec`, and `Rab A t true b` equals `2 * Pr_{Z ~ aliceViewDist t.nonSpec}[Z ∈ A ∧
  Z_{j,k} = b]`! -/
theorem R1_Rab_eq_viewDist {h : ℕ} (hh : 1 ≤ h) (A : Finset (TribesInput (2 * h))) (t : TribesCond (2 * h)) :
    R1 A t = evProb (aliceViewDist t.nonSpec) (fun x => x ∈ A) ∧
    ∀ b : Bool, Rab A t true b = 2 * evProb (aliceViewDist t.nonSpec) (fun x => x ∈ A ∧ x t.j t.k = b) := by
  have hM := condAlice_spec_marginals hh t
  have hratio : ∀ (Q : TribesInput (2 * h) → Prop),
      evProb (condAlice t) (fun x => Q x ∧ x t.j (t.l t.j) = true) / (tribesBeta (2 * h) / 2) =
      evProb (aliceViewDist t.nonSpec) Q := fun Q => by
    have h1 := (tribes_choose_ratios hh).1
    have hch1_pos : (0 : ℝ) < (Nat.choose (2 * h + 1) (h + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h1' : (Nat.choose (2 * h + 1) (h + 1) : ℝ) * (tribesBeta (2 * h) / 2) = (Nat.choose (2 * h) h : ℝ) := by
      rw [← h1, mul_div_cancel₀ _ (ne_of_gt hch1_pos)]
    have hcard_eq : ((Finset.univ.filter fun x' : TribesInput (2 * h) => ValidAlice t x').card : ℝ) * (tribesBeta (2 *
        h) / 2) =
        ((Nat.choose (2 * h) h ^ (2 * (2 * h) + 1) : ℕ) : ℝ) := by
      rw [card_validAlice, show 2 * h / 2 = h by omega]; push_cast
      rw [mul_assoc, h1', ← pow_succ]
    simp_rw [evProb_eq_probEvent]; unfold probEvent condAlice aliceViewDist; dsimp only
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hQ : Q x
    · by_cases hv : ValidAliceView t.nonSpec x
      · have hvl := (validAlice_and_l_iff_view t x).mpr hv
        simp only [hQ, hvl.1, hvl.2, hv, and_self, ↓reduceIte, show 2 * h / 2 = h by omega]
        rw [div_eq_mul_inv, ← mul_inv, hcard_eq]
      · have hnvl : ¬ (ValidAlice t x ∧ x t.j (t.l t.j) = true) := fun h' => hv ((validAlice_and_l_iff_view t x).mp h')
        by_cases hl : x t.j (t.l t.j) = true
        · have hnva : ¬ ValidAlice t x := fun ha => hnvl ⟨ha, hl⟩
          simp [hQ, hv, hl, hnva]
        · simp [hQ, hv, hl]
    · simp [hQ]
  refine ⟨by unfold R1; rw [hM.1]; exact hratio (fun x => x ∈ A), fun b => ?_⟩
  unfold Rab
  have hden : evProb (condAlice t) (fun x => x t.j (t.l t.j) = true ∧ x t.j t.k = b) = tribesBeta (2 * h) / 4 := by
    cases b; exact hM.2.2.1; exact hM.2.1
  rw [hden, show evProb (condAlice t) (fun x => x ∈ A ∧ x t.j (t.l t.j) = true ∧ x t.j t.k = b) =
    evProb (condAlice t) (fun x => (x ∈ A ∧ x t.j t.k = b) ∧ x t.j (t.l t.j) = true) from
      evProb_congr _ fun _ => by tauto]
  have hr := hratio (fun x => x ∈ A ∧ x t.j t.k = b)
  have hhalf_beta : tribesBeta (2 * h) / 4 = (tribesBeta (2 * h) / 2) / 2 := by ring
  rw [hhalf_beta, div_div_eq_mul_div, mul_comm, mul_div_assoc, hr]

/-- **`HJ14` Claim 3.3 (`[HJ14-E1]`, Stirling-Free Entropy Concentration):**
For every even `r = 2 h ≥ 2^36`, every Alice set `A`, and every Alice view `vA`, strictly fewer than
`1 / 6400` of the `(2 r + 1) * r` coordinates `(j, k)` with `k ∈ (vA j).tA` trigger `BadA A t`. -/
theorem hj14_claim3_3_badA_fiber {h : ℕ} (hr : 2 ^ 36 ≤ 2 * h)
    (A : Finset (TribesInput (2 * h))) (vA : Fin (2 * (2 * h) + 1) → NonSpecPart (2 * h)) :
    let r := 2 * h
    ((Finset.univ.filter fun t : TribesCond r => t.nonSpec = vA ∧ BadA A t).card : ℝ) <
      (1 / 6400 : ℝ) * ((Finset.univ.filter fun t : TribesCond r => t.nonSpec = vA).card : ℝ) := by
  intro r
  have hh : 1 ≤ h := by omega
  let m := 2 * r + 1
  -- Exact bijection of the `vA`-fiber with `(j : Fin m) × (k : {u // u ∈ (vA j).tA}) × (d : {u // u ∈ (vA j).tB})`.
  let Fiber := Σ j : Fin m, { u // u ∈ (vA j).tA } × { u // u ∈ (vA j).tB }
  let eFib : Fiber ≃ { t : TribesCond r // t.nonSpec = vA } :=
    ⟨fun ⟨j, ⟨k, hk⟩, ⟨d, hd⟩⟩ => ⟨⟨j, vA, k, d, hk, hd⟩, rfl⟩,
     fun ⟨t, ht⟩ => ⟨t.j, ⟨t.k, ht ▸ t.hk⟩, ⟨t.d, ht ▸ t.hd⟩⟩,
     fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl,
     fun ⟨t, ht⟩ => Subtype.ext (by cases t; dsimp only at ht; subst ht; rfl)⟩
  have hfib_card : (Finset.univ.filter fun t : TribesCond r => t.nonSpec = vA).card = m * r * r := by
    rw [← Fintype.card_subtype, ← Fintype.card_congr eFib]
    simp only [Fiber, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe,
      NonSpecPart.card_tA, NonSpecPart.card_tB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  -- Uniform probability `pE := Pr_{Z ~ aliceViewDist vA}[Z ∈ A]`.
  let Z := aliceViewDist vA
  set pE := evProb Z (fun x => x ∈ A)
  set eps := (2 : ℝ) ^ (-(hj14Delta * ((2 * r + 1) ^ 2 : ℝ)))
  have hm_sq : (m ^ 2 : ℝ) = ((2 * r + 1) ^ 2 : ℝ) := by dsimp only [m]; push_cast; ring
  by_cases hpE : pE < eps
  · -- Easy case: `R1 A t = pE < 2^{-δ n}`, so `BadA A t` is impossible for every `t` in the fiber!
    have hzero : (Finset.univ.filter fun t : TribesCond r => t.nonSpec = vA ∧ BadA A t).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t _ ⟨ht, hbad⟩
      unfold BadA at hbad
      have hR1 := (R1_Rab_eq_viewDist hh A t).1; rw [ht] at hR1
      have hmin_nn : 0 ≤ min (Rab A t true true) (Rab A t true false) :=
        le_min ((R1_Rab_basic hh A t).2.1 true true).1 ((R1_Rab_basic hh A t).2.1 true false).1
      have : (99 / 100 : ℝ) * pE - eps < 0 := by linarith [evProb_nonneg Z (fun x => x ∈ A)]
      have heps_def : (2 : ℝ) ^ (-(hj14Delta * (2 * ((2 * h : ℕ) : ℝ) + 1) ^ 2)) = eps := rfl
      rw [heps_def] at hbad; linarith
    rw [hzero, hfib_card]; push_cast; positivity
  · -- Hard case: `pE ≥ 2^{-δ n}`. Condition `Z` on `E = {x ∈ A}` and apply entropy subadditivity!
    have hpE_ge : eps ≤ pE := not_lt.mp hpE
    have hpE_pos : 0 < pE := lt_of_lt_of_le (by positivity) hpE_ge
    let ZE : ProbDist (TribesInput r) :=
      ⟨fun x => if x ∈ A then Z.p x / pE else 0,
       fun x => by split_ifs; exact div_nonneg (Z.nonneg x) hpE_pos.le; exact le_rfl,
       by
         have : (∑ x, if x ∈ A then Z.p x / pE else 0) = pE / pE := by
           dsimp only [pE]; rw [evProb_eq_probEvent]; unfold probEvent; rw [Finset.sum_div]
           exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ A <;> simp [hx]
         rw [this, div_self (ne_of_gt hpE_pos)]⟩
    -- Biject each `(vA j).tA` with `Fin r` to index the `m * r` free bits of `Z`.
    let eA : ∀ j : Fin m, Fin r ≃ { u // u ∈ (vA j).tA } := fun j =>
      (Fintype.equivFinOfCardEq (by simp [(vA j).card_tA, r])).symm
    let enc : TribesInput r → (Fin m × Fin r → Bool) := fun x jk => x jk.1 (eA jk.1 jk.2).1
    have henc_inj : ∀ x₁ x₂, ValidAliceView vA x₁ → ValidAliceView vA x₂ → enc x₁ = enc x₂ → x₁ = x₂ := by
      intro x₁ x₂ h1 h2 heq; funext j u
      by_cases hul : u = (vA j).l
      · subst hul; exact (h1 j).1.trans (h2 j).1.symm
      · by_cases hua : u ∈ (vA j).tA
        · have := congrFun heq (j, (eA j).symm ⟨u, hua⟩); simp [enc] at this; exact this
        · have hf1 : x₁ j u = false := by
            by_contra hn; have ht : x₁ j u = true := by cases h' : x₁ j u <;> simp_all
            exact hua ((h1 j).2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [hul, ht]⟩))
          have hf2 : x₂ j u = false := by
            by_contra hn; have ht : x₂ j u = true := by cases h' : x₂ j u <;> simp_all
            exact hua ((h2 j).2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [hul, ht]⟩))
          exact hf1.trans hf2.symm
    -- Step 1: Lower bound `H(enc(ZE)) = H(ZE) ≥ m * log₂ C(r, h) - δ n`.
    let Pbits : ProbDist (Fin m × Fin r → Bool) := mapProbDist enc ZE
    have hH_lb : (m : ℝ) * Real.logb 2 (Nat.choose r h : ℝ) - hj14Delta * (m ^ 2 : ℝ) ≤ entropy2 Pbits := by
      have hH_eq : entropy2 Pbits = entropy2 ZE := by
        unfold entropy2
        have hfib : ∀ x, 0 < ZE.p x → Pbits.p (enc x) = ZE.p x := fun x hx => by
          have hvx : ValidAliceView vA x := by
            by_contra hn; dsimp only [ZE, Z, aliceViewDist] at hx; split_ifs at hx <;> simp_all
          refine (Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun x' _ hne => ?_).trans (by simp)
          by_cases hvx' : ValidAliceView vA x'
          · simp [show enc x' ≠ enc x from fun h' => hne (henc_inj x' x hvx' hvx h')]
          · dsimp only [ZE, Z, aliceViewDist]; split_ifs <;> simp_all
        rw [show (∑ b, -(Pbits.p b * Real.logb 2 (Pbits.p b))) =
            ∑ b ∈ Finset.univ.filter fun b => 0 < Pbits.p b, -(Pbits.p b * Real.logb 2 (Pbits.p b)) from by
              symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb => by
                simp [le_antisymm (not_lt.mp (by simpa using hb)) (Pbits.nonneg b)],
          show (∑ x, -(ZE.p x * Real.logb 2 (ZE.p x))) =
            ∑ x ∈ Finset.univ.filter fun x => 0 < ZE.p x, -(ZE.p x * Real.logb 2 (ZE.p x)) from by
              symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => by
                simp [le_antisymm (not_lt.mp (by simpa using hx)) (ZE.nonneg x)]]
        symm; refine Finset.sum_bij (fun x _ => enc x)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hfib x (Finset.mem_filter.mp hx).2).symm ▸ (Finset.mem_filter.mp hx).2⟩)
          (fun x₁ h1 x₂ h2 heq => henc_inj x₁ x₂
            (by
              by_contra hn; have h' := (Finset.mem_filter.mp h1).2; dsimp only [ZE, Z, aliceViewDist] at h'
              split_ifs at h' <;> simp_all)
            (by
              by_contra hn; have h' := (Finset.mem_filter.mp h2).2; dsimp only [ZE, Z, aliceViewDist] at h'
              split_ifs at h' <;> simp_all) heq)
          (fun b hb => by
            have hp := (Finset.mem_filter.mp hb).2; unfold Pbits mapProbDist at hp; dsimp only at hp
            obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hp)
            have hex : enc x = b := by by_contra hn; simp [hn] at hx
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (ZE.nonneg x) fun h0 =>
              hx (by simp [← h0])⟩, hex⟩)
          (fun x hx => by rw [hfib x (Finset.mem_filter.mp hx).2])
      rw [hH_eq]; unfold entropy2
      set M : ℝ := (Nat.choose r h : ℝ) ^ m
      have hM_pos : 0 < M := pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) m
      have hpt : ∀ x, ZE.p x ≤ (M * eps)⁻¹ := fun x => by
        dsimp only [ZE, Z, aliceViewDist]
        split_ifs
        · rw [show r / 2 = h by omega, Nat.cast_pow, show (Nat.choose r h : ℝ) ^ m = M from rfl,
            div_eq_mul_inv, ← mul_inv]
          exact inv_anti₀ (mul_pos hM_pos (by positivity)) (mul_le_mul_of_nonneg_left hpE_ge hM_pos.le)
        · rw [zero_div]; positivity
        · positivity
      have hlog_M : Real.logb 2 (M * eps) = (m : ℝ) * Real.logb 2 (Nat.choose r h : ℝ) - hj14Delta * (m ^ 2 : ℝ) := by
        dsimp only [M, eps]; rw [← hm_sq]
        rw [Real.logb_mul (ne_of_gt hM_pos) (by positivity), Real.logb_pow,
          Real.logb_rpow (by norm_num) (by norm_num)]; ring
      calc (m : ℝ) * Real.logb 2 (Nat.choose r h : ℝ) - hj14Delta * (m ^ 2 : ℝ)
          = ∑ x : TribesInput r, ZE.p x * Real.logb 2 (M * eps) := by rw [← Finset.sum_mul, ZE.sum_one, one_mul, hlog_M]
        _ ≤ ∑ x : TribesInput r, -(ZE.p x * Real.logb 2 (ZE.p x)) := Finset.sum_le_sum fun x _ => by
            rcases (ZE.nonneg x).eq_or_lt with h0 | hx
            · simp [← h0]
            · have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hx (hpt x)
              rw [Real.logb_inv] at hle; nlinarith
    -- Step 2: Upper bound `H(Pbits) ≤ ∑_{j, l} H((Pbits)_{j,l})`.
    let eIdx : Fin (m * r) ≃ Fin m × Fin r := (finProdFinEquiv (m := m) (n := r)).symm
    let ePi : (Fin m × Fin r → Bool) ≃ (Fin (m * r) → Bool) := Equiv.arrowCongr eIdx.symm (Equiv.refl Bool)
    have hH_sub : entropy2 Pbits ≤ ∑ jk : Fin m × Fin r, entropy2 (mapProbDist (fun v => v jk) Pbits) := by
      have h1 : entropy2 (mapProbDist ePi Pbits) = entropy2 Pbits := by
        unfold entropy2; rw [← Equiv.sum_comp ePi]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hp : (mapProbDist ePi Pbits).p (ePi v) = Pbits.p v :=
          (Finset.sum_eq_single_of_mem v (Finset.mem_univ _) fun v' _ hne => by
            simp [show ePi v' ≠ ePi v from fun h' => hne (ePi.injective h')]).trans (by simp)
        rw [hp]
      have h2 := entropy2_pi_le_sum (m * r) (mapProbDist ePi Pbits)
      rw [h1] at h2; refine h2.trans_eq ?_
      rw [← Equiv.sum_comp eIdx.symm]
      refine Finset.sum_congr rfl fun jk _ => ?_
      congr 1; ext b; unfold mapProbDist; dsimp only
      refine Eq.trans (b := ∑ w : Fin (m * r) → Bool, ∑ v : Fin m × Fin r → Bool,
          if ePi v = w ∧ w (eIdx.symm jk) = b then Pbits.p v else 0) ?_ ?_
      · refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : w (eIdx.symm jk) = b
        · rw [ite_of_true hw]
          exact Finset.sum_congr rfl fun v _ => ite_congr_iff (and_iff_left hw).symm rfl rfl
        · rw [ite_of_false hw]
          exact (Finset.sum_eq_zero fun v _ => ite_of_false fun h => hw h.2).symm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
        refine (Finset.sum_eq_single_of_mem (ePi v) (Finset.mem_univ _) fun _ _ hne =>
          ite_of_false fun h => hne h.1.symm).trans ?_
        exact ite_congr_iff (by simp [ePi]) rfl rfl
    -- Step 3: On every bad coordinate `(j, l)`, `H((Pbits)_{j, l}) ≤ 1 - 1 / 20000`.
    let isBadCoord : Fin m × Fin r → Prop := fun jk =>
      ∃ d : { u // u ∈ (vA jk.1).tB }, BadA A ⟨jk.1, vA, (eA jk.1 jk.2).1, d.1, (eA jk.1 jk.2).2, d.2⟩
    have hcoord_le : ∀ jk : Fin m × Fin r,
        entropy2 (mapProbDist (fun v => v jk) Pbits) ≤ if isBadCoord jk then 1 - 1 / 20000 else 1 := fun jk => by
      rw [entropy2_bool_eq_binEntropy]
      have hmarg : ∀ b : Bool, (mapProbDist (fun v => v jk) Pbits).p b =
          evProb Z (fun x => x ∈ A ∧ x jk.1 (eA jk.1 jk.2).1 = b) / pE := fun b => by
        unfold Pbits mapProbDist; dsimp only
        simp_rw [show ∀ w, (if w jk = b then ∑ x, if enc x = w then ZE.p x else 0 else 0) =
          ∑ x, if enc x = w ∧ w jk = b then ZE.p x else 0 from fun w => by by_cases h' : w jk = b <;> simp [h']]
        rw [Finset.sum_comm, evProb_eq_probEvent]; unfold probEvent; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine (Finset.sum_eq_single_of_mem (enc x) (Finset.mem_univ _) fun _ _ hne => by simp [hne.symm]).trans ?_
        dsimp only [enc, ZE]; by_cases h1 : x ∈ A <;> by_cases h2 : x jk.1 (eA jk.1 jk.2).1 = b <;> simp [h1, h2]
      split_ifs with hbad
      · obtain ⟨d, hbad_t⟩ := hbad
        let t0 : TribesCond r := ⟨jk.1, vA, (eA jk.1 jk.2).1, d.1, (eA jk.1 jk.2).2, d.2⟩
        have hR1 := (R1_Rab_eq_viewDist hh A t0).1
        have hRab := (R1_Rab_eq_viewDist hh A t0).2
        unfold BadA at hbad_t
        have hlt_99 : min (Rab A t0 true true) (Rab A t0 true false) < (99 / 100 : ℝ) * pE := by
          have : 0 < eps := by positivity
          have : R1 A t0 = pE := hR1
          have heps_def : (2 : ℝ) ^ (-(hj14Delta * (2 * ((2 * h : ℕ) : ℝ) + 1) ^ 2)) = eps := rfl
          rw [heps_def] at hbad_t; linarith
        have hpt_lt : (mapProbDist (fun v => v jk) Pbits).p true < 99 / 200 ∨
            (mapProbDist (fun v => v jk) Pbits).p false < 99 / 200 := by
          rcases lt_or_ge (Rab A t0 true true) ((99 / 100 : ℝ) * pE) with hltT | hgeT
          · left; rw [hmarg true, div_lt_iff₀ hpE_pos]
            have := hRab true; dsimp only [t0] at this; linarith
          · right; have hltF : Rab A t0 true false < (99 / 100 : ℝ) * pE := by
              have := min_le_right (Rab A t0 true true) (Rab A t0 true false)
              rcases le_total (Rab A t0 true true) (Rab A t0 true false) with hle | hle
              · rw [min_eq_left hle] at hlt_99; linarith
              · rw [min_eq_right hle] at hlt_99; exact hlt_99
            rw [hmarg false, div_lt_iff₀ hpE_pos]
            have := hRab false; dsimp only [t0] at this; linarith
        have hsum1 : (mapProbDist (fun v => v jk) Pbits).p true + (mapProbDist (fun v => v jk) Pbits).p false = 1 := by
          simpa [Fintype.sum_bool] using (mapProbDist (fun v => v jk) Pbits).sum_one
        rcases hpt_lt with ht | hf
        · exact (binEntropy_le_of_le_half_sub ((mapProbDist _ _).nonneg true) (by norm_num : (0 : ℝ) ≤ 1 / 200)
            (by linarith)).trans (by norm_num)
        · have hsym : binEntropy ((mapProbDist (fun v => v jk) Pbits).p true) =
              binEntropy ((mapProbDist (fun v => v jk) Pbits).p false) := by
            unfold binEntropy; rw [show 1 - (mapProbDist (fun v => v jk) Pbits).p true =
              (mapProbDist (fun v => v jk) Pbits).p false by linarith,
              show 1 - (mapProbDist (fun v => v jk) Pbits).p false =
              (mapProbDist (fun v => v jk) Pbits).p true by linarith, add_comm]
          rw [hsym]
          exact (binEntropy_le_of_le_half_sub ((mapProbDist _ _).nonneg false) (by norm_num : (0 : ℝ) ≤ 1 / 200)
            (by linarith)).trans (by norm_num)
      · have hs1 : (mapProbDist (fun v => v jk) Pbits).p true + (mapProbDist (fun v => v jk) Pbits).p false = 1 := by
          simpa [Fintype.sum_bool] using (mapProbDist (fun v => v jk) Pbits).sum_one
        exact binEntropy_le_one ((mapProbDist _ _).nonneg true)
          (by linarith [(mapProbDist (fun v => v jk) Pbits).nonneg false])
    -- Step 4: Count bad fiber elements vs bad coordinates (`BadA` is independent of `d`!).
    have hbad_indep_d : ∀ (j : Fin m) (k : { u // u ∈ (vA j).tA }) (d₁ d₂ : { u // u ∈ (vA j).tB }),
        BadA A ⟨j, vA, k.1, d₁.1, k.2, d₁.2⟩ ↔ BadA A ⟨j, vA, k.1, d₂.1, k.2, d₂.2⟩ := fun j k d₁ d₂ => by
      unfold BadA; rw [(R1_Rab_eq_viewDist hh A _).1, (R1_Rab_eq_viewDist hh A _).1,
        (R1_Rab_eq_viewDist hh A _).2 true, (R1_Rab_eq_viewDist hh A _).2 true,
        (R1_Rab_eq_viewDist hh A _).2 false, (R1_Rab_eq_viewDist hh A _).2 false]
    have hbad_card : (Finset.univ.filter fun t : TribesCond r => t.nonSpec = vA ∧ BadA A t).card =
        r * (Finset.univ.filter isBadCoord).card := by
      have h1 : (Finset.univ.filter fun t : TribesCond r => t.nonSpec = vA ∧ BadA A t).card =
          (Finset.univ.filter fun f : Fiber => BadA A (eFib f).1).card := by
        refine Finset.card_bij (fun t ht => eFib.symm ⟨t, (Finset.mem_filter.mp ht).2.1⟩)
          (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [eFib.apply_symm_apply] using (Finset.mem_filter.mp ht).2.2⟩)
          (fun t₁ h1 t₂ h2 heq => congrArg Subtype.val (eFib.symm.injective heq))
          (fun f hf => ⟨(eFib f).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eFib f).2, (Finset.mem_filter.mp hf).2⟩,
            by simp⟩)
      rw [h1]
      have h2 : (Finset.univ.filter fun f : Fiber => BadA A (eFib f).1).card =
          ∑ jk : Fin m × Fin r, (Finset.univ.filter fun d : { u // u ∈ (vA jk.1).tB } =>
            BadA A ⟨jk.1, vA, (eA jk.1 jk.2).1, d.1, (eA jk.1 jk.2).2, d.2⟩).card := by
        let eF2 : (Σ jk : Fin m × Fin r, { u // u ∈ (vA jk.1).tB }) ≃ Fiber :=
          ⟨fun ⟨⟨j, l⟩, d⟩ => ⟨j, eA j l, d⟩, fun ⟨j, k, d⟩ => ⟨(j, (eA j).symm k), d⟩,
           fun ⟨⟨_, _⟩, _⟩ => by simp, fun ⟨_, _, _⟩ => by simp⟩
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun f _ => eF2.symm f)
          (fun f hf => by
            rcases f with ⟨j, k, d⟩; simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter, eF2]
            simpa [eFib] using (Finset.mem_filter.mp hf).2)
          (fun _ _ _ _ heq => eF2.symm.injective heq)
          (fun s hs => ⟨eF2 s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rcases s with ⟨⟨j, l⟩, d⟩; simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hs
            exact hs⟩, by simp⟩)
      rw [h2, Finset.card_eq_sum_ones, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun jk _ => ?_
      by_cases hbc : isBadCoord jk
      · rw [ite_of_true hbc, mul_one]
        obtain ⟨d0, hd0⟩ := hbc
        have hall : ∀ d : { u // u ∈ (vA jk.1).tB }, BadA A ⟨jk.1, vA, (eA jk.1 jk.2).1, d.1, (eA jk.1 jk.2).2, d.2⟩ :=
          fun d => (hbad_indep_d jk.1 (eA jk.1 jk.2) d0 d).mp hd0
        simp [hall, (vA jk.1).card_tB, r]
      · rw [ite_of_false hbc]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun d _ hbd => hbc ⟨d, hbd⟩
    -- Step 5: Contradiction if `|(filter isBadCoord)| ≥ m * r / 6400`!
    by_contra hge; push Not at hge
    rw [hbad_card, hfib_card] at hge; push_cast at hge
    have hbad_ge : ((m : ℝ) * (r : ℝ)) / 6400 ≤ ((Finset.univ.filter isBadCoord).card : ℝ) := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      nlinarith
    have hH_ub : entropy2 Pbits ≤ (m : ℝ) * (r : ℝ) - ((Finset.univ.filter isBadCoord).card : ℝ) / 20000 := by
      refine hH_sub.trans ((Finset.sum_le_sum fun jk _ => hcoord_le jk).trans ?_)
      have hsplit : (∑ jk : Fin m × Fin r, if isBadCoord jk then (1 - 1 / 20000 : ℝ) else 1) =
          ((m * r : ℕ) : ℝ) - ((Finset.univ.filter isBadCoord).card : ℝ) / 20000 := by
        rw [show (∑ jk : Fin m × Fin r, if isBadCoord jk then (1 - 1 / 20000 : ℝ) else 1) =
            (∑ _ : Fin m × Fin r, (1 : ℝ)) - ∑ jk : Fin m × Fin r, if isBadCoord jk then (1 / 20000 : ℝ) else 0 by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun jk _ => by split_ifs <;> ring]
        have hf : (∑ jk : Fin m × Fin r, if isBadCoord jk then (1 / 20000 : ℝ) else 0) =
            ((Finset.univ.filter isBadCoord).card : ℝ) / 20000 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_div, Finset.sum_filter]
          refine Finset.sum_congr rfl fun jk _ => ?_
          by_cases h' : isBadCoord jk
          · rw [ite_of_true h', ite_of_true h']; norm_num
          · rw [ite_of_false h', ite_of_false h']
        rw [hf]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
            mul_one]
      rw [hsplit]; push_cast; linarith
    have hbin_lb : (r : ℝ) - Real.logb 2 ((r : ℝ) + 1) ≤ Real.logb 2 (Nat.choose r h : ℝ) := by
      have h1 := central_choose_mul_succ_ge_two_pow r
      have h1r : (2 : ℝ) ^ r ≤ ((r : ℝ) + 1) * (Nat.choose r h : ℝ) := by
        simpa [show r / 2 = h by omega] using (Nat.cast_le (α := ℝ)).mpr h1
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1r
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Real.logb_mul (by positivity) (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega))))] at h2
      linarith
    have hlog_ub : Real.logb 2 ((r : ℝ) + 1) ≤ hj14Delta * (r : ℝ) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (r : ℝ))).mp (logb2_succ_div_le hr)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hcomb : (m : ℝ) * (r : ℝ) - (m : ℝ) * (hj14Delta * (r : ℝ)) - hj14Delta * (m ^ 2 : ℝ) ≤
        (m : ℝ) * (r : ℝ) - ((m : ℝ) * (r : ℝ)) / 128000000 := by
      have h1 : (m : ℝ) * ((r : ℝ) - hj14Delta * (r : ℝ)) ≤ (m : ℝ) * Real.logb 2 (Nat.choose r h : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
      linarith
    have hm_le : (m : ℝ) ≤ 3 * (r : ℝ) := by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
      have hm_def : (m : ℝ) = 2 * (r : ℝ) + 1 := by dsimp only [m]; push_cast; ring
      linarith
    have hcontra : (m : ℝ) * (r : ℝ) / 128000000 ≤ hj14Delta * (m : ℝ) * ((r : ℝ) + (m : ℝ)) := by linarith
    unfold hj14Delta at hcontra
    have hmr_pos : (0 : ℝ) < (m : ℝ) * (r : ℝ) := by positivity
    nlinarith

/-- **`HJ14` Claim 3.4 (`[HJ14-E2]`):**
Whenever `¬ BadT hr W t`, `μ(U₁ ∩ W | T = t) ≤ (16 / (3 · 0.99²)) μ(U₂ ∩ W | T = t) + (16 / 0.99²) μ(U₀ ∩ W | T = t) +
12 · 2^{-δ n / 2}`. -/
theorem hj14_claim3_4_good_t {h : ℕ} (hh : 1 ≤ h)
    (W : Rect (TribesInput (2 * h)) (TribesInput (2 * h))) (t : TribesCond (2 * h))
    (hgood : ¬ BadT (by omega : 1 ≤ 2 * h) W t) :
    let r := 2 * h
    let hr : 1 ≤ r := by omega
    evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr 1 xy) ≤
      (16 / (3 * (99 / 100 : ℝ) ^ 2)) * evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr 2 xy) +
      (16 / (99 / 100 : ℝ) ^ 2) * evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr 0 xy) +
      12 * (2 : ℝ) ^ (-(hj14Delta * ((2 * r + 1) ^ 2 : ℝ) / 2)) := by
  intro r hr
  set e : ℝ := (2 : ℝ) ^ (-(hj14Delta * ((2 * r + 1) ^ 2 : ℝ)))
  set sqe : ℝ := (2 : ℝ) ^ (-(hj14Delta * ((2 * r + 1) ^ 2 : ℝ) / 2))
  have he_pos : 0 < e := by positivity
  have hsqe_pos : 0 < sqe := by positivity
  have hsqe_sq : sqe ^ 2 = e := by
    dsimp only [sqe, e]; rw [sq, ← Real.rpow_add (by norm_num)]; congr 1; ring
  have he_le1 : e ≤ 1 := by
    have hnn : 0 ≤ hj14Delta * ((2 * r + 1) ^ 2 : ℝ) := by unfold hj14Delta; positivity
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have he_le_sqe : e ≤ sqe := by nlinarith [hsqe_sq]
  have hβ_b := tribesBeta_bounds (by omega : 2 ≤ r)
  have hMA := condAlice_spec_marginals hh t; have hMB := condBob_spec_marginals hh t
  have hRB := R1_Rab_basic hh W.1 t; have hCB := R1_Rab_basic hh W.2 t.swapAB
  set μ1 := evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr 1 xy)
  set μ2 := evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr 2 xy)
  set μ0 := evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr 0 xy)
  have hμ1_nn : 0 ≤ μ1 := evProb_nonneg _ _
  have hμ2_nn : 0 ≤ μ2 := evProb_nonneg _ _
  have hμ0_nn : 0 ≤ μ0 := evProb_nonneg _ _
  have hC1_def : ∀ (B' : Finset (TribesInput r)) (t0 : TribesCond r),
      C1 B' t0 = evProb (condBob t0) (fun y => y ∈ B' ∧ y t0.j (t0.l t0.j) = true) /
        evProb (condBob t0) (fun y => y t0.j (t0.l t0.j) = true) := fun _ _ => rfl
  have hCab_def : ∀ (B' : Finset (TribesInput r)) (t0 : TribesCond r) (a b : Bool),
      Cab B' t0 a b = evProb (condBob t0) (fun y => y ∈ B' ∧ y t0.j (t0.l t0.j) = a ∧ y t0.j t0.k = b) /
        evProb (condBob t0) (fun y => y t0.j (t0.l t0.j) = a ∧ y t0.j t0.k = b) := fun _ _ _ _ => rfl
  -- Helper: `ρ_l(t) ≤ (β²/4) * R1(t) * C1(t)` and `ρ_k(t) ≤ (β²/4) * R1(t') * C1(t')`.
  have hρL_le : rhoL hr W t ≤ (tribesBeta r ^ 2 / 4) * R1 W.1 t * C1 W.2 t := by
    calc rhoL hr W t
        ≤ evProb (condDist t) (fun xy => (xy.1 ∈ W.1 ∧ xy.1 t.j (t.l t.j) = true) ∧
            (xy.2 ∈ W.2 ∧ xy.2 t.j (t.l t.j) = true)) :=
          evProb_mono _ fun xy ⟨hl1, hl2, hm, _⟩ => ⟨⟨hm.1, hl1⟩, ⟨hm.2, hl2⟩⟩
      _ = evProb (condAlice t) (fun x => x ∈ W.1 ∧ x t.j (t.l t.j) = true) *
          evProb (condBob t) (fun y => y ∈ W.2 ∧ y t.j (t.l t.j) = true) :=
          evProb_condDist_prod t (fun x => x ∈ W.1 ∧ x t.j (t.l t.j) = true)
            (fun y => y ∈ W.2 ∧ y t.j (t.l t.j) = true)
      _ = (tribesBeta r ^ 2 / 4) * R1 W.1 t * C1 W.2 t := by
          rw [hC1_def]; unfold R1; rw [hMA.1, hMB.1]
          have hβ_ne : tribesBeta (2 * h) ≠ 0 := ne_of_gt (by linarith [hβ_b.1])
          dsimp only [r]; field_simp [hβ_ne]; ring
  have hρK_le : rhoK hr W t ≤ (tribesBeta r ^ 2 / 4) * R1 W.1 t.swapLK * C1 W.2 t.swapLK := by
    have hρK_eq : rhoK hr W t = rhoL hr W t.swapLK := by
      unfold rhoK rhoL condDist; rw [condAlice_swapLK, condBob_swapLK]
      refine evProb_congr _ fun xy => ?_
      have hl : t.swapLK.l t.swapLK.j = t.k := by simp [TribesCond.swapLK, TribesCond.l]
      have hj : t.swapLK.j = t.j := rfl
      rw [hl, hj]
    rw [hρK_eq]
    calc rhoL hr W t.swapLK
        ≤ evProb (condDist t.swapLK) (fun xy => (xy.1 ∈ W.1 ∧ xy.1 t.swapLK.j (t.swapLK.l t.swapLK.j) = true) ∧
            (xy.2 ∈ W.2 ∧ xy.2 t.swapLK.j (t.swapLK.l t.swapLK.j) = true)) :=
          evProb_mono _ fun xy ⟨hl1, hl2, hm, _⟩ => ⟨⟨hm.1, hl1⟩, ⟨hm.2, hl2⟩⟩
      _ = evProb (condAlice t.swapLK) (fun x => x ∈ W.1 ∧ x t.swapLK.j (t.swapLK.l t.swapLK.j) = true) *
          evProb (condBob t.swapLK) (fun y => y ∈ W.2 ∧ y t.swapLK.j (t.swapLK.l t.swapLK.j) = true) :=
          evProb_condDist_prod t.swapLK (fun x => x ∈ W.1 ∧ x t.swapLK.j (t.swapLK.l t.swapLK.j) = true)
            (fun y => y ∈ W.2 ∧ y t.swapLK.j (t.swapLK.l t.swapLK.j) = true)
      _ = (tribesBeta r ^ 2 / 4) * R1 W.1 t.swapLK * C1 W.2 t.swapLK := by
          rw [hC1_def]; unfold R1; rw [(condAlice_spec_marginals hh t.swapLK).1, (condBob_spec_marginals hh t.swapLK).1]
          have hβ_ne : tribesBeta (2 * h) ≠ 0 := ne_of_gt (by linarith [hβ_b.1])
          dsimp only [r]; field_simp [hβ_ne]; ring
  -- Helper: `(β² / 16) * Rab(1,1) * Cab(1,1) = μ2`, `(β² / 16) * Rab(1,0) * Cab(0,1) ≤ μ0`, `(β² / 16) * Rab(0,1) *
  -- Cab(1,0) ≤ μ0`.
  have hpos_of : ∀ xy, 0 < (condDist t).p xy → 0 < (tribesDist hr).p xy := fun xy hp =>
    mul_pos (by have := tribesCond_nonempty hr; positivity)
      (lt_of_lt_of_le hp (Finset.single_le_sum (fun t' _ => (condDist t').nonneg xy) (Finset.mem_univ t)))
  have hvalid_of : ∀ xy, 0 < (condDist t).p xy → ValidAlice t xy.1 ∧ ValidBob t xy.2 :=
    fun xy hp => condDist_ne_zero_valid t (ne_of_gt hp)
  have hμ2_eq : (tribesBeta r ^ 2 / 16) * Rab W.1 t true true * Cab W.2 t true true = μ2 := by
    have hprod : evProb (condDist t) (fun xy => (xy.1 ∈ W.1 ∧ xy.1 t.j (t.l t.j) = true ∧ xy.1 t.j t.k = true) ∧
        (xy.2 ∈ W.2 ∧ xy.2 t.j (t.l t.j) = true ∧ xy.2 t.j t.k = true)) =
        (tribesBeta r ^ 2 / 16) * Rab W.1 t true true * Cab W.2 t true true := by
      rw [evProb_condDist_prod t (fun x => x ∈ W.1 ∧ x t.j (t.l t.j) = true ∧ x t.j t.k = true)
        (fun y => y ∈ W.2 ∧ y t.j (t.l t.j) = true ∧ y t.j t.k = true), hCab_def]
      unfold Rab; rw [hMA.2.1, hMB.2.1]
      have hβ_ne : tribesBeta (2 * h) ≠ 0 := ne_of_gt (by linarith [hβ_b.1])
      dsimp only [r]; field_simp [hβ_ne]; ring
    rw [← hprod]; simp_rw [evProb_eq_probEvent]; unfold probEvent; refine Finset.sum_congr rfl fun xy _ => ?_
    rcases ((condDist t).nonneg xy).eq_or_lt with h0 | hp
    · simp [← h0]
    · obtain ⟨hx, hy⟩ := hvalid_of xy hp; have hc := interCount_of_valid t hx hy
      have hiff : ((xy.1 ∈ W.1 ∧ xy.1 t.j (t.l t.j) = true ∧ xy.1 t.j t.k = true) ∧
          (xy.2 ∈ W.2 ∧ xy.2 t.j (t.l t.j) = true ∧ xy.2 t.j t.k = true)) ↔
          (rectMem W xy ∧ TribesLayer hr 2 xy) := by
        unfold rectMem TribesLayer; simp only [hpos_of xy hp, true_and, hc]
        generalize xy.1 t.j (t.l t.j) = b1, xy.1 t.j t.k = b2, xy.2 t.j (t.l t.j) = b3, xy.2 t.j t.k = b4
        by_cases hA : xy.1 ∈ W.1 <;> by_cases hB : xy.2 ∈ W.2 <;>
          cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> (simp [hA, hB]; try omega)
      exact ite_congr_iff hiff rfl rfl
  have hμ0_10 : (tribesBeta r ^ 2 / 16) * Rab W.1 t true false * Cab W.2 t false true ≤ μ0 := by
    have hprod : evProb (condDist t) (fun xy => (xy.1 ∈ W.1 ∧ xy.1 t.j (t.l t.j) = true ∧ xy.1 t.j t.k = false) ∧
        (xy.2 ∈ W.2 ∧ xy.2 t.j (t.l t.j) = false ∧ xy.2 t.j t.k = true)) =
        (tribesBeta r ^ 2 / 16) * Rab W.1 t true false * Cab W.2 t false true := by
      rw [evProb_condDist_prod t (fun x => x ∈ W.1 ∧ x t.j (t.l t.j) = true ∧ x t.j t.k = false)
        (fun y => y ∈ W.2 ∧ y t.j (t.l t.j) = false ∧ y t.j t.k = true), hCab_def]
      unfold Rab; rw [hMA.2.2.1, hMB.2.2.2]
      have hβ_ne : tribesBeta (2 * h) ≠ 0 := ne_of_gt (by linarith [hβ_b.1])
      dsimp only [r]; field_simp [hβ_ne]; ring
    rw [← hprod]; simp_rw [evProb_eq_probEvent]; unfold probEvent; refine Finset.sum_le_sum fun xy _ => ?_
    rcases ((condDist t).nonneg xy).eq_or_lt with h0 | hp
    · simp [← h0]
    · split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2; obtain ⟨hx, hy⟩ := hvalid_of xy hp; have hc := interCount_of_valid t hx hy
        exact ⟨⟨h1.1.1, h1.2.1⟩, hpos_of xy hp, by simp [hc, h1.1.2.1, h1.1.2.2, h1.2.2.1, h1.2.2.2, r]⟩
      · exact hp.le
      · exact le_rfl
  have hμ0_01 : (tribesBeta r ^ 2 / 16) * Rab W.1 t false true * Cab W.2 t true false ≤ μ0 := by
    have hprod : evProb (condDist t) (fun xy => (xy.1 ∈ W.1 ∧ xy.1 t.j (t.l t.j) = false ∧ xy.1 t.j t.k = true) ∧
        (xy.2 ∈ W.2 ∧ xy.2 t.j (t.l t.j) = true ∧ xy.2 t.j t.k = false)) =
        (tribesBeta r ^ 2 / 16) * Rab W.1 t false true * Cab W.2 t true false := by
      rw [evProb_condDist_prod t (fun x => x ∈ W.1 ∧ x t.j (t.l t.j) = false ∧ x t.j t.k = true)
        (fun y => y ∈ W.2 ∧ y t.j (t.l t.j) = true ∧ y t.j t.k = false), hCab_def]
      unfold Rab; rw [hMA.2.2.2, hMB.2.2.1]
      have hβ_ne : tribesBeta (2 * h) ≠ 0 := ne_of_gt (by linarith [hβ_b.1])
      dsimp only [r]; field_simp [hβ_ne]; ring
    rw [← hprod]; simp_rw [evProb_eq_probEvent]; unfold probEvent; refine Finset.sum_le_sum fun xy _ => ?_
    rcases ((condDist t).nonneg xy).eq_or_lt with h0 | hp
    · simp [← h0]
    · split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2; obtain ⟨hx, hy⟩ := hvalid_of xy hp; have hc := interCount_of_valid t hx hy
        exact ⟨⟨h1.1.1, h1.2.1⟩, hpos_of xy hp, by simp [hc, h1.1.2.1, h1.1.2.2, h1.2.2.1, h1.2.2.2, r]⟩
      · exact hp.le
      · exact le_rfl
  -- Helper: `¬ BadA A t0` implies `R1 A t0 ≤ (Rab A t0 true b + e) / 0.99`, and `4/9 * 3 / 0.99² < 2`.
  have hcross2 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      (tribesBeta r ^ 2 / 4) * ((a + e) / (99 / 100 : ℝ)) * ((b + e) / (99 / 100 : ℝ)) ≤
      (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ) ^ 2)) * a * b + 2 * e := fun a b ha0 ha1 hb0 hb1 => by
    have hβ2 : tribesBeta r ^ 2 ≤ 16 / 9 := by
      clear hMA hMB hRB hCB hρL_le hρK_le hμ2_eq hμ0_10 hμ0_01; nlinarith [hβ_b.1, hβ_b.2]
    have hdiff : (tribesBeta r ^ 2 / 4) * ((a + e) / (99 / 100 : ℝ)) * ((b + e) / (99 / 100 : ℝ)) -
        (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ) ^ 2)) * a * b =
        (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ) ^ 2)) * e * (a + b + e) := by ring
    have h1 : a + b + e ≤ 3 := by linarith
    have hc_le : tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ) ^ 2) ≤ (16 / 9) / (4 * (99 / 100 : ℝ) ^ 2) := by
      rw [div_le_div_iff_of_pos_right (by norm_num)]; exact hβ2
    have h2 : (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ) ^ 2)) * (a + b + e) ≤ 2 :=
      (mul_le_mul hc_le h1 (by positivity) (by norm_num)).trans (by norm_num)
    have h3 : ((tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ) ^ 2)) * (a + b + e)) * e ≤ 2 * e :=
      mul_le_mul_of_nonneg_right h2 he_pos.le
    linarith [show (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ) ^ 2)) * e * (a + b + e) =
      ((tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ) ^ 2)) * (a + b + e)) * e by ring]
  have hgood_R : ∀ (A' : Finset (TribesInput r)) (t0 : TribesCond r), ¬ BadA A' t0 → ∀ b : Bool,
      R1 A' t0 ≤ (Rab A' t0 true b + e) / (99 / 100 : ℝ) := fun A' t0 hng b => by
    unfold BadA at hng; push Not at hng
    have hmin : min (Rab A' t0 true true) (Rab A' t0 true false) ≤ Rab A' t0 true b := by
      cases b; exact min_le_right _ _; exact min_le_left _ _
    change (99 / 100 : ℝ) * R1 A' t0 - e ≤ min _ _ at hng
    linarith
  -- Split into the 3 cases of `BadT`!
  unfold BadT at hgood
  change ¬ (if (3 / 4 : ℝ) * μ1 < rhoL hr W t then BadA W.1 t ∨ BadB W.2 t
    else if (3 / 4 : ℝ) * μ1 < rhoK hr W t then BadA W.1 t.swapLK ∨ BadB W.2 t.swapLK
    else BadA W.1 t ∨ BadB W.2 t ∨ BadA W.1 t.swapLK ∨ BadB W.2 t.swapLK) at hgood
  by_cases h1 : (3 / 4 : ℝ) * μ1 < rhoL hr W t
  · rw [ite_of_true h1, not_or] at hgood
    have hR := hgood_R W.1 t hgood.1 true; have hC := hgood_R W.2 t.swapAB hgood.2 true
    have hstep : rhoL hr W t ≤ (4 / (99 / 100 : ℝ) ^ 2) * μ2 + 2 * e := by
      calc rhoL hr W t
          ≤ (tribesBeta r ^ 2 / 4) * R1 W.1 t * C1 W.2 t := hρL_le
        _ ≤ (tribesBeta r ^ 2 / 4) * ((Rab W.1 t true true + e) / (99 / 100 : ℝ)) *
              ((Cab W.2 t true true + e) / (99 / 100 : ℝ)) := by
            have h1' := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ tribesBeta r ^ 2 / 4)
            exact mul_le_mul h1' hC hCB.1.1 ((mul_nonneg (by positivity) hRB.1.1).trans h1')
        _ ≤ (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ) ^ 2)) * Rab W.1 t true true * Cab W.2 t true true + 2 * e :=
            hcross2 _ _ (hRB.2.1 true true).1 (hRB.2.1 true true).2 (hCB.2.1 true true).1 (hCB.2.1 true true).2
        _ = (4 / (99 / 100 : ℝ) ^ 2) * μ2 + 2 * e := by rw [← hμ2_eq]; ring
    have hμ0_term : 0 ≤ (16 / (99 / 100 : ℝ) ^ 2) * μ0 := mul_nonneg (by norm_num) hμ0_nn
    linarith
  · by_cases h2 : (3 / 4 : ℝ) * μ1 < rhoK hr W t
    · rw [ite_of_false h1, ite_of_true h2, not_or] at hgood
      have hR := hgood_R W.1 t.swapLK hgood.1 true
      have hC := hgood_R W.2 t.swapLK.swapAB hgood.2 true
      have hR_eq : Rab W.1 t.swapLK true true = Rab W.1 t true true := hRB.2.2.2.1
      have hC_eq : Cab W.2 t.swapLK true true = Cab W.2 t true true := by
        rw [hCab_def W.2 t.swapLK, hCab_def W.2 t, condBob_swapLK]
        exact congrArg₂ (· / ·)
          (evProb_congr _ fun y => by
            simp only [TribesCond.swapLK, TribesCond.l, ↓reduceIte]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩)
          (evProb_congr _ fun y => by simp [TribesCond.swapLK, TribesCond.l, and_comm])
      have hstep : rhoK hr W t ≤ (4 / (99 / 100 : ℝ) ^ 2) * μ2 + 2 * e := by
        calc rhoK hr W t
            ≤ (tribesBeta r ^ 2 / 4) * R1 W.1 t.swapLK * C1 W.2 t.swapLK := hρK_le
          _ ≤ (tribesBeta r ^ 2 / 4) * ((Rab W.1 t.swapLK true true + e) / (99 / 100 : ℝ)) *
                ((Cab W.2 t.swapLK true true + e) / (99 / 100 : ℝ)) := by
              have h1' := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ tribesBeta r ^ 2 / 4)
              exact mul_le_mul h1' hC (R1_Rab_basic hh W.2 t.swapLK.swapAB).1.1
                ((mul_nonneg (by positivity) (R1_Rab_basic hh W.1 t.swapLK).1.1).trans h1')
          _ ≤ (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ) ^ 2)) * Rab W.1 t.swapLK true true * Cab W.2 t.swapLK true true +
              2 * e :=
              hcross2 _ _ ((R1_Rab_basic hh W.1 t.swapLK).2.1 true true).1 ((R1_Rab_basic hh W.1 t.swapLK).2.1 true
                true).2
                ((R1_Rab_basic hh W.2 t.swapLK.swapAB).2.1 true true).1 ((R1_Rab_basic hh W.2 t.swapLK.swapAB).2.1 true
                  true).2
          _ = (4 / (99 / 100 : ℝ) ^ 2) * μ2 + 2 * e := by rw [hR_eq, hC_eq, ← hμ2_eq]; ring
      have hμ0_term : 0 ≤ (16 / (99 / 100 : ℝ) ^ 2) * μ0 := mul_nonneg (by norm_num) hμ0_nn
      linarith
    · -- Case 3: `min(ρ_l, ρ_k) ≥ μ1 / 4`, cut-and-paste into `μ0²` (`[HJ14-E2]`)!
      rw [ite_of_false h1, ite_of_false h2] at hgood; push Not at hgood
      have hsum_ρ : rhoL hr W t + rhoK hr W t = μ1 := by
        unfold rhoL rhoK μ1; simp_rw [evProb_eq_probEvent]; unfold probEvent; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun xy _ => ?_
        rcases ((condDist t).nonneg xy).eq_or_lt with h0 | hp
        · simp [← h0]
        · obtain ⟨hx, hy⟩ := hvalid_of xy hp; have hc := interCount_of_valid t hx hy
          unfold TribesLayer; simp only [hpos_of xy hp, true_and, hc]
          rcases Bool.eq_false_or_eq_true (xy.1 t.j (t.l t.j)) with hb1 | hb1 <;>
            rcases Bool.eq_false_or_eq_true (xy.1 t.j t.k) with hb2 | hb2 <;>
            rcases Bool.eq_false_or_eq_true (xy.2 t.j (t.l t.j)) with hb3 | hb3 <;>
            rcases Bool.eq_false_or_eq_true (xy.2 t.j t.k) with hb4 | hb4 <;>
            by_cases hW : rectMem W xy <;> simp [hb1, hb2, hb3, hb4, hW, r]
      have hρL_ge : (1 / 4 : ℝ) * μ1 ≤ rhoL hr W t := by linarith
      have hρK_ge : (1 / 4 : ℝ) * μ1 ≤ rhoK hr W t := by linarith
      set a₁ : ℝ := (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ) ^ 2)) * Rab W.1 t true false * Cab W.2 t true false
      set a₂ : ℝ := (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ) ^ 2)) * Rab W.1 t false true * Cab W.2 t false true
      have ha₁_le : (1 / 4 : ℝ) * μ1 ≤ a₁ + 2 * e := by
        have hR := hgood_R W.1 t hgood.1 false; have hC := hgood_R W.2 t.swapAB hgood.2.1 false
        have h1' := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ tribesBeta r ^ 2 / 4)
        calc (1 / 4 : ℝ) * μ1 ≤ rhoL hr W t := hρL_ge
          _ ≤ (tribesBeta r ^ 2 / 4) * R1 W.1 t * C1 W.2 t := hρL_le
          _ ≤ (tribesBeta r ^ 2 / 4) * ((Rab W.1 t true false + e) / (99 / 100 : ℝ)) *
                ((Cab W.2 t true false + e) / (99 / 100 : ℝ)) :=
              mul_le_mul h1' hC hCB.1.1 ((mul_nonneg (by positivity) hRB.1.1).trans h1')
          _ ≤ a₁ + 2 * e :=
              hcross2 _ _ (hRB.2.1 true false).1 (hRB.2.1 true false).2 (hCB.2.1 true false).1 (hCB.2.1 true false).2
      have ha₂_le : (1 / 4 : ℝ) * μ1 ≤ a₂ + 2 * e := by
        have hR := hgood_R W.1 t.swapLK hgood.2.2.1 false
        have hC := hgood_R W.2 t.swapLK.swapAB hgood.2.2.2 false
        have hR_eq : Rab W.1 t.swapLK true false = Rab W.1 t false true := hRB.2.2.2.2
        have hC_eq : Cab W.2 t.swapLK true false = Cab W.2 t false true := by
          rw [hCab_def W.2 t.swapLK, hCab_def W.2 t, condBob_swapLK]
          exact congrArg₂ (· / ·)
            (evProb_congr _ fun y => by
              simp only [TribesCond.swapLK, TribesCond.l, ↓reduceIte]
              exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩)
            (evProb_congr _ fun y => by simp [TribesCond.swapLK, TribesCond.l, and_comm])
        have h1' := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ tribesBeta r ^ 2 / 4)
        calc (1 / 4 : ℝ) * μ1 ≤ rhoK hr W t := hρK_ge
          _ ≤ (tribesBeta r ^ 2 / 4) * R1 W.1 t.swapLK * C1 W.2 t.swapLK := hρK_le
          _ ≤ (tribesBeta r ^ 2 / 4) * ((Rab W.1 t.swapLK true false + e) / (99 / 100 : ℝ)) *
                ((Cab W.2 t.swapLK true false + e) / (99 / 100 : ℝ)) :=
              mul_le_mul h1' hC (R1_Rab_basic hh W.2 t.swapLK.swapAB).1.1
                ((mul_nonneg (by positivity) (R1_Rab_basic hh W.1 t.swapLK).1.1).trans h1')
          _ ≤ a₂ + 2 * e := by
              rw [hR_eq, hC_eq]
              exact hcross2 _ _ (hRB.2.1 false true).1 (hRB.2.1 false true).2 (hCB.2.1 false true).1 (hCB.2.1 false
                true).2
      have hβ2_le : tribesBeta r ^ 2 ≤ 16 / 9 := by
        clear hMA hMB hRB hCB hρL_le hρK_le hμ2_eq hμ0_10 hμ0_01 hcross2 hgood_R; nlinarith [hβ_b.1, hβ_b.2]
      have hc0 : 0 ≤ tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ) ^ 2) := by positivity
      have hc' : tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by norm_num)]; linarith
      have ha₁_b : 0 ≤ a₁ ∧ a₁ ≤ 1 / 2 := ⟨by
          dsimp only [a₁]; exact mul_nonneg (mul_nonneg hc0 (hRB.2.1 true false).1) (hCB.2.1 true false).1,
        by
          have h1' : Rab W.1 t true false * Cab W.2 t true false ≤ 1 :=
            (mul_le_of_le_one_right (hRB.2.1 true false).1 (hCB.2.1 true false).2).trans (hRB.2.1 true false).2
          dsimp only [a₁]; rw [mul_assoc]
          exact (mul_le_of_le_one_right hc0 h1').trans hc'⟩
      have ha₂_b : 0 ≤ a₂ ∧ a₂ ≤ 1 / 2 := ⟨by
          dsimp only [a₂]; exact mul_nonneg (mul_nonneg hc0 (hRB.2.1 false true).1) (hCB.2.1 false true).1,
        by
          have h1' : Rab W.1 t false true * Cab W.2 t false true ≤ 1 :=
            (mul_le_of_le_one_right (hRB.2.1 false true).1 (hCB.2.1 false true).2).trans (hRB.2.1 false true).2
          dsimp only [a₂]; rw [mul_assoc]
          exact (mul_le_of_le_one_right hc0 h1').trans hc'⟩
      have hcut : a₁ * a₂ ≤ ((4 / (99 / 100 : ℝ) ^ 2) * μ0) ^ 2 := by
        have hreord : a₁ * a₂ = (4 / (99 / 100 : ℝ) ^ 2) ^ 2 *
            (((tribesBeta r ^ 2 / 16) * Rab W.1 t true false * Cab W.2 t false true) *
             ((tribesBeta r ^ 2 / 16) * Rab W.1 t false true * Cab W.2 t true false)) := by
          dsimp only [a₁, a₂]; ring
        rw [hreord, mul_pow, sq μ0]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hμ0_10 hμ0_01
          (mul_nonneg (mul_nonneg (by positivity) (hRB.2.1 false true).1) (hCB.2.1 true false).1) hμ0_nn)
              (by positivity)
      have hsq : ((1 / 4 : ℝ) * μ1) ^ 2 ≤ ((4 / (99 / 100 : ℝ) ^ 2) * μ0 + 3 * sqe) ^ 2 := by
        have hmul : ((1 / 4 : ℝ) * μ1) ^ 2 ≤ (a₁ + 2 * e) * (a₂ + 2 * e) := by
          rw [sq]
          exact mul_le_mul ha₁_le ha₂_le (mul_nonneg (by norm_num) hμ1_nn)
            (add_nonneg ha₁_b.1 (mul_nonneg (by norm_num) he_pos.le))
        have hcr : (a₁ + 2 * e) * (a₂ + 2 * e) ≤ a₁ * a₂ + 9 * e := by
          have hsum_le : 2 * (a₁ + a₂) + 4 * e ≤ 9 :=
            calc 2 * (a₁ + a₂) + 4 * e
                ≤ 2 * (1 / 2 + 1 / 2) + 4 * 1 :=
                  add_le_add (mul_le_mul_of_nonneg_left (add_le_add ha₁_b.2 ha₂_b.2) (by norm_num))
                    (mul_le_mul_of_nonneg_left he_le1 (by norm_num))
              _ ≤ 9 := by norm_num
          calc (a₁ + 2 * e) * (a₂ + 2 * e)
              = a₁ * a₂ + (2 * (a₁ + a₂) + 4 * e) * e := by ring
            _ ≤ a₁ * a₂ + 9 * e := add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum_le he_pos.le)
        have hrhs : ((4 / (99 / 100 : ℝ) ^ 2) * μ0) ^ 2 + 9 * e ≤ ((4 / (99 / 100 : ℝ) ^ 2) * μ0 + 3 * sqe) ^ 2 :=
          calc ((4 / (99 / 100 : ℝ) ^ 2) * μ0) ^ 2 + 9 * e
              = ((4 / (99 / 100 : ℝ) ^ 2) * μ0) ^ 2 + 9 * sqe ^ 2 + 0 := by rw [hsqe_sq, add_zero]
            _ ≤ ((4 / (99 / 100 : ℝ) ^ 2) * μ0) ^ 2 + 9 * sqe ^ 2 + 6 * ((4 / (99 / 100 : ℝ) ^ 2) * μ0) * sqe :=
                add_le_add le_rfl
                  (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6)
                    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / (99 / 100 : ℝ) ^ 2) hμ0_nn)) hsqe_pos.le)
            _ = ((4 / (99 / 100 : ℝ) ^ 2) * μ0 + 3 * sqe) ^ 2 := by ring
        exact hmul.trans (hcr.trans ((add_le_add hcut le_rfl).trans hrhs))
      have hlin : (1 / 4 : ℝ) * μ1 ≤ (4 / (99 / 100 : ℝ) ^ 2) * μ0 + 3 * sqe := by
        by_contra hlt; push Not at hlt
        have hpos_l : 0 ≤ (4 / (99 / 100 : ℝ) ^ 2) * μ0 + 3 * sqe :=
          add_nonneg (mul_nonneg (by norm_num) hμ0_nn) (mul_nonneg (by norm_num) hsqe_pos.le)
        have hlt2 := mul_lt_mul'' hlt hlt hpos_l hpos_l
        rw [← sq, ← sq] at hlt2
        exact (not_lt_of_ge hsq) hlt2
      have hμ2_term : 0 ≤ (16 / (3 * (99 / 100 : ℝ) ^ 2)) * μ2 := mul_nonneg (by norm_num) hμ2_nn
      calc μ1 = 4 * ((1 / 4 : ℝ) * μ1) := by ring
        _ ≤ 4 * ((4 / (99 / 100 : ℝ) ^ 2) * μ0 + 3 * sqe) := mul_le_mul_of_nonneg_left hlin (by norm_num)
        _ = 0 + (16 / (99 / 100 : ℝ) ^ 2) * μ0 + 12 * sqe := by ring
        _ ≤ (16 / (3 * (99 / 100 : ℝ) ^ 2)) * μ2 + (16 / (99 / 100 : ℝ) ^ 2) * μ0 + 12 * sqe :=
            add_le_add (add_le_add hμ2_term le_rfl) le_rfl

/-- **`Claim 3.5` `d_j`-Averaging Key Identity:**
Averaging `R(t, 1, 0)` over uniform `d_j ∈ (tB_j)` (with Bob's view `vB = t.swapAB.nonSpec` fixed)
yields a value `r(vB)` strictly independent of both `j` and `k_j`! -/
theorem avg_d_Rab10_eq_viewDist {h : ℕ} (hh : 1 ≤ h) (A : Finset (TribesInput (2 * h)))
    (vB : Fin (2 * (2 * h) + 1) → NonSpecPart (2 * h)) (j : Fin (2 * (2 * h) + 1)) (k : { u // u ∈ (vB j).tA }) :
    let r := 2 * h
    ((r : ℝ)⁻¹) * ∑ d : { u // u ∈ (vB j).tB }, Rab A (TribesCond.mk j vB k.1 d.1 k.2 d.2).swapAB true false =
      evProb (aliceViewDist fun i => (vB i).swap) (fun x => x ∈ A) := by
  intro r
  let vA := fun i => (vB i).swap
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  -- For fixed `d ∈ (vB j).tB = (vA j).tA`, `Rab A t.swapAB true false` is uniform over `ValidAliceView vA` with `x j d
  -- = false`!
  have hterm : ∀ d : { u // u ∈ (vB j).tB },
      Rab A (TribesCond.mk j vB k.1 d.1 k.2 d.2).swapAB true false =
      2 * evProb (aliceViewDist vA) (fun x => x ∈ A ∧ x j d.1 = false) := fun d => by
    let t0 : TribesCond r := ⟨j, vB, k.1, d.1, k.2, d.2⟩
    let tA0 := t0.swapAB
    have hM := condAlice_spec_marginals hh tA0
    have hrat := (tribes_choose_ratios hh).2.2
    have hch1_pos : (0 : ℝ) < (Nat.choose (r + 1) (h + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hcard_eq : ((Finset.univ.filter fun x' : TribesInput r => ValidAlice tA0 x').card : ℝ) * (tribesBeta r / 4) =
        ((Nat.choose r h ^ (2 * r + 1) : ℕ) : ℝ) / 2 := by
      have h1 := (tribes_choose_ratios hh).1
      have h1' : (Nat.choose (2 * h + 1) (h + 1) : ℝ) * (tribesBeta (2 * h) / 2) = (Nat.choose (2 * h) h : ℝ) := by
        rw [← h1, mul_div_cancel₀ _ (ne_of_gt hch1_pos)]
      dsimp only [r]; rw [card_validAlice, show 2 * h / 2 = h by omega]; push_cast
      have : ((Nat.choose (2 * h) h : ℝ) ^ (2 * (2 * h)) * (Nat.choose (2 * h + 1) (h + 1) : ℝ)) * (tribesBeta (2 *
          h) / 4) =
          ((Nat.choose (2 * h) h : ℝ) ^ (2 * (2 * h)) * ((Nat.choose (2 * h + 1) (h + 1) : ℝ) * (tribesBeta (2 *
              h) / 2))) / 2 := by ring
      rw [this, h1', ← pow_succ]
    have hiff : ∀ x : TribesInput r, (ValidAlice tA0 x ∧ x tA0.j (tA0.l tA0.j) = true ∧ x tA0.j tA0.k = false) ↔
        (ValidAliceView vA x ∧ x j d.1 = false) := fun x => by
      have htAj : tA0.j = j := rfl
      have htAl : ∀ i, tA0.l i = (vB i).l := fun _ => rfl
      have htAk : tA0.k = k.1 := rfl
      have htA_other : ∀ i, i ≠ j → tA0.tA i = (vA i).tA := fun i hi => by
        simp [tA0, t0, TribesCond.swapAB, TribesCond.tA, TribesCond.tB, vA, NonSpecPart.swap, hi]
      have htA_j : tA0.tA j = insert k.1 ((vA j).tA.erase d.1) := by
        simp [tA0, t0, TribesCond.swapAB, TribesCond.tA, TribesCond.tB, vA, NonSpecPart.swap]
      have hk_not : k.1 ∉ (vA j).tA := fun hm => Finset.disjoint_left.mp (vB j).disjoint_tA_tB k.2 hm
      have hdl : d.1 ≠ (vB j).l := fun heq => (vB j).l_notMem_tB (heq ▸ d.2)
      have hkl : k.1 ≠ (vB j).l := fun heq => (vB j).l_notMem (heq ▸ k.2)
      have hkd : k.1 ≠ d.1 := fun heq => Finset.disjoint_left.mp (vB j).disjoint_tA_tB k.2 (heq ▸ d.2)
      have hvl : (vA j).l = (vB j).l := rfl
      rw [htAj, htAl j, htAk]
      constructor
      · rintro ⟨⟨h1, hsub, hcard⟩, hl, hk0⟩
        rw [htAj] at hcard
        have hxd : x j d.1 = false := by
          by_contra hn; have ht : x j d.1 = true := by cases h' : x j d.1 <;> simp_all
          have hm := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ d.1, ht⟩)
          rw [htAj, htAl j, htA_j] at hm
          simp [hdl, hkd.symm] at hm
        refine ⟨fun i => ?_, hxd⟩
        by_cases hij : i = j
        · subst i; refine ⟨hl, ?_⟩
          have hset : (Finset.univ.filter fun u => (if u = (vA j).l then false else x j u) = true) =
              (Finset.univ.filter fun u => x j u = true).erase (vB j).l := by
            ext u; rw [hvl]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases hu : u = (vB j).l <;> simp [hu]
          unfold IsBlockRow; rw [hset]
          have hmem_l : (vB j).l ∈ Finset.univ.filter (fun u => x j u = true) := by simp [hl]
          refine ⟨fun u hu => ?_, by rw [Finset.card_erase_of_mem hmem_l, hcard]; omega⟩
          have hm := hsub (Finset.mem_of_mem_erase hu)
          rw [htAj, htAl j, htA_j] at hm
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact (Finset.ne_of_mem_erase hu rfl).elim
          · rcases Finset.mem_insert.mp hm' with rfl | hm''
            · have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2; rw [hk0] at this; cases this
            · exact Finset.mem_of_mem_erase hm''
        · have hi := h1 i hij; rw [htAl i, htA_other i hij] at hi; exact hi
      · rintro ⟨hv, hxd⟩
        have hxk : x j k.1 = false := by
          by_contra hn; have ht : x j k.1 = true := by cases h' : x j k.1 <;> simp_all
          exact hk_not ((hv j).2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ k.1, by rw [hvl]; simp [hkl, ht]⟩))
        refine ⟨⟨fun i hi => by rw [htAl i, htA_other i hi]; exact hv i, ?_⟩, (hv j).1, hxk⟩
        obtain ⟨hl, hsub, hcard⟩ := hv j
        have hset : (Finset.univ.filter fun u => x j u = true) =
            insert (vB j).l (Finset.univ.filter fun u => (if u = (vA j).l then false else x j u) = true) := by
          ext u; rw [hvl]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hu : u = (vB j).l
          · subst u; simp only [true_or, iff_true]; rw [← hvl]; exact hl
          · simp [hu]
        unfold IsBlockRow; rw [htAj, htAl j, htA_j, hset]
        have hnot_l : (vB j).l ∉ Finset.univ.filter (fun u => (if u = (vA j).l then false else x j u) = true) := by
          rw [hvl]; simp
        refine ⟨fun u hu => ?_, by rw [Finset.card_insert_of_notMem hnot_l, hcard]⟩
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_insert_self _ _
        · have hua := hsub hu'
          have hne : u ≠ d.1 := fun heq => by
            subst u; have := (Finset.mem_filter.mp hu').2; rw [hvl] at this; simp [hdl, hxd] at this
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hua⟩))
    unfold Rab; rw [hM.2.2.1]; simp_rw [evProb_eq_probEvent]; unfold probEvent condAlice aliceViewDist; dsimp only
    rw [Finset.sum_div, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hA : x ∈ A
    · by_cases hv : ValidAliceView vA x ∧ x j d.1 = false
      · have hvl := (hiff x).mpr hv
        rw [ite_of_true ⟨hA, hvl.2.1, hvl.2.2⟩, ite_of_true hvl.1, ite_of_true ⟨hA, hv.2⟩, ite_of_true hv.1]
        have hce := hcard_eq; dsimp only [r] at hce ⊢
        rw [div_eq_mul_inv, ← mul_inv, hce, show 2 * h / 2 = h by omega, div_eq_mul_inv, mul_inv, inv_inv]; ring
      · have hnvl : ¬ (ValidAlice tA0 x ∧ x tA0.j (tA0.l tA0.j) = true ∧ x tA0.j tA0.k = false) := fun h' =>
            hv ((hiff x).mp h')
        have hL : (if x ∈ A ∧ x tA0.j (tA0.l tA0.j) = true ∧ x tA0.j tA0.k = false then
            if ValidAlice tA0 x then ((Finset.univ.filter fun x' => ValidAlice tA0 x').card : ℝ)⁻¹ else 0 else 0) =
              0 := by
          by_cases h1 : x ∈ A ∧ x tA0.j (tA0.l tA0.j) = true ∧ x tA0.j tA0.k = false
          · rw [ite_of_true h1, ite_of_false fun ha => hnvl ⟨ha, h1.2⟩]
          · rw [ite_of_false h1]
        have hR : (if x ∈ A ∧ x j d.1 = false then
            if ValidAliceView vA x then ((Nat.choose (2 * h) (2 * h / 2) ^ (2 * (2 * h) +
              1) : ℕ) : ℝ)⁻¹ else 0 else 0) = 0 := by
          by_cases h2 : x ∈ A ∧ x j d.1 = false
          · rw [ite_of_true h2, ite_of_false fun ha => hv ⟨ha, h2.2⟩]
          · rw [ite_of_false h2]
        rw [hL, hR, zero_div, mul_zero]
    · rw [ite_of_false fun h' => hA h'.1, ite_of_false fun h' => hA h'.1, zero_div, mul_zero]
  simp_rw [hterm, evProb_eq_probEvent]; unfold probEvent
  simp_rw [← Finset.mul_sum]; rw [← mul_assoc, Finset.sum_comm]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hv : ValidAliceView vA x
  · by_cases hA : x ∈ A
    · have hcnt : (Finset.univ.filter fun d : { u // u ∈ (vB j).tB } => x j d.1 = false).card = h := by
        obtain ⟨hl, hsub, hcard⟩ := hv j
        have h1 : (Finset.univ.filter fun d : { u // u ∈ (vB j).tB } => x j d.1 = true).card = h := by
          have hbij : (Finset.univ.filter fun d : { u // u ∈ (vB j).tB } => x j d.1 = true).card =
              (Finset.univ.filter fun u => (if u = (vA j).l then false else x j u) = true).card :=
            Finset.card_bij (fun d _ => d.1)
              (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hne : d.1 ≠ (vB j).l := fun heq => (vB j).l_notMem_tB (heq ▸ d.2)
                simp [vA, NonSpecPart.swap, hne, (Finset.mem_filter.mp hd).2]⟩)
              (fun _ _ _ _ heq => Subtype.ext heq)
              (fun u hu => ⟨⟨u, hsub hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hne : u ≠ (vB j).l := fun heq => (vB j).l_notMem_tB (heq ▸ hsub hu)
                simpa [vA, NonSpecPart.swap, hne] using (Finset.mem_filter.mp hu).2⟩, rfl⟩)
          rw [hbij, hcard]; omega
        have htot : (Finset.univ.filter fun d : { u // u ∈ (vB j).tB } => x j d.1 = false).card +
            (Finset.univ.filter fun d : { u // u ∈ (vB j).tB } => x j d.1 = true).card = r := by
          have hd : Disjoint (Finset.univ.filter fun d : { u // u ∈ (vB j).tB } => x j d.1 = false)
              (Finset.univ.filter fun d : { u // u ∈ (vB j).tB } => x j d.1 = true) :=
            Finset.disjoint_filter.mpr fun _ _ hf ht => by rw [hf] at ht; cases ht
          have hu : (Finset.univ.filter fun d : { u // u ∈ (vB j).tB } => x j d.1 = false) ∪
              (Finset.univ.filter fun d : { u // u ∈ (vB j).tB } => x j d.1 = true) = Finset.univ := by
            ext d; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            cases x j d.1 <;> simp
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_coe, (vB j).card_tB]
        omega
      have hsum_d : (∑ d : { u // u ∈ (vB j).tB }, if x ∈ A ∧ x j d.1 = false then (aliceViewDist vA).p x else 0) =
          (h : ℝ) * (aliceViewDist vA).p x := by
        have h1 : (∑ d : { u // u ∈ (vB j).tB }, if x ∈ A ∧ x j d.1 = false then (aliceViewDist vA).p x else 0) =
            ∑ d : { u // u ∈ (vB j).tB }, if x j d.1 = false then (aliceViewDist vA).p x else 0 :=
          Finset.sum_congr rfl fun d _ => ite_congr_iff (and_iff_right hA) rfl rfl
        rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
      rw [hsum_d, ite_of_true hA]
      have hr2h : (r : ℝ) = 2 * (h : ℝ) := by dsimp only [r]; push_cast; ring
      rw [hr2h]; field_simp [show (h : ℝ) ≠ 0 by positivity]; ring
    · rw [Finset.sum_eq_zero fun d _ => ite_of_false fun h' => hA h'.1, mul_zero, ite_of_false hA]
  · have hp0 : (aliceViewDist vA).p x = 0 := by unfold aliceViewDist; dsimp only; exact ite_of_false hv
    dsimp only [vA] at hp0 ⊢
    simp only [hp0, ite_self, Finset.sum_const_zero, mul_zero]

/-- **`HJ14` Claim 3.5 (with `d_j`-Averaging Repair & Tight `+ 4 · 2^{-δ n}` Tail):**
`E_{t}[μ(U₁ ∩ W | T = t) · BAD(t)] ≤ (1 / 100) μ(U₁ ∩ W) + 4 · 2^{-δ n}`. -/
theorem hj14_claim3_5_bad_expect {h : ℕ} (hr : 2 ^ 36 ≤ 2 * h)
    (W : Rect (TribesInput (2 * h)) (TribesInput (2 * h))) :
    let r := 2 * h
    let hr1 : 1 ≤ r := by omega
    ((Fintype.card (TribesCond r) : ℝ)⁻¹) * ∑ t : TribesCond r,
        (if BadT hr1 W t then evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) else 0) ≤
      (1 / 100 : ℝ) * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) +
      4 * (2 : ℝ) ^ (-(hj14Delta * ((2 * r + 1) ^ 2 : ℝ))) := by
  intro r hr1
  have hh : 1 ≤ h := by omega
  have : Nonempty (TribesCond r) := tribesCond_nonempty hr1
  set N : ℝ := (Fintype.card (TribesCond r) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set e : ℝ := (2 : ℝ) ^ (-(hj14Delta * ((2 * r + 1) ^ 2 : ℝ)))
  have hβ_b := tribesBeta_bounds (by omega : 2 ≤ r)
  have hβ2_b : 1 < tribesBeta r ^ 2 ∧ tribesBeta r ^ 2 ≤ 16 / 9 := ⟨by nlinarith [hβ_b.1],
      by nlinarith [hβ_b.1, hβ_b.2]⟩
  -- Key expectation bound for `R(t,1,0) * C(t,1) * BadB(t)` via `vB` fiber decomposition + `avg_d_Rab10_eq_viewDist` +
  -- `Claim 3.3`!
  have hRC_badB : ∀ (A' B' : Finset (TribesInput r)),
      N⁻¹ * ∑ t : TribesCond r, (if BadB B' t then Rab A' t true false * C1 B' t else 0) ≤
      (1 / 6400 : ℝ) * (N⁻¹ * ∑ t : TribesCond r, Rab A' t true false * C1 B' t) := fun A' B' => by
    -- Re-index `t : TribesCond r` via `t.swapAB` so `t.swapAB.nonSpec = vB`!
    let eAB : TribesCond r ≃ TribesCond r := ⟨TribesCond.swapAB, TribesCond.swapAB, TribesCond.swapAB_swapAB,
        TribesCond.swapAB_swapAB⟩
    rw [← Equiv.sum_comp eAB (fun t => if BadB B' t then Rab A' t true false * C1 B' t else 0),
        ← Equiv.sum_comp eAB (fun t => Rab A' t true false * C1 B' t)]
    -- Partition both sums by `vB := t.nonSpec`!
    let m := 2 * r + 1
    let Fiber := fun vB : Fin m → NonSpecPart r => Σ j : Fin m, { u // u ∈ (vB j).tA } × { u // u ∈ (vB j).tB }
    let eAll : (Σ vB : Fin m → NonSpecPart r, Fiber vB) ≃ TribesCond r :=
      ⟨fun ⟨vB, j, ⟨k, hk⟩, ⟨d, hd⟩⟩ => ⟨j, vB, k, d, hk, hd⟩,
       fun t => ⟨t.nonSpec, t.j, ⟨t.k, t.hk⟩, ⟨t.d, t.hd⟩⟩,
       fun ⟨_, _, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl, fun ⟨_, _, _, _, _, _⟩ => rfl⟩
    rw [← Equiv.sum_comp eAll, ← Equiv.sum_comp eAll, Fintype.sum_sigma, Fintype.sum_sigma,
      ← mul_assoc (1 / 6400 : ℝ), mul_comm (1 / 6400 : ℝ) (N⁻¹), mul_assoc (N⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun vB _ => ?_
    set cB : ℝ := evProb (aliceViewDist vB) (fun y => y ∈ B')
    set rA : ℝ := evProb (aliceViewDist fun i => (vB i).swap) (fun x => x ∈ A')
    have hcB_nn : 0 ≤ cB := evProb_nonneg _ _; have hrA_nn : 0 ≤ rA := evProb_nonneg _ _
    have hC1_eq : ∀ f : Fiber vB, C1 B' (eAB (eAll ⟨vB, f⟩)) = cB := fun ⟨j, k, d⟩ => by
      dsimp only [C1, eAB, eAll, Equiv.coe_fn_mk]; rw [TribesCond.swapAB_swapAB]; exact (R1_Rab_eq_viewDist hh B' _).1
    have hBadB_eq : ∀ f : Fiber vB, BadB B' (eAB (eAll ⟨vB, f⟩)) ↔ BadA B' (eAll ⟨vB, f⟩) := fun f => by
      dsimp only [BadB, eAB, Equiv.coe_fn_mk]; rw [TribesCond.swapAB_swapAB]
    have hBad_indep : ∀ (j : Fin m) (k : { u // u ∈ (vB j).tA }) (d₁ d₂ : { u // u ∈ (vB j).tB }),
        BadA B' ⟨j, vB, k.1, d₁.1, k.2, d₁.2⟩ ↔ BadA B' ⟨j, vB, k.1, d₂.1, k.2, d₂.2⟩ := fun j k d₁ d₂ => by
      unfold BadA; rw [(R1_Rab_eq_viewDist hh B' _).1, (R1_Rab_eq_viewDist hh B' _).1,
        (R1_Rab_eq_viewDist hh B' _).2 true, (R1_Rab_eq_viewDist hh B' _).2 true,
        (R1_Rab_eq_viewDist hh B' _).2 false, (R1_Rab_eq_viewDist hh B' _).2 false]
    have hsum_d : ∀ (j : Fin m) (k : { u // u ∈ (vB j).tA }),
        (∑ d : { u // u ∈ (vB j).tB }, Rab A' (eAB (eAll ⟨vB, j, k, d⟩)) true false) = (r : ℝ) * rA := fun j k => by
      have havg := avg_d_Rab10_eq_viewDist hh A' vB j k
      have hr_ne : (r : ℝ) ≠ 0 := by positivity
      calc (∑ d : { u // u ∈ (vB j).tB }, Rab A' (eAB (eAll ⟨vB, j, k, d⟩)) true false)
          = (r : ℝ) * ((r : ℝ)⁻¹ * ∑ d : { u // u ∈ (vB j).tB },
              Rab A' (TribesCond.mk j vB k.1 d.1 k.2 d.2).swapAB true false) := by
            dsimp only [eAB, eAll, Equiv.coe_fn_mk]; field_simp [hr_ne]
        _ = (r : ℝ) * rA := by rw [havg]
    -- Rewrite LHS fiber sum as `cB * rA * #(bad t in fiber vB)` and RHS fiber sum as `cB * rA * #(t in fiber vB)`!
    have hL_eq : (∑ f : Fiber vB, if BadB B' (eAB (eAll ⟨vB, f⟩)) then
          Rab A' (eAB (eAll ⟨vB, f⟩)) true false * C1 B' (eAB (eAll ⟨vB, f⟩)) else 0) =
        cB * rA * ((Finset.univ.filter fun t : TribesCond r => t.nonSpec = vB ∧ BadA B' t).card : ℝ) := by
      -- Group by `(j, k)` and sum over `d`!
      have hcard_eq : ((Finset.univ.filter fun t : TribesCond r => t.nonSpec = vB ∧ BadA B' t).card : ℝ) =
          ∑ j : Fin m, ∑ k : { u // u ∈ (vB j).tA }, ∑ d : { u // u ∈ (vB j).tB },
            if BadA B' ⟨j, vB, k.1, d.1, k.2, d.2⟩ then (1 : ℝ) else 0 := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        rw [← Equiv.sum_comp eAll, Fintype.sum_sigma]
        refine (Finset.sum_eq_single_of_mem vB (Finset.mem_univ vB) fun vB' _ hne =>
          Finset.sum_eq_zero fun ⟨j, ⟨k, hk⟩, ⟨d, hd⟩⟩ _ => by simp [eAll, hne]).trans ?_
        rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ => ?_
        exact Finset.sum_congr rfl fun d _ => by
          dsimp only [eAll, Equiv.coe_fn_mk]; exact ite_congr_iff (and_iff_right rfl) Nat.cast_one rfl
      rw [hcard_eq, Finset.mul_sum, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      obtain ⟨d0, hd0⟩ := Finset.card_pos.mp (by rw [(vB j).card_tB]; omega)
      by_cases hbad : BadA B' ⟨j, vB, k.1, d0, k.2, hd0⟩
      · have hall : ∀ d : { u // u ∈ (vB j).tB }, BadA B' ⟨j, vB, k.1, d.1, k.2, d.2⟩ :=
          fun d => (hBad_indep j k ⟨d0, hd0⟩ d).mp hbad
        have h1 : (∑ d : { u // u ∈ (vB j).tB }, if BadB B' (eAB (eAll ⟨vB, j, k, d⟩)) then
              Rab A' (eAB (eAll ⟨vB, j, k, d⟩)) true false * C1 B' (eAB (eAll ⟨vB, j, k, d⟩)) else 0) =
            (∑ d : { u // u ∈ (vB j).tB }, Rab A' (eAB (eAll ⟨vB, j, k, d⟩)) true false) * cB := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => ?_
          rw [hC1_eq, ite_of_true ((hBadB_eq ⟨j, k, d⟩).mpr (hall d))]
        have h2 : (∑ d : { u // u ∈ (vB j).tB }, if BadA B' ⟨j, vB, k.1, d.1, k.2, d.2⟩ then (1 : ℝ) else 0) =
            (r : ℝ) := by
          simp [hall, (vB j).card_tB]
        rw [h1, h2, hsum_d j k]; ring
      · have hnone : ∀ d : { u // u ∈ (vB j).tB }, ¬ BadA B' ⟨j, vB, k.1, d.1, k.2, d.2⟩ :=
          fun d hd => hbad ((hBad_indep j k ⟨d0, hd0⟩ d).mpr hd)
        have h1 : (∑ d : { u // u ∈ (vB j).tB }, if BadB B' (eAB (eAll ⟨vB, j, k, d⟩)) then
              Rab A' (eAB (eAll ⟨vB, j, k, d⟩)) true false * C1 B' (eAB (eAll ⟨vB, j, k, d⟩)) else 0) = 0 :=
          Finset.sum_eq_zero fun d _ => ite_of_false fun h' => hnone d ((hBadB_eq ⟨j, k, d⟩).mp h')
        have h2 : (∑ d : { u // u ∈ (vB j).tB }, if BadA B' ⟨j, vB, k.1, d.1, k.2, d.2⟩ then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun d _ => ite_of_false (hnone d)
        rw [h1, h2, mul_zero]
    have hR_eq : (∑ f : Fiber vB, Rab A' (eAB (eAll ⟨vB, f⟩)) true false * C1 B' (eAB (eAll ⟨vB, f⟩))) =
        cB * rA * ((Finset.univ.filter fun t : TribesCond r => t.nonSpec = vB).card : ℝ) := by
      have hcard_eq : ((Finset.univ.filter fun t : TribesCond r => t.nonSpec = vB).card : ℝ) =
          ∑ j : Fin m, ∑ k : { u // u ∈ (vB j).tA }, (r : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]; simp only [Nat.cast_one]
        rw [Finset.sum_filter, ← Equiv.sum_comp eAll, Fintype.sum_sigma]
        refine (Finset.sum_eq_single_of_mem vB (Finset.mem_univ vB) fun vB' _ hne =>
          Finset.sum_eq_zero fun ⟨j, ⟨k, hk⟩, ⟨d, hd⟩⟩ _ => by simp [eAll, hne]).trans ?_
        rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : (∑ d : { u // u ∈ (vB j).tB }, if (eAll ⟨vB, j, k, d⟩).nonSpec = vB then (1 : ℝ) else 0) =
            ∑ _d : { u // u ∈ (vB j).tB }, (1 : ℝ) :=
          Finset.sum_congr rfl fun d _ => by dsimp only [eAll, Equiv.coe_fn_mk]; exact ite_of_true rfl
        rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, (vB j).card_tB, nsmul_eq_mul, mul_one]
      rw [hcard_eq, Finset.mul_sum, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (∑ d : { u // u ∈ (vB j).tB }, Rab A' (eAB (eAll ⟨vB, j, k, d⟩)) true false * C1 B' (eAB (eAll ⟨vB, j,
          k, d⟩))) =
          (∑ d : { u // u ∈ (vB j).tB }, Rab A' (eAB (eAll ⟨vB, j, k, d⟩)) true false) * cB := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ => by rw [hC1_eq]
      rw [h1, hsum_d j k]; ring
    rw [hL_eq, hR_eq, ← mul_assoc (1 / 6400 : ℝ), mul_comm (1 / 6400 : ℝ) (cB * rA), mul_assoc (cB * rA)]
    exact mul_le_mul_of_nonneg_left (hj14_claim3_3_badA_fiber hr B' vB).le (mul_nonneg hcB_nn hrA_nn)
  -- Symmetric bound for `R(t,1) * C(t,1,0) * BadA(t)` via `swapAB`!
  have hRC_badA : N⁻¹ * ∑ t : TribesCond r, (if BadA W.1 t then R1 W.1 t * Cab W.2 t true false else 0) ≤
      (1 / 6400 : ℝ) * (N⁻¹ * ∑ t : TribesCond r, R1 W.1 t * Cab W.2 t true false) := by
    let eAB : TribesCond r ≃ TribesCond r := ⟨TribesCond.swapAB, TribesCond.swapAB, TribesCond.swapAB_swapAB,
        TribesCond.swapAB_swapAB⟩
    have h1 := hRC_badB W.2 W.1
    rw [← Equiv.sum_comp eAB (fun t => if BadA W.1 t then R1 W.1 t * Cab W.2 t true false else 0),
        ← Equiv.sum_comp eAB (fun t => R1 W.1 t * Cab W.2 t true false)]
    have hpt1 : ∀ t : TribesCond r, (if BadA W.1 (eAB t) then R1 W.1 (eAB t) * Cab W.2 (eAB t) true false else 0) =
        if BadB W.1 t then Rab W.2 t true false * C1 W.1 t else 0 := fun t => by
      dsimp only [eAB, Equiv.coe_fn_mk, BadB, C1, Cab]
      exact ite_congr_iff Iff.rfl (by rw [TribesCond.swapAB_swapAB, mul_comm]) rfl
    have hpt2 : ∀ t : TribesCond r, R1 W.1 (eAB t) * Cab W.2 (eAB t) true false = Rab W.2 t true false * C1 W.1 t :=
        fun t => by
      dsimp only [eAB, Equiv.coe_fn_mk, C1, Cab]; rw [TribesCond.swapAB_swapAB, mul_comm]
    simp_rw [hpt1, hpt2]; exact h1
  -- Pointwise domination: `(β² / 8) * R(t,1,0) * C(t,1) ≤ ρ_l(t)` and `(β² / 8) * R(t,1) * C(t,1,0) ≤ ρ_l(t)`!
  have hC1_def : ∀ (t0 : TribesCond r),
      C1 W.2 t0 = evProb (condBob t0) (fun y => y ∈ W.2 ∧ y t0.j (t0.l t0.j) = true) /
        evProb (condBob t0) (fun y => y t0.j (t0.l t0.j) = true) := fun _ => rfl
  have hCab_def : ∀ (t0 : TribesCond r) (a b : Bool),
      Cab W.2 t0 a b = evProb (condBob t0) (fun y => y ∈ W.2 ∧ y t0.j (t0.l t0.j) = a ∧ y t0.j t0.k = b) /
        evProb (condBob t0) (fun y => y t0.j (t0.l t0.j) = a ∧ y t0.j t0.k = b) := fun _ _ _ => rfl
  have hpos_of : ∀ (t : TribesCond r) xy, 0 < (condDist t).p xy → 0 < (tribesDist hr1).p xy := fun t xy hp =>
    mul_pos (by positivity) (lt_of_lt_of_le hp (Finset.single_le_sum (fun t' _ =>
        (condDist t').nonneg xy) (Finset.mem_univ t)))
  have hvalid_of : ∀ (t : TribesCond r) xy, 0 < (condDist t).p xy → ValidAlice t xy.1 ∧ ValidBob t xy.2 :=
    fun t xy hp => condDist_ne_zero_valid t (ne_of_gt hp)
  have hdomA : ∀ t : TribesCond r, (tribesBeta r ^ 2 / 8) * Rab W.1 t true false * C1 W.2 t ≤ rhoL hr1 W t :=
      fun t => by
    have hMA := condAlice_spec_marginals hh t; have hMB := condBob_spec_marginals hh t
    have hprod : evProb (condDist t) (fun xy => (xy.1 ∈ W.1 ∧ xy.1 t.j (t.l t.j) = true ∧ xy.1 t.j t.k = false) ∧
        (xy.2 ∈ W.2 ∧ xy.2 t.j (t.l t.j) = true)) = (tribesBeta r ^ 2 / 8) * Rab W.1 t true false * C1 W.2 t := by
      rw [evProb_condDist_prod t (fun x => x ∈ W.1 ∧ x t.j (t.l t.j) = true ∧ x t.j t.k = false)
        (fun y => y ∈ W.2 ∧ y t.j (t.l t.j) = true), hC1_def]
      unfold Rab; rw [hMA.2.2.1, hMB.1]
      dsimp only [r]; field_simp [show tribesBeta (2 * h) ≠ 0 by linarith [hβ_b.1]]; ring
    rw [← hprod]; unfold rhoL; simp_rw [evProb_eq_probEvent]; unfold probEvent
    refine Finset.sum_le_sum fun xy _ => ?_
    rcases ((condDist t).nonneg xy).eq_or_lt with h0 | hp
    · simp [← h0]
    · split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2; obtain ⟨hx, hy⟩ := hvalid_of t xy hp; have hc := interCount_of_valid t hx hy
        exact ⟨h1.1.2.1, h1.2.2, ⟨h1.1.1, h1.2.1⟩, hpos_of t xy hp, by simp [hc, h1.1.2.1, h1.1.2.2, h1.2.2, r]⟩
      · exact hp.le
      · exact le_rfl
  have hdomB : ∀ t : TribesCond r, (tribesBeta r ^ 2 / 8) * R1 W.1 t * Cab W.2 t true false ≤ rhoL hr1 W t :=
      fun t => by
    have hMA := condAlice_spec_marginals hh t; have hMB := condBob_spec_marginals hh t
    have hprod : evProb (condDist t) (fun xy => (xy.1 ∈ W.1 ∧ xy.1 t.j (t.l t.j) = true) ∧
        (xy.2 ∈ W.2 ∧ xy.2 t.j (t.l t.j) = true ∧ xy.2 t.j t.k = false)) =
        (tribesBeta r ^ 2 / 8) * R1 W.1 t * Cab W.2 t true false := by
      rw [evProb_condDist_prod t (fun x => x ∈ W.1 ∧ x t.j (t.l t.j) = true)
        (fun y => y ∈ W.2 ∧ y t.j (t.l t.j) = true ∧ y t.j t.k = false), hCab_def]
      unfold R1; rw [hMA.1, hMB.2.2.1]
      dsimp only [r]; field_simp [show tribesBeta (2 * h) ≠ 0 by linarith [hβ_b.1]]; ring
    rw [← hprod]; unfold rhoL; simp_rw [evProb_eq_probEvent]; unfold probEvent
    refine Finset.sum_le_sum fun xy _ => ?_
    rcases ((condDist t).nonneg xy).eq_or_lt with h0 | hp
    · simp [← h0]
    · split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2; obtain ⟨hx, hy⟩ := hvalid_of t xy hp; have hc := interCount_of_valid t hx hy
        exact ⟨h1.1.2, h1.2.2.1, ⟨h1.1.1, h1.2.1⟩, hpos_of t xy hp, by simp [hc, h1.1.2, h1.2.2.1, h1.2.2.2, r]⟩
      · exact hp.le
      · exact le_rfl
  -- Equation `(3.9)` with tight `+ (1/2) e` tail (`β² / 4 ≤ 4/9 < 1/2`, `β² / (4 * 0.99) ≤ 400/891 < 1/2`)!
  have heq39 : ∀ t : TribesCond r, (if BadA W.1 t ∨ BadB W.2 t then rhoL hr1 W t else 0) ≤
      (1 / 2 : ℝ) * ((if BadB W.2 t then Rab W.1 t true false * C1 W.2 t else 0) +
        (if BadA W.1 t then R1 W.1 t * Cab W.2 t true false else 0)) + (1 / 2 : ℝ) * e := fun t => by
    have hMA := condAlice_spec_marginals hh t; have hMB := condBob_spec_marginals hh t
    have hRB := R1_Rab_basic hh W.1 t; have hCB := R1_Rab_basic hh W.2 t.swapAB
    have hρL_le : rhoL hr1 W t ≤ (tribesBeta r ^ 2 / 4) * R1 W.1 t * C1 W.2 t := by
      calc rhoL hr1 W t
          ≤ evProb (condDist t) (fun xy => (xy.1 ∈ W.1 ∧ xy.1 t.j (t.l t.j) = true) ∧
              (xy.2 ∈ W.2 ∧ xy.2 t.j (t.l t.j) = true)) := evProb_mono _ fun _ h => ⟨⟨h.2.2.1.1, h.1⟩, ⟨h.2.2.1.2,
                h.2.1⟩⟩
        _ = (tribesBeta r ^ 2 / 4) * R1 W.1 t * C1 W.2 t := by
            rw [evProb_condDist_prod t (fun x => x ∈ W.1 ∧ x t.j (t.l t.j) = true)
              (fun y => y ∈ W.2 ∧ y t.j (t.l t.j) = true), hC1_def]
            unfold R1; rw [hMA.1, hMB.1]
            dsimp only [r]; field_simp [show tribesBeta (2 * h) ≠ 0 by linarith [hβ_b.1]]; ring
    have hρL_split : rhoL hr1 W t ≤ (tribesBeta r ^ 2 / 8) * (Rab W.1 t true false * C1 W.2 t + R1 W.1 t *
        Cab W.2 t true false) := by
      have h1 : rhoL hr1 W t ≤ evProb (condDist t) (fun xy => (xy.1 ∈ W.1 ∧ xy.1 t.j (t.l t.j) = true ∧ xy.1 t.j t.k =
          false) ∧
            (xy.2 ∈ W.2 ∧ xy.2 t.j (t.l t.j) = true)) +
          evProb (condDist t) (fun xy => (xy.1 ∈ W.1 ∧ xy.1 t.j (t.l t.j) = true) ∧
            (xy.2 ∈ W.2 ∧ xy.2 t.j (t.l t.j) = true ∧ xy.2 t.j t.k = false)) := by
        unfold rhoL; simp_rw [evProb_eq_probEvent]; unfold probEvent; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun xy _ => ?_
        rcases ((condDist t).nonneg xy).eq_or_lt with h0 | hp
        · simp [← h0]
        · obtain ⟨hx, hy⟩ := hvalid_of t xy hp; have hc := interCount_of_valid t hx hy
          by_cases hρ : xy.1 t.j (t.l t.j) = true ∧ xy.2 t.j (t.l t.j) = true ∧ rectMem W xy ∧ TribesLayer hr1 1 xy
          · have hnot11 : xy.1 t.j t.k = false ∨ xy.2 t.j t.k = false := by
              have hcnt := hρ.2.2.2.2; rw [hc, hρ.1, hρ.2.1] at hcnt
              cases h1' : xy.1 t.j t.k <;> cases h2' : xy.2 t.j t.k <;> simp [h1', h2'] at hcnt ⊢
            rcases hnot11 with hk1 | hk2
            · have hL1 : (xy.1 ∈ W.1 ∧ xy.1 t.j (t.l t.j) = true ∧ xy.1 t.j t.k = false) ∧
                  (xy.2 ∈ W.2 ∧ xy.2 t.j (t.l t.j) = true) := ⟨⟨hρ.2.2.1.1, hρ.1, hk1⟩, hρ.2.2.1.2, hρ.2.1⟩
              rw [ite_of_true hρ, ite_of_true hL1]; split_ifs <;> linarith
            · have hL2 : (xy.1 ∈ W.1 ∧ xy.1 t.j (t.l t.j) = true) ∧
                  (xy.2 ∈ W.2 ∧ xy.2 t.j (t.l t.j) = true ∧ xy.2 t.j t.k = false) :=
                ⟨⟨hρ.2.2.1.1, hρ.1⟩, hρ.2.2.1.2, hρ.2.1, hk2⟩
              rw [ite_of_true hρ, ite_of_true hL2]; split_ifs <;> linarith
          · rw [ite_of_false hρ]; split_ifs <;> linarith
      rw [evProb_condDist_prod t (fun x => x ∈ W.1 ∧ x t.j (t.l t.j) = true ∧ x t.j t.k = false)
            (fun y => y ∈ W.2 ∧ y t.j (t.l t.j) = true),
          evProb_condDist_prod t (fun x => x ∈ W.1 ∧ x t.j (t.l t.j) = true)
            (fun y => y ∈ W.2 ∧ y t.j (t.l t.j) = true ∧ y t.j t.k = false)] at h1
      have hAeq : evProb (condAlice t) (fun x => x ∈ W.1 ∧ x t.j (t.l t.j) = true ∧ x t.j t.k = false) *
          evProb (condBob t) (fun y => y ∈ W.2 ∧ y t.j (t.l t.j) = true) =
          (tribesBeta r ^ 2 / 8) * Rab W.1 t true false * C1 W.2 t := by
        rw [hC1_def]; unfold Rab; rw [hMA.2.2.1, hMB.1]
        dsimp only [r]; field_simp [show tribesBeta (2 * h) ≠ 0 by linarith [hβ_b.1]]; ring
      have hBeq : evProb (condAlice t) (fun x => x ∈ W.1 ∧ x t.j (t.l t.j) = true) *
          evProb (condBob t) (fun y => y ∈ W.2 ∧ y t.j (t.l t.j) = true ∧ y t.j t.k = false) =
          (tribesBeta r ^ 2 / 8) * R1 W.1 t * Cab W.2 t true false := by
        rw [hCab_def]; unfold R1; rw [hMA.1, hMB.2.2.1]
        dsimp only [r]; field_simp [show tribesBeta (2 * h) ≠ 0 by linarith [hβ_b.1]]; ring
      linarith
    have hnn1 : 0 ≤ Rab W.1 t true false * C1 W.2 t := mul_nonneg (hRB.2.1 true false).1 hCB.1.1
    have hnn2 : 0 ≤ R1 W.1 t * Cab W.2 t true false := mul_nonneg hRB.1.1 (hCB.2.1 true false).1
    have he_nn : 0 ≤ e := by positivity
    have hc1 : tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by norm_num)]; linarith [hβ2_b.2]
    have hc1_nn : 0 ≤ tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ)) := by positivity
    by_cases hA : BadA W.1 t <;> by_cases hB : BadB W.2 t
    · simp only [hA, hB, or_self, ↓reduceIte]
      have h29 : tribesBeta r ^ 2 / 8 ≤ 1 / 2 := by linarith [hβ2_b.2]
      exact hρL_split.trans (mul_le_mul_of_nonneg_right h29 (by linarith) |>.trans (by linarith))
    · simp only [hA, hB, or_false, ↓reduceIte, zero_add]
      unfold BadB BadA at hB; push Not at hB
      have hC_le : C1 W.2 t ≤ (Cab W.2 t true false + e) / (99 / 100 : ℝ) := by
        have hmin := min_le_right (Rab W.2 t.swapAB true true) (Rab W.2 t.swapAB true false)
        have he_def : (2 : ℝ) ^ (-(hj14Delta * (2 * ((2 * h : ℕ) : ℝ) + 1) ^ 2)) = e := rfl
        rw [he_def] at hB; unfold C1 Cab; linarith
      have h1 : (tribesBeta r ^ 2 / 4) * R1 W.1 t * C1 W.2 t ≤
          (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ))) * (R1 W.1 t * Cab W.2 t true false) +
          (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ))) * R1 W.1 t * e := by
        have hmul := mul_le_mul_of_nonneg_left hC_le (mul_nonneg (by positivity : 0 ≤ tribesBeta r ^ 2 / 4) hRB.1.1)
        linarith [show (tribesBeta r ^ 2 / 4 * R1 W.1 t) * ((Cab W.2 t true false + e) / (99 / 100 : ℝ)) =
          (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ))) * (R1 W.1 t * Cab W.2 t true false) +
          (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ))) * R1 W.1 t * e by ring]
      have ht1 := mul_le_mul_of_nonneg_right hc1 hnn2
      have ht2 : (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ))) * R1 W.1 t * e ≤ (1 / 2) * e := by
        have : (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ))) * R1 W.1 t ≤ 1 / 2 :=
          (mul_le_of_le_one_right hc1_nn hRB.1.2).trans hc1
        exact mul_le_mul_of_nonneg_right this he_nn
      linarith
    · simp only [hA, hB, false_or, ↓reduceIte, add_zero]
      unfold BadA at hA; push Not at hA
      have hR_le : R1 W.1 t ≤ (Rab W.1 t true false + e) / (99 / 100 : ℝ) := by
        have hmin := min_le_right (Rab W.1 t true true) (Rab W.1 t true false)
        have he_def : (2 : ℝ) ^ (-(hj14Delta * (2 * ((2 * h : ℕ) : ℝ) + 1) ^ 2)) = e := rfl
        rw [he_def] at hA; linarith
      have h1 : (tribesBeta r ^ 2 / 4) * R1 W.1 t * C1 W.2 t ≤
          (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ))) * (Rab W.1 t true false * C1 W.2 t) +
          (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ))) * C1 W.2 t * e := by
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hR_le (by positivity : 0 ≤ tribesBeta r ^ 2 / 4))
          (show 0 ≤ C1 W.2 t from hCB.1.1)
        have hid : ((tribesBeta r ^ 2 / 4) * ((Rab W.1 t true false + e) / (99 / 100 : ℝ))) * C1 W.2 t =
            (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ))) * (Rab W.1 t true false * C1 W.2 t) +
            (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ))) * C1 W.2 t * e := by ring
        rw [hid] at hmul; exact hmul
      have ht1 := mul_le_mul_of_nonneg_right hc1 hnn1
      have ht2 : (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ))) * C1 W.2 t * e ≤ (1 / 2) * e := by
        have : (tribesBeta r ^ 2 / (4 * (99 / 100 : ℝ))) * C1 W.2 t ≤ 1 / 2 :=
          (mul_le_of_le_one_right hc1_nn hCB.1.2).trans hc1
        exact mul_le_mul_of_nonneg_right this he_nn
      linarith
    · simp only [hA, hB, or_self, ↓reduceIte]; positivity
  -- Equation `(3.8)`: `E[ρ_l(t) · Bad_{A∨B}(t)] ≤ (1/800) μ(U₁ ∩ W) + (1/2) e`!
  have heq38L : N⁻¹ * ∑ t : TribesCond r, (if BadA W.1 t ∨ BadB W.2 t then rhoL hr1 W t else 0) ≤
      (1 / 800 : ℝ) * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) + (1 / 2 : ℝ) * e := by
    have havg_e : N⁻¹ * ((1 / 2 : ℝ) * ∑ _ : TribesCond r, e) = (1 / 2 : ℝ) * e := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have : N⁻¹ * ((1 / 2 : ℝ) * (N * e)) = (N⁻¹ * N) * ((1 / 2 : ℝ) * e) := by ring
      rw [this, inv_mul_cancel₀ (ne_of_gt hN_pos), one_mul]
    have hsum1 : N⁻¹ * ∑ t : TribesCond r, (if BadA W.1 t ∨ BadB W.2 t then rhoL hr1 W t else 0) ≤
        (1 / 2 : ℝ) * (N⁻¹ * ∑ t : TribesCond r, (if BadB W.2 t then Rab W.1 t true false * C1 W.2 t else 0)) +
        (1 / 2 : ℝ) * (N⁻¹ * ∑ t : TribesCond r, (if BadA W.1 t then R1 W.1 t * Cab W.2 t true false else 0)) +
        (1 / 2 : ℝ) * e := by
      have hstep := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun t _ =>
          heq39 t) (by positivity : 0 ≤ N⁻¹)
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hstep
      have hid : N⁻¹ * ((1 / 2 : ℝ) * ((∑ t, if BadB W.2 t then Rab W.1 t true false * C1 W.2 t else 0) +
            ∑ t, if BadA W.1 t then R1 W.1 t * Cab W.2 t true false else 0) +
            (1 / 2 : ℝ) * ∑ _t : TribesCond r, e) =
          (1 / 2 : ℝ) * (N⁻¹ * ∑ t, if BadB W.2 t then Rab W.1 t true false * C1 W.2 t else 0) +
          (1 / 2 : ℝ) * (N⁻¹ * ∑ t, if BadA W.1 t then R1 W.1 t * Cab W.2 t true false else 0) +
          (N⁻¹ * ((1 / 2 : ℝ) * ∑ _t : TribesCond r, e)) := by ring
      rw [hid, havg_e] at hstep; exact hstep
    have hR10_le : N⁻¹ * ∑ t : TribesCond r, Rab W.1 t true false * C1 W.2 t ≤
        8 * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) := by
      rw [evProb_tribesDist_eq hr1]
      have hpt : ∀ t : TribesCond r, Rab W.1 t true false * C1 W.2 t ≤
          8 * evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) := fun t => by
        have h1 := hdomA t
        have h2 : rhoL hr1 W t ≤ evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) :=
          evProb_mono _ fun _ h => ⟨h.2.2.1, h.2.2.2⟩
        have hnn : 0 ≤ Rab W.1 t true false * C1 W.2 t :=
          mul_nonneg ((R1_Rab_basic hh W.1 t).2.1 true false).1 (R1_Rab_basic hh W.2 t.swapAB).1.1
        nlinarith [hβ2_b.1]
      have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun t _ =>
          hpt t) (by positivity : 0 ≤ N⁻¹)
      rw [← Finset.mul_sum, ← mul_left_comm] at h1; exact h1
    have hC10_le : N⁻¹ * ∑ t : TribesCond r, R1 W.1 t * Cab W.2 t true false ≤
        8 * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) := by
      rw [evProb_tribesDist_eq hr1]
      have hpt : ∀ t : TribesCond r, R1 W.1 t * Cab W.2 t true false ≤
          8 * evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) := fun t => by
        have h1 := hdomB t
        have h2 : rhoL hr1 W t ≤ evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) :=
          evProb_mono _ fun _ h => ⟨h.2.2.1, h.2.2.2⟩
        have hnn : 0 ≤ R1 W.1 t * Cab W.2 t true false :=
          mul_nonneg (R1_Rab_basic hh W.1 t).1.1 ((R1_Rab_basic hh W.2 t.swapAB).2.1 true false).1
        nlinarith [hβ2_b.1]
      have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun t _ =>
          hpt t) (by positivity : 0 ≤ N⁻¹)
      rw [← Finset.mul_sum, ← mul_left_comm] at h1; exact h1
    have hRC_B := hRC_badB W.1 W.2
    linarith
  -- Symmetric bound for `ρ_k(t) · Bad_{A∨B}(t')` via `swapLK`!
  have heq38K : N⁻¹ * ∑ t : TribesCond r, (if BadA W.1 t.swapLK ∨ BadB W.2 t.swapLK then rhoK hr1 W t else 0) ≤
      (1 / 800 : ℝ) * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) + (1 / 2 : ℝ) * e := by
    let eLK : TribesCond r ≃ TribesCond r := ⟨TribesCond.swapLK, TribesCond.swapLK, TribesCond.swapLK_swapLK,
        TribesCond.swapLK_swapLK⟩
    rw [← Equiv.sum_comp eLK (fun t => if BadA W.1 t.swapLK ∨ BadB W.2 t.swapLK then rhoK hr1 W t else 0)]
    have hpt : ∀ t : TribesCond r, (if BadA W.1 (eLK t).swapLK ∨
        BadB W.2 (eLK t).swapLK then rhoK hr1 W (eLK t) else 0) =
        if BadA W.1 t ∨ BadB W.2 t then rhoL hr1 W t else 0 := fun t => by
      dsimp only [eLK, Equiv.coe_fn_mk]
      refine ite_congr_iff (by rw [TribesCond.swapLK_swapLK]) ?_ rfl
      unfold rhoK rhoL condDist; rw [condAlice_swapLK, condBob_swapLK]
      exact evProb_congr _ fun xy => by simp [TribesCond.swapLK, TribesCond.l]
    simp_rw [hpt]; exact heq38L
  -- Equation `(3.7)`: pointwise `μ₁(t) · BadT(t) ≤ 4 (ρ_l(t) Bad_{A∨B}(t) + ρ_k(t) Bad_{A∨B}(t'))`!
  have heq37 : ∀ t : TribesCond r,
      (if BadT hr1 W t then evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) else 0) ≤
      4 * ((if BadA W.1 t ∨ BadB W.2 t then rhoL hr1 W t else 0) +
           (if BadA W.1 t.swapLK ∨ BadB W.2 t.swapLK then rhoK hr1 W t else 0)) := fun t => by
    unfold BadT
    set μ1 := evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy)
    have hsum_ρ : rhoL hr1 W t + rhoK hr1 W t = μ1 := by
      unfold rhoL rhoK μ1; simp_rw [evProb_eq_probEvent]; unfold probEvent; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun xy _ => ?_
      rcases ((condDist t).nonneg xy).eq_or_lt with h0 | hp
      · simp [← h0]
      · obtain ⟨hx, hy⟩ := hvalid_of t xy hp; have hc := interCount_of_valid t hx hy
        unfold TribesLayer; simp only [hpos_of t xy hp, true_and, hc]
        cases xy.1 t.j (t.l t.j) <;> cases xy.1 t.j t.k <;> cases xy.2 t.j (t.l t.j) <;> cases xy.2 t.j t.k <;>
          by_cases hW : rectMem W xy <;> simp [hW, r]
    have hρL_nn : 0 ≤ rhoL hr1 W t := evProb_nonneg _ _
    have hρK_nn : 0 ≤ rhoK hr1 W t := evProb_nonneg _ _
    by_cases h1 : (3 / 4 : ℝ) * μ1 < rhoL hr1 W t
    · simp only [h1, ↓reduceIte]
      by_cases hA : BadA W.1 t ∨ BadB W.2 t <;> by_cases hB : BadA W.1 t.swapLK ∨ BadB W.2 t.swapLK <;>
        simp only [hA, hB, ↓reduceIte] <;> linarith
    · by_cases h2 : (3 / 4 : ℝ) * μ1 < rhoK hr1 W t
      · simp only [h1, h2, ↓reduceIte]
        by_cases hA : BadA W.1 t ∨ BadB W.2 t <;> by_cases hB : BadA W.1 t.swapLK ∨ BadB W.2 t.swapLK <;>
          simp only [hA, hB, ↓reduceIte] <;> linarith
      · simp only [h1, h2, ↓reduceIte]
        have h3 : (1 / 4 : ℝ) * μ1 ≤ rhoL hr1 W t := by linarith
        have h4 : (1 / 4 : ℝ) * μ1 ≤ rhoK hr1 W t := by linarith
        by_cases hA : BadA W.1 t ∨ BadB W.2 t <;> by_cases hB : BadA W.1 t.swapLK ∨ BadB W.2 t.swapLK
        · rw [ite_of_true (hA.elim Or.inl (Or.inr ∘ Or.inl)), ite_of_true hA, ite_of_true hB]; linarith
        · rw [ite_of_true (hA.elim Or.inl (Or.inr ∘ Or.inl)), ite_of_true hA, ite_of_false hB]; linarith
        · rw [ite_of_true (Or.inr (Or.inr hB)), ite_of_false hA, ite_of_true hB]; linarith
        · rw [ite_of_false (by rintro (h | h | h); exact hA (Or.inl h); exact hA (Or.inr h); exact hB h),
            ite_of_false hA, ite_of_false hB]; norm_num
  have hstep := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun t _ =>
      heq37 t) (by positivity : 0 ≤ N⁻¹)
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at hstep
  have hid : N⁻¹ * (4 * ((∑ t, if BadA W.1 t ∨ BadB W.2 t then rhoL hr1 W t else 0) +
        ∑ t, if BadA W.1 t.swapLK ∨ BadB W.2 t.swapLK then rhoK hr1 W t else 0)) =
      4 * (N⁻¹ * ∑ t, if BadA W.1 t ∨ BadB W.2 t then rhoL hr1 W t else 0) +
      4 * (N⁻¹ * ∑ t, if BadA W.1 t.swapLK ∨ BadB W.2 t.swapLK then rhoK hr1 W t else 0) := by ring
  rw [hid] at hstep; linarith

/-- **`HJ14` Lemma 3.1 (Three-Way Rectangle Dominance for `Tribes_n`, with `[HJ14-E1, E2]`):**
For every even `r = 2 h ≥ 2^36` and every rectangle `W`,
`0.99 μ(U₁ ∩ W) ≤ (16 / (3 · 0.99²)) μ(U₂ ∩ W) + (16 / 0.99²) μ(U₀ ∩ W) + 2^{-δ n / 2 + 4}`. -/
theorem hj14_lemma3_1_tribes_rect_dominance {h : ℕ} (hr : 2 ^ 36 ≤ 2 * h)
    (W : Rect (TribesInput (2 * h)) (TribesInput (2 * h))) :
    let r := 2 * h
    let hr1 : 1 ≤ r := by omega
    (99 / 100 : ℝ) * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) ≤
      (16 / (3 * (99 / 100 : ℝ) ^ 2)) * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 2 xy) +
      (16 / (99 / 100 : ℝ) ^ 2) * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 0 xy) +
      (2 : ℝ) ^ (-(hj14Delta * ((2 * r + 1) ^ 2 : ℝ) / 2) + 4) := by
  intro r hr1
  have hh : 1 ≤ h := by omega
  have : Nonempty (TribesCond r) := tribesCond_nonempty hr1
  set N : ℝ := (Fintype.card (TribesCond r) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set e : ℝ := (2 : ℝ) ^ (-(hj14Delta * ((2 * r + 1) ^ 2 : ℝ)))
  set sqe : ℝ := (2 : ℝ) ^ (-(hj14Delta * ((2 * r + 1) ^ 2 : ℝ) / 2))
  have hsqe_sq : sqe ^ 2 = e := by dsimp only [sqe, e]; rw [sq, ← Real.rpow_add (by norm_num)]; congr 1; ring
  have he_le1 : e ≤ 1 := by
    have hnn : 0 ≤ hj14Delta * ((2 * r + 1) ^ 2 : ℝ) := by unfold hj14Delta; positivity
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have he_le_sqe : e ≤ sqe := by
    have hsqe0 : 0 < sqe := by positivity
    nlinarith [hsqe_sq]
  have hpow4 : (2 : ℝ) ^ (-(hj14Delta * ((2 * r + 1) ^ 2 : ℝ) / 2) + 4) = 16 * sqe := by
    rw [Real.rpow_add (by norm_num)]; norm_num [sqe]; ring
  have hsplit : evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) =
      (N⁻¹ * ∑ t : TribesCond r, if BadT hr1 W t then evProb (condDist t) (fun xy => rectMem W xy ∧
          TribesLayer hr1 1 xy) else 0) +
      (N⁻¹ * ∑ t : TribesCond r, if ¬ BadT hr1 W t then evProb (condDist t) (fun xy => rectMem W xy ∧
          TribesLayer hr1 1 xy) else 0) := by
    rw [evProb_tribesDist_eq hr1, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun t _ => by by_cases hb : BadT hr1 W t <;> simp [hb]
  have hgood_avg : N⁻¹ * ∑ t : TribesCond r, (if ¬ BadT hr1 W t then
        evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) else 0) ≤
      (16 / (3 * (99 / 100 : ℝ) ^ 2)) * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 2 xy) +
      (16 / (99 / 100 : ℝ) ^ 2) * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 0 xy) + 12 *
          sqe := by
    have hpt : ∀ t : TribesCond r,
        (if ¬ BadT hr1 W t then evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) else 0) ≤
        (16 / (3 * (99 / 100 : ℝ) ^ 2)) * evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 2 xy) +
        (16 / (99 / 100 : ℝ) ^ 2) * evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 0 xy) + 12 * sqe :=
            fun t => by
      by_cases hb : BadT hr1 W t
      · simp only [hb, not_true_eq_false, ↓reduceIte]
        have h2 := evProb_nonneg (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 2 xy)
        have h0 := evProb_nonneg (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 0 xy)
        have : 0 < sqe := by positivity
        positivity
      · simp only [hb, not_false_eq_true, ↓reduceIte]; exact hj14_claim3_4_good_t hh W t hb
    have havg12 : N⁻¹ * (12 * ∑ _ : TribesCond r, sqe) = 12 * sqe := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have : N⁻¹ * (12 * (N * sqe)) = (N⁻¹ * N) * (12 * sqe) := by ring
      rw [this, inv_mul_cancel₀ (ne_of_gt hN_pos), one_mul]
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun t _ =>
        hpt t) (by positivity : 0 ≤ N⁻¹)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hid : N⁻¹ * (((16 / (3 * (99 / 100 : ℝ) ^ 2)) * ∑ t, evProb (condDist t) (fun xy => rectMem W xy ∧
        TribesLayer hr1 2 xy) +
          (16 / (99 / 100 : ℝ) ^ 2) * ∑ t, evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 0 xy)) +
          12 * ∑ _t : TribesCond r, sqe) =
        (16 / (3 * (99 / 100 : ℝ) ^ 2)) * (N⁻¹ * ∑ t, evProb (condDist t) (fun xy => rectMem W xy ∧
            TribesLayer hr1 2 xy)) +
        (16 / (99 / 100 : ℝ) ^ 2) * (N⁻¹ * ∑ t, evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 0 xy)) +
        (N⁻¹ * (12 * ∑ _t : TribesCond r, sqe)) := by ring
    rw [hid, havg12] at hsum
    rw [evProb_tribesDist_eq hr1, evProb_tribesDist_eq hr1]
    exact hsum
  have hbad : N⁻¹ * ∑ t : TribesCond r,
      (if BadT hr1 W t then evProb (condDist t) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) else 0) ≤
      (1 / 100 : ℝ) * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 1 xy) + 4 * e :=
    hj14_claim3_5_bad_expect hr W
  rw [hpow4]; linarith

end CutAndPasteCore

/-! ## Section 4: Dual Witness, `HJ14` Theorems 3.2 & 1.1, Separation, & Corollary 1.2 SDPT -/
section TribesMainTheorems

open Classical

/-- Harsha–Jain exponential smooth-rectangle constant `γ = 1 / 2500000000` (`< δ / 2 = 1 / 2000000000`). -/
noncomputable def hj14Gamma : ℝ := 1 / 2500000000

/-- Dual ratio constant `D = 16 / (3 · 0.99³) = 16000000 / 2910897 < 6`, strictly beating the
global ratio `μ(U₁) / μ(U₂) = 6`. -/
theorem hj14_dual_ratio_lt_six : (16 : ℝ) / (3 * (99 / 100 : ℝ) ^ 3) = 16000000 / 2910897 ∧
    (16 : ℝ) / (3 * (99 / 100 : ℝ) ^ 3) < 6 := by
  constructor <;> norm_num

/-- Explicit Harsha–Jain dual witness `λ` (`HJ14` Theorem 3.2, scaled by `2^{δ n / 2 - 4}` per `[HJ14-E2]`). -/
noncomputable def hj14DualLam {r : ℕ} (hr : 1 ≤ r) (xy : TribesInput r × TribesInput r) : ℝ :=
  let scale : ℝ := (2 : ℝ) ^ (hj14Delta * ((2 * r + 1) ^ 2 : ℝ) / 2 - 4)
  if TribesLayer hr 1 xy then (99 / 100 : ℝ) * (tribesDist hr).p xy * scale
  else if TribesLayer hr 0 xy then (16 / (99 / 100 : ℝ) ^ 2) * (tribesDist hr).p xy * scale
  else 0

/-- Explicit Harsha–Jain dual witness `φ` (`HJ14` Theorem 3.2, supported on `U₂`). -/
noncomputable def hj14DualPhi {r : ℕ} (hr : 1 ≤ r) (xy : TribesInput r × TribesInput r) : ℝ :=
  let scale : ℝ := (2 : ℝ) ^ (hj14Delta * ((2 * r + 1) ^ 2 : ℝ) / 2 - 4)
  if TribesLayer hr 2 xy then (16 / (3 * (99 / 100 : ℝ) ^ 2)) * (tribesDist hr).p xy * scale else 0

/-- **`HJ14` Theorem 3.2 (Dual Feasibility & Exponential Smooth-Rectangle Lower Bound for `Tribes_n`):**
For every even `r ≥ 2^36` (`n = (2 r + 1)²`) and every `ε ≤ 1 / 1000`, the explicit witness
`(hj14DualLam, hj14DualPhi)` is dual-feasible for `tribesFn r` at `z₀ = true` and achieves
`srecDualObj (tribesFn r) ε true (hj14DualLam hr) (hj14DualPhi hr) ≥ 2^{γ n}` (hence
`srecDualOpt (tribesFn r) ε true ≥ 2^{γ n}` for `0 ≤ ε ≤ 1 / 1000`). -/
theorem hj14_thm3_2_tribes_srec_exp {r : ℕ} (hr_even : Even r) (hr : 2 ^ 36 ≤ r)
    {ε : ℝ} (hε : ε ≤ 1 / 1000) :
    have hr1 : 1 ≤ r := by omega
    IsSrecDualFeasible (tribesFn r) true (hj14DualLam hr1) (hj14DualPhi hr1) ∧
    (2 : ℝ) ^ (hj14Gamma * ((2 * r + 1) ^ 2 : ℝ)) ≤
      srecDualObj (tribesFn r) ε true (hj14DualLam hr1) (hj14DualPhi hr1) ∧
    (0 ≤ ε → (2 : ℝ) ^ (hj14Gamma * ((2 * r + 1) ^ 2 : ℝ)) ≤ srecDualOpt (tribesFn r) ε true) := by
  intro hr1
  obtain ⟨h, hrh⟩ := hr_even; have h2h : r = 2 * h := by omega
  subst h2h
  let r0 : ℕ := 2 * h
  have hh : 1 ≤ h := by omega
  let scale : ℝ := (2 : ℝ) ^ (hj14Delta * ((2 * r0 + 1) ^ 2 : ℝ) / 2 - 4)
  have hscale_pos : 0 < scale := by positivity
  have hscale_inv : scale * (2 : ℝ) ^ (-(hj14Delta * ((2 * r0 + 1) ^ 2 : ℝ) / 2) + 4) = 1 := by
    dsimp only [scale]; rw [← Real.rpow_add (by norm_num)]
    have : hj14Delta * ((2 * r0 + 1) ^ 2 : ℝ) / 2 - 4 + (-(hj14Delta * ((2 * r0 + 1) ^ 2 : ℝ) / 2) + 4) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hdisj : ∀ xy i j, i ≠ j → TribesLayer hr1 i xy → ¬ TribesLayer hr1 j xy := fun xy i j hne hi hj =>
    hne (by have := hi.2.symm.trans hj.2; omega)
  have hfeas : IsSrecDualFeasible (tribesFn r0) true (hj14DualLam hr1) (hj14DualPhi hr1) := by
    refine ⟨fun xy => by
              unfold hj14DualLam; have hp := (tribesDist hr1).nonneg xy
              split_ifs <;> positivity,
            fun xy => by
              unfold hj14DualPhi; have hp := (tribesDist hr1).nonneg xy
              split_ifs <;> positivity, fun W => ?_⟩
    have hdom := hj14_lemma3_1_tribes_rect_dominance hr W
    refine (le_of_eq (b := scale * ((99 / 100 : ℝ) * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧
        TribesLayer hr1 1 xy) -
        (16 / (3 * (99 / 100 : ℝ) ^ 2)) * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 2 xy) -
        (16 / (99 / 100 : ℝ) ^ 2) * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 0 xy))) ?_).trans
            ?_
    · simp_rw [evProb_eq_probEvent]; unfold probEvent
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases hW : rectMem W xy
      · by_cases h1 : TribesLayer hr1 1 xy
        · have hf := (tribesFn_on_layers hr1).2.1 h1
          have h0 := hdisj xy 1 0 (by omega) h1; have h2 := hdisj xy 1 2 (by omega) h1
          simp only [hW, h1, h0, h2, hf, true_and, and_false, ↓reduceIte, hj14DualLam, hj14DualPhi, scale, r0, sub_zero]
          ring
        · by_cases h2 : TribesLayer hr1 2 xy
          · have hf := (tribesFn_on_layers hr1).2.2 h2
            have h0 := hdisj xy 2 0 (by omega) h2
            simp only [hW, h1, h0, h2, hf, true_and, and_false, ↓reduceIte, hj14DualLam, hj14DualPhi, scale, r0,
              zero_sub]; ring
          · by_cases h0 : TribesLayer hr1 0 xy
            · have hf := (tribesFn_on_layers hr1).1 h0
              simp only [hW, h1, h0, h2, hf, Bool.false_eq_true, true_and, and_false, ↓reduceIte, hj14DualLam, scale,
                r0]; ring
            · simp only [hW, h1, h0, h2, and_false, ↓reduceIte, hj14DualLam, hj14DualPhi, scale, r0]; split_ifs <;> ring
      · simp [hW]
    · have hmul := mul_le_mul_of_nonneg_left (show (99 / 100 : ℝ) * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧
          TribesLayer hr1 1 xy) -
        (16 / (3 * (99 / 100 : ℝ) ^ 2)) * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 2 xy) -
        (16 / (99 / 100 : ℝ) ^ 2) * evProb (tribesDist hr1) (fun xy => rectMem W xy ∧ TribesLayer hr1 0 xy) ≤
        (2 : ℝ) ^ (-(hj14Delta * ((2 * r0 + 1) ^ 2 : ℝ) / 2) + 4) by dsimp only [r0]; linarith) hscale_pos.le
      linarith [hscale_inv]
  -- Evaluate objective on `(hj14DualLam hr1, hj14DualPhi hr1)` (`coeff ≥ 1 / 50` for all even `r ≥ 2`, `ε ≤ 1/1000`)!
  have hobj_ge : (2 : ℝ) ^ (hj14Gamma * ((2 * r0 + 1) ^ 2 : ℝ)) ≤
      srecDualObj (tribesFn r0) ε true (hj14DualLam hr1) (hj14DualPhi hr1) := by
    have hw := tribesDist_layer_weights hh
    have hβ_b := tribesBeta_bounds (by omega : 2 ≤ r0)
    have hobj_eq : srecDualObj (tribesFn r0) ε true (hj14DualLam hr1) (hj14DualPhi hr1) =
        scale * ((1 - ε) * (99 / 100 : ℝ) * evProb (tribesDist hr1) (TribesLayer hr1 1) -
          (16 / (3 * (99 / 100 : ℝ) ^ 2)) * evProb (tribesDist hr1) (TribesLayer hr1 2) -
          ε * (16 / (99 / 100 : ℝ) ^ 2) * evProb (tribesDist hr1) (TribesLayer hr1 0)) := by
      unfold srecDualObj; simp_rw [evProb_eq_probEvent]; unfold probEvent
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases h1 : TribesLayer hr1 1 xy
      · have hf := (tribesFn_on_layers hr1).2.1 h1
        have h0 := hdisj xy 1 0 (by omega) h1; have h2 := hdisj xy 1 2 (by omega) h1
        simp only [h1, h0, h2, hf, ↓reduceIte, hj14DualLam, hj14DualPhi, scale, r0]; ring
      · by_cases h2 : TribesLayer hr1 2 xy
        · have hf := (tribesFn_on_layers hr1).2.2 h2
          have h0 := hdisj xy 2 0 (by omega) h2
          simp only [h1, h0, h2, hf, ↓reduceIte, hj14DualLam, hj14DualPhi, scale, r0]; ring
        · by_cases h0 : TribesLayer hr1 0 xy
          · have hf := (tribesFn_on_layers hr1).1 h0
            simp only [h1, h0, h2, hf, Bool.false_eq_true, ↓reduceIte, hj14DualLam, scale, r0]; ring
          · simp only [h1, h0, h2, ↓reduceIte, hj14DualLam, hj14DualPhi, scale, r0]; split_ifs <;> ring
    have hcoeff : (1 / 50 : ℝ) ≤ (1 - ε) * (99 / 100 : ℝ) * evProb (tribesDist hr1) (TribesLayer hr1 1) -
        (16 / (3 * (99 / 100 : ℝ) ^ 2)) * evProb (tribesDist hr1) (TribesLayer hr1 2) -
        ε * (16 / (99 / 100 : ℝ) ^ 2) * evProb (tribesDist hr1) (TribesLayer hr1 0) := by
      rw [hw.1, hw.2.1, hw.2.2]; dsimp only [r0] at hβ_b
      have hβ2_lo : 1 < tribesBeta (2 * h) ^ 2 := by nlinarith [hβ_b.1]
      have hβ2_hi : tribesBeta (2 * h) ^ 2 ≤ 16 / 9 := by nlinarith [hβ_b.1, hβ_b.2]
      have hU0_nn : 0 ≤ 1 - 7 * tribesBeta (2 * h) ^ 2 / 16 := by nlinarith
      have hU1_nn : 0 ≤ 6 * tribesBeta (2 * h) ^ 2 / 16 := by positivity
      have hstep : (999 / 1000 : ℝ) * (99 / 100 : ℝ) * (6 * tribesBeta (2 * h) ^ 2 / 16) -
          (16 / (3 * (99 / 100 : ℝ) ^ 2)) * (tribesBeta (2 * h) ^ 2 / 16) -
          (1 / 1000 : ℝ) * (16 / (99 / 100 : ℝ) ^ 2) * (1 - 7 * tribesBeta (2 * h) ^ 2 / 16) ≤
          (1 - ε) * (99 / 100 : ℝ) * (6 * tribesBeta (2 * h) ^ 2 / 16) -
          (16 / (3 * (99 / 100 : ℝ) ^ 2)) * (tribesBeta (2 * h) ^ 2 / 16) -
          ε * (16 / (99 / 100 : ℝ) ^ 2) * (1 - 7 * tribesBeta (2 * h) ^ 2 / 16) := by nlinarith
      nlinarith
    have hpow_le : (2 : ℝ) ^ (hj14Gamma * ((2 * r0 + 1) ^ 2 : ℝ)) ≤ (1 / 50 : ℝ) * scale := by
      have h50 : (2 : ℝ) ^ (-(6 : ℝ)) ≤ (1 / 50 : ℝ) := by norm_num
      have hexp : hj14Gamma * ((2 * r0 + 1) ^ 2 : ℝ) ≤ hj14Delta * ((2 * r0 + 1) ^ 2 : ℝ) / 2 - 4 - 6 := by
        unfold hj14Gamma hj14Delta
        have hn : (2 : ℝ) ^ (36 : ℕ) ≤ (r0 : ℝ) := by exact_mod_cast hr
        have hsq : (2 : ℝ) ^ (72 : ℕ) ≤ ((2 * r0 + 1) ^ 2 : ℝ) := by
          have : (2 : ℝ) ^ (36 : ℕ) ≤ 2 * (r0 : ℝ) + 1 := by linarith
          nlinarith [show ((2 : ℝ) ^ (36 : ℕ)) ^ 2 = (2 : ℝ) ^ (72 : ℕ) by norm_num]
        norm_num at hsq ⊢; linarith
      calc (2 : ℝ) ^ (hj14Gamma * ((2 * r0 + 1) ^ 2 : ℝ))
          ≤ (2 : ℝ) ^ (hj14Delta * ((2 * r0 + 1) ^ 2 : ℝ) / 2 - 4 - 6) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = (2 : ℝ) ^ (-(6 : ℝ)) * scale := by
            dsimp only [scale]; rw [show hj14Delta * ((2 * r0 + 1) ^ 2 : ℝ) / 2 - 4 - 6 =
              -(6 : ℝ) + (hj14Delta * ((2 * r0 + 1) ^ 2 : ℝ) / 2 - 4) by ring, Real.rpow_add (by norm_num)]
        _ ≤ (1 / 50 : ℝ) * scale := mul_le_mul_of_nonneg_right h50 hscale_pos.le
    rw [hobj_eq]; nlinarith
  exact ⟨hfeas, hobj_ge, fun hε0 => hobj_ge.trans (srecDualObj_le_srecDualOpt hε0 (by linarith) hfeas)⟩

/-- **Exponential Separation `srec^1_ε(Tribes_n) ≥ 2^{γ n}` vs. `N⁰(Tribes_n) ≤ 4 r + 2` &
`N¹(Tribes_n) ≤ (2 r + 1)(⌊log₂(2 r + 1)⌋ + 1)` (`hj14_srec_vs_rec_exponential_separation`):**
For every even `r ≥ 2^36` (`n = (2 r + 1)²`) and `ε ∈ [0, 1 / 1000]`, the smooth-rectangle dual
optimum is strictly exponential `≥ 2^{γ n}` while both monochromatic covers have size
`≤ (2 r + 1)^(2 r + 1) = 2^{O(√n log n)}` (and `N⁰ ≤ 4 r + 2 = O(√n)`), strictly separating
`srec` from two-sided `rec` by an exponential gap (`(2 r + 1)^(2 r + 1) < 2^{γ n}`). -/
theorem hj14_srec_vs_rec_exponential_separation {r : ℕ} (hr_even : Even r) (hr : 2 ^ 36 ≤ r)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000) :
    HasN0Cost (tribesFn r) (4 * r + 2) ∧
    HasN1Cost (tribesFn r) ((2 * r + 1) * (Nat.log 2 (2 * r + 1) + 1)) ∧
    (((tribesOneCover r).size : ℝ) < (2 : ℝ) ^ (hj14Gamma * ((2 * r + 1) ^ 2 : ℝ))) ∧
    (2 : ℝ) ^ (hj14Gamma * ((2 * r + 1) ^ 2 : ℝ)) ≤ srecDualOpt (tribesFn r) ε true := by
  have h32 := hj14_thm3_2_tribes_srec_exp hr_even hr hε
  refine ⟨tribes_hasN0Cost r, tribes_hasN1Cost r, ?_, h32.2.2 hε0⟩
  rw [tribesOneCover_size]
  have hlog : Real.logb 2 ((2 * r + 1 : ℕ) : ℝ) < hj14Gamma * ((2 * r + 1 : ℕ) : ℝ) := by
    set m : ℝ := ((2 * r + 1 : ℕ) : ℝ)
    have hr_n : 68719476736 ≤ r := by simpa using hr
    have hr_r : (68719476736 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_n
    have hm_ge : (137438953473 : ℝ) ≤ m := by dsimp only [m]; push_cast; linarith
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h; linarith
    have hm_pos : (0 : ℝ) < m := by linarith
    have hln : Real.log m ≤ 39 * Real.log 2 + m / (2 : ℝ) ^ (39 : ℕ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < m / (2 : ℝ) ^ (39 : ℕ) by positivity)
      rw [Real.log_div (ne_of_gt hm_pos) (by positivity), Real.log_pow] at h1
      push_cast at h1; linarith
    have hlb : Real.logb 2 m ≤ 39 + 2 * (m / (2 : ℝ) ^ (39 : ℕ)) := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      nlinarith [show 0 ≤ m / (2 : ℝ) ^ (39 : ℕ) by positivity]
    unfold hj14Gamma
    norm_num at hlb ⊢; linarith
  have hm_pos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := by positivity
  have hmul_lt : ((2 * r + 1 : ℕ) : ℝ) * Real.logb 2 ((2 * r + 1 : ℕ) : ℝ) <
      hj14Gamma * ((2 * r + 1) ^ 2 : ℝ) := by
    have := mul_lt_mul_of_pos_left hlog hm_pos
    push_cast at this ⊢; linarith
  calc (((2 * r + 1) ^ (2 * r + 1) : ℕ) : ℝ)
      = ((2 * r + 1 : ℕ) : ℝ) ^ ((2 * r + 1 : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
    _ = ((2 : ℝ) ^ Real.logb 2 ((2 * r + 1 : ℕ) : ℝ)) ^ ((2 * r + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hm_pos]
    _ = (2 : ℝ) ^ (((2 * r + 1 : ℕ) : ℝ) * Real.logb 2 ((2 * r + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul (by norm_num), mul_comm]
    _ < (2 : ℝ) ^ (hj14Gamma * ((2 * r + 1) ^ 2 : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hmul_lt

/-- **`HJ14` Theorem 1.1 (Linear `Ω(n)` Randomized & `BPP` Lower Bound for `Tribes_n`):**
Wired directly to both `HasRandCCCost` (`ε ≤ 1 / 1000`) and `HasBPPCost` (`ε = 1 / 3` via
`120`-fold `majority_amp_two_pow`). -/
theorem hj14_thm1_1_tribes_randCC_and_bpp_lb {r : ℕ} (hr_even : Even r) (hr : 2 ^ 36 ≤ r) :
    (∀ {ε : ℝ} {B : ℕ}, ε ≤ 1 / 1000 → HasRandCCCost (tribesFn r) ε B →
      hj14Gamma * ((2 * r + 1) ^ 2 : ℝ) ≤ (B : ℝ)) ∧
    (∀ {B : ℕ}, HasBPPCost (tribesFn r) B →
      (hj14Gamma / 120) * ((2 * r + 1) ^ 2 : ℝ) ≤ (B : ℝ)) := by
  refine ⟨fun {ε B} hε hcost => ?_, fun {B} hbpp => ?_⟩
  · have h32 := hj14_thm3_2_tribes_srec_exp hr_even hr hε
    have h23 := hj14_thm2_3_srecDualObj_le_two_pow_randCC h32.1 hcost
    have hpow : (2 : ℝ) ^ (hj14Gamma * ((2 * r + 1) ^ 2 : ℝ)) ≤ (2 : ℝ) ^ (B : ℝ) := by
      rw [Real.rpow_natCast]; exact h32.2.1.trans h23
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rwa [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  · have hrand := hasBPPCost_to_hasRandCCCost_1024 hbpp
    have h32 := hj14_thm3_2_tribes_srec_exp hr_even hr (by norm_num : (1 / 1024 : ℝ) ≤ 1 / 1000)
    have h23 := hj14_thm2_3_srecDualObj_le_two_pow_randCC h32.1 hrand
    have hpow : (2 : ℝ) ^ (hj14Gamma * ((2 * r + 1) ^ 2 : ℝ)) ≤ (2 : ℝ) ^ ((120 * B : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact h32.2.1.trans h23
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    push_cast at hlog; linarith

/-- **`HJ14` Corollary 1.2 (Unconditional Strong Direct Product Theorem for `Tribes_n^{(t)}`):**
Combining `hj14_thm3_2_tribes_srec_exp` at `ε₀ = 1 / 1000` with `hj14_thm2_4_srecDual_sdpt` yields
explicit universal constant `η₀ := jy12Eta (1 / 1000) ∈ (0, 1 / 33)` such that for every even
`r ≥ 2^36` (`n = (2 r + 1)²`) and every `t : ℕ`, any public-coin randomized protocol computing
`tribesDirectProd r t` with error `< 1 - (1 - η₀)^⌊(η₀² / 32) t⌋₊` requires communication
`≥ (η₀² / 32) * t * (hj14Gamma * n + 3 log₂(1 / 1000) - 5 / η₀ - 1) = Ω(t · n)`. -/
theorem hj14_cor1_2_tribes_sdpt {r t B : ℕ} (hr_even : Even r) (hr : 2 ^ 36 ≤ r) {ε_err : ℝ}
    (hε_lt : ε_err < 1 - (1 - jy12Eta (1 / 1000)) ^ Nat.floor ((jy12Eta (1 / 1000) ^ 2 / 32) * (t : ℝ)))
    (hcost : HasRandCCCost (tribesDirectProd r t) ε_err B) :
    (jy12Eta (1 / 1000) ^ 2 / 32) * (t : ℝ) *
      (hj14Gamma * ((2 * r + 1) ^ 2 : ℝ) + 3 * Real.logb 2 (1 / 1000 : ℝ) - 5 / jy12Eta (1 / 1000) - 1) ≤ (B : ℝ) ∧
    (jy12Eta (1 / 1000) ^ 2 / 64) * hj14Gamma * (t : ℝ) * ((2 * r + 1) ^ 2 : ℝ) ≤ (B : ℝ) := by
  have h32 := hj14_thm3_2_tribes_srec_exp hr_even hr (le_refl (1 / 1000 : ℝ))
  have hVpos : 0 < srecDualObj (tribesFn r) (1 / 1000) true (hj14DualLam (by omega)) (hj14DualPhi (by omega)) :=
    lt_of_lt_of_le (by positivity) h32.2.1
  have hsdpt := hj14_thm2_4_srecDual_sdpt (tribesFn r) true (by norm_num : (0 : ℝ) < 1 / 1000)
    (by norm_num : (1 / 1000 : ℝ) < 1) h32.1 hVpos hε_lt hcost
  have hlog_ge : hj14Gamma * ((2 * r + 1) ^ 2 : ℝ) ≤
      Real.logb 2 (srecDualObj (tribesFn r) (1 / 1000) true (hj14DualLam (by omega)) (hj14DualPhi (by omega))) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h32.2.1
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  have hfac_nn : 0 ≤ (jy12Eta (1 / 1000) ^ 2 / 32) * (t : ℝ) := by
    have := (jy12Eta_bounds (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num : (1 / 1000 : ℝ) < 1)).1
    positivity
  have hfirst : (jy12Eta (1 / 1000) ^ 2 / 32) * (t : ℝ) *
      (hj14Gamma * ((2 * r + 1) ^ 2 : ℝ) + 3 * Real.logb 2 (1 / 1000 : ℝ) - 5 / jy12Eta (1 / 1000) - 1) ≤ (B : ℝ) :=
    (mul_le_mul_of_nonneg_left (by linarith) hfac_nn).trans hsdpt
  refine ⟨hfirst, ?_⟩
  -- For `r ≥ 2^36`, `n = (2 r + 1)² ≥ 2^74`, so `(1/2) * hj14Gamma * n ≥ 2^41 > 5 / η₀ + 30 + 1`!
  have hlog1000 : -(10 : ℝ) ≤ Real.logb 2 (1 / 1000 : ℝ) := by
    have h1 : (2 : ℝ) ^ (-(10 : ℝ)) ≤ (1 / 1000 : ℝ) := by norm_num
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
  have hη_val : jy12Eta (1 / 1000) = 999 / 200200000000000 := by unfold jy12Eta; norm_num
  have hhalf_ge : (1 / 2 : ℝ) * (hj14Gamma * ((2 * r + 1) ^ 2 : ℝ)) ≤
      hj14Gamma * ((2 * r + 1) ^ 2 : ℝ) + 3 * Real.logb 2 (1 / 1000 : ℝ) - 5 / jy12Eta (1 / 1000) - 1 := by
    rw [hη_val]; unfold hj14Gamma
    have hr_n : 68719476736 ≤ r := by simpa using hr
    have hr_r : (68719476736 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_n
    have hsq : (2 : ℝ) ^ (74 : ℕ) ≤ ((2 * r + 1) ^ 2 : ℝ) := by
      have : (137438953472 : ℝ) ≤ 2 * (r : ℝ) + 1 := by linarith
      nlinarith [show (137438953472 : ℝ) ^ 2 = (2 : ℝ) ^ (74 : ℕ) by norm_num]
    norm_num at hsq ⊢; linarith
  have h2 := mul_le_mul_of_nonneg_left hhalf_ge hfac_nn
  linarith [show (jy12Eta (1 / 1000) ^ 2 / 32) * (t : ℝ) * ((1 / 2 : ℝ) * (hj14Gamma * ((2 * r + 1) ^ 2 : ℝ))) =
    (jy12Eta (1 / 1000) ^ 2 / 64) * hj14Gamma * (t : ℝ) * ((2 * r + 1) ^ 2 : ℝ) by ring]

end TribesMainTheorems

end PNP.HJ14TribesSmoothRectDualCore
