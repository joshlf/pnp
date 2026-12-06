/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BvM99StageCompilerCore

/-!
# Buhrman–van Melkebeek (1999): Measure-Zero Sublinear-`tt` Hardness for `EXP` and `NP`

This module proves the flagship theorems of Harry Buhrman and Dieter van Melkebeek,
*"Hard Sets Are Hard to Find"*, *Journal of Computer and System Sciences* **59**(2):327–345, 1999
(`doi:10.1006/jcss.1999.1650`), over the concrete clocked `WordProg` model and pure-`ℚ` Lutz `p`-
and `p₂`-measure framework built in `PNP.BvM99MeasureAndQueryHardnessCore`,
`PNP.BvM99ClassMeasureAndBucketCore`, `PNP.BvM99BucketCompilerCore`, and
`PNP.BvM99StageCompilerCore`:

1. **Majority-Trapped Languages Have `p`-Measure Zero (`hasPMeasureZero_bvm99MajTrappedSet`):**
   Constructs a `PUniformMartingaleFamily` over the uniform sparse tower `stageLen α j` and applies
   `bvm99_p_union_measure_zero` to prove `HasPMeasureZero (bvm99MajTrappedSet α)` for every
   rational `0 ≤ α < 1`.
2. **Unified Master Theorem (`bvm99_non_majority_exp_lang_hard_measure_zero`):**
   For every `0 ≤ α < 1` and every `A ∈ InEXP` with `A ∉ bvm99MajTrappedSet α`, constructs a
   `P2UniformMartingaleFamily` via adaptive short-query conditioning and minority long-query
   betting (`majBit_opposite_minority`, `stageLen_hi_le_lo`, `bvm99_p2_union_measure_zero`) to
   prove `HasP2MeasureZero {H | SublinearTTRed α A H}`.
3. **Flagship Theorem 1 (`bvm99_exp_sublinear_tt_hard_measure_zero`, `bvm99_exp_log_tt_hard_measure_zero`):**
   Combines `not_hasPMeasureZero_inE` with `hasPMeasureZero_bvm99MajTrappedSet` to obtain an
   unconditional language `A ∈ InE ⊆ InEXP` escaping `bvm99MajTrappedSet α`, proving
   `HasP2MeasureZero (HardSetsOf InE (SublinearTTRed α))`,
   `HasP2MeasureZero (HardSetsOf InEXP (SublinearTTRed α))`, `CompleteSetsOf` and `≤_m^p` /
   `≤_{k-tt}^p` / `≤_{O(\log n)-tt}^p` corollaries, and that non-trivial incomplete languages
   in `EXP \ P` retain non-zero `p₂`-measure.
4. **Flagship Theorem 2 (`bvm99_np_measure_nonzero_implies_np_hard_measure_zero`,
   `bvm99_np_p2_measure_nonzero_quantitative_incompleteness`):**
   Proves that `¬ HasPMeasureZero InNP` implies `HasP2MeasureZero (HardSetsOf InNP (SublinearTTRed α))`,
   `HasP2MeasureZero (CompleteSetsOf InNP (SublinearTTRed α))`, `≤_m^p` / `≤_{k-tt}^p` /
   `≤_{O(\log n)-tt}^p` corollaries, and `InNP ≠ InP`, and that `¬ HasP2MeasureZero InNP`
   further implies quantitative `p₂`-incompleteness of `NP \ P`.
-/

set_option autoImplicit false

namespace PNP.BvM99HardSetsMeasureZeroCore

open scoped BigOperators
open PNP.BvM99MeasureAndQueryHardnessCore
open PNP.BvM99ClassMeasureAndBucketCore
open PNP.BvM99BucketCompilerCore
open PNP.BvM99StageCompilerCore

/-! ## Section 1: Rational Product Lower Bound & `HasPMeasureZero (bvm99MajTrappedSet α)` -/

/-- Elementary `ℚ` finite-product lower bound: if every factor in `T` is `≥ 1` and every factor
in `S ⊆ T` is `≥ 2`, then `∏ j ∈ T, f j ≥ 2 ^ S.card`. -/
theorem finset_prod_ge_two_pow {S T : Finset ℕ} {f : ℕ → ℚ}
    (hsub : S ⊆ T) (hge1 : ∀ j ∈ T, (1 : ℚ) ≤ f j) (hge2 : ∀ j ∈ S, (2 : ℚ) ≤ f j) :
    (2 : ℚ) ^ S.card ≤ ∏ j ∈ T, f j := by
  classical
  induction T using Finset.induction generalizing S with
  | empty =>
    have hS : S = ∅ := Finset.subset_empty.mp hsub
    subst hS; simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have hge1_t : ∀ j ∈ t, (1 : ℚ) ≤ f j := fun j hj => hge1 j (Finset.mem_insert_of_mem hj)
    have hfa1 : (1 : ℚ) ≤ f a := hge1 a (Finset.mem_insert_self a t)
    by_cases haS : a ∈ S
    · have hsub' : S.erase a ⊆ t := fun j hj => by
        have hmem := Finset.mem_erase.mp hj
        rcases Finset.mem_insert.mp (hsub hmem.2) with rfl | ht
        · exact absurd rfl hmem.1
        · exact ht
      have hih := ih hsub' hge1_t (fun j hj => hge2 j (Finset.mem_of_mem_erase hj))
      have hfa2 : (2 : ℚ) ≤ f a := hge2 a haS
      have hcard : S.card = (S.erase a).card + 1 := (Finset.card_erase_add_one haS).symm
      rw [hcard, pow_succ']
      have hpos : (0 : ℚ) ≤ (2 : ℚ) ^ (S.erase a).card := by positivity
      nlinarith
    · have hsub' : S ⊆ t := fun j hj => by
        rcases Finset.mem_insert.mp (hsub hj) with rfl | ht
        · exact absurd hj haS
        · exact ht
      have hih := ih hsub' hge1_t hge2
      have hpos : (0 : ℚ) ≤ (2 : ℚ) ^ S.card := by positivity
      nlinarith

/-- Elementary rational upper bound: every `B : ℚ` is bounded above by `2 ^ (B.num.toNat + 1)`. -/
theorem rat_le_two_pow_nat (B : ℚ) : B ≤ (2 : ℚ) ^ (B.num.toNat + 1) := by
  let k : ℕ := B.num.toNat + 1
  have h1 : B ≤ (k : ℚ) := by
    have hnum : B.num ≤ (k : ℤ) := by dsimp only [k]; omega
    have hden : (1 : ℚ) ≤ (B.den : ℚ) := by exact_mod_cast B.den_pos
    have hB : B = (B.num : ℚ) / (B.den : ℚ) := (Rat.num_div_den B).symm
    rw [hB, div_le_iff₀ (by positivity : (0 : ℚ) < (B.den : ℚ))]
    have h2 : (B.num : ℚ) ≤ (k : ℚ) := by exact_mod_cast hnum
    have h3 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    nlinarith
  exact le_trans h1 (by exact_mod_cast nat_le_two_pow k)

/-- Membership of `A`'s restriction to the short-query bucket at `(e, n)` inside `inMajRange`. -/
def bvm99InMajRangeA (α : ℚ) (e n : ℕ) (A : Lang) : Bool :=
  let (_, _, C, _, _, _, _) := decodeRed7 e
  let q := qBound α C n
  let m := shortLen α C n
  let bucket := findBucket (simQ α e n) m q n
  let qs_s := shortQueries m (simQ α e n (bucket.getD 0 []))
  inMajRange (simQ α e n) (simE α e n) m bucket qs_s.length
    (maskOfBits bucket.length (fun i => A (bucket.getD i.1 [])))

/-- The class of languages `A` eventually trapped inside `bvm99InMajRangeA α e (stageLen α j) A`
for some sublinear-`tt` reduction code `e` and threshold `N₀`. -/
def bvm99MajTrappedSet (α : ℚ) : Set Lang :=
  {A : Lang | ∃ e N₀ : ℕ, ∀ j ≥ N₀, bvm99Guard α e (stageLen α j) = true →
    bvm99InMajRangeA α e (stageLen α j) A = true}

/-- Stage-`j` betting martingale for `bvm99MajTrappedSet α` at Cantor-encoded pair `idx = ⟨e, N₀⟩`. -/
def majStageD (α : ℚ) (idx j : ℕ) : RatMartingale :=
  let e := cantorFst idx
  let N₀ := cantorSnd idx
  let n := stageLen α j
  if N₀ ≤ j ∧ bvm99Guard α e n = true then
    let (_, _, C, _, _, _, _) := decodeRed7 e
    let q := qBound α C n
    let m := shortLen α C n
    let bucket := findBucket (simQ α e n) m q n
    let qs_s := shortQueries m (simQ α e n (bucket.getD 0 []))
    querySubsetMartingale bucket (fun a =>
      inMajRange (simQ α e n) (simE α e n) m bucket qs_s.length (maskOfBits bucket.length a))
  else fun _ => 1

/-- Product martingale for `bvm99MajTrappedSet α` at `idx = ⟨e, N₀⟩`. -/
def majStageMart (α : ℚ) (idx : ℕ) : RatMartingale :=
  stageProductMartingale (majStageD α idx) (fun m => Nat.log 2 (m + 1) + 1)

/-- `majStageMart α idx` is an exact rational martingale, and succeeds on every language trapped
by `(cantorFst idx, cantorSnd idx)`. -/
theorem majStageMart_spec {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) (idx : ℕ) :
    IsMartingale (majStageMart α idx) ∧
    (∀ A : Lang, (∀ j ≥ cantorSnd idx, bvm99Guard α (cantorFst idx) (stageLen α j) = true →
      bvm99InMajRangeA α (cantorFst idx) (stageLen α j) A = true) →
      Succeeds (majStageMart α idx) A) := by
  set e := cantorFst idx; set N₀ := cantorSnd idx
  let act : ℕ → Bool := fun j => decide (N₀ ≤ j) && bvm99Guard α e (stageLen α j)
  let lo : ℕ → ℕ := fun j => 2 ^ stageLen α j - 1
  let hi : ℕ → ℕ := fun j => 2 ^ (stageLen α j + 1) - 1
  have hact_iff : ∀ j, act j = true ↔ N₀ ≤ j ∧ bvm99Guard α e (stageLen α j) = true := fun j => by
    simp [act]
  have hmart : IsMartingale (majStageMart α idx) := by
    refine isMartingale_activeStageProduct (lo := lo) (hi := hi) (active := act) ?_ ?_ ?_ ?_ ?_ ?_
    · intro j
      unfold majStageD; dsimp only [e, N₀]
      split_ifs with h
      · exact (isMartingale_querySubsetMartingale (bvm99Guard_bucket_spec hα0 hα1 h.2).2.1 _).1
      · exact isMartingale_const (by norm_num)
    · intro j hj w
      unfold majStageD
      have hn : ¬ (cantorSnd idx ≤ j ∧ bvm99Guard α (cantorFst idx) (stageLen α j) = true) := fun h => by
        have := (hact_iff j).mpr h; rw [hj] at this; cases this
      simp only [hn, ↓reduceIte]
    · intro j₁ j₂ hlt _ _
      have h1 : stageLen α j₁ + 1 ≤ stageLen α j₂ := (stageLen_strictMono α) hlt
      have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h1
      dsimp only [hi, lo]; omega
    · intro j hj
      have h := (hact_iff j).mp hj
      have hbk := bvm99Guard_bucket_spec hα0 hα1 h.2
      have hqm := isMartingale_querySubsetMartingale hbk.2.1
        (fun a => inMajRange (simQ α e (stageLen α j)) (simE α e (stageLen α j))
          (shortLen α (decodeRed7 e).2.2.1 (stageLen α j))
          (findBucket (simQ α e (stageLen α j)) (shortLen α (decodeRed7 e).2.2.1 (stageLen α j))
            (qBound α (decodeRed7 e).2.2.1 (stageLen α j)) (stageLen α j))
          (shortQueries (shortLen α (decodeRed7 e).2.2.1 (stageLen α j))
            (simQ α e (stageLen α j) ((findBucket (simQ α e (stageLen α j))
              (shortLen α (decodeRed7 e).2.2.1 (stageLen α j))
              (qBound α (decodeRed7 e).2.2.1 (stageLen α j)) (stageLen α j)).getD 0 []))).length
          (maskOfBits _ a))
      have hlo_hi : lo j ≤ hi j := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_succ (stageLen α j))
        dsimp only [lo, hi]; omega
      refine ⟨hlo_hi, fun w hw => ?_, fun w b hw => ?_⟩
      · unfold majStageD; simp only [e, N₀, h, and_self, ↓reduceIte]
        exact hqm.2.1 (lo j) w (fun y hy => by
          have hyl := hbk.2.2.1 y hy; have hwb := (wordToNat_bounds y).1
          rw [hyl] at hwb; dsimp only [lo]; omega) hw
      · unfold majStageD; simp only [e, N₀, h, and_self, ↓reduceIte]
        exact hqm.2.2.1 (hi j) w b (fun y hy => by
          have hyl := hbk.2.2.1 y hy; have hwb := (wordToNat_bounds y).2
          rw [hyl] at hwb; dsimp only [hi]; omega) hw
    · intro m; exact Nat.succ_le_succ (Nat.log_mono_right (by omega))
    · intro m j hj _
      have h1 : j + 4 ≤ stageLen α j := (stageLen_props α j).2.2
      have h2 : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (m + 1)
      have h3 : 2 ^ (Nat.log 2 (m + 1) + 2) ≤ 2 ^ stageLen α j :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : 2 ^ (Nat.log 2 (m + 1) + 2) = 2 * 2 ^ (Nat.log 2 (m + 1) + 1) := by rw [pow_succ']
      dsimp only [lo]; omega
  refine ⟨hmart, fun A htrap B => ?_⟩
  obtain ⟨N₁, hN₁⟩ := (bvm99Guard_spec hα0 hα1 e 0).2
  let r : ℕ := B.num.toNat + 1
  have hr : B ≤ (2 : ℚ) ^ r := rat_le_two_pow_nat B
  let J₀ := max N₀ N₁
  let m := hi (J₀ + r)
  have hK_ge : J₀ + r < Nat.log 2 (m + 1) + 1 := by
    have hm1 : m + 1 = 2 ^ (stageLen α (J₀ + r) + 1) := by
      dsimp only [m, hi]; have : 1 ≤ 2 ^ (stageLen α (J₀ + r) + 1) := Nat.one_le_two_pow; omega
    rw [hm1, Nat.log_pow (by omega : 1 < 2)]
    have := (stageLen_props α (J₀ + r)).2.2; omega
  have hfac_ge2_of : ∀ j, N₀ ≤ j → bvm99Guard α e (stageLen α j) = true → j ≤ J₀ + r →
      (2 : ℚ) ≤ majStageD α idx j (charPrefix A m) := by
    intro j hjN hgn hjle
    have htr := htrap j hjN hgn
    have hbk := bvm99Guard_bucket_spec hα0 hα1 hgn
    rcases hdec : decodeRed7 e with ⟨code_q, code_e, C, cq, kq, ce, ke⟩
    rw [hdec] at hbk
    dsimp only at hbk
    set q := qBound α C (stageLen α j)
    set sl := shortLen α C (stageLen α j)
    set bkt := findBucket (simQ α e (stageLen α j)) sl q (stageLen α j)
    set qs_s := shortQueries sl (simQ α e (stageLen α j) (bkt.getD 0 []))
    have hdiag := bvm99_majority_diagonalization_lemma (simQ α e (stageLen α j))
      (simE α e (stageLen α j)) sl bkt qs_s.length hbk.2.2.2.2.2.1
    have hqm := isMartingale_querySubsetMartingale hbk.2.1
      (fun a => inMajRange (simQ α e (stageLen α j)) (simE α e (stageLen α j))
        sl bkt qs_s.length (maskOfBits bkt.length a))
    unfold majStageD
    have htr' : inMajRange (simQ α e (stageLen α j)) (simE α e (stageLen α j)) sl bkt qs_s.length
        (maskOfBits bkt.length (fun i => A (bkt.getD i.1 []))) = true := by
      unfold bvm99InMajRangeA at htr; rw [hdec] at htr; exact htr
    simp only [e, N₀, hjN, hgn, and_self, ↓reduceIte]
    rw [hdec]; dsimp only
    have hhi_le : hi j ≤ m := by
      have := (stageLen_strictMono α).monotone hjle
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ this)
      dsimp only [m, hi]; omega
    refine hqm.2.2.2 (hi j) (charPrefix A m) (fun y hy => by
      have hyl := hbk.2.2.1 y hy; have hwb := (wordToNat_bounds y).2
      rw [hyl] at hwb; dsimp only [hi]; omega)
      (by simpa [charPrefix_length] using hhi_le) ?_ hdiag.1
    have hfun : (fun i : Fin bkt.length => (charPrefix A m).getD (wordToNat bkt[i]) false) =
        (fun i : Fin bkt.length => A (bkt.getD i.1 [])) := by
      funext i
      have hyl := hbk.2.2.1 bkt[i] (List.getElem_mem i.2)
      have hwb := (wordToNat_bounds bkt[i]).2; rw [hyl] at hwb
      have hlt : wordToNat bkt[i] < m := lt_of_lt_of_le (by dsimp only [hi]; omega) hhi_le
      rw [charPrefix_getD A m _ hlt]
      simp [List.getD_eq_getElem?_getD]
    rw [hfun]; exact htr'
  have hfac_ge1 : ∀ j, (1 : ℚ) ≤ majStageD α idx j (charPrefix A m) := by
    intro j
    by_cases hact : N₀ ≤ j ∧ bvm99Guard α e (stageLen α j) = true
    · by_cases hjle : j ≤ J₀ + r
      · linarith [hfac_ge2_of j hact.1 hact.2 hjle]
      · have hlo_ge : m ≤ lo j := by
          have h1 : stageLen α (J₀ + r) + 1 ≤ stageLen α j := (stageLen_strictMono α) (by omega)
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h1
          dsimp only [m, hi, lo]; omega
        have hbk := bvm99Guard_bucket_spec hα0 hα1 hact.2
        rcases hdec : decodeRed7 e with ⟨code_q, code_e, C, cq, kq, ce, ke⟩
        rw [hdec] at hbk; dsimp only at hbk
        set q := qBound α C (stageLen α j)
        set sl := shortLen α C (stageLen α j)
        set bkt := findBucket (simQ α e (stageLen α j)) sl q (stageLen α j)
        set qs_s := shortQueries sl (simQ α e (stageLen α j) (bkt.getD 0 []))
        have hqm := isMartingale_querySubsetMartingale hbk.2.1
          (fun a => inMajRange (simQ α e (stageLen α j)) (simE α e (stageLen α j))
            sl bkt qs_s.length (maskOfBits bkt.length a))
        unfold majStageD
        simp only [e, N₀, hact.1, hact.2, and_self, ↓reduceIte]
        rw [hdec]; dsimp only
        rw [hqm.2.1 (lo j) (charPrefix A m) (fun y hy => by
          have hyl := hbk.2.2.1 y hy; have hwb := (wordToNat_bounds y).1
          rw [hyl] at hwb; dsimp only [lo]; omega)
          (by simpa [charPrefix_length] using hlo_ge)]
    · unfold majStageD; simp [e, N₀, hact]
  refine ⟨m, le_trans hr ?_⟩
  unfold majStageMart stageProductMartingale
  rw [charPrefix_length]
  let S := Finset.Ico J₀ (J₀ + r)
  have hsub : S ⊆ Finset.range (Nat.log 2 (m + 1) + 1) := fun j hj => by
    simp only [S, Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
  have hprod := finset_prod_ge_two_pow hsub (fun j _ => hfac_ge1 j) (fun j hj => by
    simp only [S, Finset.mem_Ico] at hj
    have hgn : bvm99Guard α e (stageLen α j) = true :=
      hN₁ _ (by have := (stageLen_props α j).2.2; omega)
    exact hfac_ge2_of j (le_trans (le_max_left _ _) hj.1) hgn (le_of_lt hj.2))
  simpa [S] using hprod

/-- Opaque-constant-safe helper `2 * c * P = c * (2 * P)`. -/
theorem nat_mul2_comm_assoc (c P : ℕ) : 2 * c * P = c * (2 * P) := by ring

/-- Opaque-constant-safe distribution helper `(k * c + d) * P = k * (c * P) + d * P`. -/
theorem nat_mul2_lin (k c d P : ℕ) : (k * c + d) * P = k * (c * P) + d * P := by ring

/-- Opaque-constant-safe helper `X * (c * X ^ 8 + 4 * X ^ 8) = c * X ^ 9 + 4 * X ^ 9`. -/
theorem nat_mul_pow8_add4 (X c : ℕ) :
    X * (c * X ^ 8 + 4 * X ^ 8) = c * X ^ 9 + 4 * X ^ 9 := by ring

/-- Opaque-constant-safe distribution helper for `majStageFactorProg` inner branch. -/
theorem nat_mul6_inner (p1 p2 p3 c1 c2 d P : ℕ) :
    (p1 + p2 + p3 + 10 * c1 + 40 * c2 + d) * P =
      p1 * P + p2 * P + p3 * P + 10 * (c1 * P) + 40 * (c2 * P) + d * P := by ring

/-- Opaque-constant-safe distribution helper for `majStageFactorConst`. -/
theorem nat_mul12_majFactor (p1 p2 p3 p4 p5 p6 c1 c2 c3 c4 c5 d P : ℕ) :
    (p1 + p2 + p3 + p4 + 2 * p5 + p6 + 40 * c1 + 40 * c2 + 80 * c3 + 40 * c4 + 80 * c5 + d) * P =
      p1 * P + p2 * P + p3 * P + p4 * P + 2 * (p5 * P) + p6 * P +
      40 * (c1 * P) + 40 * (c2 * P) + 80 * (c3 * P) + 40 * (c4 * P) + 80 * (c5 * P) + d * P := by ring

/-- Wrapper around `runsIn_inMajRangeRawProg` directly in terms of `stageParamsVal`, `simQ`, and `simE`. -/
theorem runsIn_inMajRangeRawProg_sim {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) {e n aMask : ℕ}
    (hg : bvm99Guard α e n = true) (ha : aMask ≤ 2 ^ n) :
    let C := (decodeRed7 e).2.2.1
    let q := qBound α C n
    let m := shortLen α C n
    let bucket := findBucket (simQ α e n) m q n
    let qs_s := shortQueries m (simQ α e n (bucket.getD 0 []))
    RunsIn (fun _ => false) inMajRangeRawProg
      [.pair (stageParamsVal α e n)
        (.pair (.list (bucket.map Val.word)) (.pair (.nat qs_s.length) (.nat aMask)))]
      (.bool (inMajRange (simQ α e n) (simE α e n) m bucket qs_s.length aMask))
      (inMajRangeRawConstPack.1 * (2 ^ n + 1) ^ 7) := by
  intro C q m bucket qs_s
  have hbk := bvm99Guard_bucket_spec hα0 hα1 hg
  have hb := bvm99Guard_B_bounds hα0 hα1 hg
  let d7 := decodeRed7 e
  let code_q := d7.1; let code_e := d7.2.1; let cq := d7.2.2.2.1; let kq := d7.2.2.2.2.1
  let ce := d7.2.2.2.2.2.1; let ke := d7.2.2.2.2.2.2
  have hdec : decodeRed7 e = (code_q, code_e, C, cq, kq, ce, ke) := rfl
  rw [hdec] at hbk hb; dsimp only at hbk hb
  have h0 := runsIn_inMajRangeRawProg code_q q (cq * cappedPow (n + 1) kq (2 ^ n))
    code_e (ce * cappedPow (n + q + 1) ke (2 ^ n)) m n (2 ^ n) qs_s.length aMask bucket
    hb.1 (le_trans (log2_le_self _) hb.2.2.1) (le_trans (log2_le_self _) hb.2.2.2.1)
    (le_trans hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1)
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (le_trans hb.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1)
    hb.2.2.2.2.2.2.2.2.2.2.1
    (le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ q)) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    hbk.2.2.2.2.2.2 (by rw [hbk.1]; exact le_trans (le_of_lt Nat.lt_two_pow_self) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun x hx => by have := hbk.2.2.1 x hx; have := hb.2.2.2.2.2.2.2.2.2.2.1; omega)
    (le_trans (log2_le_self aMask) ha)
  dsimp only at h0
  convert h0 using 2
  · congr 1
  · refine congrFun (congrFun (congrFun (congrFun (congrArg₂ inMajRange ?_ ?_) m) bucket) qs_s.length) aMask
    · funext x; unfold simQ; dsimp only [q, C, code_q, cq, kq, d7]
      cases evalProgAux (fun _ => false) (cq * cappedPow (n + 1) kq (2 ^ n))
          [.word x] (decodeWordProg code_q) with
      | none => rfl
      | some r => rcases r with ⟨⟨v, _⟩, _⟩; cases v <;> rfl
    · funext x bs; unfold simE; dsimp only [q, C, code_e, ce, ke, d7]
      cases evalProgAux (fun _ => false) (ce * cappedPow (n + q + 1) ke (2 ^ n))
          [.pair (.word x) (.word bs)] (decodeWordProg code_e) with
      | none => rfl
      | some r => rfl

/-- Closed 1-argument `WordProg` computing `majStageD α idx j w` from
`[.pair (.nat j) (.pair (.nat idx) (.word w))]` in polynomial time `O((|w| + 1) ^ 8)`. -/
def majStageFactorProg (α : ℚ) : WordProg :=
  .letIn (.unop .wordLen (.unop .snd (.unop .snd (.var 0))))
    -- env1: [W, inp]
    (.letIn (.unop .natLog2 (.binop .natAdd (.var 0) (.constNat 1)))
      -- env2: [L, W, inp]
      (.letIn (callPureProg cantorUnpairProg (polyFuelProg cantorUnpairConst 2 (.var 1))
          (.unop .fst (.unop .snd (.var 2))))
        -- env3: [(e, N₀), L, W, inp]
        (.letIn (callPureProg (cappedStageLenProg α.den)
            (polyFuelProg (cappedStageLenConstPack α.den).1 3 (.var 2))
            (.binop .mkPair (.unop .fst (.var 3)) (.var 1)))
          -- env4: [n, (e, N₀), L, W, inp]
          (.ite (.binop .boolAnd (.binop .natLe (.unop .snd (.var 1)) (.unop .fst (.var 4)))
              (.binop .natLe (.var 0) (.var 2)))
            (.ite (.binop .natLe (.unop .natPow2 (.var 0)) (.var 3))
              (.ite (callPureProg (bvm99GuardProg α) (polyFuelProg (2 * bvm99GuardConst α) 3 (.var 3))
                  (.binop .mkPair (.unop .fst (.var 1)) (.var 0)))
                (.letIn (callPureProg (stageSetupProg α) (polyFuelProg (stageSetupConstPack α).1 6 (.var 3))
                    (.binop .mkPair (.unop .fst (.var 1)) (.var 0)))
                  -- env5: [(params, (bucket, qs_s)), n, (e, N₀), L, W, inp]
                  (.letIn (foldWordProg (.unop .natPow2 (.unop .listLen (.unop .fst (.unop .snd (.var 0)))))
                      -- envA: [aMask, acc, setup, n, (e, N₀), L, W, inp]
                      (callPureProg inMajRangeRawProg (polyFuelProg inMajRangeRawConstPack.1 7 (.var 6))
                        (.binop .mkPair (.unop .fst (.var 2))
                          (.binop .mkPair (.unop .fst (.unop .snd (.var 2)))
                            (.binop .mkPair (.unop .listLen (.unop .snd (.unop .snd (.var 2)))) (.var 0))))))
                    -- env6: [tb, setup, n, (e, N₀), L, W, inp]
                    (callPureProg querySubsetMartProg (polyFuelProg 512 4 (.var 5))
                      (.binop .mkPair
                        (.binop .mkPair (.unop .fst (.unop .snd (.var 1))) (.var 0))
                        (.unop .snd (.unop .snd (.var 6)))))))
                (.unop .ratOfNat (.constNat 1)))
              (.unop .ratOfNat (.constNat 1)))
            (.unop .ratOfNat (.constNat 1))))))

/-- Subtype-packed degree-8 fuel constant for `majStageFactorProg α`. -/
def majStageFactorConstPack (α : ℚ) : { n : ℕ // n =
    progCodeSize cantorUnpairProg + progCodeSize (cappedStageLenProg α.den) +
      progCodeSize (bvm99GuardProg α) + progCodeSize (stageSetupProg α) +
      2 * progCodeSize inMajRangeRawProg + progCodeSize querySubsetMartProg +
      40 * cantorUnpairConst + 40 * (cappedStageLenConstPack α.den).1 + 80 * bvm99GuardConst α +
      40 * (stageSetupConstPack α).1 + 80 * inMajRangeRawConstPack.1 + 131072 } :=
  ⟨progCodeSize cantorUnpairProg + progCodeSize (cappedStageLenProg α.den) +
    progCodeSize (bvm99GuardProg α) + progCodeSize (stageSetupProg α) +
    2 * progCodeSize inMajRangeRawProg + progCodeSize querySubsetMartProg +
    40 * cantorUnpairConst + 40 * (cappedStageLenConstPack α.den).1 + 80 * bvm99GuardConst α +
    40 * (stageSetupConstPack α).1 + 80 * inMajRangeRawConstPack.1 + 131072, rfl⟩

/-- `majStageFactorProg α` is oracle-free. -/
theorem majStageFactorProg_isOracleFree (α : ℚ) : (majStageFactorProg α).IsOracleFree := by
  unfold majStageFactorProg foldWordProg
  dsimp only [WordProg.IsOracleFree]
  refine ⟨trivial, ⟨trivial, trivial⟩,
    callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) trivial,
    callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) ⟨trivial, trivial⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩,
      ⟨callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) ⟨trivial, trivial⟩,
        ⟨callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) ⟨trivial, trivial⟩,
          ⟨trivial, trivial, ⟨trivial,
            callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial)
              ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, trivial⟩⟩,
          callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) ⟨⟨trivial, trivial⟩, trivial⟩⟩,
        trivial⟩,
      trivial⟩,
    trivial⟩

/-- Degree-8 polynomial fuel bound for `majStageFactorProg α` when `idx ≤ w.length` and
`j < Nat.log 2 (w.length + 1) + 1`. -/
theorem runsIn_majStageFactorProg {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) {idx j : ℕ} {w : List Bool}
    (hidx : idx ≤ w.length) (hj : j < Nat.log 2 (w.length + 1) + 1) :
    RunsIn (fun _ => false) (majStageFactorProg α) [.pair (.nat j) (.pair (.nat idx) (.word w))]
      (.rat (majStageD α idx j w)) ((majStageFactorConstPack α).1 * (w.length + 1) ^ 8) := by
  set W := w.length; set L := Nat.log 2 (W + 1)
  set e := cantorFst idx; set N₀ := cantorSnd idx
  set n := cappedStageLen α.den j L
  have h1W : 1 ≤ W + 1 := by omega
  have hstepW : ∀ k, (W + 1) ^ k ≤ (W + 1) ^ (k + 1) := fun k => Nat.pow_le_pow_right h1W (Nat.le_succ k)
  have hW1 : 1 ≤ (W + 1) ^ 8 := Nat.one_le_pow _ _ h1W
  have hW_p1 : W + 1 ≤ (W + 1) ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right h1W (by omega : 1 ≤ 2)
  have hW_p2 : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := hstepW 2
  have hW_p3 : (W + 1) ^ 3 ≤ (W + 1) ^ 4 := hstepW 3
  have hW_p4 : (W + 1) ^ 4 ≤ (W + 1) ^ 5 := hstepW 4
  have hW_p5 : (W + 1) ^ 5 ≤ (W + 1) ^ 6 := hstepW 5
  have hW_p6 : (W + 1) ^ 6 ≤ (W + 1) ^ 7 := hstepW 6
  have hW_p7 : (W + 1) ^ 7 ≤ (W + 1) ^ 8 := hstepW 7
  have hL_le : L ≤ W := by
    have := Nat.log_lt_of_lt_pow (by omega : W + 1 ≠ 0) (Nat.lt_two_pow_self (n := W + 1))
    dsimp only [L]; omega
  have hjW : j ≤ W := by omega
  have heW : e ≤ W := le_trans (cantor_spec 0 0 idx).2.2.1 hidx
  have hN0W : N₀ ≤ W := le_trans (cantor_spec 0 0 idx).2.2.2.1 hidx
  have hn_spec : n = min (stageLen α j) (L + 1) := cappedStageLen_spec α j L
  have hnW : n ≤ W + 1 := by omega
  let iw : Val := .pair (.nat idx) (.word w)
  let inp : Val := .pair (.nat j) iw
  have hvs_w : valSize (.word w) = W + 1 := by simp [valSize, W]
  have hvs_idx := valSize_nat_le_of_le hidx
  have hvs_j := valSize_nat_le_of_le hjW
  have hvs_W := valSize_nat_le_of_le (le_refl W)
  have hvs_L := valSize_nat_le_of_le hL_le
  have hvs_e := valSize_nat_le_of_le heW
  have hvs_N0 := valSize_nat_le_of_le hN0W
  have hvs_n : valSize (.nat n) ≤ W + 2 := valSize_nat_le_of_le hnW
  have hvs_p : valSize (.pair (.nat e) (.nat N₀)) ≤ 2 * W + 3 := by rw [valSize_pair]; omega
  have hvs_iw : valSize iw ≤ 2 * W + 3 := by dsimp only [iw]; rw [valSize_pair, hvs_w]; omega
  have hvs_inp : valSize inp ≤ 3 * W + 5 := by dsimp only [inp]; rw [valSize_pair]; omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hW_e := runsIn_wordLen (runsIn_snd (runsIn_snd hv0))
  let env1 := [Val.nat W, inp]
  have h1v0 : RunsIn (fun _ => false) (.var 0) env1 (.nat W) (valSize (.nat W) + 1) := runsIn_var_eq rfl
  have hL_e := runsIn_unop (op := .natLog2) (runsIn_natAdd h1v0 (runsIn_constNat _ env1 1))
  simp only [evalUnaryOp] at hL_e
  let env2 := [Val.nat L, Val.nat W, inp]
  have h2v1 : RunsIn (fun _ => false) (.var 1) env2 (.nat W) (valSize (.nat W) + 1) := runsIn_var_eq rfl
  have h2v2 : RunsIn (fun _ => false) (.var 2) env2 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hcu_inner : RunsIn (fun _ => false) cantorUnpairProg [.nat idx] (.pair (.nat e) (.nat N₀))
      (cantorUnpairConst * (W + 1) ^ 2) :=
    runsIn_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (runsIn_cantorUnpairProg idx)
  have hcu := runsIn_callPureProg_le (runsIn_polyFuelProg h2v1 cantorUnpairConst 2)
    (runsIn_fst (runsIn_snd h2v2)) hcu_inner
  let env3 := [Val.pair (.nat e) (.nat N₀), Val.nat L, Val.nat W, inp]
  have h3v1 : RunsIn (fun _ => false) (.var 1) env3 (.nat L) (valSize (.nat L) + 1) := runsIn_var_eq rfl
  have h3v2 : RunsIn (fun _ => false) (.var 2) env3 (.nat W) (valSize (.nat W) + 1) := runsIn_var_eq rfl
  have h3v3 : RunsIn (fun _ => false) (.var 3) env3 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hcsl := runsIn_callPureProg_le (runsIn_polyFuelProg h3v2 (cappedStageLenConstPack α.den).1 3)
    (runsIn_mkPair (runsIn_fst h3v3) h3v1) (runsIn_cappedStageLenProg_le α.den j L W hjW hL_le)
  let env4 := [Val.nat n, Val.pair (.nat e) (.nat N₀), Val.nat L, Val.nat W, inp]
  have h4v0 : RunsIn (fun _ => false) (.var 0) env4 (.nat n) (valSize (.nat n) + 1) := runsIn_var_eq rfl
  have h4v1 : RunsIn (fun _ => false) (.var 1) env4 (.pair (.nat e) (.nat N₀))
      (valSize (.pair (.nat e) (.nat N₀)) + 1) := runsIn_var_eq rfl
  have h4v2 : RunsIn (fun _ => false) (.var 2) env4 (.nat L) (valSize (.nat L) + 1) := runsIn_var_eq rfl
  have h4v3 : RunsIn (fun _ => false) (.var 3) env4 (.nat W) (valSize (.nat W) + 1) := runsIn_var_eq rfl
  have h4v4 : RunsIn (fun _ => false) (.var 4) env4 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hcond1 := runsIn_boolAnd (runsIn_natLe (runsIn_snd h4v1) (runsIn_fst h4v4)) (runsIn_natLe h4v0 h4v2)
  have hr1_4 := runsIn_ratOfNat (runsIn_constNat (fun _ => false) env4 1)
  simp only [Nat.cast_one] at hr1_4
  have hite1 := runsIn_ite hcond1
    (fun hc1 => by
      have hc1' := Bool.and_eq_true_iff.mp hc1
      have hN0j : N₀ ≤ j := of_decide_eq_true hc1'.1
      have hnL : n ≤ L := of_decide_eq_true hc1'.2
      have hns : n = stageLen α j := by omega
      have hcond_2n := runsIn_natLe (runsIn_natPow2 h4v0) h4v3
      exact runsIn_ite hcond_2n
        (fun hc_2n => by
          have h2nW : 2 ^ n ≤ W := of_decide_eq_true hc_2n
          have hg_inner : RunsIn (fun _ => false) (bvm99GuardProg α) [.pair (.nat e) (.nat n)]
              (.bool (bvm99Guard α e n)) (2 * bvm99GuardConst α * (W + 1) ^ 3) := by
            refine runsIn_mono ?_ (runsIn_bvm99GuardProg α e n)
            have h1 : Nat.log 2 e ≤ (W + 1) ^ 3 := le_trans (log2_le_self e) (by omega)
            have h2 : (2 ^ n + 1) ^ 3 ≤ (W + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
            have h3 := nat_mul2_comm_assoc (bvm99GuardConst α) ((W + 1) ^ 3)
            rw [h3]; exact Nat.mul_le_mul_left _ (by omega)
          have hcond2 := runsIn_callPureProg_le (runsIn_polyFuelProg h4v3 (2 * bvm99GuardConst α) 3)
            (runsIn_mkPair (runsIn_fst h4v1) h4v0) hg_inner
          exact runsIn_ite hcond2
            (fun hg => by
              have hbk := bvm99Guard_bucket_spec hα0 hα1 hg
              have hb := bvm99Guard_B_bounds hα0 hα1 hg
              let d7 := decodeRed7 e
              let code_q := d7.1; let code_e := d7.2.1; let C := d7.2.2.1
              let cq := d7.2.2.2.1; let kq := d7.2.2.2.2.1
              let ce := d7.2.2.2.2.2.1; let ke := d7.2.2.2.2.2.2
              have hdec : decodeRed7 e = (code_q, code_e, C, cq, kq, ce, ke) := rfl
              rw [hdec] at hbk hb
              dsimp only at hbk hb
              let q := qBound α C n; let m := shortLen α C n
              let bucket := findBucket (simQ α e n) m q n
              let qs_s := shortQueries m (simQ α e n (bucket.getD 0 []))
              have hst_inner : RunsIn (fun _ => false) (stageSetupProg α) [.pair (.nat e) (.nat n)]
                  (.pair (stageParamsVal α e n) (.pair (.list (bucket.map Val.word)) (.list (qs_s.map Val.word))))
                  ((stageSetupConstPack α).1 * (W + 1) ^ 6) := by
                have h0 := runsIn_stageSetupProg hα0 hα1 hg
                rw [hdec] at h0; dsimp only at h0
                exact runsIn_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)) h0
              have hst := runsIn_callPureProg_le (runsIn_polyFuelProg h4v3 (stageSetupConstPack α).1 6)
                (runsIn_mkPair (runsIn_fst h4v1) h4v0) hst_inner
              let setupVal := Val.pair (stageParamsVal α e n)
                (.pair (.list (bucket.map Val.word)) (.list (qs_s.map Val.word)))
              have hvs_par : valSize (stageParamsVal α e n) ≤ 10 * (W + 1) + 12 :=
                le_trans (valSize_stageParamsVal hα0 hα1 hg) (by omega)
              have hvs_bkt : valSize (.list (bucket.map Val.word)) ≤ (W + 1) ^ 2 :=
                valSize_wordList_le_sq (by rw [hbk.1]; have := hb.2.2.2.2.2.2.2.2.2.2.2.1; omega)
                  (fun x hx => by have := hbk.2.2.1 x hx; omega)
              have hvs_qss : valSize (.list (qs_s.map Val.word)) ≤ (W + 1) ^ 2 :=
                valSize_wordList_le_sq
                  (by have hql : qs_s.length ≤ q := hbk.2.2.2.2.1; have := hb.2.2.2.2.2.2.2.2.2.1; omega)
                  (fun y hy => by
                    have h1 := (((shortLongQueries_spec m (simQ α e n (bucket.getD 0 []))).2.2.1 y).mp hy).2
                    have := hb.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
              have hvs_bqp : valSize (.pair (.list (bucket.map Val.word)) (.list (qs_s.map Val.word))) ≤
                  2 * (W + 1) ^ 2 + 1 := by rw [valSize_pair]; omega
              have hvs_setup : valSize setupVal ≤ 2 * (W + 1) ^ 2 + 10 * (W + 1) + 14 := by
                dsimp only [setupVal]; rw [valSize_pair]; omega
              let env5 := setupVal :: env4
              have h5v0 : RunsIn (fun _ => false) (.var 0) env5 setupVal (valSize setupVal + 1) := runsIn_var_eq rfl
              have hlim5 := runsIn_natPow2 (runsIn_listLen (runsIn_fst (runsIn_snd h5v0)))
              rw [List.length_map] at hlim5
              let bitFn : ℕ → Bool := fun aMask =>
                inMajRange (simQ α e n) (simE α e n) m bucket qs_s.length aMask
              have htb := runsIn_foldWordProg bitFn hlim5
                (cb := (progCodeSize inMajRangeRawProg + 40 * inMajRangeRawConstPack.1 + 16384) * (W + 1) ^ 7)
                (fun aMask ha acc _ => by
                  let envA : List Val := .nat aMask :: .word acc :: env5
                  have hav0 : RunsIn (fun _ => false) (.var 0) envA (.nat aMask) (valSize (.nat aMask) + 1) :=
                    runsIn_var_eq rfl
                  have hav2 : RunsIn (fun _ => false) (.var 2) envA setupVal (valSize setupVal + 1) :=
                    runsIn_var_eq rfl
                  have hav6 : RunsIn (fun _ => false) (.var 6) envA (.nat W) (valSize (.nat W) + 1) :=
                    runsIn_var_eq rfl
                  have ha_le : aMask ≤ 2 ^ n := le_trans (le_of_lt ha)
                    (by rw [hbk.1]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                  have hinm_inner : RunsIn (fun _ => false) inMajRangeRawProg
                      [.pair (stageParamsVal α e n)
                        (.pair (.list (bucket.map Val.word)) (.pair (.nat qs_s.length) (.nat aMask)))]
                      (.bool (bitFn aMask)) (inMajRangeRawConstPack.1 * (W + 1) ^ 7) :=
                    runsIn_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 7))
                      (runsIn_inMajRangeRawProg_sim hα0 hα1 hg ha_le)
                  have hlen_qs := runsIn_listLen (runsIn_snd (runsIn_snd hav2))
                  rw [List.length_map] at hlen_qs
                  have hcall := runsIn_callPureProg_le (runsIn_polyFuelProg hav6 inMajRangeRawConstPack.1 7)
                    (runsIn_mkPair (runsIn_fst hav2) (runsIn_mkPair (runsIn_fst (runsIn_snd hav2))
                      (runsIn_mkPair hlen_qs hav0))) hinm_inner
                  refine runsIn_mono ?_ hcall
                  clear hv0 hW_e hL_e hcu hcu_inner hcsl h4v0 h4v1 h4v2 h4v3 h4v4 hcond1 hr1_4 hcond_2n
                    hg_inner hcond2 hst_inner hst h5v0 hlim5 hav0 hav2 hav6 hinm_inner hlen_qs hcall
                  have hvs_a : valSize (.nat aMask) ≤ W + 1 := valSize_nat_le_of_le (by omega)
                  have hvs_ql : valSize (.nat qs_s.length) ≤ W + 1 :=
                    valSize_nat_le_of_le
                      (by have hql : qs_s.length ≤ q := hbk.2.2.2.2.1; have := hb.2.2.2.2.2.2.2.2.2.1; omega)
                  have hvs_pa1 := valSize_pair_le hvs_ql hvs_a
                  have hvs_pa2 := valSize_pair_le hvs_bkt hvs_pa1
                  have hvs_pa3 := valSize_pair_le hvs_par hvs_pa2
                  have hpf := polyFuelProg_cost_simple (cn := valSize (.nat W) + 1) (n := W)
                    (c := inMajRangeRawConstPack.1) (k := 7) (A := 2) (P := (W + 1) ^ 7)
                    (by omega) (by omega) (by omega) (by omega)
                  have hpf' := nat_polyFuel_split inMajRangeRawConstPack.1 (2 + 1)
                    (7 * (2 * 2 + 3 * 7 * 2 + 10)) 12 ((W + 1) ^ 7)
                  have h404 : 7 * (2 * 2 + 3 * 7 * 2 + 10) + 12 = 404 := by decide
                  rw [h404] at hpf'; rw [hpf'] at hpf
                  have hpc : progCodeSize inMajRangeRawProg ≤ progCodeSize inMajRangeRawProg * (W + 1) ^ 7 :=
                    Nat.le_mul_of_pos_right _ (by omega)
                  have hd := nat_mul3_add (progCodeSize inMajRangeRawProg) 40
                    inMajRangeRawConstPack.1 16384 ((W + 1) ^ 7)
                  rw [hd]
                  generalize progCodeSize inMajRangeRawProg = pI, inMajRangeRawConstPack.1 = cI at hpf hpc ⊢
                  omega)
              let tb := (List.range (2 ^ bucket.length)).map bitFn
              let env6 := Val.word tb :: env5
              have h6v0 : RunsIn (fun _ => false) (.var 0) env6 (.word tb) (valSize (.word tb) + 1) := runsIn_var_eq rfl
              have h6v1 : RunsIn (fun _ => false) (.var 1) env6 setupVal (valSize setupVal + 1) := runsIn_var_eq rfl
              have h6v5 : RunsIn (fun _ => false) (.var 5) env6 (.nat W) (valSize (.nat W) + 1) := runsIn_var_eq rfl
              have h6v6 : RunsIn (fun _ => false) (.var 6) env6 inp (valSize inp + 1) := runsIn_var_eq rfl
              have hqm_inner : RunsIn (fun _ => false) querySubsetMartProg
                  [.pair (.pair (.list (bucket.map Val.word)) (.word tb)) (.word w)]
                  (.rat (querySubsetMartingale bucket (fun a =>
                    inMajRange (simQ α e n) (simE α e n) m bucket qs_s.length (maskOfBits bucket.length a)) w))
                  (512 * (W + 1) ^ 4) := by
                refine runsIn_mono ?_ (runsIn_querySubsetMartProg bucket
                  (fun a => inMajRange (simQ α e n) (simE α e n) m bucket qs_s.length (maskOfBits bucket.length a))
                  tb w (2 ^ n) hb.1 (by rw [hbk.1]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                  (fun x hx => by have := hbk.2.2.1 x hx; omega) (by simp [tb])
                  (fun a ha => by
                    simp only [tb, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha,
                      Option.map_some, Option.getD_some, bitFn]
                    rw [(maskOfBits_spec bucket.length (fun _ => false)).2.2 a ha]))
                have h1 : (2 ^ n + 1) ^ 4 ≤ (W + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
                have h2 : (2 ^ n + 1) * (W + 1) ≤ (W + 1) ^ 4 := by
                  have h3 : (W + 1) * (W + 1) = (W + 1) ^ 2 := by ring
                  calc (2 ^ n + 1) * (W + 1) ≤ (W + 1) * (W + 1) := Nat.mul_le_mul_right _ (by omega)
                    _ = (W + 1) ^ 2 := h3
                    _ ≤ (W + 1) ^ 4 := by omega
                have hW_def : w.length = W := rfl
                rw [hW_def, Nat.mul_assoc 32 (2 ^ n + 1) (W + 1)]; omega
              have hqm := runsIn_callPureProg_le (runsIn_polyFuelProg h6v5 512 4)
                (runsIn_mkPair (runsIn_mkPair (runsIn_fst (runsIn_snd h6v1)) h6v0)
                  (runsIn_snd (runsIn_snd h6v6))) hqm_inner
              -- Normalize inner branch cost to a clean degree-8 bound
              refine runsIn_mono (c₂ := (progCodeSize (stageSetupProg α) + progCodeSize inMajRangeRawProg +
                  progCodeSize querySubsetMartProg + 10 * (stageSetupConstPack α).1 +
                  40 * inMajRangeRawConstPack.1 + 32768) * (W + 1) ^ 8) ?_
                (runsIn_letIn hst (runsIn_letIn htb hqm))
              clear hv0 hW_e hL_e hcu hcu_inner hcsl h4v0 h4v1 h4v2 h4v3 h4v4 hcond1 hr1_4 hcond_2n
                hg_inner hcond2 hst_inner hst h5v0 hlim5 htb h6v0 h6v1 h6v5 h6v6 hqm_inner hqm
              have h2b_le : 2 ^ bucket.length ≤ W :=
                le_trans (by rw [hbk.1]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h2nW
              have hvs_bl : valSize (.nat bucket.length) ≤ W + 1 :=
                valSize_nat_le_of_le (by rw [hbk.1]; omega)
              have hvs_2b : valSize (.nat (2 ^ bucket.length)) ≤ W + 1 := valSize_nat_le_of_le h2b_le
              have hvs_tb : valSize (.word tb) ≤ W + 1 := by
                simp only [valSize, tb, List.length_map, List.length_range]; omega
              have hvs_en : valSize (.pair (.nat e) (.nat n)) ≤ 2 * W + 4 := by rw [valSize_pair]; omega
              have hvs_bt := valSize_pair_le hvs_bkt hvs_tb
              have hvs_qma := valSize_pair_le hvs_bt (by omega : valSize (.word w) ≤ W + 1)
              have hpf_st := polyFuelProg_cost_simple (cn := valSize (.nat W) + 1) (n := W)
                (c := (stageSetupConstPack α).1) (k := 6) (A := 2) (P := (W + 1) ^ 6)
                (by omega) (by omega) (by omega) (by omega)
              have hpf_st' := nat_polyFuel_split (stageSetupConstPack α).1 (2 + 1)
                (6 * (2 * 2 + 3 * 6 * 2 + 10)) 12 ((W + 1) ^ 6)
              have h312 : 6 * (2 * 2 + 3 * 6 * 2 + 10) + 12 = 312 := by decide
              rw [h312] at hpf_st'; rw [hpf_st'] at hpf_st
              have hpf_qm := polyFuelProg_cost_simple (cn := valSize (.nat W) + 1) (n := W)
                (c := 512) (k := 4) (A := 2) (P := (W + 1) ^ 4)
                (by omega) (by omega) (by omega) (by omega)
              have hpf_qm' : (512 * (2 + 1) + 4 * (2 * 2 + 3 * 4 * 2 + 10) + 12) * (W + 1) ^ 4 =
                  1700 * (W + 1) ^ 4 := by ring
              rw [hpf_qm'] at hpf_qm
              have hmul_tb : 2 ^ bucket.length * ((progCodeSize inMajRangeRawProg + 40 * inMajRangeRawConstPack.1 +
                  16384) * (W + 1) ^ 7 + 2 * 2 ^ bucket.length + 12) ≤
                  (progCodeSize inMajRangeRawProg + 40 * inMajRangeRawConstPack.1 + 16400) * (W + 1) ^ 8 := by
                have h1 : (progCodeSize inMajRangeRawProg + 40 * inMajRangeRawConstPack.1 + 16384) * (W + 1) ^ 7 +
                    2 * 2 ^ bucket.length + 12 ≤
                    (progCodeSize inMajRangeRawProg + 40 * inMajRangeRawConstPack.1 + 16400) * (W + 1) ^ 7 := by
                  rw [nat_mul3_add _ 40 _ 16384, nat_mul3_add _ 40 _ 16400]
                  generalize progCodeSize inMajRangeRawProg = pI, inMajRangeRawConstPack.1 = cI
                  omega
                calc 2 ^ bucket.length * _ ≤ (W + 1) * ((progCodeSize inMajRangeRawProg +
                      40 * inMajRangeRawConstPack.1 + 16400) * (W + 1) ^ 7) := Nat.mul_le_mul (by omega) h1
                  _ = (progCodeSize inMajRangeRawProg + 40 * inMajRangeRawConstPack.1 + 16400) * (W + 1) ^ 8 := by
                      rw [Nat.mul_left_comm, ← pow_succ']
              rw [nat_mul3_add (progCodeSize inMajRangeRawProg) 40
                inMajRangeRawConstPack.1 16400 ((W + 1) ^ 8)] at hmul_tb
              have hp_st : progCodeSize (stageSetupProg α) ≤ progCodeSize (stageSetupProg α) * (W + 1) ^ 8 :=
                Nat.le_mul_of_pos_right _ hW1
              have hp_qm : progCodeSize querySubsetMartProg ≤ progCodeSize querySubsetMartProg * (W + 1) ^ 8 :=
                Nat.le_mul_of_pos_right _ hW1
              have hc_st : (stageSetupConstPack α).1 * (W + 1) ^ 6 ≤ (stageSetupConstPack α).1 * (W + 1) ^ 8 :=
                Nat.mul_le_mul_left _ (by omega)
              have hinner_dist := nat_mul6_inner (progCodeSize (stageSetupProg α))
                (progCodeSize inMajRangeRawProg) (progCodeSize querySubsetMartProg)
                (stageSetupConstPack α).1 inMajRangeRawConstPack.1 32768 ((W + 1) ^ 8)
              rw [hinner_dist]
              dsimp only [iw] at hvs_iw
              generalize progCodeSize (stageSetupProg α) = pS, progCodeSize inMajRangeRawProg = pI,
                progCodeSize querySubsetMartProg = pQ, (stageSetupConstPack α).1 = cS, inMajRangeRawConstPack.1 = cI
                at hpf_st hmul_tb hp_st hp_qm hc_st ⊢
              generalize 2 ^ bucket.length * ((pI + 40 * cI + 16384) * (W + 1) ^ 7 +
                2 * 2 ^ bucket.length + 12) = MTB at hmul_tb ⊢
              omega)
            (fun _ => hr1_4))
        (fun _ => hr1_4))
    (fun _ => hr1_4)
  -- Match the output value with `.rat (majStageD α idx j w)`
  have hval_eq :
      (if (decide (N₀ ≤ j) && decide (n ≤ L)) = true then
        if decide (2 ^ n ≤ W) = true then
          if bvm99Guard α e n = true then
            Val.rat (querySubsetMartingale (findBucket (simQ α e n) (shortLen α (decodeRed7 e).2.2.1 n)
              (qBound α (decodeRed7 e).2.2.1 n) n) (fun a =>
                inMajRange (simQ α e n) (simE α e n) (shortLen α (decodeRed7 e).2.2.1 n)
                  (findBucket (simQ α e n) (shortLen α (decodeRed7 e).2.2.1 n)
                    (qBound α (decodeRed7 e).2.2.1 n) n)
                  (shortQueries (shortLen α (decodeRed7 e).2.2.1 n)
                    (simQ α e n ((findBucket (simQ α e n) (shortLen α (decodeRed7 e).2.2.1 n)
                      (qBound α (decodeRed7 e).2.2.1 n) n).getD 0 []))).length
                  (maskOfBits _ a)) w)
          else .rat 1
        else .rat 1
      else .rat 1) = .rat (majStageD α idx j w) := by
    by_cases hN0j : N₀ ≤ j
    · by_cases h2s : 2 ^ stageLen α j ≤ W
      · have hsL : stageLen α j ≤ L := by
          have : stageLen α j ≤ Nat.log 2 (W + 1) :=
            (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
          exact this
        have hn_eq : n = stageLen α j := by omega
        have hnL : n ≤ L := by omega
        have h2n : 2 ^ n ≤ W := by rw [hn_eq]; exact h2s
        simp only [hN0j, hnL, h2n, decide_true, Bool.and_self, ↓reduceIte]
        by_cases hg : bvm99Guard α e n = true
        · rw [hn_eq] at hg ⊢
          unfold majStageD
          simp only [e, N₀, hN0j, hg, and_self, ↓reduceIte]
        · have hgf : bvm99Guard α e (stageLen α j) = false := by
            rw [← hn_eq]; exact Bool.eq_false_iff.mpr hg
          unfold majStageD; simp only [e, hg, hgf, Bool.false_eq_true, and_false, ↓reduceIte]
      · have hnot_both : ¬ ((decide (N₀ ≤ j) && decide (n ≤ L)) = true ∧ decide (2 ^ n ≤ W) = true) := by
          rintro ⟨h1, h2⟩
          have hnL : n ≤ L := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2
          have h2n : 2 ^ n ≤ W := of_decide_eq_true h2
          have : n = stageLen α j := by omega
          rw [this] at h2n; exact h2s h2n
        have hlo : W ≤ 2 ^ stageLen α j - 1 := by omega
        have hmaj1 : majStageD α idx j w = 1 := by
          unfold majStageD; dsimp only [e, N₀]
          split_ifs with h
          · have hbk := bvm99Guard_bucket_spec hα0 hα1 h.2
            exact (isMartingale_querySubsetMartingale hbk.2.1 _).2.1 (2 ^ stageLen α j - 1) w
              (fun y hy => by have hyl := hbk.2.2.1 y hy; have := (wordToNat_bounds y).1; rw [hyl] at this; omega)
              hlo
          · rfl
        rw [hmaj1]
        split_ifs with ha hb
        · exact absurd ⟨ha, hb⟩ hnot_both
        · rfl
        · rfl
        · rfl
    · unfold majStageD; simp only [N₀, hN0j, decide_false, Bool.false_and, Bool.false_eq_true,
        false_and, ↓reduceIte]
  have hfull := runsIn_letIn hW_e (runsIn_letIn hL_e (runsIn_letIn hcu (runsIn_letIn hcsl hite1)))
  rw [hval_eq] at hfull
  refine runsIn_mono ?_ hfull
  clear hv0 hW_e hL_e hcu hcu_inner hcsl h4v0 h4v1 h4v2 h4v3 h4v4 hcond1 hr1_4 hite1 hval_eq hfull
  have hvs_W1 : valSize (.nat (W + 1)) ≤ W + 2 := valSize_nat_le_of_le (by omega)
  have hvs_2n : valSize (.nat (2 ^ n)) ≤ W + 2 := by
    have : Nat.log 2 (2 ^ n) = n := Nat.log_pow (by omega : 1 < 2) n
    simp only [valSize, this]; omega
  have hvs_n1 : valSize (.nat 1) = 1 := by simp [valSize]
  have hvs_r1 : valSize (.rat 1) = 2 := by simp [valSize]
  have hvs_en : valSize (.pair (.nat e) (.nat n)) ≤ 2 * W + 4 := by rw [valSize_pair]; omega
  have hvs_jL : valSize (.pair (.nat j) (.nat L)) ≤ 2 * W + 3 := by rw [valSize_pair]; omega
  have hpf_cu := polyFuelProg_cost_simple (cn := valSize (.nat W) + 1) (n := W)
    (c := cantorUnpairConst) (k := 2) (A := 2) (P := (W + 1) ^ 2) (by omega) (by omega) (by omega) (by omega)
  have hpf_cu' := nat_polyFuel_split cantorUnpairConst (2 + 1) (2 * (2 * 2 + 3 * 2 * 2 + 10)) 12 ((W + 1) ^ 2)
  have h64 : 2 * (2 * 2 + 3 * 2 * 2 + 10) + 12 = 64 := by decide
  rw [h64] at hpf_cu'; rw [hpf_cu'] at hpf_cu
  have hpf_csl := polyFuelProg_cost_simple (cn := valSize (.nat W) + 1) (n := W)
    (c := (cappedStageLenConstPack α.den).1) (k := 3) (A := 2) (P := (W + 1) ^ 3)
    (by omega) (by omega) (by omega) (by omega)
  have hpf_csl' := nat_polyFuel_split (cappedStageLenConstPack α.den).1 (2 + 1)
    (3 * (2 * 2 + 3 * 3 * 2 + 10)) 12 ((W + 1) ^ 3)
  have h108 : 3 * (2 * 2 + 3 * 3 * 2 + 10) + 12 = 108 := by decide
  rw [h108] at hpf_csl'; rw [hpf_csl'] at hpf_csl
  have hpf_g := polyFuelProg_cost_simple (cn := valSize (.nat W) + 1) (n := W)
    (c := 2 * bvm99GuardConst α) (k := 3) (A := 2) (P := (W + 1) ^ 3) (by omega) (by omega) (by omega) (by omega)
  have hpf_g' := nat_polyFuel_split (2 * bvm99GuardConst α) (2 + 1)
    (3 * (2 * 2 + 3 * 3 * 2 + 10)) 12 ((W + 1) ^ 3)
  rw [h108] at hpf_g'; rw [hpf_g'] at hpf_g
  have hp_cu : progCodeSize cantorUnpairProg ≤ progCodeSize cantorUnpairProg * (W + 1) ^ 8 :=
    Nat.le_mul_of_pos_right _ hW1
  have hp_csl : progCodeSize (cappedStageLenProg α.den) ≤ progCodeSize (cappedStageLenProg α.den) * (W + 1) ^ 8 :=
    Nat.le_mul_of_pos_right _ hW1
  have hp_g : progCodeSize (bvm99GuardProg α) ≤ progCodeSize (bvm99GuardProg α) * (W + 1) ^ 8 :=
    Nat.le_mul_of_pos_right _ hW1
  have hc_cu : cantorUnpairConst * (W + 1) ^ 2 ≤ cantorUnpairConst * (W + 1) ^ 8 :=
    Nat.mul_le_mul_left _ (by omega)
  have hc_csl : (cappedStageLenConstPack α.den).1 * (W + 1) ^ 3 ≤ (cappedStageLenConstPack α.den).1 * (W + 1) ^ 8 :=
    Nat.mul_le_mul_left _ (by omega)
  have hc_g : 2 * bvm99GuardConst α * (W + 1) ^ 3 ≤ 2 * (bvm99GuardConst α * (W + 1) ^ 8) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))
  have htot_dist : (majStageFactorConstPack α).1 * (W + 1) ^ 8 =
      progCodeSize cantorUnpairProg * (W + 1) ^ 8 + progCodeSize (cappedStageLenProg α.den) * (W + 1) ^ 8 +
      progCodeSize (bvm99GuardProg α) * (W + 1) ^ 8 + progCodeSize (stageSetupProg α) * (W + 1) ^ 8 +
      2 * (progCodeSize inMajRangeRawProg * (W + 1) ^ 8) + progCodeSize querySubsetMartProg * (W + 1) ^ 8 +
      40 * (cantorUnpairConst * (W + 1) ^ 8) + 40 * ((cappedStageLenConstPack α.den).1 * (W + 1) ^ 8) +
      80 * (bvm99GuardConst α * (W + 1) ^ 8) + 40 * ((stageSetupConstPack α).1 * (W + 1) ^ 8) +
      80 * (inMajRangeRawConstPack.1 * (W + 1) ^ 8) + 131072 * (W + 1) ^ 8 :=
  by
    rw [(majStageFactorConstPack α).2]
    exact nat_mul12_majFactor (progCodeSize cantorUnpairProg) (progCodeSize (cappedStageLenProg α.den))
      (progCodeSize (bvm99GuardProg α)) (progCodeSize (stageSetupProg α)) (progCodeSize inMajRangeRawProg)
      (progCodeSize querySubsetMartProg) cantorUnpairConst (cappedStageLenConstPack α.den).1
      (bvm99GuardConst α) (stageSetupConstPack α).1 inMajRangeRawConstPack.1 131072 ((W + 1) ^ 8)
  have hinner_dist := nat_mul6_inner (progCodeSize (stageSetupProg α))
    (progCodeSize inMajRangeRawProg) (progCodeSize querySubsetMartProg)
    (stageSetupConstPack α).1 inMajRangeRawConstPack.1 32768 ((W + 1) ^ 8)
  rw [htot_dist, hinner_dist]
  dsimp only [iw] at hvs_iw
  have hvs_L2 : valSize (.nat (Nat.log 2 (W + 1))) ≤ W + 1 := hvs_L
  have hW_def : w.length = W := rfl
  rw [hW_def, hvs_n1, hvs_r1]
  have hcomb : ∀ (p1 p2 p3 p4 p5 p6 c1 c2 c3 c4 c5 pf1 pf2 pf3 : ℕ),
      pf1 ≤ 3 * (c1 * (W + 1) ^ 2) + 64 * (W + 1) ^ 2 →
      pf2 ≤ 3 * (c2 * (W + 1) ^ 3) + 108 * (W + 1) ^ 3 →
      pf3 ≤ 3 * (2 * c3 * (W + 1) ^ 3) + 108 * (W + 1) ^ 3 →
      p1 ≤ p1 * (W + 1) ^ 8 → p2 ≤ p2 * (W + 1) ^ 8 → p3 ≤ p3 * (W + 1) ^ 8 →
      c1 * (W + 1) ^ 2 ≤ c1 * (W + 1) ^ 8 → c2 * (W + 1) ^ 3 ≤ c2 * (W + 1) ^ 8 →
      2 * c3 * (W + 1) ^ 3 ≤ 2 * (c3 * (W + 1) ^ 8) →
      valSize inp + 1 + valSize (.pair (.nat idx) (.word w)) + 1 + valSize (.word w) + 1 +
          valSize (.nat W) + 1 +
        (valSize (.nat W) + 1 + (1 + 1) + valSize (.nat (W + 1)) + 1 +
            valSize (.nat (Nat.log 2 (W + 1))) + 1 +
          (p1 + pf1 + (valSize inp + 1 + valSize (.pair (.nat idx) (.word w)) + 1 + valSize (.nat idx) + 1) +
              3 * (c1 * (W + 1) ^ 2) + 6 +
            (p2 + pf2 + (valSize inp + 1 + valSize (.nat j) + 1 + (valSize (.nat L) + 1) +
                valSize (.nat j) + valSize (.nat L) + 2) + 3 * (c2 * (W + 1) ^ 3) + 6 +
              (valSize (.pair (.nat e) (.nat N₀)) + 1 + valSize (.nat N₀) + 1 +
                  (valSize inp + 1 + valSize (.nat j) + 1) + 2 +
                  (valSize (.nat n) + 1 + (valSize (.nat L) + 1) + 2) + 2 +
                max (valSize (.nat n) + 1 + valSize (.nat (2 ^ n)) + 1 + (valSize (.nat W) + 1) + 2 +
                  max (p3 + pf3 + (valSize (.pair (.nat e) (.nat N₀)) + 1 + valSize (.nat e) + 1 +
                      (valSize (.nat n) + 1) + valSize (.nat e) + valSize (.nat n) + 2) +
                      3 * (2 * c3 * (W + 1) ^ 3) + 6 +
                    max (p4 * (W + 1) ^ 8 + p5 * (W + 1) ^ 8 + p6 * (W + 1) ^ 8 +
                        10 * (c4 * (W + 1) ^ 8) + 40 * (c5 * (W + 1) ^ 8) + 32768 * (W + 1) ^ 8)
                      (1 + 1 + 2 + 1) + 1)
                    (1 + 1 + 2 + 1) + 1)
                  (1 + 1 + 2 + 1) + 1) + 1) + 1) + 1) + 1 ≤
        p1 * (W + 1) ^ 8 + p2 * (W + 1) ^ 8 + p3 * (W + 1) ^ 8 + p4 * (W + 1) ^ 8 +
        2 * (p5 * (W + 1) ^ 8) + p6 * (W + 1) ^ 8 +
        40 * (c1 * (W + 1) ^ 8) + 40 * (c2 * (W + 1) ^ 8) + 80 * (c3 * (W + 1) ^ 8) +
        40 * (c4 * (W + 1) ^ 8) + 80 * (c5 * (W + 1) ^ 8) + 131072 * (W + 1) ^ 8 := by
    clear hpf_cu hpf_cu' hpf_csl hpf_csl' hpf_g hpf_g' hp_cu hp_csl hp_g hc_cu hc_csl hc_g htot_dist hinner_dist
    intro p1 p2 p3 p4 p5 p6 c1 c2 c3 c4 c5 pf1 pf2 pf3 h1 h2 h3 hp1 hp2 hp3 hc1 hc2 hc3
    have hm1 : max (p4 * (W + 1) ^ 8 + p5 * (W + 1) ^ 8 + p6 * (W + 1) ^ 8 +
        10 * (c4 * (W + 1) ^ 8) + 40 * (c5 * (W + 1) ^ 8) + 32768 * (W + 1) ^ 8) (1 + 1 + 2 + 1) =
        p4 * (W + 1) ^ 8 + p5 * (W + 1) ^ 8 + p6 * (W + 1) ^ 8 +
        10 * (c4 * (W + 1) ^ 8) + 40 * (c5 * (W + 1) ^ 8) + 32768 * (W + 1) ^ 8 :=
      Nat.max_eq_left (by omega)
    rw [hm1]
    have hm2 : ∀ a : ℕ, 5 ≤ a → max a (1 + 1 + 2 + 1) = a := fun a ha => Nat.max_eq_left (by omega)
    rw [hm2 _ (by omega), hm2 _ (by omega)]
    omega
  exact hcomb (progCodeSize cantorUnpairProg) (progCodeSize (cappedStageLenProg α.den))
    (progCodeSize (bvm99GuardProg α)) (progCodeSize (stageSetupProg α)) (progCodeSize inMajRangeRawProg)
    (progCodeSize querySubsetMartProg) cantorUnpairConst (cappedStageLenConstPack α.den).1
    (bvm99GuardConst α) (stageSetupConstPack α).1 inMajRangeRawConstPack.1 _ _ _
    hpf_cu hpf_csl hpf_g hp_cu hp_csl hp_g hc_cu hc_csl hc_g

/-- Closed 1-argument `WordProg` computing `majStageMart α idx w` from `[.pair (.nat idx) (.word w)]`. -/
def majStageMartProg (α : ℚ) : WordProg :=
  stageProdLoopProg (majStageFactorProg α)
    (polyFuelProg (majStageFactorConstPack α).1 8 (.unop .wordLen (.unop .snd (.var 2))))

/-- Subtype-packed degree-10 polynomial fuel constant for `majStageMartProg α`. -/
def majStageMartConstPack (α : ℚ) : { n : ℕ // n =
    progCodeSize (majStageFactorProg α) + 32 * (majStageFactorConstPack α).1 + 4096 } :=
  ⟨progCodeSize (majStageFactorProg α) + 32 * (majStageFactorConstPack α).1 + 4096, rfl⟩

/-- **Core Measure Lemma 1 (`hasPMeasureZero_bvm99MajTrappedSet`):**
For every rational `0 ≤ α < 1`, the class `bvm99MajTrappedSet α` of languages eventually trapped
inside `inMajRange` along `stageLen α j` has Lutz `p`-measure zero. -/
theorem hasPMeasureZero_bvm99MajTrappedSet {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    HasPMeasureZero (bvm99MajTrappedSet α) := by
  have hof : (majStageMartProg α).IsOracleFree :=
    stageProdLoopProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial)
  let fam : PUniformMartingaleFamily := {
    ds := majStageMart α
    isMart := fun idx => (majStageMart_spec hα0 hα1 idx).1
    prog := majStageMartProg α
    oracleFree := hof
    c := (majStageMartConstPack α).1
    k := 10
    computes := fun idx w hidx => by
      set W := w.length
      set K := Nat.log 2 (W + 1) + 1
      set F := (majStageFactorConstPack α).1 * (W + 1) ^ 8
      have h1W : 1 ≤ W + 1 := by omega
      have hW_p1 : W + 1 ≤ (W + 1) ^ 8 :=
        le_trans (le_of_eq (pow_one _).symm) (Nat.pow_le_pow_right h1W (by omega))
      have hW_p8 : (W + 1) ^ 8 ≤ (W + 1) ^ 9 := Nat.pow_le_pow_right h1W (by omega)
      have hW_p9 : (W + 1) ^ 9 ≤ (W + 1) ^ 10 := Nat.pow_le_pow_right h1W (by omega)
      have hW_1 : 1 ≤ (W + 1) ^ 8 := Nat.one_le_pow _ _ h1W
      have hK_le : K ≤ W + 1 := by
        have := Nat.log_lt_of_lt_pow (by omega : W + 1 ≠ 0) (Nat.lt_two_pow_self (n := W + 1))
        dsimp only [K]; omega
      have hvs_idx := valSize_nat_le_of_le hidx
      have hvs_w : valSize (.word w) = W + 1 := by simp [valSize, W]
      have hvs_W := valSize_nat_le_of_le (le_refl W)
      have hvs_iw : valSize (.pair (.nat idx) (.word w)) ≤ 2 * W + 3 := by rw [valSize_pair, hvs_w]; omega
      have hfac : ∀ j < K, RunsIn (fun _ => false) (majStageFactorProg α)
          [.pair (.nat j) (.pair (.nat idx) (.word w))] (.rat (majStageD α idx j w)) F :=
        fun j hj => runsIn_majStageFactorProg hα0 hα1 hidx hj
      have hV : ∀ j < K, valSize (.rat (majStageD α idx j w)) ≤ F :=
        fun j hj => (hfac j hj).valSize_le
      have hcf : ∀ j < K, ∀ acc : ℚ, valSize (.rat acc) ≤ (j + 1) * (F + 4) →
          RunsIn (fun _ => false) (polyFuelProg (majStageFactorConstPack α).1 8 (.unop .wordLen (.unop .snd (.var 2))))
            [.nat j, .rat acc, .pair (.nat idx) (.word w)] (.nat F)
            ((12 * (majStageFactorConstPack α).1 + 2048) * (W + 1) ^ 8) := by
        intro j _ acc _
        let envJ : List Val := [.nat j, .rat acc, .pair (.nat idx) (.word w)]
        have hjv2 : RunsIn (fun _ => false) (.var 2) envJ (.pair (.nat idx) (.word w))
            (valSize (.pair (.nat idx) (.word w)) + 1) := runsIn_var_eq rfl
        have hrun := runsIn_polyFuelProg (runsIn_wordLen (runsIn_snd hjv2)) (majStageFactorConstPack α).1 8
        refine runsIn_mono ?_ hrun
        have hpf := polyFuelProg_cost_simple
          (cn := valSize (.pair (.nat idx) (.word w)) + 1 + valSize (.word w) + 1 + valSize (.nat W) + 1)
          (n := W) (c := (majStageFactorConstPack α).1) (k := 8) (A := 8) (P := (W + 1) ^ 8)
          hW_1 (by omega) (by omega) (by omega)
        have hpf' := nat_polyFuel_split (majStageFactorConstPack α).1 (8 + 1)
          (8 * (2 * 8 + 3 * 8 * 8 + 10)) 12 ((W + 1) ^ 8)
        have h1756 : 8 * (2 * 8 + 3 * 8 * 8 + 10) + 12 = 1756 := by decide
        rw [h1756] at hpf'; rw [hpf'] at hpf
        have hd := nat_mul2_lin 12 (majStageFactorConstPack α).1 2048 ((W + 1) ^ 8)
        rw [hd]
        have hW_def : w.length = W := rfl
        rw [hW_def]
        exact le_trans hpf (by
          generalize (majStageFactorConstPack α).1 * (W + 1) ^ 8 = M; omega)
      have hloop := runsIn_stageProdLoopProg (stageD := majStageD α idx) hfac hcf hV
      refine runsIn_mono ?_ hloop
      have h4KF : 4 * K * (F + 4) ≤ 4 * ((majStageFactorConstPack α).1 * (W + 1) ^ 9) + 16 * (W + 1) ^ 9 := by
        have h1 : K * (F + 4) ≤ (W + 1) * ((majStageFactorConstPack α).1 * (W + 1) ^ 8 + 4 * (W + 1) ^ 8) :=
          Nat.mul_le_mul hK_le (by dsimp only [F]; omega)
        have h2 := nat_mul_pow8_add4 (W + 1) (majStageFactorConstPack α).1
        rw [Nat.mul_assoc 4 K (F + 4)]
        omega
      have hbody : progCodeSize (majStageFactorProg α) +
          (12 * (majStageFactorConstPack α).1 + 2048) * (W + 1) ^ 8 + 3 * F + 4 * K * (F + 4) +
          4 * valSize (.nat idx) + 4 * W + 32 ≤
          (progCodeSize (majStageFactorProg α) + 20 * (majStageFactorConstPack α).1 + 2120) * (W + 1) ^ 9 := by
        have hp : progCodeSize (majStageFactorProg α) ≤ progCodeSize (majStageFactorProg α) * (W + 1) ^ 9 :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hc : (majStageFactorConstPack α).1 * (W + 1) ^ 8 ≤ (majStageFactorConstPack α).1 * (W + 1) ^ 9 :=
          Nat.mul_le_mul_left _ hW_p8
        have hd1 := nat_mul2_lin 12 (majStageFactorConstPack α).1 2048 ((W + 1) ^ 8)
        have hd2 := nat_mul3_add (progCodeSize (majStageFactorProg α)) 20
          (majStageFactorConstPack α).1 2120 ((W + 1) ^ 9)
        rw [hd1, hd2]
        dsimp only [F] at h4KF ⊢
        generalize progCodeSize (majStageFactorProg α) = pM, (majStageFactorConstPack α).1 = cM at h4KF hp hc ⊢
        omega
      have hKmul : K * (progCodeSize (majStageFactorProg α) +
          (12 * (majStageFactorConstPack α).1 + 2048) * (W + 1) ^ 8 + 3 * F + 4 * K * (F + 4) +
          4 * valSize (.nat idx) + 4 * W + 32) ≤
          (progCodeSize (majStageFactorProg α) + 20 * (majStageFactorConstPack α).1 + 2120) * (W + 1) ^ 10 := by
        calc K * _ ≤ (W + 1) * ((progCodeSize (majStageFactorProg α) + 20 * (majStageFactorConstPack α).1 +
              2120) * (W + 1) ^ 9) := Nat.mul_le_mul hK_le hbody
          _ = (progCodeSize (majStageFactorProg α) + 20 * (majStageFactorConstPack α).1 + 2120) * (W + 1) ^ 10 := by
              rw [Nat.mul_left_comm, ← pow_succ']
      have htot : (majStageMartConstPack α).1 * (W + 1) ^ 10 =
          progCodeSize (majStageFactorProg α) * (W + 1) ^ 10 +
          32 * ((majStageFactorConstPack α).1 * (W + 1) ^ 10) + 4096 * (W + 1) ^ 10 :=
      by
        rw [(majStageMartConstPack α).2]
        exact nat_mul3_add (progCodeSize (majStageFactorProg α)) 32 (majStageFactorConstPack α).1 4096 ((W + 1) ^ 10)
      have hsub := nat_mul3_add (progCodeSize (majStageFactorProg α)) 20
        (majStageFactorConstPack α).1 2120 ((W + 1) ^ 10)
      rw [hsub] at hKmul; rw [htot]
      have hcomb_m : ∀ (pM cM KM : ℕ),
          KM ≤ pM * (W + 1) ^ 10 + 20 * (cM * (W + 1) ^ 10) + 2120 * (W + 1) ^ 10 →
          KM + 4 * valSize (.nat idx) + 8 * W + 32 ≤
            pM * (W + 1) ^ 10 + 32 * (cM * (W + 1) ^ 10) + 4096 * (W + 1) ^ 10 := by
        clear hfac hV hcf hloop h4KF hbody hKmul htot hsub
        intro pM cM KM hKM; omega
      exact hcomb_m (progCodeSize (majStageFactorProg α)) (majStageFactorConstPack α).1 _ hKmul
  }
  refine hasPMeasureZero_mono ?_ (bvm99_p_union_measure_zero fam)
  intro A hA
  rcases hA with ⟨e, N₀, htrap⟩
  refine Set.mem_iUnion.mpr ⟨cantorPair e N₀, ?_⟩
  have hsp := (majStageMart_spec hα0 hα1 (cantorPair e N₀)).2 A
  have hc := cantor_spec e N₀ 0
  rw [hc.2.2.2.2.1, hc.2.2.2.2.2] at hsp
  exact hsp htrap

/-! ## Section 2: Unified Master Theorem (`bvm99_non_majority_exp_lang_hard_measure_zero`) -/

/-- Stage-`j` activation predicate for the `p₂`-martingale betting against a sublinear-`tt`
reduction `e = cantorFst idx` from `A` with threshold `N₀ = cantorSnd idx`. -/
def hardStageActive (α : ℚ) (A : Lang) (idx j : ℕ) : Bool :=
  let e := cantorFst idx
  let N₀ := cantorSnd idx
  let n := stageLen α j
  let C := (decodeRed7 e).2.2.1
  let m := shortLen α C n
  decide (N₀ ≤ j) && bvm99Guard α e n && decide (j ≤ m) && !bvm99InMajRangeA α e n A

/-- First bucket index `i < bucket.length` where `A` disagrees with `majBit` at short-query
assignment `zMask` (defaulting to `0` if none exists). -/
def hardStagePickIdx (α : ℚ) (A : Lang) (e n : ℕ) (bucket : List Word) (zMask : ℕ) : ℕ :=
  let m := shortLen α (decodeRed7 e).2.2.1 n
  let idx := ((List.range bucket.length).find? fun i =>
    !(A (bucket.getD i []) == majBit (simQ α e n) (simE α e n) m (bucket.getD i []) zMask)).getD bucket.length
  if idx < bucket.length then idx else 0

/-- Whenever `bvm99InMajRangeA α e n A = false` and `zMask < 2 ^ qs_s.length`, `hardStagePickIdx`
returns a valid bucket index witnessing disagreement between `A` and `majBit`. -/
theorem hardStagePickIdx_spec {α : ℚ} {A : Lang} {e n zMask : ℕ}
    (hnot : bvm99InMajRangeA α e n A = false) :
    let (_, _, C, _, _, _, _) := decodeRed7 e
    let q := qBound α C n
    let m := shortLen α C n
    let bucket := findBucket (simQ α e n) m q n
    let qs_s := shortQueries m (simQ α e n (bucket.getD 0 []))
    zMask < 2 ^ qs_s.length →
    let pIdx := hardStagePickIdx α A e n bucket zMask
    pIdx < bucket.length ∧
    A (bucket.getD pIdx []) ≠ majBit (simQ α e n) (simE α e n) m (bucket.getD pIdx []) zMask := by
  rcases hdec : decodeRed7 e with ⟨code_q, code_e, C, cq, kq, ce, ke⟩
  dsimp only
  set q := qBound α C n; set m := shortLen α C n
  set bucket := findBucket (simQ α e n) m q n
  set qs_s := shortQueries m (simQ α e n (bucket.getD 0 []))
  intro hz
  have hnot' : inMajRange (simQ α e n) (simE α e n) m bucket qs_s.length
      (maskOfBits bucket.length (fun i => A (bucket.getD i.1 []))) = false := by
    unfold bvm99InMajRangeA at hnot; rw [hdec] at hnot; exact hnot
  have hex : ∃ i ∈ List.range bucket.length,
      (!(A (bucket.getD i []) == majBit (simQ α e n) (simE α e n) m (bucket.getD i []) zMask)) = true := by
    by_contra hnone; push Not at hnone
    have hall : (List.range bucket.length).all (fun i =>
        maskBit (maskOfBits bucket.length (fun j => A (bucket.getD j.1 []))) i ==
          majBit (simQ α e n) (simE α e n) m (bucket.getD i []) zMask) = true := by
      rw [List.all_eq_true]; intro i hi
      have hlt : i < bucket.length := List.mem_range.mp hi
      have hmb := (maskOfBits_spec bucket.length (fun j => A (bucket.getD j.1 []))).2.1 ⟨i, hlt⟩
      have hni := hnone i hi
      cases heq : (A (bucket.getD i []) == majBit (simQ α e n) (simE α e n) m (bucket.getD i []) zMask)
      · rw [heq] at hni; simp at hni
      · rw [hmb]; exact heq
    have hany : inMajRange (simQ α e n) (simE α e n) m bucket qs_s.length
        (maskOfBits bucket.length (fun j => A (bucket.getD j.1 []))) = true := by
      unfold inMajRange; rw [List.any_eq_true]
      exact ⟨zMask, List.mem_range.mpr hz, hall⟩
    rw [hnot'] at hany; cases hany
  rcases hex with ⟨i0, hi0_mem, hi0_ok⟩
  have hfind : ∃ k, ((List.range bucket.length).find? fun i =>
      !(A (bucket.getD i []) == majBit (simQ α e n) (simE α e n) m (bucket.getD i []) zMask)) = some k := by
    rcases Option.eq_none_or_eq_some ((List.range bucket.length).find? fun i =>
        !(A (bucket.getD i []) == majBit (simQ α e n) (simE α e n) m (bucket.getD i []) zMask))
      with hnone | ⟨k, hk⟩
    · exact absurd hi0_ok (List.find?_eq_none.mp hnone i0 hi0_mem)
    · exact ⟨k, hk⟩
  rcases hfind with ⟨k, hsome⟩
  have hk_lt : k < bucket.length := List.mem_range.mp (List.mem_of_find?_eq_some hsome)
  have hk_ok := List.find?_some hsome
  have hpick : hardStagePickIdx α A e n bucket zMask = k := by
    unfold hardStagePickIdx; rw [hdec]; dsimp only
    change (if (((List.range bucket.length).find? fun i =>
        !(A (bucket.getD i []) == majBit (simQ α e n) (simE α e n) m (bucket.getD i []) zMask)).getD
          bucket.length) < bucket.length then _ else 0) = k
    rw [hsome]; simp [hk_lt]
  rw [hpick]
  refine ⟨hk_lt, ?_⟩
  intro heq; rw [heq] at hk_ok; simp at hk_ok

/-- Conditional long-query minority martingale evaluated at fixed short-query assignment `zMask`. -/
def hardStageBranch (α : ℚ) (A : Lang) (e n : ℕ) (bucket : List Word) (zMask : ℕ) (w : List Bool) : ℚ :=
  let m := shortLen α (decodeRed7 e).2.2.1 n
  let pIdx := hardStagePickIdx α A e n bucket zMask
  let x := bucket.getD pIdx []
  let qs_l := longQueries m (simQ α e n x)
  querySubsetMartingale qs_l (fun u =>
    simE α e n x (combineQueryAnswers m (simQ α e n x) zMask (maskOfBits qs_l.length u)) == A x) w

/-- Stage-`j` adaptive short-query-conditioned minority long-query martingale betting against
`SublinearTTRed α A H` at Cantor-encoded `(e, N₀) = (cantorFst idx, cantorSnd idx)`. -/
def hardStageD (α : ℚ) (A : Lang) (idx j : ℕ) : RatMartingale :=
  fun w =>
    let e := cantorFst idx
    let n := stageLen α j
    let C := (decodeRed7 e).2.2.1
    let m := shortLen α C n
    let lo := 2 ^ (m + 1) - 1
    if hardStageActive α A idx j = true ∧ lo ≤ w.length then
      let q := qBound α C n
      let bucket := findBucket (simQ α e n) m q n
      let qs_s := shortQueries m (simQ α e n (bucket.getD 0 []))
      let zMask := maskOfBits qs_s.length (fun i => w.getD (wordToNat (qs_s.getD i.1 [])) false)
      hardStageBranch α A e n bucket zMask w
    else 1

/-- Exact rational martingale and minority-doubling specification for `hardStageD`. -/
theorem hardStageD_spec {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) (A : Lang) (idx j : ℕ) :
    let e := cantorFst idx
    let n := stageLen α j
    let C := (decodeRed7 e).2.2.1
    let m := shortLen α C n
    let lo := 2 ^ (m + 1) - 1
    let hi := 2 ^ (2 ^ n + 1)
    IsMartingale (hardStageD α A idx j) ∧
    (hardStageActive α A idx j = false → ∀ w, hardStageD α A idx j w = 1) ∧
    (hardStageActive α A idx j = true →
      lo ≤ hi ∧
      (∀ w, w.length ≤ lo → hardStageD α A idx j w = 1) ∧
      (∀ w b, hi ≤ w.length → hardStageD α A idx j (w ++ [b]) = hardStageD α A idx j w) ∧
      (∀ (H : Lang) (mPref : ℕ), hi ≤ mPref →
        (∀ x : Word, x.length = n → A x = simE α e n x ((simQ α e n x).map H)) →
        (2 : ℚ) ≤ hardStageD α A idx j (charPrefix H mPref))) := by
  set e := cantorFst idx; set N₀ := cantorSnd idx
  set n := stageLen α j; set C := (decodeRed7 e).2.2.1
  set q := qBound α C n; set m := shortLen α C n
  set lo := 2 ^ (m + 1) - 1; set hi := 2 ^ (2 ^ n + 1)
  have hact_split : hardStageActive α A idx j = true →
      N₀ ≤ j ∧ bvm99Guard α e n = true ∧ j ≤ m ∧ bvm99InMajRangeA α e n A = false := by
    intro h; unfold hardStageActive at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hlo_hi : bvm99Guard α e n = true → lo ≤ hi := fun hg => by
    have hb := bvm99Guard_B_bounds hα0 hα1 hg
    rcases hdec : decodeRed7 e with ⟨_, _, C', _, _, _, _⟩
    rw [hdec] at hb; dsimp only at hb
    have hCeq : C = C' := by dsimp only [C]; rw [hdec]
    have hmn : m ≤ n := by dsimp only [m]; rw [hCeq]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hn2n : n ≤ 2 ^ n := nat_le_two_pow n
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : m + 1 ≤ 2 ^ n + 1)
    exact le_trans (Nat.sub_le _ 1) hp
  have hshort_lt : ∀ (qs : List Word) (y : Word), y ∈ shortQueries m qs → wordToNat y < lo := fun qs y hy => by
    have hyl := ((shortLongQueries_spec m qs).2.2.1 y).mp hy |>.2
    have hwb := (wordToNat_bounds y).2
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ hyl)
    dsimp only [lo]; omega
  have hlong_ge : ∀ (qs : List Word) (y : Word), y ∈ longQueries m qs → lo ≤ wordToNat y := fun qs y hy => by
    have hyl := ((shortLongQueries_spec m qs).2.2.2.2.2 y).mp hy |>.2
    have hwb := (wordToNat_bounds y).1
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : m + 1 ≤ y.length)
    dsimp only [lo]; omega
  have hlong_lt : bvm99Guard α e n = true → ∀ (x y : Word), y ∈ longQueries m (simQ α e n x) →
      wordToNat y < hi := fun hg x y hy => by
    have hb := bvm99Guard_B_bounds hα0 hα1 hg
    have hsb := (simQ_bounds α e n x).2 y (((shortLongQueries_spec m (simQ α e n x)).2.2.2.2.2 y).mp hy).1
    rcases hdec : decodeRed7 e with ⟨_, _, C', cq, kq, _, _⟩
    rw [hdec] at hb; dsimp only at hb
    have hcq : cantorFst (cantorSnd (cantorSnd (cantorSnd e))) = cq := by
      have := congrArg (fun t => t.2.2.2.1) hdec; simpa [decodeRed7] using this
    have hkq : cantorFst (cantorSnd (cantorSnd (cantorSnd (cantorSnd e)))) = kq := by
      have := congrArg (fun t => t.2.2.2.2.1) hdec; simpa [decodeRed7] using this
    rw [hcq, hkq] at hsb
    have hyl : y.length ≤ 2 ^ n := le_trans hsb hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hwb := (wordToNat_bounds y).2
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ hyl)
    exact lt_of_lt_of_le (by omega) hp
  have hz_congr : ∀ (qs_s : List Word), (∀ y ∈ qs_s, wordToNat y < lo) →
      ∀ (w : List Bool) (b : Bool), lo ≤ w.length →
      maskOfBits qs_s.length (fun i => (w ++ [b]).getD (wordToNat (qs_s.getD i.1 [])) false) =
      maskOfBits qs_s.length (fun i => w.getD (wordToNat (qs_s.getD i.1 [])) false) := by
    intro qs_s hlt w b hw
    congr 1; funext i
    have hget : qs_s.getD i.1 [] = qs_s[i.1] := by simp [List.getD_eq_getElem?_getD, i.2]
    have hmem : qs_s[i.1] ∈ qs_s := List.getElem_mem i.2
    have hidx_lt : wordToNat qs_s[i.1] < w.length := lt_of_lt_of_le (hlt _ hmem) hw
    rw [hget]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx_lt]
  set bucket := findBucket (simQ α e n) m q n
  set qs_s := shortQueries m (simQ α e n (bucket.getD 0 []))
  let zOf : List Bool → ℕ := fun w =>
    maskOfBits qs_s.length (fun i => w.getD (wordToNat (qs_s.getD i.1 [])) false)
  have hdef : ∀ w, hardStageD α A idx j w =
      if hardStageActive α A idx j = true ∧ lo ≤ w.length then
        hardStageBranch α A e n bucket (zOf w) w
      else 1 := fun _ => rfl
  have heq_lo : hardStageActive α A idx j = true → ∀ w, w.length ≤ lo → hardStageD α A idx j w = 1 := by
    intro hact w hw
    rw [hdef]
    by_cases hge : lo ≤ w.length
    · simp only [hact, hge, and_self, ↓reduceIte]
      unfold hardStageBranch
      have hnd := (shortLongQueries_spec m (simQ α e n (bucket.getD
        (hardStagePickIdx α A e n bucket (zOf w)) []))).2.2.2.1
      exact (isMartingale_querySubsetMartingale hnd _).2.1 lo w (fun y hy => hlong_ge _ y hy) hw
    · simp only [hact, hge, and_false, ↓reduceIte]
  refine ⟨⟨fun w => ?_, fun w => ?_⟩, fun hinact w => by rw [hdef]; simp [hinact],
    fun hact => ⟨hlo_hi (hact_split hact).2.1, heq_lo hact, fun w b hw => ?_, fun H mPref hmP hred => ?_⟩⟩
  · rw [hdef]
    split_ifs with h
    · unfold hardStageBranch
      exact (isMartingale_querySubsetMartingale (shortLongQueries_spec m _).2.2.2.1 _).1.1 w
    · norm_num
  · cases hact : hardStageActive α A idx j with
    | false => rw [hdef, hdef, hdef]; simp [hact]; ring
    | true =>
      by_cases hlo : lo ≤ w.length
      · have hlo0 : lo ≤ (w ++ [false]).length := by simp; omega
        have hlo1 : lo ≤ (w ++ [true]).length := by simp; omega
        have hz0 : zOf (w ++ [false]) = zOf w := hz_congr qs_s (fun y hy => hshort_lt _ y hy) w false hlo
        have hz1 : zOf (w ++ [true]) = zOf w := hz_congr qs_s (fun y hy => hshort_lt _ y hy) w true hlo
        rw [hdef (w ++ [false]), hdef (w ++ [true]), hdef w]
        simp only [hact, hlo, hlo0, hlo1, and_self, ↓reduceIte, hz0, hz1]
        unfold hardStageBranch
        exact (isMartingale_querySubsetMartingale (shortLongQueries_spec m _).2.2.2.1 _).1.2 w
      · have h0 : hardStageD α A idx j (w ++ [false]) = 1 := heq_lo hact _ (by simp; omega)
        have h1 : hardStageD α A idx j (w ++ [true]) = 1 := heq_lo hact _ (by simp; omega)
        have hw1 : hardStageD α A idx j w = 1 := heq_lo hact _ (by omega)
        rw [h0, h1, hw1]; ring
  · have hg := (hact_split hact).2.1
    have hlo : lo ≤ w.length := le_trans (hlo_hi hg) hw
    have hlo' : lo ≤ (w ++ [b]).length := by simp; omega
    have hzb : zOf (w ++ [b]) = zOf w := hz_congr qs_s (fun y hy => hshort_lt _ y hy) w b hlo
    rw [hdef (w ++ [b]), hdef w]
    simp only [hact, hlo, hlo', and_self, ↓reduceIte, hzb]
    unfold hardStageBranch
    exact (isMartingale_querySubsetMartingale (shortLongQueries_spec m _).2.2.2.1 _).2.2.1 hi w b
      (fun y hy => hlong_lt hg _ y hy) hw
  · have ⟨_, hg, _, hnot⟩ := hact_split hact
    have hlo_m : lo ≤ (charPrefix H mPref).length := by rw [charPrefix_length]; exact le_trans (hlo_hi hg) hmP
    rw [hdef (charPrefix H mPref)]
    simp only [hact, hlo_m, and_self, ↓reduceIte]
    set zMask := zOf (charPrefix H mPref)
    set pIdx := hardStagePickIdx α A e n bucket zMask
    set x := bucket.getD pIdx []
    set qs_l := longQueries m (simQ α e n x)
    have hbr : hardStageBranch α A e n bucket zMask (charPrefix H mPref) =
        querySubsetMartingale qs_l (fun u =>
          simE α e n x (combineQueryAnswers m (simQ α e n x) zMask (maskOfBits qs_l.length u)) == A x)
          (charPrefix H mPref) := rfl
    rw [hbr]
    have hbk := bvm99Guard_bucket_spec hα0 hα1 hg
    have hps := hardStagePickIdx_spec (zMask := zMask) hnot
    rcases hdec : decodeRed7 e with ⟨code_q, code_e, C', cq, kq, ce, ke⟩
    rw [hdec] at hbk hps; dsimp only at hbk hps
    have hCeq : C = C' := by dsimp only [C]; rw [hdec]
    have hpick : pIdx < bucket.length ∧ A x ≠ majBit (simQ α e n) (simE α e n) m x zMask := by
      have hzlt : zMask < 2 ^ qs_s.length := (maskOfBits_spec qs_s.length _).1
      simpa [pIdx, x, bucket, qs_s, m, q, hCeq] using hps (by simpa [qs_s, bucket, m, q, hCeq] using hzlt)
    have hx_mem : x ∈ bucket := by
      have : x = bucket[pIdx] := by simp [x, pIdx, List.getD_eq_getElem?_getD, hpick.1]
      rw [this]; exact List.getElem_mem hpick.1
    have hx_len : x.length = n := by
      have h1 := hbk.2.2.1 x (by simpa [bucket, m, q, hCeq] using hx_mem); exact h1
    have hb0_mem : bucket.getD 0 [] ∈ bucket := by
      have hpos : 0 < bucket.length := by omega
      have : bucket.getD 0 [] = bucket[0] := by simp [List.getD_eq_getElem?_getD, hpos]
      rw [this]; exact List.getElem_mem hpos
    have hqss_eq : shortQueries m (simQ α e n x) = qs_s := by
      have h1 := hbk.2.2.2.1 x (by simpa [bucket, m, q, hCeq] using hx_mem)
        (bucket.getD 0 []) (by simpa [bucket, m, q, hCeq] using hb0_mem)
      simpa [qs_s, m, hCeq] using h1
    have hmb_congr : ∀ {l₁ l₂ : List Word}, l₁ = l₂ →
        maskOfBits l₁.length (fun i => H l₁[i.1]) = maskOfBits l₂.length (fun i => H l₂[i.1]) := by
      intro l₁ l₂ h; subst h; rfl
    have hz_eq_H : zMask = maskOfBits (shortQueries m (simQ α e n x)).length
        (fun i => H (shortQueries m (simQ α e n x))[i.1]) := by
      have h1 : zMask = maskOfBits qs_s.length (fun i => H qs_s[i.1]) := by
        dsimp only [zMask, zOf]; congr 1; funext i
        have hget : qs_s.getD i.1 [] = qs_s[i.1] := by simp [List.getD_eq_getElem?_getD, i.2]
        rw [hget]
        have hlt : wordToNat qs_s[i.1] < mPref :=
          lt_of_lt_of_le (hshort_lt _ qs_s[i.1] (List.getElem_mem i.2)) (le_trans (hlo_hi hg) hmP)
        exact charPrefix_getD H mPref _ hlt
      exact h1.trans (hmb_congr hqss_eq.symm)
    have hu_eq_H : (fun i : Fin qs_l.length => (charPrefix H mPref).getD (wordToNat qs_l[i]) false) =
        (fun i : Fin qs_l.length => H qs_l[i.1]) := by
      funext i
      exact charPrefix_getD H mPref qs_l[i] (lt_of_lt_of_le (hlong_lt hg x qs_l[i] (List.getElem_mem i.2)) hmP)
    have hPtrue : (simE α e n x (combineQueryAnswers m (simQ α e n x) zMask
        (maskOfBits qs_l.length (fun i : Fin qs_l.length =>
          (charPrefix H mPref).getD (wordToNat qs_l[i]) false))) == A x) = true := by
      rw [hz_eq_H, hu_eq_H, combineQueryAnswers_map m (simQ α e n x) H, ← hred x hx_len]; simp
    have hmin := majBit_opposite_minority (simQ α e n) (simE α e n) m x zMask (A x) hpick.2
    exact (isMartingale_querySubsetMartingale (shortLongQueries_spec m _).2.2.2.1 _).2.2.2
      hi (charPrefix H mPref) (fun y hy => hlong_lt hg x y hy) (by rw [charPrefix_length]; exact hmP)
      hPtrue hmin

/-- Product martingale for `bvm99_non_majority_exp_lang_hard_measure_zero` at `idx = ⟨e, N₀⟩`. -/
def hardStageMart (α : ℚ) (A : Lang) (idx : ℕ) : RatMartingale :=
  stageProductMartingale (hardStageD α A idx) (fun m => Nat.log 2 (m + 1) + 1)

/-- `hardStageMart α A idx` is an exact rational martingale, and succeeds on every oracle `H`
correctly reducing `A` via `e = cantorFst idx` from threshold `N₀ = cantorSnd idx` onward. -/
theorem hardStageMart_spec {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) {A : Lang}
    (hAnot : A ∉ bvm99MajTrappedSet α) (idx : ℕ) :
    IsMartingale (hardStageMart α A idx) ∧
    (∀ H : Lang,
      (∀ j ≥ cantorSnd idx, bvm99Guard α (cantorFst idx) (stageLen α j) = true ∧
        ∀ x : Word, x.length = stageLen α j →
          A x = simE α (cantorFst idx) (stageLen α j) x ((simQ α (cantorFst idx) (stageLen α j) x).map H)) →
      Succeeds (hardStageMart α A idx) H) := by
  set e := cantorFst idx; set N₀ := cantorSnd idx; set C := (decodeRed7 e).2.2.1
  let lo : ℕ → ℕ := fun j => 2 ^ (shortLen α C (stageLen α j) + 1) - 1
  let hi : ℕ → ℕ := fun j => 2 ^ (2 ^ stageLen α j + 1)
  have hact_g : ∀ j, hardStageActive α A idx j = true →
      N₀ ≤ j ∧ bvm99Guard α e (stageLen α j) = true ∧ j ≤ shortLen α C (stageLen α j) := fun j h => by
    unfold hardStageActive at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
  have hmart : IsMartingale (hardStageMart α A idx) := by
    refine isMartingale_activeStageProduct (lo := lo) (hi := hi) (active := hardStageActive α A idx)
      (fun j => (hardStageD_spec hα0 hα1 A idx j).1)
      (fun j hj => (hardStageD_spec hα0 hα1 A idx j).2.1 hj)
      (fun j₁ j₂ hlt h₁ _ => (stageLen_hi_le_lo hα0 hα1 (hact_g j₁ h₁).2.1 hlt).1)
      (fun j hj => let hs := (hardStageD_spec hα0 hα1 A idx j).2.2 hj; ⟨hs.1, hs.2.1, hs.2.2.1⟩)
      (fun m => Nat.succ_le_succ (Nat.log_mono_right (by omega)))
      (fun m j hj ha => ?_)
    have hjm := (hact_g j ha).2.2
    have h1 : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (m + 1)
    have h2 : 2 ^ (Nat.log 2 (m + 1) + 1) ≤ 2 ^ shortLen α C (stageLen α j) :=
      Nat.pow_le_pow_right (by omega) (le_trans hj hjm)
    have h3 : 2 ^ (shortLen α C (stageLen α j) + 1) = 2 * 2 ^ shortLen α C (stageLen α j) := by rw [pow_succ']
    have h4 : 1 ≤ 2 ^ shortLen α C (stageLen α j) := Nat.one_le_two_pow
    dsimp only [lo]; omega
  refine ⟨hmart, fun H hred B => ?_⟩
  have hinf : ∀ N : ℕ, ∃ j ≥ N, hardStageActive α A idx j = true := by
    intro N
    have hnot : ¬ (∀ j ≥ max N (N₀ + 1), bvm99Guard α e (stageLen α j) = true →
        bvm99InMajRangeA α e (stageLen α j) A = true) := fun hall => hAnot ⟨e, max N (N₀ + 1), hall⟩
    push Not at hnot
    rcases hnot with ⟨j, hjge, hg, hne⟩
    have hnf : bvm99InMajRangeA α e (stageLen α j) A = false := Bool.eq_false_iff.mpr hne
    have hg0 : bvm99Guard α e (stageLen α N₀) = true := (hred N₀ (le_refl N₀)).1
    have hjm : j ≤ shortLen α C (stageLen α j) :=
      (stageLen_hi_le_lo hα0 hα1 hg0 (by omega)).2
    refine ⟨j, by omega, ?_⟩
    unfold hardStageActive; simp [e, C, hg, hjm, hnf]; omega
  have hexSet : ∀ r : ℕ, ∃ (S : Finset ℕ) (J : ℕ), S.card = r ∧
      (∀ j ∈ S, j ≤ J ∧ hardStageActive α A idx j = true) ∧ hardStageActive α A idx J = true := by
    intro r; induction r with
    | zero =>
      obtain ⟨j0, _, hj0⟩ := hinf 0
      exact ⟨∅, j0, by simp, fun _ h => absurd h (Finset.notMem_empty _), hj0⟩
    | succ r ih =>
      rcases ih with ⟨S, J, hcard, hS, _⟩
      obtain ⟨J', hJ'ge, hJ'act⟩ := hinf (J + 1)
      have hnotmem : J' ∉ S := fun h => by have := (hS J' h).1; omega
      refine ⟨insert J' S, J', by rw [Finset.card_insert_of_notMem hnotmem, hcard], fun j hj => ?_, hJ'act⟩
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact ⟨le_refl _, hJ'act⟩
      · exact ⟨le_trans (hS j hjS).1 (by omega), (hS j hjS).2⟩
  let r : ℕ := B.num.toNat + 1
  obtain ⟨S, J, hScard, hS, hJact⟩ := hexSet r
  let mPref := hi J
  have hJ_lt : J < Nat.log 2 (mPref + 1) + 1 := by
    have h1 : 2 ^ stageLen α J + 1 ≤ Nat.log 2 (mPref + 1) :=
      (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (Nat.le_succ _)
    have h2 := (stageLen_props α J).2.2
    have h3 := nat_le_two_pow (stageLen α J)
    omega
  have hfac_ge2 : ∀ j, j ≤ J → hardStageActive α A idx j = true →
      (2 : ℚ) ≤ hardStageD α A idx j (charPrefix H mPref) := by
    intro j hjJ hjact
    have hhi_le : hi j ≤ mPref := by
      have h1 := (stageLen_strictMono α).monotone hjJ
      have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h1
      exact Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ h2)
    have hjN0 := (hact_g j hjact).1
    exact (hardStageD_spec hα0 hα1 A idx j).2.2 hjact |>.2.2.2 H mPref hhi_le (hred j hjN0).2
  have hfac_ge1 : ∀ j, (1 : ℚ) ≤ hardStageD α A idx j (charPrefix H mPref) := by
    intro j
    cases hjact : hardStageActive α A idx j with
    | false => rw [(hardStageD_spec hα0 hα1 A idx j).2.1 hjact]
    | true =>
      by_cases hjJ : j ≤ J
      · linarith [hfac_ge2 j hjJ hjact]
      · have hle : mPref ≤ lo j :=
          (stageLen_hi_le_lo hα0 hα1 (hact_g J hJact).2.1 (by omega)).1
        rw [(hardStageD_spec hα0 hα1 A idx j).2.2 hjact |>.2.1 (charPrefix H mPref)
          (by rw [charPrefix_length]; exact hle)]
  refine ⟨mPref, le_trans (rat_le_two_pow_nat B) ?_⟩
  unfold hardStageMart stageProductMartingale
  rw [charPrefix_length]
  have hsub : S ⊆ Finset.range (Nat.log 2 (mPref + 1) + 1) := fun j hj =>
    Finset.mem_range.mpr (lt_of_le_of_lt (hS j hj).1 hJ_lt)
  have hprod := finset_prod_ge_two_pow hsub (fun j _ => hfac_ge1 j)
    (fun j hj => hfac_ge2 j (hS j hj).1 (hS j hj).2)
  simpa [hScard] using hprod

/-- `WordProg` expression extracting bit `jExpr` from natural bitmask `mExpr`. -/
def maskBitExpr (mExpr jExpr : WordProg) : WordProg :=
  .binop .natEq (.binop .natMod (.binop .natDiv mExpr (.unop .natPow2 jExpr)) (.constNat 2)) (.constNat 1)

/-- `maskBitExpr` is oracle-free whenever its subexpressions are oracle-free. -/
theorem maskBitExpr_isOracleFree {mExpr jExpr : WordProg}
    (hm : mExpr.IsOracleFree) (hj : jExpr.IsOracleFree) : (maskBitExpr mExpr jExpr).IsOracleFree :=
  ⟨⟨⟨hm, hj⟩, trivial⟩, trivial⟩

/-- Exact `RunsIn` rule for `maskBitExpr`. -/
theorem runsIn_maskBitExpr {H : Oracle} {env : List Val} {mExpr jExpr : WordProg} {m j cm cj : ℕ}
    (hm : RunsIn H mExpr env (.nat m) cm) (hj : RunsIn H jExpr env (.nat j) cj) :
    RunsIn H (maskBitExpr mExpr jExpr) env (.bool (maskBit m j))
      (cm + cj + valSize (.nat (2 ^ j)) + valSize (.nat (m / 2 ^ j)) + 12) := by
  have hpow := runsIn_natPow2 hj
  have hdiv := runsIn_natDiv hm hpow
  have hmod := runsIn_natMod hdiv (runsIn_constNat H env 2)
  have heq := runsIn_natEq hmod (runsIn_constNat H env 1)
  have hval : decide (m / 2 ^ j % 2 = 1) = maskBit m j := rfl
  rw [hval] at heq
  refine runsIn_mono ?_ heq
  have h2 : valSize (.nat 2) = 2 := by simp [valSize, show Nat.log 2 2 = 1 by decide]
  have h1 : valSize (.nat 1) = 1 := by simp [valSize]
  have hm2 : valSize (.nat (m / 2 ^ j % 2)) ≤ 2 := by
    have hle1 : m / 2 ^ j % 2 ≤ 1 := by omega
    have hlog := Nat.log_mono_right (b := 2) hle1
    simp only [valSize, Nat.log_one_right] at hlog ⊢; omega
  have hb := valSize_bool (maskBit m j)
  omega

/-- Wrapper around `runsIn_majBitRawProg` directly in terms of `stageParamsVal`, `simQ`, and `simE`. -/
theorem runsIn_majBitRawProg_sim {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) {e n zMask : ℕ} {x : Word}
    (hg : bvm99Guard α e n = true) (hx : x.length ≤ 2 ^ n) (hz : zMask ≤ 2 ^ n) :
    let m := shortLen α (decodeRed7 e).2.2.1 n
    RunsIn (fun _ => false) majBitRawProg
      [.pair (stageParamsVal α e n) (.pair (.word x) (.nat zMask))]
      (.bool (majBit (simQ α e n) (simE α e n) m x zMask))
      (majBitRawConstPack.1 * (2 ^ n + 1) ^ 5) := by
  intro m
  have hb := bvm99Guard_B_bounds hα0 hα1 hg
  let d7 := decodeRed7 e
  let code_q := d7.1; let code_e := d7.2.1; let C := d7.2.2.1
  let cq := d7.2.2.2.1; let kq := d7.2.2.2.2.1; let ce := d7.2.2.2.2.2.1; let ke := d7.2.2.2.2.2.2
  have hdec : decodeRed7 e = (code_q, code_e, C, cq, kq, ce, ke) := rfl
  rw [hdec] at hb; dsimp only at hb
  have h0 := runsIn_majBitRawProg code_q (qBound α C n) (cq * cappedPow (n + 1) kq (2 ^ n))
    code_e (ce * cappedPow (n + qBound α C n + 1) ke (2 ^ n)) m n (2 ^ n) zMask x
    hb.1 (le_trans (log2_le_self _) hb.2.2.1) (le_trans (log2_le_self _) hb.2.2.2.1)
    (le_trans hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1)
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (le_trans hb.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1)
    hb.2.2.2.2.2.2.2.2.2.2.1 hx
    (le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (le_trans (log2_le_self zMask) hz)
  dsimp only at h0
  convert h0 using 2
  · congr 1
  · refine congrFun (congrFun (congrFun (congrArg₂ majBit ?_ ?_) m) x) zMask
    · funext w; unfold simQ; dsimp only [C, code_q, cq, kq, d7]
      cases evalProgAux (fun _ => false) (cq * cappedPow (n + 1) kq (2 ^ n))
          [.word w] (decodeWordProg code_q) with
      | none => rfl | some r => rcases r with ⟨⟨v, _⟩, _⟩; cases v <;> rfl
    · funext w bs; unfold simE; dsimp only [C, code_e, ce, ke, d7]
      cases evalProgAux (fun _ => false) (ce * cappedPow (n + qBound α C n + 1) ke (2 ^ n))
          [.pair (.word w) (.word bs)] (decodeWordProg code_e) with
      | none => rfl | some r => rfl

/-- Wrapper around `runsIn_longTruthBitsRawProg` directly in terms of `stageParamsVal`, `simQ`,
and `simE`. -/
theorem runsIn_longTruthBitsRawProg_sim {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) {e n zMask : ℕ}
    {x : Word} {b0 : Bool} (hg : bvm99Guard α e n = true) (hx : x.length ≤ 2 ^ n) (hz : zMask ≤ 2 ^ n) :
    let m := shortLen α (decodeRed7 e).2.2.1 n
    let qs_l := longQueries m (simQ α e n x)
    let tb : Word := (List.range (2 ^ qs_l.length)).map fun uMask =>
      simE α e n x (combineQueryAnswers m (simQ α e n x) zMask uMask) == b0
    RunsIn (fun _ => false) longTruthBitsRawProg
      [.pair (stageParamsVal α e n) (.pair (.word x) (.pair (.nat zMask) (.bool b0)))]
      (.pair (.list (qs_l.map Val.word)) (.word tb))
      (majBitRawConstPack.1 * (2 ^ n + 1) ^ 5) := by
  intro m qs_l tb
  have hb := bvm99Guard_B_bounds hα0 hα1 hg
  let d7 := decodeRed7 e
  let code_q := d7.1; let code_e := d7.2.1; let C := d7.2.2.1
  let cq := d7.2.2.2.1; let kq := d7.2.2.2.2.1; let ce := d7.2.2.2.2.2.1; let ke := d7.2.2.2.2.2.2
  have hdec : decodeRed7 e = (code_q, code_e, C, cq, kq, ce, ke) := rfl
  rw [hdec] at hb; dsimp only at hb
  have h0 := runsIn_longTruthBitsRawProg code_q (qBound α C n) (cq * cappedPow (n + 1) kq (2 ^ n))
    code_e (ce * cappedPow (n + qBound α C n + 1) ke (2 ^ n)) m n (2 ^ n) zMask x b0
    hb.1 (le_trans (log2_le_self _) hb.2.2.1) (le_trans (log2_le_self _) hb.2.2.2.1)
    (le_trans hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1)
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (le_trans hb.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1)
    hb.2.2.2.2.2.2.2.2.2.2.1 hx
    (le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (le_trans (log2_le_self zMask) hz)
  dsimp only at h0
  have hpar : stageParamsVal α e n =
      .pair (.pair (.nat code_q) (.pair (.nat (qBound α C n)) (.nat (cq * cappedPow (n + 1) kq (2 ^ n)))))
        (.pair (.pair (.nat code_e) (.nat (ce * cappedPow (n + qBound α C n + 1) ke (2 ^ n))))
          (.pair (.nat m) (.pair (.nat n) (.nat (2 ^ n))))) := by
    simp [stageParamsVal, hdec, m]
  rw [hpar]
  exact h0

/-- Closed 1-argument `WordProg` computing the guarded inner branch of `hardStageD` from
`[.pair (.pair setupVal (.word w)) (.nat n)]`, where `setupVal = (params, (bucket, qs_s))`. -/
def hardStageInnerProg (pA : WordProg) (cA kA : ℕ) : WordProg :=
  let setupP (v : WordProg) := .unop .fst (.unop .fst v)
  let parP (v : WordProg) := .unop .fst (setupP v)
  let bktP (v : WordProg) := .unop .fst (.unop .snd (setupP v))
  let qssP (v : WordProg) := .unop .snd (.unop .snd (setupP v))
  let wP (v : WordProg) := .unop .snd (.unop .fst v)
  let nP (v : WordProg) := .unop .snd v
  let bP (v : WordProg) := .unop .natPow2 (nP v)
  .letIn (foldMaskProg (.unop .listLen (bktP (.var 0)))
      -- envA: [i, acc, inp]
      (callPureProg pA (.unop .natPow2 (polyFuelProg cA kA (nP (.var 2))))
        (.binop .listGet (.var 0) (bktP (.var 2)))))
    -- env1: [aMask, inp]
    (.ite (callPureProg inMajRangeRawProg (polyFuelProg inMajRangeRawConstPack.1 7 (bP (.var 1)))
        (.binop .mkPair (parP (.var 1))
          (.binop .mkPair (bktP (.var 1)) (.binop .mkPair (.unop .listLen (qssP (.var 1))) (.var 0)))))
      (.unop .ratOfNat (.constNat 1))
      (.letIn (foldMaskProg (.unop .listLen (qssP (.var 1)))
          -- envZ: [i, acc, aMask, inp]
          (.binop .wordGet (.unop .wordToNat (.binop .listGet (.var 0) (qssP (.var 3)))) (wP (.var 3))))
        -- env2: [zMask, aMask, inp]
        (.letIn (foldFindProg (.unop .listLen (bktP (.var 2)))
            -- envF: [i, acc, len, zMask, aMask, inp]
            (.unop .boolNot (.binop .boolEq (maskBitExpr (.var 4) (.var 0))
              (callPureProg majBitRawProg (polyFuelProg majBitRawConstPack.1 5 (bP (.var 5)))
                (.binop .mkPair (parP (.var 5))
                  (.binop .mkPair (.binop .listGet (.var 0) (bktP (.var 5))) (.var 3)))))))
          -- env3: [pIdxRaw, zMask, aMask, inp]
          (.letIn (.ite (.binop .natLt (.var 0) (.unop .listLen (bktP (.var 3)))) (.var 0) (.constNat 0))
            -- env4: [pIdx, pIdxRaw, zMask, aMask, inp]
            (.letIn (callPureProg longTruthBitsRawProg
                (polyFuelProg majBitRawConstPack.1 5 (bP (.var 4)))
                (.binop .mkPair (parP (.var 4))
                  (.binop .mkPair (.binop .listGet (.var 0) (bktP (.var 4)))
                    (.binop .mkPair (.var 2) (maskBitExpr (.var 3) (.var 0))))))
              -- env5: [ltb, pIdx, pIdxRaw, zMask, aMask, inp]
              (callPureProg querySubsetMartProg
                (polyFuelProg 512 4 (.binop .natAdd (bP (.var 5)) (.unop .wordLen (wP (.var 5)))))
                (.binop .mkPair (.var 0) (wP (.var 5)))))))))

/-- `hardStageInnerProg pA cA kA` is oracle-free. -/
theorem hardStageInnerProg_isOracleFree (pA : WordProg) (cA kA : ℕ) :
    (hardStageInnerProg pA cA kA).IsOracleFree := by
  simp only [hardStageInnerProg, foldMaskProg, foldFindProg, maskBitExpr, callPureProg,
    WordProg.IsOracleFree, and_self, true_and, and_true]
  exact ⟨polyFuelProg_isOracleFree _ _ trivial, polyFuelProg_isOracleFree _ _ trivial,
    polyFuelProg_isOracleFree _ _ trivial, polyFuelProg_isOracleFree _ _ trivial,
    polyFuelProg_isOracleFree _ _ ⟨trivial, trivial⟩⟩

/-- Constant multiplier for `hardStageInnerProg pA cA kA`. -/
def hardStageInnerConstPack (pA : WordProg) (cA kA : ℕ) : { n : ℕ // n =
    progCodeSize pA + progCodeSize inMajRangeRawProg + 2 * progCodeSize majBitRawProg +
      progCodeSize longTruthBitsRawProg + progCodeSize querySubsetMartProg +
      100 * inMajRangeRawConstPack.1 + 200 * majBitRawConstPack.1 +
      40 * (valSize (.nat cA) + kA * (200 + 180 * kA) + 64 * cA + 1024) + 1048576 } :=
  ⟨progCodeSize pA + progCodeSize inMajRangeRawProg + 2 * progCodeSize majBitRawProg +
    progCodeSize longTruthBitsRawProg + progCodeSize querySubsetMartProg +
    100 * inMajRangeRawConstPack.1 + 200 * majBitRawConstPack.1 +
    40 * (valSize (.nat cA) + kA * (200 + 180 * kA) + 64 * cA + 1024) + 1048576, rfl⟩

/-- Elementary `p₂`-dominance helper for `hardStageInnerProg` and `hardStageFactorProg`. -/
theorem p2_scale_le_exp (C d cA kA L W n : ℕ) (hL : L = Nat.log 2 (W + 1))
    (hn : n ≤ 16 ^ d * (L + 2) ^ (d + 1)) :
    let L2 := Nat.log 2 (W + 2) + 1
    let A0 := 16 ^ d * 2 ^ (d + 1) + 1
    let K := (d + 1) * (kA + 1) + 1
    let Cexp := C + 8 * A0 + 16 + cA * A0 ^ kA
    C * ((2 ^ n + W + 1) ^ 8 * 2 ^ (cA * (n + 1) ^ kA)) ≤ 2 ^ (Cexp * L2 ^ K) := by
  intro L2 A0 K Cexp
  have h1L2 : 1 ≤ L2 := by omega
  have h1LK : 1 ≤ L2 ^ K := Nat.one_le_pow _ _ h1L2
  have hL_le : L + 2 ≤ 2 * L2 := by
    have : Nat.log 2 (W + 1) ≤ Nat.log 2 (W + 2) := Nat.log_mono_right (by omega)
    dsimp only [L2]; omega
  have hW_le : W + 1 ≤ 2 ^ L2 := by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (W + 2)
    dsimp only [L2]; omega
  have hcap : 16 ^ d * (L + 2) ^ (d + 1) + 1 ≤ A0 * L2 ^ (d + 1) := by
    have hp : (L + 2) ^ (d + 1) ≤ 2 ^ (d + 1) * L2 ^ (d + 1) := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hL_le (d + 1)
    have h1 : 1 ≤ L2 ^ (d + 1) := Nat.one_le_pow _ _ h1L2
    have hm : 16 ^ d * (L + 2) ^ (d + 1) ≤ 16 ^ d * 2 ^ (d + 1) * L2 ^ (d + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp
    have hA : A0 * L2 ^ (d + 1) = 16 ^ d * 2 ^ (d + 1) * L2 ^ (d + 1) + L2 ^ (d + 1) := by
      dsimp only [A0]; ring
    omega
  have hn1 : n + 1 ≤ A0 * L2 ^ (d + 1) := le_trans (by omega) hcap
  have hn_pow : (n + 1) ^ kA ≤ A0 ^ kA * L2 ^ ((d + 1) * kA) := by
    calc (n + 1) ^ kA ≤ (A0 * L2 ^ (d + 1)) ^ kA := Nat.pow_le_pow_left hn1 kA
      _ = A0 ^ kA * (L2 ^ (d + 1)) ^ kA := Nat.mul_pow _ _ _
      _ = A0 ^ kA * L2 ^ ((d + 1) * kA) := by rw [← pow_mul]
  have hBW : 2 ^ n + W + 1 ≤ 2 ^ (n + L2 + 1) := by
    have h1 : 2 ^ n ≤ 2 ^ (n + L2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : W + 1 ≤ 2 ^ (n + L2) := le_trans hW_le (Nat.pow_le_pow_right (by omega) (by omega))
    rw [pow_succ']; omega
  have hBW8 : (2 ^ n + W + 1) ^ 8 ≤ 2 ^ (8 * (n + L2 + 1)) := by
    calc (2 ^ n + W + 1) ^ 8 ≤ (2 ^ (n + L2 + 1)) ^ 8 := Nat.pow_le_pow_left hBW 8
      _ = 2 ^ ((n + L2 + 1) * 8) := (pow_mul 2 _ 8).symm
      _ = 2 ^ (8 * (n + L2 + 1)) := by ring_nf
  have hC2 : C ≤ 2 ^ C := nat_le_two_pow C
  have hmul : C * ((2 ^ n + W + 1) ^ 8 * 2 ^ (cA * (n + 1) ^ kA)) ≤
      2 ^ (C + 8 * (n + L2 + 1) + cA * (n + 1) ^ kA) := by
    calc C * ((2 ^ n + W + 1) ^ 8 * 2 ^ (cA * (n + 1) ^ kA))
        ≤ 2 ^ C * (2 ^ (8 * (n + L2 + 1)) * 2 ^ (cA * (n + 1) ^ kA)) :=
          Nat.mul_le_mul hC2 (Nat.mul_le_mul_right _ hBW8)
      _ = 2 ^ (C + 8 * (n + L2 + 1) + cA * (n + 1) ^ kA) := by rw [← pow_add, ← pow_add, ← Nat.add_assoc]
  refine le_trans hmul (Nat.pow_le_pow_right (by omega) ?_)
  have hLK1 : L2 ≤ L2 ^ K := le_trans (le_of_eq (pow_one _).symm) (Nat.pow_le_pow_right h1L2 (by dsimp only [K]; omega))
  have hLKd : L2 ^ (d + 1) ≤ L2 ^ K := Nat.pow_le_pow_right h1L2 (by
    have : d + 1 ≤ (d + 1) * (kA + 1) := Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [K]; omega)
  have hLKk : L2 ^ ((d + 1) * kA) ≤ L2 ^ K := Nat.pow_le_pow_right h1L2 (by
    have : (d + 1) * kA ≤ (d + 1) * (kA + 1) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [K]; omega)
  have h1 : C ≤ C * L2 ^ K := Nat.le_mul_of_pos_right C h1LK
  have h2 : 8 * n ≤ 8 * A0 * L2 ^ K := by
    have : n ≤ A0 * L2 ^ K := le_trans (by omega : n ≤ A0 * L2 ^ (d + 1)) (Nat.mul_le_mul_left A0 hLKd)
    calc 8 * n ≤ 8 * (A0 * L2 ^ K) := Nat.mul_le_mul_left 8 this
      _ = 8 * A0 * L2 ^ K := by ring
  have h3 : 8 * L2 + 8 ≤ 16 * L2 ^ K := by omega
  have h4 : cA * (n + 1) ^ kA ≤ cA * A0 ^ kA * L2 ^ K := by
    have : (n + 1) ^ kA ≤ A0 ^ kA * L2 ^ K := le_trans hn_pow (Nat.mul_le_mul_left _ hLKk)
    calc cA * (n + 1) ^ kA ≤ cA * (A0 ^ kA * L2 ^ K) := Nat.mul_le_mul_left cA this
      _ = cA * A0 ^ kA * L2 ^ K := by ring
  have h5 : Cexp * L2 ^ K = C * L2 ^ K + 8 * A0 * L2 ^ K + 16 * L2 ^ K + cA * A0 ^ kA * L2 ^ K := by
    dsimp only [Cexp]; ring
  omega

/-- Helper distribution identity for `hardStageInnerConstPack`. -/
theorem nat_mul_inner_hard (pA pI pM pL pQ cI cM cK d S : ℕ) :
    (pA + pI + 2 * pM + pL + pQ + 100 * cI + 200 * cM + 40 * cK + d) * S =
      pA * S + pI * S + 2 * (pM * S) + pL * S + pQ * S +
      100 * (cI * S) + 200 * (cM * S) + 40 * (cK * S) + d * S := by ring

/-- Arithmetic budget combiner for the outer `runsIn_hardStageInnerProg` cost bound. -/
theorem nat_hardStage_inner_top_combine {S U7 pA' pI' pM' pL' pQ' cI' cM' cK' pfI maL meE cIB7 ov : ℕ}
    (hU7S : U7 ≤ S) (h1 : pfI ≤ 33 * (cI' * U7) + 5234 * U7)
    (h2 : maL ≤ pA' * S + cK' * S + 160 * S)
    (h3 : meE ≤ 2 * (pM' * S) + pL' * S + pQ' * S + 200 * (cM' * S) + 262144 * S)
    (h4 : pI' ≤ pI' * S) (h5 : cI' * U7 ≤ cI' * S) (h6 : cIB7 ≤ cI' * S) (h7 : ov ≤ 1000 * S) :
    maL + pI' + pfI + 3 * cIB7 + meE + ov ≤
      pA' * S + pI' * S + 2 * (pM' * S) + pL' * S + pQ' * S +
        100 * (cI' * S) + 200 * (cM' * S) + 40 * (cK' * S) + 1048576 * S := by
  omega

/-- Rational output value of the guarded inner branch `hardStageInnerProg`. -/
def hardStageInnerOut (α : ℚ) (A : Lang) (e n : ℕ) (w : List Bool) : ℚ :=
  if bvm99InMajRangeA α e n A = true then 1
  else
    let C := (decodeRed7 e).2.2.1
    let q := qBound α C n
    let m := shortLen α C n
    let bucket := findBucket (simQ α e n) m q n
    let qs_s := shortQueries m (simQ α e n (bucket.getD 0 []))
    let zMask := maskOfBits qs_s.length (fun i => w.getD (wordToNat (qs_s.getD i.1 [])) false)
    hardStageBranch α A e n bucket zMask w

/-- Exact fuel bound for `hardStageInnerProg` in terms of `S = (2 ^ n + w.length + 1) ^ 8 * 2 ^ (cA * (n + 1) ^ kA)`. -/
theorem runsIn_hardStageInnerProg {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) {A : Lang}
    {pA : WordProg} {cA kA : ℕ}
    (hcA : kA + 1 ≤ cA) (hkA : 1 ≤ kA)
    (hA : ∀ x : Word, RunsIn (fun _ => false) pA [.word x] (.bool (A x)) (2 ^ (cA * (x.length + 1) ^ kA)))
    {e n : ℕ} {w : List Bool} (hg : bvm99Guard α e n = true) :
    let (_, _, C, _, _, _, _) := decodeRed7 e
    let q := qBound α C n
    let m := shortLen α C n
    let bucket := findBucket (simQ α e n) m q n
    let qs_s := shortQueries m (simQ α e n (bucket.getD 0 []))
    let setupVal : Val := .pair (stageParamsVal α e n)
      (.pair (.list (bucket.map Val.word)) (.list (qs_s.map Val.word)))
    RunsIn (fun _ => false) (hardStageInnerProg pA cA kA)
      [.pair (.pair setupVal (.word w)) (.nat n)] (.rat (hardStageInnerOut α A e n w))
      ((hardStageInnerConstPack pA cA kA).1 * ((2 ^ n + w.length + 1) ^ 8 * 2 ^ (cA * (n + 1) ^ kA))) := by
  have hb := bvm99Guard_B_bounds hα0 hα1 hg
  have hbk := bvm99Guard_bucket_spec hα0 hα1 hg
  rcases hdec : decodeRed7 e with ⟨code_q, code_e, C, cq, kq, ce, ke⟩
  rw [hdec] at hb hbk; dsimp only at hb hbk ⊢
  set q := qBound α C n; set m := shortLen α C n; set B := 2 ^ n; set W := w.length
  set bucket := findBucket (simQ α e n) m q n
  set qs_s := shortQueries m (simQ α e n (bucket.getD 0 []))
  set setupVal : Val := .pair (stageParamsVal α e n)
    (.pair (.list (bucket.map Val.word)) (.list (qs_s.map Val.word)))
  set MA := 2 ^ (cA * (n + 1) ^ kA)
  set U := B + W + 1
  set S := U ^ 8 * MA
  have h1B : 1 ≤ B := hb.1
  have h1U : 1 ≤ U := by omega
  have h1MA : 1 ≤ MA := Nat.one_le_two_pow
  have h1S : 1 ≤ S := Nat.mul_pos (Nat.one_le_pow _ _ h1U) h1MA
  have hU_pow : ∀ k ≤ 8, U ^ k ≤ U ^ 8 := fun k hk => Nat.pow_le_pow_right h1U hk
  have hU8_S : U ^ 8 ≤ S := Nat.le_mul_of_pos_right _ h1MA
  have hMA_S : MA ≤ S := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ h1U)
  have hU_le : U ≤ U ^ 8 := le_trans (le_of_eq (pow_one U).symm) (hU_pow 1 (by omega))
  have hU2_le : U ^ 2 ≤ U ^ 8 := hU_pow 2 (by omega)
  have hU4_le : U ^ 4 ≤ U ^ 8 := hU_pow 4 (by omega)
  have hU5_le : U ^ 5 ≤ U ^ 8 := hU_pow 5 (by omega)
  have hU6_le : U ^ 6 ≤ U ^ 8 := hU_pow 6 (by omega)
  have hU7_le : U ^ 7 ≤ U ^ 8 := hU_pow 7 (by omega)
  have hB1_U : B + 1 ≤ U := by omega
  have hW1_U : W + 1 ≤ U := by omega
  have hnk_MA : (n + 1) ^ kA ≤ MA := by
    have h1 : n + 1 ≤ 2 ^ (n + 1) := nat_le_two_pow (n + 1)
    have h2 : (n + 1) ^ kA ≤ 2 ^ (kA * (n + 1)) := by
      calc (n + 1) ^ kA ≤ (2 ^ (n + 1)) ^ kA := Nat.pow_le_pow_left h1 kA
        _ = 2 ^ ((n + 1) * kA) := (pow_mul 2 _ _).symm
        _ = 2 ^ (kA * (n + 1)) := by ring_nf
    have h3 : kA * (n + 1) ≤ cA * (n + 1) ^ kA := by
      have hp : n + 1 ≤ (n + 1) ^ kA := le_trans (le_of_eq (pow_one _).symm) (Nat.pow_le_pow_right (by omega) hkA)
      exact Nat.mul_le_mul (by omega) hp
    exact le_trans h2 (Nat.pow_le_pow_right (by omega) h3)
  have hcnk_MA : cA * (n + 1) ^ kA ≤ MA := nat_le_two_pow _
  have hbl : bucket.length ≤ B := by rw [hbk.1]; have := hb.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have h2b : 2 ^ bucket.length ≤ B := by rw [hbk.1]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqsl_le : qs_s.length ≤ B := le_trans hbk.2.2.2.2.1 (le_trans hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1)
  have h2s : 2 ^ qs_s.length ≤ B := hbk.2.2.2.2.2.2
  have hvs_par : valSize (stageParamsVal α e n) ≤ 10 * U + 12 :=
    le_trans (valSize_stageParamsVal hα0 hα1 hg) (by omega)
  have hvs_bkt : valSize (.list (bucket.map Val.word)) ≤ U ^ 2 :=
    le_trans (valSize_wordList_le_sq hbl (fun x hx => by have := hbk.2.2.1 x hx; omega))
      (Nat.pow_le_pow_left hB1_U 2)
  have hvs_qss : valSize (.list (qs_s.map Val.word)) ≤ U ^ 2 :=
    le_trans (valSize_wordList_le_sq hqsl_le (fun y hy => by
      have := (((shortLongQueries_spec m (simQ α e n (bucket.getD 0 []))).2.2.1 y).mp hy).2
      have := hb.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)) (Nat.pow_le_pow_left hB1_U 2)
  have hvs_bqp : valSize (.pair (.list (bucket.map Val.word)) (.list (qs_s.map Val.word))) ≤ 2 * U ^ 2 + 1 := by
    rw [valSize_pair]; omega
  have hvs_setup : valSize setupVal ≤ 2 * U ^ 2 + 10 * U + 14 := by dsimp only [setupVal]; rw [valSize_pair]; omega
  have hvs_w : valSize (.word w) = W + 1 := by simp [valSize, W]
  have hvs_n : valSize (.nat n) ≤ U := by have := valSize_nat_le_of_le hb.2.2.2.2.2.2.2.2.2.2.1; omega
  have hvs_B : valSize (.nat B) ≤ U := by dsimp only [B]; rw [valSize_nat_pow2]; omega
  let sw : Val := .pair setupVal (.word w)
  let inp : Val := .pair sw (.nat n)
  have hvs_sw : valSize sw ≤ 2 * U ^ 2 + 11 * U + 16 := by dsimp only [sw]; rw [valSize_pair, hvs_w]; omega
  have hvs_inp : valSize inp ≤ 2 * U ^ 2 + 12 * U + 17 := by dsimp only [inp]; rw [valSize_pair]; omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hblen0 := runsIn_listLen (runsIn_fst (runsIn_snd (runsIn_fst (runsIn_fst hv0))))
  rw [List.length_map] at hblen0
  let CK := valSize (.nat cA) + kA * (200 + 180 * kA) + 64 * cA + 1024
  -- Step 1: `aMask` via `foldMaskProg`
  have haMask := runsIn_foldMaskProg (fun i => A (bucket.getD i [])) hblen0
    (cp := (progCodeSize pA + CK + 128) * (U ^ 2 * MA))
    (fun i hi acc _ => by
      let envA : List Val := [.nat i, .nat acc, inp]
      have hav0 : RunsIn (fun _ => false) (.var 0) envA (.nat i) (valSize (.nat i) + 1) := runsIn_var_eq rfl
      have hav2 : RunsIn (fun _ => false) (.var 2) envA inp (valSize inp + 1) := runsIn_var_eq rfl
      have hbi : (bucket.map Val.word).getD i (.nat 0) = .word (bucket.getD i []) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      have hget := runsIn_listGet hav0 (runsIn_fst (runsIn_snd (runsIn_fst (runsIn_fst hav2))))
      rw [hbi] at hget
      have hxi_len : (bucket.getD i []).length = n := by
        have : bucket.getD i [] = bucket[i] := by simp [List.getD_eq_getElem?_getD, hi]
        rw [this]; exact hbk.2.2.1 bucket[i] (List.getElem_mem hi)
      have hpfA := runsIn_polyFuelProg (runsIn_snd hav2) cA kA
      have hpowA := runsIn_natPow2 hpfA
      have hpA_run : RunsIn (fun _ => false) pA [.word (bucket.getD i [])] (.bool (A (bucket.getD i []))) MA := by
        have h0 := hA (bucket.getD i [])
        rw [hxi_len] at h0
        exact h0
      have hcall := runsIn_callPureProg_le hpowA hget hpA_run
      refine runsIn_mono ?_ hcall
      clear hv0 hblen0 hav0 hav2 hget hpfA hpowA hpA_run hcall
      set UM := U ^ 2 * MA
      have hvs_i : valSize (.nat i) ≤ U := by have := valSize_nat_le_of_le (le_trans (le_of_lt hi) hbl); omega
      have hvs_xi : valSize (.word (bucket.getD i [])) ≤ U := by rw [valSize, hxi_len]; omega
      have hvs_MA : valSize (.nat (2 ^ (cA * (n + 1) ^ kA))) ≤ MA + 1 := by
        dsimp only [MA]; rw [valSize_nat_pow2]; omega
      have h1UM : 1 ≤ UM := Nat.mul_pos (Nat.one_le_pow _ _ h1U) h1MA
      have hU_U2 : U ≤ U ^ 2 :=
        le_trans (le_of_eq (pow_one U).symm) (Nat.pow_le_pow_right h1U (by decide : 1 ≤ 2))
      have hU2_UM : U ^ 2 ≤ UM := Nat.le_mul_of_pos_right _ h1MA
      have hMA_UM : MA ≤ UM := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ h1U)
      have hcn_le : valSize inp + 1 + valSize (.nat n) + 1 ≤ 60 * UM := by omega
      have hpf_le := polyFuelProg_cost_le (cn := valSize inp + 1 + valSize (.nat n) + 1) (n := n)
        (c := cA) (k := kA) (A := 60) (P := UM) h1UM (by omega) hcn_le (by omega)
      have hpA_le : progCodeSize pA ≤ progCodeSize pA * UM := Nat.le_mul_of_pos_right _ h1UM
      have hCK_ge : (valSize (.nat cA) + kA * (2 * 60 + 3 * kA * 60 + 10) + cA * 60 + 10) * UM ≤
          CK * UM := Nat.mul_le_mul_right _ (by
            have h1 : kA * (2 * 60 + 3 * kA * 60 + 10) ≤ kA * (200 + 180 * kA) :=
              Nat.mul_le_mul_left kA (by omega)
            dsimp only [CK]; omega)
      have hpf_ck := le_trans hpf_le hCK_ge
      have hd1 : (progCodeSize pA + CK + 128) * UM = progCodeSize pA * UM + CK * UM + 128 * UM := by ring
      change _ ≤ (progCodeSize pA + CK + 128) * UM
      rw [hd1]
      simp only [valSize_pair, hvs_w]
      generalize progCodeSize pA = pX, CK = cX at hpA_le hpf_ck ⊢
      omega)
  set aMask := maskOfBits bucket.length (fun i => A (bucket.getD i.1 []))
  have haMask_le : aMask ≤ B := le_trans (le_of_lt (maskOfBits_spec bucket.length _).1) h2b
  have hvs_aMask : valSize (.nat aMask) ≤ U := by have := valSize_nat_le_of_le haMask_le; omega
  let env1 := [Val.nat aMask, inp]
  have h1v0 : RunsIn (fun _ => false) (.var 0) env1 (.nat aMask) (valSize (.nat aMask) + 1) := runsIn_var_eq rfl
  have h1v1 : RunsIn (fun _ => false) (.var 1) env1 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hB1 := runsIn_natPow2 (runsIn_snd h1v1)
  have hqss_len1 := runsIn_listLen (runsIn_snd (runsIn_snd (runsIn_fst (runsIn_fst h1v1))))
  rw [List.length_map] at hqss_len1
  have hinm_inner : RunsIn (fun _ => false) inMajRangeRawProg
      [.pair (stageParamsVal α e n) (.pair (.list (bucket.map Val.word)) (.pair (.nat qs_s.length) (.nat aMask)))]
      (.bool (bvm99InMajRangeA α e n A)) (inMajRangeRawConstPack.1 * (B + 1) ^ 7) := by
    have h0 := runsIn_inMajRangeRawProg_sim hα0 hα1 hg haMask_le
    dsimp only at h0
    have hCeq : (decodeRed7 e).2.2.1 = C := by rw [hdec]
    rw [hCeq] at h0
    have heq : inMajRange (simQ α e n) (simE α e n) m bucket qs_s.length aMask = bvm99InMajRangeA α e n A := by
      unfold bvm99InMajRangeA; rw [hdec]
    rw [← heq]
    exact h0
  have hinm := runsIn_callPureProg_le (runsIn_polyFuelProg hB1 inMajRangeRawConstPack.1 7)
    (runsIn_mkPair (runsIn_fst (runsIn_fst (runsIn_fst h1v1)))
      (runsIn_mkPair (runsIn_fst (runsIn_snd (runsIn_fst (runsIn_fst h1v1))))
        (runsIn_mkPair hqss_len1 h1v0))) hinm_inner
  have hr1 := runsIn_ratOfNat (runsIn_constNat (fun _ => false) env1 1)
  simp only [Nat.cast_one] at hr1
  -- Else branch: `bvm99InMajRangeA α e n A = false`
  have helse : bvm99InMajRangeA α e n A = false →
      RunsIn (fun _ => false)
        (.letIn (foldMaskProg (.unop .listLen (.unop .snd (.unop .snd (.unop .fst (.unop .fst (.var 1))))))
            (.binop .wordGet (.unop .wordToNat (.binop .listGet (.var 0)
              (.unop .snd (.unop .snd (.unop .fst (.unop .fst (.var 3))))))) (.unop .snd (.unop .fst (.var 3)))))
          (.letIn (foldFindProg (.unop .listLen (.unop .fst (.unop .snd (.unop .fst (.unop .fst (.var 2))))))
              (.unop .boolNot (.binop .boolEq (maskBitExpr (.var 4) (.var 0))
                (callPureProg majBitRawProg (polyFuelProg majBitRawConstPack.1 5 (.unop .natPow2 (.unop .snd (.var 5))))
                  (.binop .mkPair (.unop .fst (.unop .fst (.unop .fst (.var 5))))
                    (.binop .mkPair (.binop .listGet (.var 0)
                      (.unop .fst (.unop .snd (.unop .fst (.unop .fst (.var 5)))))) (.var 3)))))))
            (.letIn (.ite (.binop .natLt (.var 0)
                (.unop .listLen (.unop .fst (.unop .snd (.unop .fst (.unop .fst (.var 3))))))) (.var 0) (.constNat 0))
              (.letIn (callPureProg longTruthBitsRawProg
                  (polyFuelProg majBitRawConstPack.1 5 (.unop .natPow2 (.unop .snd (.var 4))))
                  (.binop .mkPair (.unop .fst (.unop .fst (.unop .fst (.var 4))))
                    (.binop .mkPair (.binop .listGet (.var 0)
                        (.unop .fst (.unop .snd (.unop .fst (.unop .fst (.var 4))))))
                      (.binop .mkPair (.var 2) (maskBitExpr (.var 3) (.var 0))))))
                (callPureProg querySubsetMartProg
                  (polyFuelProg 512 4 (.binop .natAdd (.unop .natPow2 (.unop .snd (.var 5)))
                    (.unop .wordLen (.unop .snd (.unop .fst (.var 5))))))
                  (.binop .mkPair (.var 0) (.unop .snd (.unop .fst (.var 5)))))))))
        env1
        (.rat (let zMask := maskOfBits qs_s.length (fun i => w.getD (wordToNat (qs_s.getD i.1 [])) false)
          let pIdx := hardStagePickIdx α A e n bucket zMask
          let x := bucket.getD pIdx []
          let qs_l := longQueries m (simQ α e n x)
          querySubsetMartingale qs_l (fun u =>
            simE α e n x (combineQueryAnswers m (simQ α e n x) zMask (maskOfBits qs_l.length u)) == A x) w))
        ((2 * progCodeSize majBitRawProg + progCodeSize longTruthBitsRawProg +
          progCodeSize querySubsetMartProg + 200 * majBitRawConstPack.1 + 262144) * U ^ 8) := by
    intro hnot
    -- Step 2: `zMask`
    have hzMask := runsIn_foldMaskProg (fun i => w.getD (wordToNat (qs_s.getD i [])) false) hqss_len1
      (cp := 128 * U ^ 2)
      (fun i hi acc _ => by
        let envZ : List Val := [.nat i, .nat acc, .nat aMask, inp]
        have hzv0 : RunsIn (fun _ => false) (.var 0) envZ (.nat i) (valSize (.nat i) + 1) := runsIn_var_eq rfl
        have hzv3 : RunsIn (fun _ => false) (.var 3) envZ inp (valSize inp + 1) := runsIn_var_eq rfl
        have hgi : (qs_s.map Val.word).getD i (.nat 0) = .word (qs_s.getD i []) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        have hget := runsIn_listGet hzv0 (runsIn_snd (runsIn_snd (runsIn_fst (runsIn_fst hzv3))))
        rw [hgi] at hget
        have hrun := runsIn_wordGet (runsIn_wordToNat hget) (runsIn_snd (runsIn_fst hzv3))
        refine runsIn_mono ?_ hrun
        have hmem : qs_s.getD i [] ∈ qs_s := by
          have : qs_s.getD i [] = qs_s[i] := by simp [List.getD_eq_getElem?_getD, hi]
          rw [this]; exact List.getElem_mem hi
        have hyl : (qs_s.getD i []).length ≤ B := by
          have := (((shortLongQueries_spec m (simQ α e n (bucket.getD 0 []))).2.2.1 _).mp hmem).2
          have := hb.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
        have hvs_i : valSize (.nat i) ≤ U := by have := valSize_nat_le_of_le (le_trans (le_of_lt hi) hqsl_le); omega
        have hvs_yi : valSize (.word (qs_s.getD i [])) ≤ U := by rw [valSize]; omega
        have hvs_wtn : valSize (.nat (wordToNat (qs_s.getD i []))) ≤ U + 1 := by
          have h1 := (wordToNat_bounds (qs_s.getD i [])).2
          have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ hyl)
          have h3 : Nat.log 2 (wordToNat (qs_s.getD i [])) ≤ B + 1 := by
            have := Nat.log_mono_right (b := 2) (show wordToNat (qs_s.getD i []) ≤ 2 ^ (B + 1) by omega)
            rwa [Nat.log_pow (by omega : 1 < 2)] at this
          rw [valSize]; omega
        have hU_U2 : U ≤ U ^ 2 :=
          le_trans (le_of_eq (pow_one U).symm) (Nat.pow_le_pow_right h1U (by decide : 1 ≤ 2))
        have h1_U2 : 1 ≤ U ^ 2 := Nat.one_le_pow _ _ h1U
        simp only [valSize_pair, hvs_w]
        omega)
    set zMask := maskOfBits qs_s.length (fun i => w.getD (wordToNat (qs_s.getD i.1 [])) false)
    have hz_le : zMask ≤ B := le_trans (le_of_lt (maskOfBits_spec qs_s.length _).1) h2s
    have hvs_z : valSize (.nat zMask) ≤ U := by have := valSize_nat_le_of_le hz_le; omega
    let env2 := Val.nat zMask :: env1
    have h2v2 : RunsIn (fun _ => false) (.var 2) env2 inp (valSize inp + 1) := runsIn_var_eq rfl
    have hblen2 := runsIn_listLen (runsIn_fst (runsIn_snd (runsIn_fst (runsIn_fst h2v2))))
    rw [List.length_map] at hblen2
    -- Step 3: `pIdxRaw` via `foldFindProg`
    let fpred : ℕ → Bool := fun i =>
      !(A (bucket.getD i []) == majBit (simQ α e n) (simE α e n) m (bucket.getD i []) zMask)
    have hfind := runsIn_foldFindProg fpred hblen2
      (cp := (progCodeSize majBitRawProg + 100 * majBitRawConstPack.1 + 32768) * U ^ 6)
      (fun i hi => by
        let envF : List Val := [.nat i, .nat bucket.length, .nat bucket.length, .nat zMask, .nat aMask, inp]
        have hfv0 : RunsIn (fun _ => false) (.var 0) envF (.nat i) (valSize (.nat i) + 1) := runsIn_var_eq rfl
        have hfv3 : RunsIn (fun _ => false) (.var 3) envF (.nat zMask) (valSize (.nat zMask) + 1) := runsIn_var_eq rfl
        have hfv4 : RunsIn (fun _ => false) (.var 4) envF (.nat aMask) (valSize (.nat aMask) + 1) := runsIn_var_eq rfl
        have hfv5 : RunsIn (fun _ => false) (.var 5) envF inp (valSize inp + 1) := runsIn_var_eq rfl
        have hbi : (bucket.map Val.word).getD i (.nat 0) = .word (bucket.getD i []) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        have hget := runsIn_listGet hfv0 (runsIn_fst (runsIn_snd (runsIn_fst (runsIn_fst hfv5))))
        rw [hbi] at hget
        have hxi_len : (bucket.getD i []).length ≤ B := by
          have : bucket.getD i [] = bucket[i] := by simp [List.getD_eq_getElem?_getD, hi]
          rw [this]; have := hbk.2.2.1 bucket[i] (List.getElem_mem hi); omega
        have hmb_in := runsIn_majBitRawProg_sim hα0 hα1 hg hxi_len hz_le
        have hmb_in' : RunsIn (fun _ => false) majBitRawProg
            [.pair (stageParamsVal α e n) (.pair (.word (bucket.getD i [])) (.nat zMask))]
            (.bool (majBit (simQ α e n) (simE α e n) m (bucket.getD i []) zMask))
            (majBitRawConstPack.1 * (B + 1) ^ 5) := by simpa [hdec, m, B] using hmb_in
        have hcall := runsIn_callPureProg_le
          (runsIn_polyFuelProg (runsIn_natPow2 (runsIn_snd hfv5)) majBitRawConstPack.1 5)
          (runsIn_mkPair (runsIn_fst (runsIn_fst (runsIn_fst hfv5))) (runsIn_mkPair hget hfv3)) hmb_in'
        have hmbit := runsIn_maskBitExpr hfv4 hfv0
        have hmbit_eq : maskBit aMask i = A (bucket.getD i []) := (maskOfBits_spec bucket.length _).2.1 ⟨i, hi⟩
        rw [hmbit_eq] at hmbit
        have hres := runsIn_boolNot (runsIn_boolEq hmbit hcall)
        refine runsIn_mono ?_ hres
        clear hv0 hblen0 haMask h1v0 h1v1 hB1 hqss_len1 hinm_inner hinm hr1 hzMask h2v2 hblen2
          hfv0 hfv3 hfv4 hfv5 hget hmb_in hmb_in' hcall hmbit hres
        have hvs_i : valSize (.nat i) ≤ U := by have := valSize_nat_le_of_le (le_trans (le_of_lt hi) hbl); omega
        have hvs_2i : valSize (.nat (2 ^ i)) ≤ U := by rw [valSize_nat_pow2]; omega
        have hvs_div : valSize (.nat (aMask / 2 ^ i)) ≤ U := by
          have := valSize_nat_le_of_le (le_trans (Nat.div_le_self aMask (2 ^ i)) haMask_le); omega
        have hvs_xi : valSize (.word (bucket.getD i [])) ≤ U := by rw [valSize]; omega
        have hvs_xz := valSize_pair_le hvs_xi hvs_z
        have hvs_arg := valSize_pair_le hvs_par hvs_xz
        have h1U5 : 1 ≤ U ^ 5 := Nat.one_le_pow _ _ h1U
        have h1U6 : 1 ≤ U ^ 6 := Nat.one_le_pow _ _ h1U
        have hU_U2 : U ≤ U ^ 2 :=
          le_trans (le_of_eq (pow_one U).symm) (Nat.pow_le_pow_right h1U (by decide : 1 ≤ 2))
        have hU2_5 : U ^ 2 ≤ U ^ 5 := Nat.pow_le_pow_right h1U (by decide)
        have hU2_6 : U ^ 2 ≤ U ^ 6 := Nat.pow_le_pow_right h1U (by decide)
        have hU5_6 : U ^ 5 ≤ U ^ 6 := Nat.pow_le_pow_right h1U (by decide)
        have hB5_U5 : (B + 1) ^ 5 ≤ U ^ 5 := Nat.pow_le_pow_left hB1_U 5
        have hB1_U5 : B + 1 ≤ 32 * U ^ 5 :=
          le_trans (le_trans hB1_U (le_trans hU_U2 hU2_5)) (Nat.le_mul_of_pos_left _ (by decide))
        have hpf := polyFuelProg_cost_simple (cn := valSize inp + 1 + valSize (.nat n) + 1 + valSize (.nat B) + 1)
          (n := B) (c := majBitRawConstPack.1) (k := 5) (A := 32) (P := U ^ 5)
          h1U5 hB1_U5 (by omega) (le_trans hB5_U5 (Nat.le_mul_of_pos_left _ (by decide)))
        have hpf' := nat_polyFuel_split majBitRawConstPack.1 (32 + 1)
          (5 * (2 * 32 + 3 * 5 * 32 + 10)) 12 (U ^ 5)
        have h2782 : 5 * (2 * 32 + 3 * 5 * 32 + 10) + 12 = 2782 := by decide
        rw [h2782] at hpf'; rw [hpf'] at hpf
        have hpM : progCodeSize majBitRawProg ≤ progCodeSize majBitRawProg * U ^ 6 := Nat.le_mul_of_pos_right _ h1U6
        have hcM : majBitRawConstPack.1 * (B + 1) ^ 5 ≤ majBitRawConstPack.1 * U ^ 6 :=
          Nat.mul_le_mul_left _ (le_trans hB5_U5 hU5_6)
        have hcM5 : majBitRawConstPack.1 * U ^ 5 ≤ majBitRawConstPack.1 * U ^ 6 := Nat.mul_le_mul_left _ hU5_6
        have hd := nat_mul3_add (progCodeSize majBitRawProg) 100 majBitRawConstPack.1 32768 (U ^ 6)
        have h2n_B : 2 ^ n = B := rfl
        rw [hd, h2n_B]
        simp only [valSize_pair, hvs_w]
        generalize progCodeSize majBitRawProg = pM, majBitRawConstPack.1 = cM at hpf hpM hcM hcM5 ⊢
        omega)
    set pIdxRaw := ((List.range bucket.length).find? fpred).getD bucket.length
    have hpRaw_le : pIdxRaw ≤ bucket.length := by
      dsimp only [pIdxRaw]
      cases hf : (List.range bucket.length).find? fpred with
      | none => simp
      | some k => exact le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some hf))
    let env3 := Val.nat pIdxRaw :: env2
    have h3v0 : RunsIn (fun _ => false) (.var 0) env3 (.nat pIdxRaw) (valSize (.nat pIdxRaw) + 1) := runsIn_var_eq rfl
    have h3v3 : RunsIn (fun _ => false) (.var 3) env3 inp (valSize inp + 1) := runsIn_var_eq rfl
    have hblen3 := runsIn_listLen (runsIn_fst (runsIn_snd (runsIn_fst (runsIn_fst h3v3))))
    rw [List.length_map] at hblen3
    have hpIdx_run := runsIn_ite (runsIn_natLt h3v0 hblen3) (fun _ => h3v0) (fun _ => runsIn_constNat _ env3 0)
    set pIdx := hardStagePickIdx α A e n bucket zMask
    have hpIdx_eq : (if decide (pIdxRaw < bucket.length) then Val.nat pIdxRaw else Val.nat 0) = .nat pIdx := by
      dsimp only [pIdx, hardStagePickIdx, pIdxRaw, fpred]; rw [hdec]; dsimp only
      simp only [decide_eq_true_eq]
      split_ifs <;> rfl
    rw [hpIdx_eq] at hpIdx_run
    have hpIdx_lt : pIdx < bucket.length := by
      have hps := hardStagePickIdx_spec (zMask := zMask) hnot
      rw [hdec] at hps; dsimp only at hps
      exact (hps (maskOfBits_spec qs_s.length _).1).1
    let env4 := Val.nat pIdx :: env3
    have h4v0 : RunsIn (fun _ => false) (.var 0) env4 (.nat pIdx) (valSize (.nat pIdx) + 1) := runsIn_var_eq rfl
    have h4v2 : RunsIn (fun _ => false) (.var 2) env4 (.nat zMask) (valSize (.nat zMask) + 1) := runsIn_var_eq rfl
    have h4v3 : RunsIn (fun _ => false) (.var 3) env4 (.nat aMask) (valSize (.nat aMask) + 1) := runsIn_var_eq rfl
    have h4v4 : RunsIn (fun _ => false) (.var 4) env4 inp (valSize inp + 1) := runsIn_var_eq rfl
    set x := bucket.getD pIdx []
    have hbx : (bucket.map Val.word).getD pIdx (.nat 0) = .word x := by
      simp [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpIdx_lt]
    have hgetx := runsIn_listGet h4v0 (runsIn_fst (runsIn_snd (runsIn_fst (runsIn_fst h4v4))))
    rw [hbx] at hgetx
    have hx_len : x.length ≤ B := by
      have : x = bucket[pIdx] := by simp [x, List.getD_eq_getElem?_getD, hpIdx_lt]
      rw [this]; have := hbk.2.2.1 bucket[pIdx] (List.getElem_mem hpIdx_lt); omega
    have hmb_p := runsIn_maskBitExpr h4v3 h4v0
    have hmb_peq : maskBit aMask pIdx = A x := (maskOfBits_spec bucket.length _).2.1 ⟨pIdx, hpIdx_lt⟩
    rw [hmb_peq] at hmb_p
    set qs_l := longQueries m (simQ α e n x)
    set tb : Word := (List.range (2 ^ qs_l.length)).map fun uMask =>
      simE α e n x (combineQueryAnswers m (simQ α e n x) zMask uMask) == A x
    have hltb_in : RunsIn (fun _ => false) longTruthBitsRawProg
        [.pair (stageParamsVal α e n) (.pair (.word x) (.pair (.nat zMask) (.bool (A x))))]
        (.pair (.list (qs_l.map Val.word)) (.word tb)) (majBitRawConstPack.1 * (B + 1) ^ 5) := by
      simpa [hdec, m, B, qs_l, tb] using runsIn_longTruthBitsRawProg_sim hα0 hα1 hg hx_len hz_le (b0 := A x)
    have hltb := runsIn_callPureProg_le
      (runsIn_polyFuelProg (runsIn_natPow2 (runsIn_snd h4v4)) majBitRawConstPack.1 5)
      (runsIn_mkPair (runsIn_fst (runsIn_fst (runsIn_fst h4v4)))
        (runsIn_mkPair hgetx (runsIn_mkPair h4v2 hmb_p))) hltb_in
    let env5 := Val.pair (.list (qs_l.map Val.word)) (.word tb) :: env4
    have h5v0 : RunsIn (fun _ => false) (.var 0) env5 (.pair (.list (qs_l.map Val.word)) (.word tb))
        (valSize (.pair (.list (qs_l.map Val.word)) (.word tb)) + 1) := runsIn_var_eq rfl
    have h5v5 : RunsIn (fun _ => false) (.var 5) env5 inp (valSize inp + 1) := runsIn_var_eq rfl
    have hproj : cantorFst (cantorSnd (cantorSnd e)) = C ∧
        cantorFst (cantorSnd (cantorSnd (cantorSnd e))) = cq ∧
        cantorFst (cantorSnd (cantorSnd (cantorSnd (cantorSnd e)))) = kq := by
      have h0 := hdec; unfold decodeRed7 at h0; simp only [Prod.mk.injEq] at h0
      exact ⟨h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1⟩
    have hqsl_q : qs_l.length ≤ q := by
      have h1 := (shortLongQueries_spec m (simQ α e n x)).2.2.2.2.1
      have h2 := (simQ_bounds α e n x).1; rw [hproj.1] at h2; exact le_trans h1 h2
    have h2ql : 2 ^ qs_l.length ≤ B :=
      le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ_of_le hqsl_q)) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hqsl_w : ∀ y ∈ qs_l, y.length ≤ B := fun y hy => by
      have h1 := (simQ_bounds α e n x).2 y (((shortLongQueries_spec m (simQ α e n x)).2.2.2.2.2 y).mp hy).1
      rw [hproj.2.1, hproj.2.2] at h1; exact le_trans h1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hqm_in : RunsIn (fun _ => false) querySubsetMartProg
        [.pair (.pair (.list (qs_l.map Val.word)) (.word tb)) (.word w)]
        (.rat (querySubsetMartingale qs_l (fun u =>
          simE α e n x (combineQueryAnswers m (simQ α e n x) zMask (maskOfBits qs_l.length u)) == A x) w))
        (512 * (B + W + 1) ^ 4) := by
      refine runsIn_mono ?_ (runsIn_querySubsetMartProg qs_l _ tb w B h1B h2ql hqsl_w (by simp [tb]) (fun u hu => by
        simp only [tb, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
          Option.map_some, Option.getD_some]
        rw [(maskOfBits_spec qs_l.length (fun _ => false)).2.2 u hu]))
      have h1 : (B + 1) ^ 4 ≤ (B + W + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h2 : (B + 1) * (W + 1) ≤ (B + W + 1) ^ 4 := by
        have h3 : (B + 1) * (W + 1) ≤ (B + W + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        exact le_trans h3 (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4))
      have hW_def : w.length = W := rfl
      rw [hW_def, Nat.mul_assoc 32 (B + 1) (W + 1)]; omega
    have hqm := runsIn_callPureProg_le
      (runsIn_polyFuelProg (runsIn_natAdd (runsIn_natPow2 (runsIn_snd h5v5))
        (runsIn_wordLen (runsIn_snd (runsIn_fst h5v5)))) 512 4)
      (runsIn_mkPair h5v0 (runsIn_snd (runsIn_fst h5v5))) hqm_in
    have hvs_bl : valSize (.nat bucket.length) ≤ U := by have := valSize_nat_le_of_le hbl; omega
    have hvs_qls : valSize (.nat qs_s.length) ≤ U := by have := valSize_nat_le_of_le hqsl_le; omega
    have hvs_pRaw : valSize (.nat pIdxRaw) ≤ U := by have := valSize_nat_le_of_le (le_trans hpRaw_le hbl); omega
    have hvs_pIdx : valSize (.nat pIdx) ≤ U := by have := valSize_nat_le_of_le (le_trans (le_of_lt hpIdx_lt) hbl); omega
    have hvs_2p : valSize (.nat (2 ^ pIdx)) ≤ U := by rw [valSize_nat_pow2]; omega
    have hvs_divp : valSize (.nat (aMask / 2 ^ pIdx)) ≤ U := by
      have := valSize_nat_le_of_le (le_trans (Nat.div_le_self aMask (2 ^ pIdx)) haMask_le); omega
    have hvs_x : valSize (.word x) ≤ U := by rw [valSize]; omega
    have hvs_0 : valSize (.nat 0) = 1 := by simp [valSize]
    have hvs_qsl : valSize (.list (qs_l.map Val.word)) ≤ U ^ 2 :=
      le_trans (valSize_wordList_le_sq (le_trans (nat_le_two_pow _) h2ql) hqsl_w) (Nat.pow_le_pow_left hB1_U 2)
    have hvs_tb : valSize (.word tb) ≤ U := by simp only [valSize, tb, List.length_map, List.length_range]; omega
    have hvs_BW : valSize (.nat (B + W)) ≤ U := by have := valSize_nat_le_of_le (le_refl (B + W)); omega
    have hvs_W : valSize (.nat W) ≤ U := by have := valSize_nat_le_of_le (le_refl W); omega
    have hvs_bAx : valSize (.bool (A x)) = 1 := by simp [valSize]
    have h1U4 : 1 ≤ U ^ 4 := Nat.one_le_pow _ _ h1U
    have h1U5 : 1 ≤ U ^ 5 := Nat.one_le_pow _ _ h1U
    have h1U8 : 1 ≤ U ^ 8 := Nat.one_le_pow _ _ h1U
    have hU_U2 : U ≤ U ^ 2 :=
      le_trans (le_of_eq (pow_one U).symm) (Nat.pow_le_pow_right h1U (by decide : 1 ≤ 2))
    have hU2_4 : U ^ 2 ≤ U ^ 4 := Nat.pow_le_pow_right h1U (by decide)
    have hU2_5 : U ^ 2 ≤ U ^ 5 := Nat.pow_le_pow_right h1U (by decide)
    have hU7_8 : U ^ 7 ≤ U ^ 8 := Nat.pow_le_pow_right h1U (by decide)
    have hB5_U5 : (B + 1) ^ 5 ≤ U ^ 5 := Nat.pow_le_pow_left hB1_U 5
    have h2n_B : 2 ^ n = B := rfl
    have hW_def : w.length = W := rfl
    have hBWU : B + W + 1 = U := rfl
    have hzMask' := runsIn_mono (c₂ := 300 * U ^ 8) (by
      have hmul_z : qs_s.length * (128 * U ^ 2 + 4 * qs_s.length + 16) ≤ 160 * U ^ 8 := by
        have h1 : 128 * U ^ 2 + 4 * qs_s.length + 16 ≤ 160 * U ^ 2 := by omega
        calc qs_s.length * _ ≤ U * (160 * U ^ 2) := Nat.mul_le_mul (by omega) h1
          _ = 160 * U ^ 3 := by ring
          _ ≤ 160 * U ^ 8 := Nat.mul_le_mul_left 160 (hU_pow 3 (by omega))
      simp only [valSize_pair, hvs_w]; omega) hzMask
    have hfind' := runsIn_mono (c₂ := (progCodeSize majBitRawProg + 100 * majBitRawConstPack.1 + 34000) * U ^ 8) (by
      have hmul_f : bucket.length * ((progCodeSize majBitRawProg + 100 * majBitRawConstPack.1 + 32768) * U ^ 6 +
          4 * bucket.length + 14) ≤ (progCodeSize majBitRawProg + 100 * majBitRawConstPack.1 + 32800) * U ^ 7 := by
        have h1 : (progCodeSize majBitRawProg + 100 * majBitRawConstPack.1 + 32768) * U ^ 6 +
            4 * bucket.length + 14 ≤ (progCodeSize majBitRawProg + 100 * majBitRawConstPack.1 + 32800) * U ^ 6 := by
          rw [nat_mul3_add _ 100 _ 32768, nat_mul3_add _ 100 _ 32800]
          generalize progCodeSize majBitRawProg = pM, majBitRawConstPack.1 = cM
          have : U ^ 2 ≤ U ^ 6 := Nat.pow_le_pow_right h1U (by omega)
          omega
        calc bucket.length * _ ≤ U * ((progCodeSize majBitRawProg + 100 * majBitRawConstPack.1 + 32800) * U ^ 6) :=
              Nat.mul_le_mul (by omega) h1
          _ = (progCodeSize majBitRawProg + 100 * majBitRawConstPack.1 + 32800) * U ^ 7 := by
              rw [Nat.mul_left_comm, ← pow_succ']
      have hle8 : (progCodeSize majBitRawProg + 100 * majBitRawConstPack.1 + 32800) * U ^ 7 ≤
          (progCodeSize majBitRawProg + 100 * majBitRawConstPack.1 + 32800) * U ^ 8 :=
        Nat.mul_le_mul_left _ hU7_8
      have hdist : (progCodeSize majBitRawProg + 100 * majBitRawConstPack.1 + 34000) * U ^ 8 =
          (progCodeSize majBitRawProg + 100 * majBitRawConstPack.1 + 32800) * U ^ 8 + 1200 * U ^ 8 := by ring
      rw [hdist]; simp only [valSize_pair, hvs_w]; omega) hfind
    have hpIdx' := runsIn_mono (c₂ := 200 * U ^ 8) (by
      rw [hvs_0]; simp only [valSize_pair, hvs_w]; omega) hpIdx_run
    have hltb' := runsIn_mono (c₂ := (progCodeSize longTruthBitsRawProg + 40 * majBitRawConstPack.1 + 4000) * U ^ 8) (by
      have hpf_ltb := polyFuelProg_cost_simple (cn := valSize inp + 1 + valSize (.nat n) + 1 + valSize (.nat B) + 1)
        (n := B) (c := majBitRawConstPack.1) (k := 5) (A := 32) (P := U ^ 5)
        h1U5 (le_trans (le_trans hB1_U (le_trans hU_U2 hU2_5)) (Nat.le_mul_of_pos_left _ (by decide))) (by omega)
        (le_trans hB5_U5 (Nat.le_mul_of_pos_left _ (by decide)))
      have hpf_ltb' := nat_polyFuel_split majBitRawConstPack.1 (32 + 1)
        (5 * (2 * 32 + 3 * 5 * 32 + 10)) 12 (U ^ 5)
      have h2782 : 5 * (2 * 32 + 3 * 5 * 32 + 10) + 12 = 2782 := by decide
      rw [h2782] at hpf_ltb'; rw [hpf_ltb'] at hpf_ltb
      have hpL : progCodeSize longTruthBitsRawProg ≤ progCodeSize longTruthBitsRawProg * U ^ 8 :=
        Nat.le_mul_of_pos_right _ h1U8
      have hcM5 : majBitRawConstPack.1 * U ^ 5 ≤ majBitRawConstPack.1 * U ^ 8 := Nat.mul_le_mul_left _ hU5_le
      have hcMB5 : majBitRawConstPack.1 * (B + 1) ^ 5 ≤ majBitRawConstPack.1 * U ^ 8 :=
        Nat.mul_le_mul_left _ (le_trans hB5_U5 hU5_le)
      have hd := nat_mul3_add (progCodeSize longTruthBitsRawProg) 40 majBitRawConstPack.1 4000 (U ^ 8)
      rw [hd, h2n_B]; simp only [valSize_pair, hvs_w, hvs_bAx] at hpf_ltb ⊢
      clear hpf_ltb' h2782 hd
      generalize progCodeSize longTruthBitsRawProg = pL, majBitRawConstPack.1 = cM at hpf_ltb hpL hcM5 hcMB5 ⊢
      omega) hltb
    have hqm' := runsIn_mono (c₂ := (progCodeSize querySubsetMartProg + 80000) * U ^ 8) (by
      have hpf_qm := polyFuelProg_cost_simple
        (cn := valSize inp + 1 + valSize (.nat n) + 1 + valSize (.nat B) + 1 +
          (valSize inp + 1 + valSize sw + 1 + valSize (.word w) + 1 + valSize (.nat W) + 1) +
          valSize (.nat (B + W)) + 1)
        (n := B + W) (c := 512) (k := 4) (A := 128) (P := U ^ 4)
        h1U4 (le_trans (le_trans hU_U2 hU2_4) (Nat.le_mul_of_pos_left _ (by decide))) (by omega)
        (Nat.le_mul_of_pos_left _ (by decide))
      have hpf_qm' : (512 * (128 + 1) + 4 * (2 * 128 + 3 * 4 * 128 + 10) + 12) * U ^ 4 = 73268 * U ^ 4 := by ring
      rw [hpf_qm'] at hpf_qm
      have hpQ : progCodeSize querySubsetMartProg ≤ progCodeSize querySubsetMartProg * U ^ 8 :=
        Nat.le_mul_of_pos_right _ h1U8
      have hd : (progCodeSize querySubsetMartProg + 80000) * U ^ 8 =
          progCodeSize querySubsetMartProg * U ^ 8 + 80000 * U ^ 8 := by ring
      rw [hBWU] at hpf_qm; rw [hd, hW_def, h2n_B, hBWU]
      simp only [valSize_pair, hvs_w] at hpf_qm ⊢
      clear hpf_qm' hd
      generalize progCodeSize querySubsetMartProg = pQ at hpQ ⊢
      omega) hqm
    refine runsIn_mono ?_ (runsIn_letIn hzMask' (runsIn_letIn hfind' (runsIn_letIn hpIdx' (runsIn_letIn hltb' hqm'))))
    have hdist : (2 * progCodeSize majBitRawProg + progCodeSize longTruthBitsRawProg +
        progCodeSize querySubsetMartProg + 200 * majBitRawConstPack.1 + 262144) * U ^ 8 =
        (progCodeSize majBitRawProg + 100 * majBitRawConstPack.1 + 34000) * U ^ 8 +
        (progCodeSize longTruthBitsRawProg + 40 * majBitRawConstPack.1 + 4000) * U ^ 8 +
        (progCodeSize querySubsetMartProg + 80000) * U ^ 8 +
        (progCodeSize majBitRawProg + 60 * majBitRawConstPack.1 + 144144) * U ^ 8 := by ring
    have hrem : 144144 * U ^ 8 ≤ (progCodeSize majBitRawProg + 60 * majBitRawConstPack.1 + 144144) * U ^ 8 :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hdist]; omega
  have hite := runsIn_ite hinm (fun _ => hr1) helse
  have hfull := runsIn_letIn haMask hite
  have hout_eq : (if bvm99InMajRangeA α e n A = true then Val.rat 1 else
      Val.rat (let zMask := maskOfBits qs_s.length (fun i => w.getD (wordToNat (qs_s.getD i.1 [])) false)
        let pIdx := hardStagePickIdx α A e n bucket zMask
        let x := bucket.getD pIdx []
        let qs_l := longQueries m (simQ α e n x)
        querySubsetMartingale qs_l (fun u =>
          simE α e n x (combineQueryAnswers m (simQ α e n x) zMask (maskOfBits qs_l.length u)) == A x) w)) =
      .rat (hardStageInnerOut α A e n w) := by
    have hCeq : (decodeRed7 e).2.2.1 = C := by rw [hdec]
    unfold hardStageInnerOut hardStageBranch
    rw [hCeq]
    split_ifs <;> rfl
  rw [hout_eq] at hfull
  refine runsIn_mono ?_ hfull
  clear hv0 hblen0 haMask h1v0 h1v1 hB1 hqss_len1 hinm_inner hinm hr1 helse hite hfull hout_eq
  have hvs_bl : valSize (.nat bucket.length) ≤ U := by have := valSize_nat_le_of_le hbl; omega
  have hvs_qls : valSize (.nat qs_s.length) ≤ U := by have := valSize_nat_le_of_le hqsl_le; omega
  have hvs_qa := valSize_pair_le hvs_qls hvs_aMask
  have hvs_bqa := valSize_pair_le hvs_bkt hvs_qa
  have hvs_inmArg := valSize_pair_le hvs_par hvs_bqa
  have hvs_1 : valSize (.nat 1) = 1 := by simp [valSize]
  have hvs_r1 : valSize (.rat 1) = 2 := by simp [valSize]
  have h1U7 : 1 ≤ U ^ 7 := Nat.one_le_pow _ _ h1U
  have hU_U2 : U ≤ U ^ 2 :=
    le_trans (le_of_eq (pow_one U).symm) (Nat.pow_le_pow_right h1U (by decide : 1 ≤ 2))
  have hU2_7 : U ^ 2 ≤ U ^ 7 := Nat.pow_le_pow_right h1U (by decide)
  have hB7_U7 : (B + 1) ^ 7 ≤ U ^ 7 := Nat.pow_le_pow_left hB1_U 7
  have hpf_inm := polyFuelProg_cost_simple (cn := valSize inp + 1 + valSize (.nat n) + 1 + valSize (.nat B) + 1)
    (n := B) (c := inMajRangeRawConstPack.1) (k := 7) (A := 32) (P := U ^ 7)
    h1U7 (le_trans (le_trans hB1_U (le_trans hU_U2 hU2_7)) (Nat.le_mul_of_pos_left _ (by decide))) (by omega)
    (le_trans hB7_U7 (Nat.le_mul_of_pos_left _ (by decide)))
  have hpf_inm' := nat_polyFuel_split inMajRangeRawConstPack.1 (32 + 1)
    (7 * (2 * 32 + 3 * 7 * 32 + 10)) 12 (U ^ 7)
  have h5234 : 7 * (2 * 32 + 3 * 7 * 32 + 10) + 12 = 5234 := by decide
  rw [h5234] at hpf_inm'; rw [hpf_inm'] at hpf_inm
  have hmul_a : bucket.length * ((progCodeSize pA + CK + 128) * (U ^ 2 * MA) + 4 * bucket.length + 16) ≤
      (progCodeSize pA + CK + 160) * S := by
    have h1 : (progCodeSize pA + CK + 128) * (U ^ 2 * MA) + 4 * bucket.length + 16 ≤
        (progCodeSize pA + CK + 160) * (U ^ 2 * MA) := by
      have hU2_UM : U ^ 2 ≤ U ^ 2 * MA := Nat.le_mul_of_pos_right _ h1MA
      have h1_UM : 1 ≤ U ^ 2 * MA := Nat.mul_pos (Nat.one_le_pow _ _ h1U) h1MA
      rw [Nat.add_mul _ 128, Nat.add_mul _ 160]
      generalize (progCodeSize pA + CK) * (U ^ 2 * MA) = X; omega
    have hU3_S : U * (U ^ 2 * MA) ≤ S := by
      have : U * (U ^ 2 * MA) = U ^ 3 * MA := by ring
      rw [this]; exact Nat.mul_le_mul_right MA (hU_pow 3 (by omega))
    calc bucket.length * _ ≤ U * ((progCodeSize pA + CK + 160) * (U ^ 2 * MA)) := Nat.mul_le_mul (by omega) h1
      _ = (progCodeSize pA + CK + 160) * (U * (U ^ 2 * MA)) := by ring
      _ ≤ (progCodeSize pA + CK + 160) * S := Nat.mul_le_mul_left _ hU3_S
  have hda : (progCodeSize pA + CK + 160) * S = progCodeSize pA * S + CK * S + 160 * S := by ring
  rw [hda] at hmul_a
  have hde : (2 * progCodeSize majBitRawProg + progCodeSize longTruthBitsRawProg +
      progCodeSize querySubsetMartProg + 200 * majBitRawConstPack.1 + 262144) * U ^ 8 ≤
      2 * (progCodeSize majBitRawProg * S) + progCodeSize longTruthBitsRawProg * S +
      progCodeSize querySubsetMartProg * S + 200 * (majBitRawConstPack.1 * S) + 262144 * S := by
    have h1 := Nat.mul_le_mul_left (2 * progCodeSize majBitRawProg + progCodeSize longTruthBitsRawProg +
      progCodeSize querySubsetMartProg + 200 * majBitRawConstPack.1 + 262144) hU8_S
    have h2 : (2 * progCodeSize majBitRawProg + progCodeSize longTruthBitsRawProg +
        progCodeSize querySubsetMartProg + 200 * majBitRawConstPack.1 + 262144) * S =
        2 * (progCodeSize majBitRawProg * S) + progCodeSize longTruthBitsRawProg * S +
        progCodeSize querySubsetMartProg * S + 200 * (majBitRawConstPack.1 * S) + 262144 * S := by ring
    omega
  have hdtot : (hardStageInnerConstPack pA cA kA).1 * S =
      progCodeSize pA * S + progCodeSize inMajRangeRawProg * S + 2 * (progCodeSize majBitRawProg * S) +
      progCodeSize longTruthBitsRawProg * S + progCodeSize querySubsetMartProg * S +
      100 * (inMajRangeRawConstPack.1 * S) + 200 * (majBitRawConstPack.1 * S) +
      40 * (CK * S) + 1048576 * S := by
    rw [(hardStageInnerConstPack pA cA kA).2]
    exact nat_mul_inner_hard _ _ _ _ _ _ _ CK 1048576 S
  rw [hdtot]
  have hpI : progCodeSize inMajRangeRawProg ≤ progCodeSize inMajRangeRawProg * S := Nat.le_mul_of_pos_right _ h1S
  have hcI7 : inMajRangeRawConstPack.1 * U ^ 7 ≤ inMajRangeRawConstPack.1 * S :=
    Nat.mul_le_mul_left _ (le_trans hU7_le hU8_S)
  have hcIB7 : inMajRangeRawConstPack.1 * (B + 1) ^ 7 ≤ inMajRangeRawConstPack.1 * S :=
    Nat.mul_le_mul_left _ (le_trans hB7_U7 (le_trans hU7_le hU8_S))
  have hmax : max (1 + 1 + 2 + 1) ((2 * progCodeSize majBitRawProg + progCodeSize longTruthBitsRawProg +
      progCodeSize querySubsetMartProg + 200 * majBitRawConstPack.1 + 262144) * U ^ 8) =
      (2 * progCodeSize majBitRawProg + progCodeSize longTruthBitsRawProg +
      progCodeSize querySubsetMartProg + 200 * majBitRawConstPack.1 + 262144) * U ^ 8 := by
    have hge : 5 ≤ (2 * progCodeSize majBitRawProg + progCodeSize longTruthBitsRawProg +
        progCodeSize querySubsetMartProg + 200 * majBitRawConstPack.1 + 262144) * U ^ 8 :=
      le_trans (by omega : 5 ≤ 262144) (le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ h1U)))
    exact Nat.max_eq_right (by omega)
  have h2n_B : 2 ^ n = B := rfl
  rw [hvs_1, hvs_r1, hmax, h2n_B]
  simp only [valSize_pair, hvs_w]
  have hov_top :
      valSize inp + 1 +
      (valSize (stageParamsVal α e n) + (valSize (.list (bucket.map Val.word)) +
        valSize (.list (qs_s.map Val.word)) + 1) + 1 + (W + 1) + 1) + 1 +
      (valSize (stageParamsVal α e n) + (valSize (.list (bucket.map Val.word)) +
        valSize (.list (qs_s.map Val.word)) + 1) + 1) + 1 +
      (valSize (.list (bucket.map Val.word)) + valSize (.list (qs_s.map Val.word)) + 1) + 1 +
      valSize (.list (bucket.map Val.word)) + 1 + valSize (.nat bucket.length) + 1 +
      2 + valSize (.nat bucket.length) + 1 +
      ((valSize inp + 1 +
          (valSize (stageParamsVal α e n) + (valSize (.list (bucket.map Val.word)) +
            valSize (.list (qs_s.map Val.word)) + 1) + 1 + (W + 1) + 1) + 1 +
          (valSize (stageParamsVal α e n) + (valSize (.list (bucket.map Val.word)) +
            valSize (.list (qs_s.map Val.word)) + 1) + 1) + 1 +
          valSize (stageParamsVal α e n) + 1 +
          (valSize inp + 1 +
            (valSize (stageParamsVal α e n) + (valSize (.list (bucket.map Val.word)) +
              valSize (.list (qs_s.map Val.word)) + 1) + 1 + (W + 1) + 1) + 1 +
            (valSize (stageParamsVal α e n) + (valSize (.list (bucket.map Val.word)) +
              valSize (.list (qs_s.map Val.word)) + 1) + 1) + 1 +
            (valSize (.list (bucket.map Val.word)) + valSize (.list (qs_s.map Val.word)) + 1) + 1 +
            valSize (.list (bucket.map Val.word)) + 1 +
            (valSize inp + 1 +
              (valSize (stageParamsVal α e n) + (valSize (.list (bucket.map Val.word)) +
                valSize (.list (qs_s.map Val.word)) + 1) + 1 + (W + 1) + 1) + 1 +
              (valSize (stageParamsVal α e n) + (valSize (.list (bucket.map Val.word)) +
                valSize (.list (qs_s.map Val.word)) + 1) + 1) + 1 +
              (valSize (.list (bucket.map Val.word)) + valSize (.list (qs_s.map Val.word)) + 1) + 1 +
              valSize (.list (qs_s.map Val.word)) + 1 + valSize (.nat qs_s.length) + 1 +
              (valSize (.nat aMask) + 1) + valSize (.nat qs_s.length) + valSize (.nat aMask) + 2) +
            valSize (.list (bucket.map Val.word)) + (valSize (.nat qs_s.length) + valSize (.nat aMask) + 1) + 2) +
          valSize (stageParamsVal α e n) +
            (valSize (.list (bucket.map Val.word)) + (valSize (.nat qs_s.length) + valSize (.nat aMask) + 1) + 1) + 2) +
        6 + 1) + 1 ≤ 1000 * S := by omega
  have htop := nat_hardStage_inner_top_combine (le_trans hU7_le hU8_S)
    hpf_inm hmul_a hde hpI hcI7 hcIB7 hov_top
  exact le_trans (by
    clear hpf_inm hpf_inm' h5234 hmul_a hda hde hdtot hpI hcI7 hcIB7 hmax
      hvs_par hvs_bkt hvs_qss hvs_bqp hvs_setup hvs_sw hvs_inp hvs_bl hvs_qls
      hvs_qa hvs_bqa hvs_inmArg hvs_1 hvs_r1 h1U7 hU_U2 hU2_7 hB7_U7 h2n_B hov_top htop
    omega) htop

/-- Closed 1-argument `WordProg` computing `hardStageD α A idx j w` from
`[.pair (.nat j) (.pair (.nat idx) (.word w))]` in `p₂`-time. -/
def hardStageFactorProg (α : ℚ) (pA : WordProg) (cA kA cIn kIn : ℕ) : WordProg :=
  .letIn (.unop .wordLen (.unop .snd (.unop .snd (.var 0))))
    -- env1: [W, inp]
    (.letIn (.unop .natLog2 (.binop .natAdd (.var 0) (.constNat 1)))
      -- env2: [L, W, inp]
      (.letIn (callPureProg cantorUnpairProg (polyFuelProg cantorUnpairConst 2 (.var 0))
          (.unop .fst (.unop .snd (.var 2))))
        -- env3: [(e, N₀), L, W, inp]
        (.letIn (polyFuelProg (16 ^ α.den) (α.den + 1) (.binop .natAdd (.var 1) (.constNat 1)))
          -- env4: [capN, (e, N₀), L, W, inp]
          (.letIn (callPureProg (cappedStageLenProg α.den)
              (polyFuelProg (cappedStageLenConstPack α.den).1 3 (.var 0))
              (.binop .mkPair (.unop .fst (.var 4)) (.var 0)))
            -- env5: [n, capN, (e, N₀), L, W, inp]
            (.ite (.binop .boolAnd (.binop .natLe (.unop .snd (.var 2)) (.unop .fst (.var 5)))
                (.binop .natLe (.var 0) (.var 1)))
              (.letIn (.unop .natPow2 (.var 0))
                -- env6: [B, n, capN, (e, N₀), L, W, inp]
                (.ite (callPureProg (bvm99GuardProg α)
                    (polyFuelProg (2 * bvm99GuardConst α) 3 (.binop .natAdd (.var 0) (.var 4)))
                    (.binop .mkPair (.unop .fst (.var 3)) (.var 1)))
                  (.letIn (callPureProg (stageSetupProg α)
                      (polyFuelProg (stageSetupConstPack α).1 6 (.var 0))
                      (.binop .mkPair (.unop .fst (.var 3)) (.var 1)))
                    -- env7: [setup, B, n, capN, (e, N₀), L, W, inp]
                    (.letIn (.unop .fst (.unop .snd (.unop .snd (.unop .fst (.var 0)))))
                      -- env8: [m, setup, B, n, capN, (e, N₀), L, W, inp]
                      (.ite (.binop .boolAnd (.binop .natLe (.unop .fst (.var 8)) (.var 0))
                          (.binop .natLe (.binop .natSub (.unop .natPow2 (.unop .natSucc (.var 0))) (.constNat 1))
                            (.var 7)))
                        (callPureProg (hardStageInnerProg pA cA kA) (p2FuelProg cIn kIn (.var 7))
                          (.binop .mkPair (.binop .mkPair (.var 1) (.unop .snd (.unop .snd (.var 8)))) (.var 3)))
                        (.unop .ratOfNat (.constNat 1)))))
                  (.unop .ratOfNat (.constNat 1))))
              (.unop .ratOfNat (.constNat 1)))))))

/-- `hardStageFactorProg` is oracle-free. -/
theorem hardStageFactorProg_isOracleFree (α : ℚ) (pA : WordProg) (cA kA cIn kIn : ℕ) :
    (hardStageFactorProg α pA cA kA cIn kIn).IsOracleFree := by
  unfold hardStageFactorProg
  dsimp only [WordProg.IsOracleFree]
  refine ⟨trivial, ⟨trivial, trivial⟩,
    callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) trivial,
    polyFuelProg_isOracleFree _ _ ⟨trivial, trivial⟩,
    callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) ⟨trivial, trivial⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨trivial,
      callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ ⟨trivial, trivial⟩) ⟨trivial, trivial⟩,
      ⟨callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) ⟨trivial, trivial⟩,
        trivial,
        ⟨⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩,
          callPureProg_isOracleFree _ (p2FuelProg_isOracleFree _ _ trivial) ⟨⟨trivial, trivial⟩, trivial⟩,
          trivial⟩⟩,
      trivial⟩,
    trivial⟩

/-- Arithmetic budget combiner for the guarded stage-setup and inner-branch call in `hardStageFactorProg`. -/
theorem nat_hardStage_inner_combine {P pS pI cS cP pfS cSB ov : ℕ}
    (hpf : pfS ≤ 5 * (cS * P) + 552 * P) (hcSB : cSB ≤ cS * P)
    (hpS : pS ≤ pS * P) (hpI : pI ≤ pI * P) (hov : ov ≤ 200 * P) :
    pS + pfS + 3 * cSB + pI + cP * P + 3 * P + ov ≤
      pS * P + pI * P + 64 * (cS * P) + 64 * (cP * P) + 65536 * P := by
  omega

/-- Arithmetic budget combiner for the full `hardStageFactorProg` outer call sequence. -/
theorem nat_hardStage_factor_combine {P p1 p2 p3 p4 p5 c1 c2 c3 c4 c5 c6 pf1 pf2 pf3 pf4 q1 q2 q3 ov : ℕ}
    (hpf1 : pf1 ≤ 5 * (c1 * P) + 96 * P) (hpf2 : pf2 ≤ c5 * P)
    (hpf3 : pf3 ≤ 5 * (c2 * P) + 174 * P) (hpf4 : pf4 ≤ 18 * (c3 * P) + 306 * P)
    (hp1 : p1 ≤ p1 * P) (hp2 : p2 ≤ p2 * P) (hp3 : p3 ≤ p3 * P)
    (hq1 : q1 ≤ c1 * P) (hq2 : q2 ≤ c2 * P) (hq3 : q3 ≤ 16 * (c3 * P)) (hov : ov ≤ 200 * P) :
    p1 + pf1 + 3 * q1 + pf2 + p2 + pf3 + 3 * q2 + p3 + pf4 + 3 * q3 +
      (p4 + p5 + 64 * c4 + 64 * c6 + 65536) * P + ov ≤
      p1 * P + p2 * P + p3 * P + p4 * P + p5 * P +
      64 * (c1 * P) + 64 * (c2 * P) + 128 * (c3 * P) +
      64 * (c4 * P) + 64 * (c5 * P) + 64 * (c6 * P) + 262144 * P := by
  have hd : (p4 + p5 + 64 * c4 + 64 * c6 + 65536) * P =
      p4 * P + p5 * P + 64 * (c4 * P) + 64 * (c6 * P) + 65536 * P := by ring
  omega

/-- Exact `p₂`-time simulation bound for `hardStageFactorProg` computing `hardStageD α A idx j w`. -/
theorem runsIn_hardStageFactorProg {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) {A : Lang}
    {pA : WordProg} {cA kA : ℕ} (hcA : kA + 1 ≤ cA) (hkA : 1 ≤ kA)
    (hArun : ∀ x : Word, RunsIn (fun _ => false) pA [.word x] (.bool (A x)) (2 ^ (cA * (x.length + 1) ^ kA))) :
    let d := α.den
    let A0 := 16 ^ d * 2 ^ (d + 1) + 1
    let kIn := (d + 1) * (kA + 1) + 1
    let cIn := (hardStageInnerConstPack pA cA kA).1 + 8 * A0 + 16 + cA * A0 ^ kA
    let CfacRaw := progCodeSize cantorUnpairProg + progCodeSize (cappedStageLenProg d) +
      progCodeSize (bvm99GuardProg α) + progCodeSize (stageSetupProg α) +
      progCodeSize (hardStageInnerProg pA cA kA) +
      64 * cantorUnpairConst + 64 * (cappedStageLenConstPack d).1 + 128 * bvm99GuardConst α +
      64 * (stageSetupConstPack α).1 +
      64 * (valSize (.nat (16 ^ d)) + (d + 1) * (200 + 180 * (d + 1)) + 64 * 16 ^ d + 64) +
      64 * (valSize (.nat cIn) + kIn * (24 + 4 * kIn) + 16) + 262144
    let kFac := max kIn ((d + 1) * (kA + 1) + 2)
    let cFac := CfacRaw + 4 * cIn + 8 * A0 + 32 + cA * A0 ^ kA
    ∀ (idx j : ℕ) (w : List Bool), 2 ^ idx ≤ w.length → j < Nat.log 2 (w.length + 1) + 1 →
      RunsIn (fun _ => false) (hardStageFactorProg α pA cA kA cIn kIn)
        [.pair (.nat j) (.pair (.nat idx) (.word w))] (.rat (hardStageD α A idx j w))
        (2 ^ (cFac * (Nat.log 2 (w.length + 2) + 1) ^ kFac)) := by
  intro d A0 kIn cIn CfacRaw kFac cFac idx j w h2idx hj
  set W := w.length; set L := Nat.log 2 (W + 1); set L2 := Nat.log 2 (W + 2) + 1
  set e := cantorFst idx; set N₀ := cantorSnd idx
  set capN := 16 ^ d * (L + 2) ^ (d + 1)
  set n := cappedStageLen d j capN
  have hidx_L : idx ≤ L := by
    have h1 : 2 ^ idx ≤ W + 1 := by omega
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr h1
  have hL_W : L ≤ W := by
    have := Nat.log_lt_of_lt_pow (by omega : W + 1 ≠ 0) (Nat.lt_two_pow_self (n := W + 1))
    dsimp only [L]; omega
  have h1L2 : 1 ≤ L2 := by omega
  have hL_L2 : L + 1 ≤ L2 := by
    have := Nat.log_mono_right (b := 2) (by omega : W + 1 ≤ W + 2); dsimp only [L, L2]; omega
  have hW_L2 : W + 1 ≤ 2 ^ L2 := by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (W + 2); dsimp only [L2]; omega
  have hjL : j ≤ L := by omega
  have heL : e ≤ L := le_trans (cantor_spec 0 0 idx).2.2.1 hidx_L
  have hN0L : N₀ ≤ L := le_trans (cantor_spec 0 0 idx).2.2.2.1 hidx_L
  have hL_capN : L ≤ capN := by
    have h1 : 1 ≤ 16 ^ d := Nat.one_le_pow _ _ (by omega)
    have h2 : L + 2 ≤ (L + 2) ^ (d + 1) :=
      le_trans (le_of_eq (pow_one _).symm) (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : L + 2 ≤ capN := le_trans h2 (Nat.le_mul_of_pos_left _ h1)
    omega
  have hn_le_cap : n ≤ capN + 1 := by
    have := cappedStageLen_spec α j capN; dsimp only [n, d] at *; omega
  have hcapN_A0 : capN + 1 ≤ A0 * L2 ^ (d + 1) := by
    have hL2 : L + 2 ≤ 2 * L2 := by omega
    have hp : (L + 2) ^ (d + 1) ≤ 2 ^ (d + 1) * L2 ^ (d + 1) := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hL2 (d + 1)
    have h1 : 1 ≤ L2 ^ (d + 1) := Nat.one_le_pow _ _ h1L2
    have hm : 16 ^ d * (L + 2) ^ (d + 1) ≤ 16 ^ d * 2 ^ (d + 1) * L2 ^ (d + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp
    have hA : A0 * L2 ^ (d + 1) = 16 ^ d * 2 ^ (d + 1) * L2 ^ (d + 1) + L2 ^ (d + 1) := by dsimp only [A0]; ring
    dsimp only [capN]; omega
  set P_in := 2 ^ (cIn * L2 ^ kIn)
  have h1Pin : 1 ≤ P_in := Nat.one_le_two_pow
  have hL2_kIn : L2 ^ (d + 1) ≤ L2 ^ kIn := Nat.pow_le_pow_right h1L2 (by
    have : d + 1 ≤ (d + 1) * (kA + 1) := Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [kIn]; omega)
  have hcapN_Pin : capN + 1 ≤ P_in := by
    have h1 : A0 * L2 ^ (d + 1) ≤ cIn * L2 ^ kIn := Nat.mul_le_mul (by dsimp only [cIn]; omega) hL2_kIn
    exact le_trans hcapN_A0 (le_trans h1 (nat_le_two_pow _))
  have h2cap_Pin : 2 ^ capN + W + 1 ≤ P_in := by
    have h0 := p2_scale_le_exp 1 d cA kA L W capN rfl (le_refl _)
    dsimp only at h0
    have h1 : 2 ^ capN + W + 1 ≤ (2 ^ capN + W + 1) ^ 8 * 2 ^ (cA * (capN + 1) ^ kA) := by
      have hp1 : 2 ^ capN + W + 1 ≤ (2 ^ capN + W + 1) ^ 8 :=
        le_trans (le_of_eq (pow_one (2 ^ capN + W + 1)).symm)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 1 ≤ 8))
      exact le_trans hp1 (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
    have hc1 : 1 + 8 * A0 + 16 + cA * A0 ^ kA ≤ cIn := by
      have hpos : 1 ≤ (hardStageInnerConstPack pA cA kA).1 := by
        rw [(hardStageInnerConstPack pA cA kA).2]; omega
      dsimp only [cIn]; omega
    exact le_trans h1 (le_trans (by simpa using h0)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hc1)))
  have hpow_cap_Pin : ∀ r ≤ 7, (2 ^ capN + L + 1) ^ r ≤ P_in := fun r hr => by
    have h0 := p2_scale_le_exp 1 d cA kA L W capN rfl (le_refl _)
    dsimp only at h0
    have h1 : (2 ^ capN + L + 1) ^ r ≤ (2 ^ capN + W + 1) ^ 8 * 2 ^ (cA * (capN + 1) ^ kA) :=
      le_trans (le_trans (Nat.pow_le_pow_left (by omega) r)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : r ≤ 8)))
        (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
    have hc1 : 1 + 8 * A0 + 16 + cA * A0 ^ kA ≤ cIn := by
      have hpos : 1 ≤ (hardStageInnerConstPack pA cA kA).1 := by
        rw [(hardStageInnerConstPack pA cA kA).2]; omega
      dsimp only [cIn]; omega
    exact le_trans h1 (le_trans (by simpa using h0)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hc1)))
  have hW_Pin : W + 2 ≤ P_in := by
    have h1 : W + 2 ≤ 2 * (2 ^ capN + W + 1) := by have : 1 ≤ 2 ^ capN := Nat.one_le_two_pow; omega
    have h0 := p2_scale_le_exp 2 d cA kA L W capN rfl (le_refl _)
    dsimp only at h0
    have hc2 : 2 + 8 * A0 + 16 + cA * A0 ^ kA ≤ cIn := by
      have hpos : 2 ≤ (hardStageInnerConstPack pA cA kA).1 := by
        rw [(hardStageInnerConstPack pA cA kA).2]; omega
      dsimp only [cIn]; omega
    have h2 : 2 * (2 ^ capN + W + 1) ≤ 2 * ((2 ^ capN + W + 1) ^ 8 * 2 ^ (cA * (capN + 1) ^ kA)) :=
      Nat.mul_le_mul_left 2 (le_trans (le_trans (le_of_eq (pow_one (2 ^ capN + W + 1)).symm)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 1 ≤ 8)))
        (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow))
    exact le_trans h1 (le_trans h2 (le_trans h0 (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hc2))))
  let iw : Val := .pair (.nat idx) (.word w)
  let inp : Val := .pair (.nat j) iw
  have hvs_w : valSize (.word w) = W + 1 := by simp [valSize, W]
  have hvs_W : valSize (.nat W) ≤ P_in := by have := valSize_nat_le_of_le (le_refl W); omega
  have hvs_L : valSize (.nat L) ≤ P_in := by have := valSize_nat_le_of_le hL_W; omega
  have hvs_idx : valSize (.nat idx) ≤ P_in := by have := valSize_nat_le_of_le (le_trans hidx_L hL_W); omega
  have hvs_j : valSize (.nat j) ≤ P_in := by have := valSize_nat_le_of_le (le_trans hjL hL_W); omega
  have hvs_e : valSize (.nat e) ≤ P_in := by have := valSize_nat_le_of_le (le_trans heL hL_W); omega
  have hvs_N0 : valSize (.nat N₀) ≤ P_in := by have := valSize_nat_le_of_le (le_trans hN0L hL_W); omega
  have hvs_capN : valSize (.nat capN) ≤ P_in := by have := valSize_nat_le_of_le (le_refl capN); omega
  have hvs_n : valSize (.nat n) ≤ P_in := by
    have h1 : n ≤ 2 ^ capN := le_trans hn_le_cap (by
      have hpos : 1 ≤ capN :=
        Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
      rcases eq_or_lt_of_le hpos with h1c | h2c
      · rw [← h1c]; decide
      · have hlt : capN < 2 ^ capN := Nat.lt_two_pow_self; omega)
    have h2 := valSize_nat_le_of_le h1; omega
  have hvs_iw : valSize iw ≤ 2 * P_in := by dsimp only [iw]; rw [valSize_pair, hvs_w]; omega
  have hvs_inp : valSize inp ≤ 4 * P_in := by dsimp only [inp]; rw [valSize_pair]; omega
  have hvs_eN : valSize (.pair (.nat e) (.nat N₀)) ≤ 3 * P_in := by rw [valSize_pair]; omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hW_e := runsIn_wordLen (runsIn_snd (runsIn_snd hv0))
  let env1 := [Val.nat W, inp]
  have h1v0 : RunsIn (fun _ => false) (.var 0) env1 (.nat W) (valSize (.nat W) + 1) := runsIn_var_eq rfl
  have hL_e := runsIn_unop (op := .natLog2) (runsIn_natAdd h1v0 (runsIn_constNat _ env1 1))
  simp only [evalUnaryOp] at hL_e
  let env2 := [Val.nat L, Val.nat W, inp]
  have h2v0 : RunsIn (fun _ => false) (.var 0) env2 (.nat L) (valSize (.nat L) + 1) := runsIn_var_eq rfl
  have h2v2 : RunsIn (fun _ => false) (.var 2) env2 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hcu := runsIn_callPureProg_le (runsIn_polyFuelProg h2v0 cantorUnpairConst 2)
    (runsIn_fst (runsIn_snd h2v2))
    (runsIn_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (runsIn_cantorUnpairProg idx))
  let env3 := [Val.pair (.nat e) (.nat N₀), Val.nat L, Val.nat W, inp]
  have h3v1 : RunsIn (fun _ => false) (.var 1) env3 (.nat L) (valSize (.nat L) + 1) := runsIn_var_eq rfl
  have hcap_e := runsIn_polyFuelProg (runsIn_natAdd h3v1 (runsIn_constNat _ env3 1)) (16 ^ d) (d + 1)
  let env4 := Val.nat capN :: env3
  have h4v0 : RunsIn (fun _ => false) (.var 0) env4 (.nat capN) (valSize (.nat capN) + 1) := runsIn_var_eq rfl
  have h4v4 : RunsIn (fun _ => false) (.var 4) env4 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hcsl := runsIn_callPureProg_le (runsIn_polyFuelProg h4v0 (cappedStageLenConstPack d).1 3)
    (runsIn_mkPair (runsIn_fst h4v4) h4v0)
    (runsIn_cappedStageLenProg_le d j capN capN (le_trans hjL hL_capN) (le_refl _))
  let env5 := Val.nat n :: env4
  have h5v0 : RunsIn (fun _ => false) (.var 0) env5 (.nat n) (valSize (.nat n) + 1) := runsIn_var_eq rfl
  have h5v1 : RunsIn (fun _ => false) (.var 1) env5 (.nat capN) (valSize (.nat capN) + 1) := runsIn_var_eq rfl
  have h5v2 : RunsIn (fun _ => false) (.var 2) env5 (.pair (.nat e) (.nat N₀))
      (valSize (.pair (.nat e) (.nat N₀)) + 1) := runsIn_var_eq rfl
  have h5v5 : RunsIn (fun _ => false) (.var 5) env5 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hcond1 := runsIn_boolAnd (runsIn_natLe (runsIn_snd h5v2) (runsIn_fst h5v5)) (runsIn_natLe h5v0 h5v1)
  have hr1_5 := runsIn_ratOfNat (runsIn_constNat (fun _ => false) env5 1)
  simp only [Nat.cast_one] at hr1_5
  -- Inner branch when `N₀ ≤ j ∧ n ≤ capN`
  have hite1 := runsIn_ite hcond1
    (fun hc1 => by
      have hc1' := Bool.and_eq_true_iff.mp hc1
      have hN0j : N₀ ≤ j := of_decide_eq_true hc1'.1
      have hn_cap : n ≤ capN := of_decide_eq_true hc1'.2
      have hB_e := runsIn_natPow2 h5v0
      set B := 2 ^ n
      have hB_le : B ≤ 2 ^ capN := Nat.pow_le_pow_right (by omega) hn_cap
      have hBL_Pin : B + L + 1 ≤ P_in := le_trans (by omega) h2cap_Pin
      have hvs_B : valSize (.nat B) ≤ P_in := by dsimp only [B]; rw [valSize_nat_pow2]; omega
      let env6 := Val.nat B :: env5
      have h6v0 : RunsIn (fun _ => false) (.var 0) env6 (.nat B) (valSize (.nat B) + 1) := runsIn_var_eq rfl
      have h6v1 : RunsIn (fun _ => false) (.var 1) env6 (.nat n) (valSize (.nat n) + 1) := runsIn_var_eq rfl
      have h6v3 : RunsIn (fun _ => false) (.var 3) env6 (.pair (.nat e) (.nat N₀))
          (valSize (.pair (.nat e) (.nat N₀)) + 1) := runsIn_var_eq rfl
      have h6v4 : RunsIn (fun _ => false) (.var 4) env6 (.nat L) (valSize (.nat L) + 1) := runsIn_var_eq rfl
      have hr1_6 := runsIn_ratOfNat (runsIn_constNat (fun _ => false) env6 1)
      simp only [Nat.cast_one] at hr1_6
      have hg_in : RunsIn (fun _ => false) (bvm99GuardProg α) [.pair (.nat e) (.nat n)]
          (.bool (bvm99Guard α e n)) (2 * bvm99GuardConst α * (B + L + 1) ^ 3) := by
        refine runsIn_mono ?_ (runsIn_bvm99GuardProg α e n)
        have he_BL : e ≤ B + L + 1 := Nat.le_trans heL (Nat.le_trans (Nat.le_add_left L B) (Nat.le_succ _))
        have h1 : Nat.log 2 e ≤ (B + L + 1) ^ 3 :=
          le_trans (le_trans (log2_le_self e) he_BL)
            (le_trans (le_of_eq (pow_one (B + L + 1)).symm)
              (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 1 ≤ 3)))
        have h2 : (2 ^ n + 1) ^ 3 ≤ (B + L + 1) ^ 3 := Nat.pow_le_pow_left (by dsimp only [B]; omega) 3
        have h3 := nat_mul2_comm_assoc (bvm99GuardConst α) ((B + L + 1) ^ 3)
        rw [h3]; exact Nat.mul_le_mul_left _ (by omega)
      have hcond2 := runsIn_callPureProg_le
        (runsIn_polyFuelProg (runsIn_natAdd h6v0 h6v4) (2 * bvm99GuardConst α) 3)
        (runsIn_mkPair (runsIn_fst h6v3) h6v1) hg_in
      have hite2 := runsIn_ite hcond2
        (fun hg => by
          let d7 := decodeRed7 e
          let code_q := d7.1; let code_e := d7.2.1; let C := d7.2.2.1
          let cq := d7.2.2.2.1; let kq := d7.2.2.2.2.1; let ce := d7.2.2.2.2.2.1; let ke := d7.2.2.2.2.2.2
          have hdec : decodeRed7 e = (code_q, code_e, C, cq, kq, ce, ke) := rfl
          have hst_in := runsIn_stageSetupProg hα0 hα1 hg
          rw [hdec] at hst_in; dsimp only at hst_in
          let q := qBound α C n; let m := shortLen α C n
          let bucket := findBucket (simQ α e n) m q n
          let qs_s := shortQueries m (simQ α e n (bucket.getD 0 []))
          let setupVal : Val := .pair (stageParamsVal α e n)
            (.pair (.list (bucket.map Val.word)) (.list (qs_s.map Val.word)))
          have hst := runsIn_callPureProg_le (runsIn_polyFuelProg h6v0 (stageSetupConstPack α).1 6)
            (runsIn_mkPair (runsIn_fst h6v3) h6v1) hst_in
          let env7 := setupVal :: env6
          have h7v0 : RunsIn (fun _ => false) (.var 0) env7 setupVal (valSize setupVal + 1) := runsIn_var_eq rfl
          have hpar7 := runsIn_fst h7v0
          have hpeq : stageParamsVal α e n =
              .pair (.pair (.nat code_q) (.pair (.nat q) (.nat (cq * cappedPow (n + 1) kq B))))
                (.pair (.pair (.nat code_e) (.nat (ce * cappedPow (n + q + 1) ke B)))
                  (.pair (.nat m) (.pair (.nat n) (.nat B)))) := by
            simp [stageParamsVal, hdec, q, m, B]
          rw [hpeq] at hpar7
          have hm_e := runsIn_fst (runsIn_snd (runsIn_snd hpar7))
          let env8 := Val.nat m :: env7
          have h8v0 : RunsIn (fun _ => false) (.var 0) env8 (.nat m) (valSize (.nat m) + 1) := runsIn_var_eq rfl
          have h8v1 : RunsIn (fun _ => false) (.var 1) env8 setupVal (valSize setupVal + 1) := runsIn_var_eq rfl
          have h8v3 : RunsIn (fun _ => false) (.var 3) env8 (.nat n) (valSize (.nat n) + 1) := runsIn_var_eq rfl
          have h8v7 : RunsIn (fun _ => false) (.var 7) env8 (.nat W) (valSize (.nat W) + 1) := runsIn_var_eq rfl
          have h8v8 : RunsIn (fun _ => false) (.var 8) env8 inp (valSize inp + 1) := runsIn_var_eq rfl
          have hcond3 := runsIn_boolAnd (runsIn_natLe (runsIn_fst h8v8) h8v0)
            (runsIn_natLe (runsIn_natSub (runsIn_natPow2 (runsIn_natSucc h8v0)) (runsIn_constNat _ env8 1)) h8v7)
          have hr1_8 := runsIn_ratOfNat (runsIn_constNat (fun _ => false) env8 1)
          simp only [Nat.cast_one] at hr1_8
          have hinner_run := runsIn_mono
            (p2_scale_le_exp (hardStageInnerConstPack pA cA kA).1 d cA kA L W n rfl hn_cap)
            (by simpa [hdec, q, m, bucket, qs_s, setupVal] using
              runsIn_hardStageInnerProg hα0 hα1 hcA hkA hArun (w := w) hg)
          have hcall_in := runsIn_callPureProg_le (p2FuelProg_cost_le h8v7 cIn kIn h1Pin (by omega) hW_Pin
              (nat_le_two_pow _))
            (runsIn_mkPair (runsIn_mkPair h8v1 (runsIn_snd (runsIn_snd h8v8))) h8v3) hinner_run
          have hite3 := runsIn_ite hcond3 (fun _ => hcall_in) (fun _ => hr1_8)
          have hlet8 := runsIn_letIn hst (runsIn_letIn hm_e hite3)
          refine runsIn_mono (c₂ := (progCodeSize (stageSetupProg α) + progCodeSize (hardStageInnerProg pA cA kA) +
              64 * (stageSetupConstPack α).1 + 64 * (valSize (.nat cIn) + kIn * (24 + 4 * kIn) + 16) + 65536) * P_in)
            ?_ hlet8
          clear hv0 hW_e hL_e h1v0 h2v0 h2v2 hcu h3v1 hcap_e h4v0 h4v4 hcsl h5v0 h5v1 h5v2 h5v5 hcond1 hr1_5
            hB_e h6v0 h6v1 h6v3 h6v4 hr1_6 hg_in hcond2 hst_in hst h7v0 hpar7 hpeq hm_e h8v0 h8v1 h8v3 h8v7 h8v8
            hcond3 hr1_8 hinner_run hcall_in hite3 hlet8
          have hb := bvm99Guard_B_bounds hα0 hα1 hg; rw [hdec] at hb; dsimp only at hb
          have hbk := bvm99Guard_bucket_spec hα0 hα1 hg; rw [hdec] at hbk; dsimp only at hbk
          have hB_def : 2 ^ n = B := rfl
          have hq_def : qBound α C n = q := rfl
          have hm_def : shortLen α C n = m := rfl
          have hbkt_def : findBucket (simQ α e n) m q n = bucket := rfl
          have hqss_def : shortQueries m (simQ α e n (bucket.getD 0 [])) = qs_s := rfl
          rw [hB_def, hq_def, hm_def] at hb hbk
          rw [hbkt_def, hqss_def] at hbk
          have hB_pow : ∀ r ≤ 7, (B + 1) ^ r ≤ P_in := fun r hr =>
            le_trans (Nat.pow_le_pow_left (by omega) r) (hpow_cap_Pin r hr)
          have hB1_Pin : B + 1 ≤ P_in := by simpa only [pow_one] using hB_pow 1 (by decide)
          have hB2_Pin : (B + 1) ^ 2 ≤ P_in := hB_pow 2 (by decide)
          have hB6_Pin : (B + 1) ^ 6 ≤ P_in := hB_pow 6 (by decide)
          have hvs_par : valSize (stageParamsVal α e n) ≤ 10 * (B + 1) + 12 := valSize_stageParamsVal hα0 hα1 hg
          have hvs_bkt : valSize (.list (bucket.map Val.word)) ≤ (B + 1) ^ 2 :=
            valSize_wordList_le_sq (by rw [hbk.1]; have := hb.2.2.2.2.2.2.2.2.2.2.2.1; omega)
              (fun x hx => by have := hbk.2.2.1 x hx; omega)
          have hvs_qss : valSize (.list (qs_s.map Val.word)) ≤ (B + 1) ^ 2 :=
            valSize_wordList_le_sq (by have := hbk.2.2.2.2.1; have := hb.2.2.2.2.2.2.2.2.2.1; omega)
              (fun y hy => by
                have := (((shortLongQueries_spec m (simQ α e n (bucket.getD 0 []))).2.2.1 y).mp hy).2
                have := hb.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
          have hvs_setup : valSize setupVal ≤ 3 * (B + 1) ^ 2 + 12 * (B + 1) + 16 := by
            dsimp only [setupVal]; rw [valSize_pair, valSize_pair]; omega
          have hm_le_B : m ≤ B := le_trans hb.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1
          have hvs_m : valSize (.nat m) ≤ P_in := by have := valSize_nat_le_of_le hm_le_B; omega
          have hvs_m1 : valSize (.nat (m + 1)) ≤ 2 * P_in := by
            have h3 : Nat.log 2 (m + 1) ≤ m + 1 := log2_le_self _
            rw [valSize]; omega
          have hvs_2m1 : valSize (.nat (2 ^ (m + 1))) ≤ 2 * P_in := by
            rw [valSize_nat_pow2]; omega
          have hvs_lo : valSize (.nat (2 ^ (m + 1) - 1)) ≤ 2 * P_in := by
            have h1 : Nat.log 2 (2 ^ (m + 1) - 1) ≤ m + 1 := by
              have := Nat.log_mono_right (b := 2) (Nat.sub_le (2 ^ (m + 1)) 1)
              rwa [Nat.log_pow (by omega : 1 < 2)] at this
            rw [valSize]; omega
          have hvs_p2a : valSize (.pair (.pair (.nat code_e) (.nat (ce * cappedPow (n + q + 1) ke B)))
              (.pair (.nat m) (.pair (.nat n) (.nat B)))) ≤ 6 * P_in := by
            have hce := valSize_nat_le_of_le hb.2.2.2.1
            have hfe := valSize_nat_le_of_le hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            simp only [valSize_pair]; omega
          have hvs_mnB : valSize (.pair (.nat m) (.pair (.nat n) (.nat B))) ≤ 4 * P_in := by
            simp only [valSize_pair]; omega
          have hvs_sw2 : valSize (.pair setupVal (.word w)) ≤ 18 * P_in := by rw [valSize_pair, hvs_w]; omega
          have hpf_st := polyFuelProg_cost_simple (cn := valSize (.nat B) + 1) (n := B)
            (c := (stageSetupConstPack α).1) (k := 6) (A := 4) (P := P_in) h1Pin (by omega) (by omega) (by omega)
          have hpf_st' := nat_polyFuel_split (stageSetupConstPack α).1 (4 + 1)
            (6 * (2 * 4 + 3 * 6 * 4 + 10)) 12 P_in
          have h552 : 6 * (2 * 4 + 3 * 6 * 4 + 10) + 12 = 552 := by decide
          rw [h552] at hpf_st'; rw [hpf_st'] at hpf_st
          have hc_st : (stageSetupConstPack α).1 * (B + 1) ^ 6 ≤ (stageSetupConstPack α).1 * P_in :=
            Nat.mul_le_mul_left _ hB6_Pin
          have hp_st : progCodeSize (stageSetupProg α) ≤ progCodeSize (stageSetupProg α) * P_in :=
            Nat.le_mul_of_pos_right _ h1Pin
          have hp_in : progCodeSize (hardStageInnerProg pA cA kA) ≤
              progCodeSize (hardStageInnerProg pA cA kA) * P_in := Nat.le_mul_of_pos_right _ h1Pin
          have hvs_1 : valSize (.nat 1) = 1 := by simp [valSize]
          have hvs_r1 : valSize (.rat 1) = 2 := by simp [valSize]
          have hdist : (progCodeSize (stageSetupProg α) + progCodeSize (hardStageInnerProg pA cA kA) +
              64 * (stageSetupConstPack α).1 + 64 * (valSize (.nat cIn) + kIn * (24 + 4 * kIn) + 16) + 65536) * P_in =
              progCodeSize (stageSetupProg α) * P_in + progCodeSize (hardStageInnerProg pA cA kA) * P_in +
              64 * ((stageSetupConstPack α).1 * P_in) +
              64 * ((valSize (.nat cIn) + kIn * (24 + 4 * kIn) + 16) * P_in) + 65536 * P_in := by ring
          rw [hdist, hvs_1, hvs_r1]
          have hmax : ∀ a : ℕ, 5 ≤ a → max a (1 + 1 + 2 + 1) = a := fun a ha => Nat.max_eq_left (by omega)
          rw [hmax _ (by omega)]
          have hcomb := nat_hardStage_inner_combine
            (cP := valSize (.nat cIn) + kIn * (24 + 4 * kIn) + 16)
            hpf_st hc_st hp_st hp_in
            (ov := valSize (.pair (.nat e) (.nat N₀)) + 1 + valSize (.nat e) + 1 +
              (valSize (.nat n) + 1) + valSize (.nat e) + valSize (.nat n) + 2 + 6 +
              (valSize setupVal + 1 + valSize (stageParamsVal α e n) + 1 +
                valSize (.pair (.pair (.nat code_e) (.nat (ce * cappedPow (n + q + 1) ke B)))
                  (.pair (.nat m) (.pair (.nat n) (.nat B)))) + 1 +
                valSize (.pair (.nat m) (.pair (.nat n) (.nat B))) + 1 + valSize (.nat m) + 1 +
                (valSize inp + 1 + valSize (.nat j) + 1 + (valSize (.nat m) + 1) + 2 +
                  (valSize (.nat m) + 1 + valSize (.nat (m + 1)) + 1 + valSize (.nat (2 ^ (m + 1))) + 1 +
                    (1 + 1) + valSize (.nat (2 ^ (m + 1) - 1)) + 1 + (valSize (.nat W) + 1) + 2) + 2 +
                  (valSize setupVal + 1 + (valSize inp + 1 + valSize iw + 1 + valSize (.word w) + 1) +
                    valSize setupVal + valSize (.word w) + 2 + (valSize (.nat n) + 1) +
                    valSize (.pair setupVal (.word w)) + valSize (.nat n) + 2 + 6) + 1) + 1) + 1)
            (by omega)
          have hPin_def : 2 ^ (cIn * (Nat.log 2 (W + 2) + 1) ^ kIn) = P_in := rfl
          have hiw_def : Val.pair (.nat idx) (.word w) = iw := rfl
          have hpar_def : Val.pair
              (.pair (.nat code_q) (.pair (.nat q) (.nat (cq * cappedPow (n + 1) kq B))))
              (.pair (.pair (.nat code_e) (.nat (ce * cappedPow (n + q + 1) ke B)))
                (.pair (.nat m) (.pair (.nat n) (.nat B)))) = stageParamsVal α e n := by
            simp [stageParamsVal, hdec, q, m, B]
          rw [hPin_def, hiw_def, hpar_def]
          exact le_trans (by omega) hcomb)
        (fun _ => hr1_6)
      exact runsIn_letIn hB_e hite2)
    (fun _ => hr1_5)
  have hfull := runsIn_letIn hW_e
    (runsIn_letIn hL_e (runsIn_letIn hcu (runsIn_letIn hcap_e (runsIn_letIn hcsl hite1))))
  -- Match output value with `.rat (hardStageD α A idx j w)`
  have hval_eq :
      (if (decide (N₀ ≤ j) && decide (n ≤ capN)) = true then
        if bvm99Guard α e n = true then
          if (decide (j ≤ shortLen α (decodeRed7 e).2.2.1 n) &&
              decide (2 ^ (shortLen α (decodeRed7 e).2.2.1 n + 1) - 1 ≤ W)) = true then
            Val.rat (hardStageInnerOut α A e n w)
          else .rat 1
        else .rat 1
      else .rat 1) = .rat (hardStageD α A idx j w) := by
    have hcap_imp : 2 ^ (shortLen α (decodeRed7 e).2.2.1 (stageLen α j) + 1) - 1 ≤ W → stageLen α j ≤ capN := by
      intro hloW
      have hC_L : (decodeRed7 e).2.2.1 ≤ L := le_trans (decodeRed7_spec 0 0 0 0 0 0 0 e).2.2.2.1 heL
      have hm_L : shortLen α (decodeRed7 e).2.2.1 (stageLen α j) + 1 ≤ L + 1 := by
        have h1 : 2 ^ (shortLen α (decodeRed7 e).2.2.1 (stageLen α j) + 1) ≤ W + 1 := by
          have : 1 ≤ 2 ^ (shortLen α (decodeRed7 e).2.2.1 (stageLen α j) + 1) := Nat.one_le_two_pow; omega
        have h2 : W + 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) (W + 1)
        have hlt := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt h1 h2)
        omega
      have hinv := shortLen_poly_inv_bound hα0 hα1 (decodeRed7 e).2.2.1 (stageLen α j)
      have h1 : (decodeRed7 e).2.2.1 + 1 ≤ L + 2 := by omega
      have h2 : (shortLen α (decodeRed7 e).2.2.1 (stageLen α j) + 1) ^ d ≤ (L + 2) ^ d :=
        Nat.pow_le_pow_left (by omega) d
      have h3 : 16 ^ d * ((decodeRed7 e).2.2.1 + 1) * (shortLen α (decodeRed7 e).2.2.1 (stageLen α j) + 1) ^ d ≤
          16 ^ d * (L + 2) * (L + 2) ^ d :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      have h4 : 16 ^ d * (L + 2) * (L + 2) ^ d = capN := by dsimp only [capN]; rw [pow_succ']; ring
      exact le_trans hinv (h4 ▸ h3)
    have hdefD : hardStageD α A idx j w =
        if hardStageActive α A idx j = true ∧
            2 ^ (shortLen α (decodeRed7 e).2.2.1 (stageLen α j) + 1) - 1 ≤ W then
          let C := (decodeRed7 e).2.2.1
          let m := shortLen α C (stageLen α j)
          let bucket := findBucket (simQ α e (stageLen α j)) m (qBound α C (stageLen α j)) (stageLen α j)
          let qs_s := shortQueries m (simQ α e (stageLen α j) (bucket.getD 0 []))
          let zMask := maskOfBits qs_s.length (fun i => w.getD (wordToNat (qs_s.getD i.1 [])) false)
          hardStageBranch α A e (stageLen α j) bucket zMask w
        else 1 := rfl
    have hdefIn : hardStageInnerOut α A e (stageLen α j) w =
        if bvm99InMajRangeA α e (stageLen α j) A = true then 1
        else
          let C := (decodeRed7 e).2.2.1
          let m := shortLen α C (stageLen α j)
          let bucket := findBucket (simQ α e (stageLen α j)) m (qBound α C (stageLen α j)) (stageLen α j)
          let qs_s := shortQueries m (simQ α e (stageLen α j) (bucket.getD 0 []))
          let zMask := maskOfBits qs_s.length (fun i => w.getD (wordToNat (qs_s.getD i.1 [])) false)
          hardStageBranch α A e (stageLen α j) bucket zMask w := rfl
    have hactDef : hardStageActive α A idx j =
        (decide (N₀ ≤ j) && bvm99Guard α e (stageLen α j) &&
          decide (j ≤ shortLen α (decodeRed7 e).2.2.1 (stageLen α j)) &&
          !bvm99InMajRangeA α e (stageLen α j) A) := rfl
    rw [hdefD]
    by_cases hcond : N₀ ≤ j ∧ n ≤ capN
    · have hn_eq : n = stageLen α j := by
        have := cappedStageLen_spec α j capN; dsimp only [n, d] at *; omega
      have hbt1 : (decide (N₀ ≤ j) && decide (n ≤ capN)) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hcond
      rw [hbt1]; simp only [↓reduceIte]; rw [hn_eq]
      by_cases hg : bvm99Guard α e (stageLen α j) = true
      · rw [hg]; simp only [↓reduceIte]
        by_cases hjm : j ≤ shortLen α (decodeRed7 e).2.2.1 (stageLen α j) ∧
            2 ^ (shortLen α (decodeRed7 e).2.2.1 (stageLen α j) + 1) - 1 ≤ W
        · have hbt2 : (decide (j ≤ shortLen α (decodeRed7 e).2.2.1 (stageLen α j)) &&
              decide (2 ^ (shortLen α (decodeRed7 e).2.2.1 (stageLen α j) + 1) - 1 ≤ W)) = true := by
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hjm
          rw [hbt2]; simp only [↓reduceIte]; rw [hdefIn]
          by_cases htr : bvm99InMajRangeA α e (stageLen α j) A = true
          · have hnot : ¬ (hardStageActive α A idx j = true ∧
                2 ^ (shortLen α (decodeRed7 e).2.2.1 (stageLen α j) + 1) - 1 ≤ W) := by
              rintro ⟨ha, _⟩; rw [hactDef] at ha; simp [htr] at ha
            rw [htr]; simp only [↓reduceIte, hnot]
          · have htrf : bvm99InMajRangeA α e (stageLen α j) A = false := Bool.eq_false_iff.mpr htr
            have haT : hardStageActive α A idx j = true := by
              rw [hactDef]; simp [hcond.1, hg, hjm.1, htrf]
            have hboth : hardStageActive α A idx j = true ∧
                2 ^ (shortLen α (decodeRed7 e).2.2.1 (stageLen α j) + 1) - 1 ≤ W := ⟨haT, hjm.2⟩
            rw [htrf]; simp only [Bool.false_eq_true, ↓reduceIte, hboth]; rfl
        · have hbf2 : (decide (j ≤ shortLen α (decodeRed7 e).2.2.1 (stageLen α j)) &&
              decide (2 ^ (shortLen α (decodeRed7 e).2.2.1 (stageLen α j) + 1) - 1 ≤ W)) = false :=
            Bool.eq_false_iff.mpr (fun h => by
              rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h; exact hjm h)
          have hnot : ¬ (hardStageActive α A idx j = true ∧
              2 ^ (shortLen α (decodeRed7 e).2.2.1 (stageLen α j) + 1) - 1 ≤ W) := by
            rintro ⟨ha, h2⟩; rw [hactDef] at ha
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact hjm ⟨ha.1.2, h2⟩
          rw [hbf2]; simp only [Bool.false_eq_true, ↓reduceIte, hnot]
      · have hgf : bvm99Guard α e (stageLen α j) = false := Bool.eq_false_iff.mpr hg
        have hnot : ¬ (hardStageActive α A idx j = true ∧
            2 ^ (shortLen α (decodeRed7 e).2.2.1 (stageLen α j) + 1) - 1 ≤ W) := by
          rintro ⟨ha, _⟩; rw [hactDef] at ha
          simp only [Bool.and_eq_true] at ha; exact hg ha.1.1.2
        rw [hgf]; simp only [Bool.false_eq_true, ↓reduceIte, hnot]
    · have hbf1 : (decide (N₀ ≤ j) && decide (n ≤ capN)) = false :=
        Bool.eq_false_iff.mpr (fun h => by
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h; exact hcond h)
      have hnot : ¬ (hardStageActive α A idx j = true ∧
          2 ^ (shortLen α (decodeRed7 e).2.2.1 (stageLen α j) + 1) - 1 ≤ W) := by
        rintro ⟨ha, h2⟩; rw [hactDef] at ha
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
        have hle := hcap_imp h2
        have hn_eq : n = stageLen α j := by
          have := cappedStageLen_spec α j capN; dsimp only [n, d] at *; omega
        exact hcond ⟨ha.1.1.1, hn_eq ▸ hle⟩
      rw [hbf1]; simp only [Bool.false_eq_true, ↓reduceIte, hnot]
  rw [hval_eq] at hfull
  refine runsIn_mono ?_ hfull
  clear hv0 hW_e hL_e h1v0 h2v0 h2v2 hcu h3v1 hcap_e h4v0 h4v4 hcsl h5v0 h5v1 h5v2 h5v5 hcond1 hr1_5
    hite1 hfull hval_eq
  have hvs_1 : valSize (.nat 1) = 1 := by simp [valSize]
  have hvs_r1 : valSize (.rat 1) = 2 := by simp [valSize]
  have hvs_W1 : valSize (.nat (W + 1)) ≤ P_in := by have := valSize_nat_le_of_le (le_refl (W + 1)); omega
  have hvs_L1 : valSize (.nat (L + 1)) ≤ P_in := by have := valSize_nat_le_of_le (by omega : L + 1 ≤ W + 1); omega
  have hvs_2n : valSize (.nat (2 ^ n)) ≤ 2 * P_in := by rw [valSize_nat_pow2]; omega
  have hvs_BL : valSize (.nat (2 ^ n + L)) ≤ 2 * P_in := by
    have h1 : 2 ^ n + L ≤ 2 ^ (capN + 2) := by
      have h2n : 2 ^ n ≤ 2 ^ (capN + 1) := Nat.pow_le_pow_right (by decide) hn_le_cap
      have hL2n : L ≤ 2 ^ (capN + 1) := le_trans hL_capN (le_trans (by omega) (nat_le_two_pow _))
      rw [pow_succ']; omega
    have h2 : Nat.log 2 (2 ^ n + L) ≤ capN + 2 := by
      have := Nat.log_mono_right (b := 2) h1; rwa [Nat.log_pow (by decide : 1 < 2)] at this
    rw [valSize]; omega
  have hL2_Pin : (L + 1) ^ 2 ≤ P_in :=
    le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_add_left L (2 ^ capN))) 2) (hpow_cap_Pin 2 (by decide))
  have hcap3_Pin : (capN + 1) ^ 3 ≤ P_in := by
    have h1 : capN + 1 ≤ 2 ^ capN + L + 1 := by have := nat_le_two_pow capN; omega
    exact le_trans (Nat.pow_le_pow_left h1 3) (hpow_cap_Pin 3 (by decide))
  have hL_d1 : (L + 2) ^ (d + 1) ≤ P_in := by
    have h1 : (L + 2) ^ (d + 1) ≤ capN := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
    omega
  have hpf_cu := polyFuelProg_cost_simple (cn := valSize (.nat L) + 1) (n := L)
    (c := cantorUnpairConst) (k := 2) (A := 4) (P := P_in) h1Pin (by omega) (by omega) (by omega)
  have hpf_cu' := nat_polyFuel_split cantorUnpairConst (4 + 1) (2 * (2 * 4 + 3 * 2 * 4 + 10)) 12 P_in
  have h96 : 2 * (2 * 4 + 3 * 2 * 4 + 10) + 12 = 96 := by decide
  rw [h96] at hpf_cu'; rw [hpf_cu'] at hpf_cu
  have hpf_cap := polyFuelProg_cost_le (cn := valSize (.nat L) + 1 + (1 + 1) + valSize (.nat (L + 1)) + 1)
    (n := L + 1) (c := 16 ^ d) (k := d + 1) (A := 60) (P := P_in) h1Pin (by omega) (by omega) (by
      have h1 : (L + 1 + 1) ^ (d + 1) = (L + 2) ^ (d + 1) := rfl; rw [h1]; omega)
  have hpf_csl := polyFuelProg_cost_simple (cn := valSize (.nat capN) + 1) (n := capN)
    (c := (cappedStageLenConstPack d).1) (k := 3) (A := 4) (P := P_in) h1Pin (by omega) (by omega) (by omega)
  have hpf_csl' := nat_polyFuel_split (cappedStageLenConstPack d).1 (4 + 1)
    (3 * (2 * 4 + 3 * 3 * 4 + 10)) 12 P_in
  have h174 : 3 * (2 * 4 + 3 * 3 * 4 + 10) + 12 = 174 := by decide
  rw [h174] at hpf_csl'; rw [hpf_csl'] at hpf_csl
  have h2nL3 : (2 ^ n + L + 1) ^ 3 ≤ 8 * P_in := by
    have h1 : 2 ^ n + L + 1 ≤ 2 * (2 ^ capN + L + 1) := by
      have h2 : 2 ^ n ≤ 2 * 2 ^ capN := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn_le_cap
        rw [pow_succ'] at this; exact this
      omega
    calc (2 ^ n + L + 1) ^ 3 ≤ (2 * (2 ^ capN + L + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
      _ = 8 * (2 ^ capN + L + 1) ^ 3 := by rw [Nat.mul_pow]
      _ ≤ 8 * P_in := Nat.mul_le_mul_left 8 (hpow_cap_Pin 3 (by decide))
  have hpf_g := polyFuelProg_cost_simple
    (cn := valSize (.nat (2 ^ n)) + 1 + (valSize (.nat L) + 1) + valSize (.nat (2 ^ n + L)) + 1)
    (n := 2 ^ n + L) (c := 2 * bvm99GuardConst α) (k := 3) (A := 8) (P := P_in) h1Pin
    (by have h1 : 2 ^ n + L + 1 ≤ (2 ^ n + L + 1) ^ 3 :=
          le_trans (le_of_eq (pow_one (2 ^ n + L + 1)).symm)
            (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 1 ≤ 3)); omega)
    (by omega) h2nL3
  have hpf_g' := nat_polyFuel_split (2 * bvm99GuardConst α) (8 + 1) (3 * (2 * 8 + 3 * 3 * 8 + 10)) 12 P_in
  have h306 : 3 * (2 * 8 + 3 * 3 * 8 + 10) + 12 = 306 := by decide
  rw [h306] at hpf_g'; rw [hpf_g'] at hpf_g
  have htot_le : CfacRaw * P_in ≤ 2 ^ (cFac * L2 ^ kFac) := by
    have hC2 : CfacRaw ≤ 2 ^ CfacRaw := nat_le_two_pow CfacRaw
    have h1 : 1 ≤ L2 ^ kFac := Nat.one_le_pow _ _ h1L2
    have h2 : L2 ^ kIn ≤ L2 ^ kFac := Nat.pow_le_pow_right h1L2 (le_max_left _ _)
    have h3 : CfacRaw ≤ CfacRaw * L2 ^ kFac := Nat.le_mul_of_pos_right _ h1
    have h4 : cIn * L2 ^ kIn ≤ cIn * L2 ^ kFac := Nat.mul_le_mul_left _ h2
    have h5 : cFac * L2 ^ kFac = CfacRaw * L2 ^ kFac + 4 * (cIn * L2 ^ kFac) +
        (8 * A0 + 32 + cA * A0 ^ kA) * L2 ^ kFac := by dsimp only [cFac]; ring
    have hexp : CfacRaw + cIn * L2 ^ kIn ≤ cFac * L2 ^ kFac := by
      generalize CfacRaw = X1, cIn = X2, L2 ^ kIn = X3, L2 ^ kFac = X4,
        (8 * A0 + 32 + cA * A0 ^ kA) = X5 at h3 h4 h5 ⊢
      omega
    calc CfacRaw * P_in ≤ 2 ^ CfacRaw * 2 ^ (cIn * L2 ^ kIn) := Nat.mul_le_mul_right _ hC2
      _ = 2 ^ (CfacRaw + cIn * L2 ^ kIn) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (cFac * L2 ^ kFac) := Nat.pow_le_pow_right (by decide) hexp
  refine le_trans ?_ htot_le
  have hdist_fac : CfacRaw * P_in =
      progCodeSize cantorUnpairProg * P_in + progCodeSize (cappedStageLenProg d) * P_in +
      progCodeSize (bvm99GuardProg α) * P_in + progCodeSize (stageSetupProg α) * P_in +
      progCodeSize (hardStageInnerProg pA cA kA) * P_in +
      64 * (cantorUnpairConst * P_in) + 64 * ((cappedStageLenConstPack d).1 * P_in) +
      128 * (bvm99GuardConst α * P_in) + 64 * ((stageSetupConstPack α).1 * P_in) +
      64 * ((valSize (.nat (16 ^ d)) + (d + 1) * (200 + 180 * (d + 1)) + 64 * 16 ^ d + 64) * P_in) +
      64 * ((valSize (.nat cIn) + kIn * (24 + 4 * kIn) + 16) * P_in) + 262144 * P_in := by
    dsimp only [CfacRaw]; ring
  rw [hdist_fac]
  have hp1 : progCodeSize cantorUnpairProg ≤ progCodeSize cantorUnpairProg * P_in := Nat.le_mul_of_pos_right _ h1Pin
  have hp2 : progCodeSize (cappedStageLenProg d) ≤ progCodeSize (cappedStageLenProg d) * P_in :=
    Nat.le_mul_of_pos_right _ h1Pin
  have hp3 : progCodeSize (bvm99GuardProg α) ≤ progCodeSize (bvm99GuardProg α) * P_in :=
    Nat.le_mul_of_pos_right _ h1Pin
  have hc1 : cantorUnpairConst * (L + 1) ^ 2 ≤ cantorUnpairConst * P_in := Nat.mul_le_mul_left _ hL2_Pin
  have hc2 : (cappedStageLenConstPack d).1 * (capN + 1) ^ 3 ≤ (cappedStageLenConstPack d).1 * P_in :=
    Nat.mul_le_mul_left _ hcap3_Pin
  have hc3 : 2 * bvm99GuardConst α * (2 ^ n + L + 1) ^ 3 ≤ 16 * (bvm99GuardConst α * P_in) := by
    have h1 := Nat.mul_le_mul_left (2 * bvm99GuardConst α) h2nL3
    have h2 : 2 * bvm99GuardConst α * (8 * P_in) = 16 * (bvm99GuardConst α * P_in) := by ring
    omega
  have hcap_c : (valSize (.nat (16 ^ d)) + (d + 1) * (2 * 60 + 3 * (d + 1) * 60 + 10) + 16 ^ d * 60 + 10) * P_in ≤
      (valSize (.nat (16 ^ d)) + (d + 1) * (200 + 180 * (d + 1)) + 64 * 16 ^ d + 64) * P_in :=
    Nat.mul_le_mul_right _ (by
      have h1 : (d + 1) * (2 * 60 + 3 * (d + 1) * 60 + 10) ≤ (d + 1) * (200 + 180 * (d + 1)) :=
        Nat.mul_le_mul_left (d + 1) (by omega)
      omega)
  have hpf_cap2 := le_trans hpf_cap hcap_c
  have h2g9 : 9 * (2 * bvm99GuardConst α * P_in) = 18 * (bvm99GuardConst α * P_in) := by ring
  rw [h2g9] at hpf_g
  have hW_def : w.length = W := rfl
  rw [hW_def, hvs_1, hvs_r1]
  have hm1 : ∀ a : ℕ, 5 ≤ a → max a (1 + 1 + 2 + 1) = a := fun a ha => Nat.max_eq_left (by omega)
  have hge5_inner : 5 ≤ (progCodeSize (stageSetupProg α) + progCodeSize (hardStageInnerProg pA cA kA) +
      64 * (stageSetupConstPack α).1 + 64 * (valSize (.nat cIn) + kIn * (24 + 4 * kIn) + 16) + 65536) * P_in := by
    have : 65536 ≤ (progCodeSize (stageSetupProg α) + progCodeSize (hardStageInnerProg pA cA kA) +
        64 * (stageSetupConstPack α).1 + 64 * (valSize (.nat cIn) + kIn * (24 + 4 * kIn) + 16) + 65536) * P_in :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ h1Pin)
    omega
  rw [hm1 _ hge5_inner, hm1 _ (by omega)]
  have hov_val :
      valSize inp + 1 + valSize iw + 1 + valSize (.word w) + 1 + valSize (.nat W) + 1 +
      (valSize (.nat W) + 1 + (1 + 1) + valSize (.nat (W + 1)) + 1 + valSize (.nat L) + 1 +
        ((valSize inp + 1 + valSize iw + 1 + valSize (.nat idx) + 1) + 6 +
          ((valSize inp + 1 + valSize (.nat j) + 1 + (valSize (.nat capN) + 1) +
              valSize (.nat j) + valSize (.nat capN) + 2) + 6 +
            (valSize (.pair (.nat e) (.nat N₀)) + 1 + valSize (.nat N₀) + 1 +
              (valSize inp + 1 + valSize (.nat j) + 1) + 2 +
              (valSize (.nat n) + 1 + (valSize (.nat capN) + 1) + 2) + 2 +
              (valSize (.nat n) + 1 + valSize (.nat (2 ^ n)) + 1 +
                ((valSize (.pair (.nat e) (.nat N₀)) + 1 + valSize (.nat e) + 1 +
                  (valSize (.nat n) + 1) + valSize (.nat e) + valSize (.nat n) + 2) + 6 + 1) + 1) + 1) +
            1) + 1) + 1) + 1 + 1 ≤ 200 * P_in := by omega
  have hcomb := nat_hardStage_factor_combine
    (p4 := progCodeSize (stageSetupProg α)) (p5 := progCodeSize (hardStageInnerProg pA cA kA))
    (c4 := (stageSetupConstPack α).1) (c6 := valSize (.nat cIn) + kIn * (24 + 4 * kIn) + 16)
    hpf_cu hpf_cap2 hpf_csl hpf_g hp1 hp2 hp3 hc1 hc2 hc3 hov_val
  have hiw_def : Val.pair (.nat idx) (.word w) = iw := rfl
  have hL_def : Nat.log 2 (W + 1) = L := rfl
  rw [hiw_def, hL_def]
  exact le_trans (by
    clear hpf_cu hpf_cu' h96 hpf_cap hpf_cap2 hpf_csl hpf_csl' h174 hpf_g hpf_g' h306 h2g9
      htot_le hdist_fac hp1 hp2 hp3 hc1 hc2 hc3 hcap_c h2nL3 hL2_Pin hcap3_Pin hL_d1
      hvs_1 hvs_r1 hm1 hge5_inner hov_val hcomb
    omega) hcomb

/-- **Unified Master Theorem (`bvm99_non_majority_exp_lang_hard_measure_zero`):**
For every rational `0 ≤ α < 1` and every `A ∈ InEXP` escaping `bvm99MajTrappedSet α`, the class
`{H | SublinearTTRed α A H}` of languages to which `A` reduces via `≤_{n^α-tt}^p` has `p₂`-measure
zero (`HasP2MeasureZero`). -/
theorem bvm99_non_majority_exp_lang_hard_measure_zero {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {A : Lang} (hAexp : InEXP A) (hAnot : A ∉ bvm99MajTrappedSet α) :
    HasP2MeasureZero {H : Lang | SublinearTTRed α A H} := by
  rcases hAexp with ⟨pA, cA0, kA0, hpAof, hArun0⟩
  let cA := cA0 + kA0 + 2
  let kA := kA0 + 1
  have hcA : kA + 1 ≤ cA := by dsimp only [cA, kA]; omega
  have hkA : 1 ≤ kA := by dsimp only [kA]; omega
  have hArun : ∀ x : Word, RunsIn (fun _ => false) pA [.word x] (.bool (A x)) (2 ^ (cA * (x.length + 1) ^ kA)) :=
    fun x => runsIn_mono (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul (by dsimp only [cA]; omega) (Nat.pow_le_pow_right (by omega) (by dsimp only [kA]; omega))))
      (hArun0 x)
  let d := α.den
  let A0 := 16 ^ d * 2 ^ (d + 1) + 1
  let kIn := (d + 1) * (kA + 1) + 1
  let cIn := (hardStageInnerConstPack pA cA kA).1 + 8 * A0 + 16 + cA * A0 ^ kA
  let CfacRaw := progCodeSize cantorUnpairProg + progCodeSize (cappedStageLenProg d) +
    progCodeSize (bvm99GuardProg α) + progCodeSize (stageSetupProg α) +
    progCodeSize (hardStageInnerProg pA cA kA) +
    64 * cantorUnpairConst + 64 * (cappedStageLenConstPack d).1 + 128 * bvm99GuardConst α +
    64 * (stageSetupConstPack α).1 +
    64 * (valSize (.nat (16 ^ d)) + (d + 1) * (200 + 180 * (d + 1)) + 64 * 16 ^ d + 64) +
    64 * (valSize (.nat cIn) + kIn * (24 + 4 * kIn) + 16) + 262144
  let kFac := max kIn ((d + 1) * (kA + 1) + 2)
  let cFac := CfacRaw + 4 * cIn + 8 * A0 + 32 + cA * A0 ^ kA
  let facProg := hardStageFactorProg α pA cA kA cIn kIn
  have hfac_run := runsIn_hardStageFactorProg hα0 hα1 hcA hkA hArun
  -- Assemble the `P2UniformMartingaleFamily` via `stageProdLoopProg`
  let martProg := stageProdLoopProg facProg (p2FuelProg cFac kFac (.unop .wordLen (.unop .snd (.var 2))))
  have hmart_of : martProg.IsOracleFree :=
    stageProdLoopProg_isOracleFree facProg (p2FuelProg_isOracleFree cFac kFac trivial)
  let cTot := progCodeSize facProg + valSize (.nat cFac) + kFac * (24 + 4 * kFac) + 4 * cFac + 128
  let kTot := kFac + 1
  let fam : P2UniformMartingaleFamily := {
    ds := hardStageMart α A
    isMart := fun idx => (hardStageMart_spec hα0 hα1 hAnot idx).1
    prog := martProg
    oracleFree := hmart_of
    c := cTot
    k := kTot
    computes := fun idx w h2idx => by
      set W := w.length; set K := Nat.log 2 (W + 1) + 1; set L2 := Nat.log 2 (W + 2) + 1
      set F := 2 ^ (cFac * L2 ^ kFac)
      have h1L2 : 1 ≤ L2 := by omega
      have h1F : 1 ≤ F := Nat.one_le_two_pow
      have hK_L2 : K ≤ L2 := Nat.succ_le_succ (Nat.log_mono_right (by omega))
      have hW_L2 : W + 2 ≤ 2 ^ L2 := by
        have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (W + 2); dsimp only [L2]; omega
      have hL2_F_exp : L2 ≤ cFac * L2 ^ kFac := by
        have h1 : L2 ≤ L2 ^ kFac :=
          le_trans (le_of_eq (pow_one L2).symm) (Nat.pow_le_pow_right h1L2 (by dsimp only [kFac]; omega))
        have h2 : 1 ≤ cFac := by dsimp only [cFac, CfacRaw]; omega
        exact le_trans h1 (Nat.le_mul_of_pos_left _ h2)
      have hW_F : W + 2 ≤ F := le_trans hW_L2 (Nat.pow_le_pow_right (by decide) hL2_F_exp)
      have hidx_L : idx ≤ L2 := by
        have h1 := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega : 2 ^ idx ≤ W + 1)
        omega
      have hL2_F : L2 + 1 ≤ F := by
        have h2 : 2 ^ L2 ≤ F := Nat.pow_le_pow_right (by decide) hL2_F_exp
        have h3 : L2 + 1 ≤ 2 ^ L2 := by have : L2 < 2 ^ L2 := Nat.lt_two_pow_self; omega
        exact le_trans h3 h2
      have hvs_idx : valSize (.nat idx) ≤ F := by have := valSize_nat_le_of_le hidx_L; omega
      have hvs_w : valSize (.word w) = W + 1 := by simp [valSize, W]
      have hfac : ∀ j < K, RunsIn (fun _ => false) facProg
          [.pair (.nat j) (.pair (.nat idx) (.word w))] (.rat (hardStageD α A idx j w)) F :=
        fun j hj => hfac_run idx j w h2idx hj
      have hV : ∀ j < K, valSize (.rat (hardStageD α A idx j w)) ≤ F := fun j hj => (hfac j hj).valSize_le
      have hcf : ∀ j < K, ∀ acc : ℚ, valSize (.rat acc) ≤ (j + 1) * (F + 4) →
          RunsIn (fun _ => false) (p2FuelProg cFac kFac (.unop .wordLen (.unop .snd (.var 2))))
            [.nat j, .rat acc, .pair (.nat idx) (.word w)] (.nat F)
            ((valSize (.nat cFac) + kFac * (24 + 4 * kFac) + 16) * F) := by
        intro j _ acc _
        let envJ : List Val := [.nat j, .rat acc, .pair (.nat idx) (.word w)]
        have hjv2 : RunsIn (fun _ => false) (.var 2) envJ (.pair (.nat idx) (.word w))
            (valSize (.pair (.nat idx) (.word w)) + 1) := runsIn_var_eq rfl
        have hwl := runsIn_wordLen (runsIn_snd hjv2)
        have hvs_iw : valSize (.pair (.nat idx) (.word w)) ≤ 2 * F := by rw [valSize_pair, hvs_w]; omega
        have hvs_W : valSize (.nat w.length) ≤ F := by
          have := valSize_nat_le_of_le (le_refl w.length); dsimp only [W] at hW_F; omega
        exact p2FuelProg_cost_le hwl cFac kFac h1F (by omega) hW_F (nat_le_two_pow _)
      have hloop := runsIn_stageProdLoopProg (stageD := hardStageD α A idx) hfac hcf hV
      refine runsIn_mono ?_ hloop
      set CP := valSize (.nat cFac) + kFac * (24 + 4 * kFac) + 16
      have h1_KF : K ≤ F := le_trans hK_L2 (by omega)
      have h4KF : 4 * K * (F + 4) ≤ 20 * (F * F) := by
        have h1 : K * (F + 4) ≤ F * (5 * F) := Nat.mul_le_mul h1_KF (by omega)
        have h2 : 4 * (F * (5 * F)) = 20 * (F * F) := by ring
        rw [Nat.mul_assoc 4 K (F + 4)]; omega
      have hF_FF : F ≤ F * F := Nat.le_mul_of_pos_right F h1F
      have hpF : progCodeSize facProg ≤ progCodeSize facProg * (F * F) :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos h1F h1F)
      have hCP_FF : CP * F ≤ CP * (F * F) := Nat.mul_le_mul_left _ hF_FF
      have hbody : progCodeSize facProg + CP * F + 3 * F + 4 * K * (F + 4) +
          4 * valSize (.nat idx) + 4 * W + 32 ≤ (progCodeSize facProg + CP + 64) * (F * F) := by
        have hd : (progCodeSize facProg + CP + 64) * (F * F) =
            progCodeSize facProg * (F * F) + CP * (F * F) + 64 * (F * F) := by ring
        rw [hd]; omega
      have htot1 : K * (progCodeSize facProg + CP * F + 3 * F + 4 * K * (F + 4) +
          4 * valSize (.nat idx) + 4 * W + 32) + 4 * valSize (.nat idx) + 8 * W + 32 ≤
          (progCodeSize facProg + CP + 112) * (F * F * F) := by
        have h1 : K * _ ≤ F * ((progCodeSize facProg + CP + 64) * (F * F)) := Nat.mul_le_mul h1_KF hbody
        have h2 : F * ((progCodeSize facProg + CP + 64) * (F * F)) =
            (progCodeSize facProg + CP + 64) * (F * F * F) := by ring
        have hF3 : F ≤ F * F * F := le_trans hF_FF (Nat.le_mul_of_pos_right _ h1F)
        have hd : (progCodeSize facProg + CP + 112) * (F * F * F) =
            (progCodeSize facProg + CP + 64) * (F * F * F) + 48 * (F * F * F) := by ring
        omega
      refine le_trans htot1 ?_
      have hC2 : progCodeSize facProg + CP + 112 ≤ 2 ^ (progCodeSize facProg + CP + 112) := nat_le_two_pow _
      have hF3_eq : F * F * F = 2 ^ (3 * (cFac * L2 ^ kFac)) := by
        dsimp only [F]; rw [← pow_add, ← pow_add]; congr 1; ring
      rw [hF3_eq]
      calc (progCodeSize facProg + CP + 112) * 2 ^ (3 * (cFac * L2 ^ kFac))
          ≤ 2 ^ (progCodeSize facProg + CP + 112) * 2 ^ (3 * (cFac * L2 ^ kFac)) := Nat.mul_le_mul_right _ hC2
        _ = 2 ^ (progCodeSize facProg + CP + 112 + 3 * (cFac * L2 ^ kFac)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (cTot * L2 ^ kTot) := Nat.pow_le_pow_right (by omega) (by
            have h1 : 1 ≤ L2 ^ kTot := Nat.one_le_pow _ _ h1L2
            have h2 : L2 ^ kFac ≤ L2 ^ kTot := Nat.pow_le_pow_right h1L2 (Nat.le_succ _)
            have h3 : progCodeSize facProg + CP + 112 ≤ (progCodeSize facProg + CP + 112) * L2 ^ kTot :=
              Nat.le_mul_of_pos_right _ h1
            have h4 : 3 * (cFac * L2 ^ kFac) ≤ 3 * cFac * L2 ^ kTot := by
              rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
            have h5 : cTot * L2 ^ kTot = (progCodeSize facProg + CP + 112) * L2 ^ kTot +
                3 * cFac * L2 ^ kTot + cFac * L2 ^ kTot := by dsimp only [cTot, CP]; ring
            omega)
  }
  refine hasP2MeasureZero_mono ?_ (bvm99_p2_union_measure_zero fam)
  intro H hH
  obtain ⟨e, N₀, hN₀⟩ := simQ_simE_exact_of_sublinearTTRed hα0 hα1 hH
  refine Set.mem_iUnion.mpr ⟨cantorPair e N₀, ?_⟩
  have hsp := (hardStageMart_spec hα0 hα1 hAnot (cantorPair e N₀)).2 H
  have hc := cantor_spec e N₀ 0
  rw [hc.2.2.2.2.1, hc.2.2.2.2.2] at hsp
  exact hsp fun j hj => hN₀ (stageLen α j) (le_trans hj (le_trans (Nat.le_add_right j 4) (stageLen_props α j).2.2))

/-! ## Section 3: Flagship Theorem 1 — Sublinear-`tt` Hard Sets for `E` and `EXP` Have `p₂`-Measure Zero -/

/-- Unconditional existence of an `InE` language escaping the `p`-measure-zero majority-trapped
set `bvm99MajTrappedSet α`, obtained directly from `not_hasPMeasureZero_inE` and
`hasPMeasureZero_bvm99MajTrappedSet`. -/
theorem bvm99_non_majority_inE_exists {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ A : Lang, InE A ∧ A ∉ bvm99MajTrappedSet α := by
  by_contra h
  push Not at h
  exact not_hasPMeasureZero_inE (hasPMeasureZero_mono h (hasPMeasureZero_bvm99MajTrappedSet hα0 hα1))

/-- **Flagship Theorem 1 (`bvm99_exp_sublinear_tt_hard_measure_zero`):**
Buhrman–van Melkebeek (1999), Theorem 4.1 (`doi:10.1006/jcss.1999.1650`): for every rational
exponent `0 ≤ α < 1`, the `≤_{n^α-tt}^p`-hard sets and `≤_{n^α-tt}^p`-complete sets for both
`E` and `EXP` — and in particular the `≤_m^p`-hard and `≤_{k-tt}^p`-hard sets for every `k` —
have `p₂`-measure zero, and non-trivial incomplete languages in `EXP \ P` retain non-zero
`p₂`-measure. -/
theorem bvm99_exp_sublinear_tt_hard_measure_zero {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    HasP2MeasureZero (HardSetsOf InE (SublinearTTRed α)) ∧
    HasP2MeasureZero (CompleteSetsOf InE (SublinearTTRed α)) ∧
    HasP2MeasureZero (HardSetsOf InEXP (SublinearTTRed α)) ∧
    HasP2MeasureZero (CompleteSetsOf InEXP (SublinearTTRed α)) ∧
    (HasP2MeasureZero (HardSetsOf InE PolyManyOneRed) ∧
      HasP2MeasureZero (HardSetsOf InEXP PolyManyOneRed)) ∧
    (∀ k : ℕ, HasP2MeasureZero (HardSetsOf InE (BoundedTTRed k)) ∧
      HasP2MeasureZero (HardSetsOf InEXP (BoundedTTRed k))) ∧
    ¬ HasP2MeasureZero {L : Lang | InEXP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InEXP (SublinearTTRed α)} ∧
    ∃ L : Lang, InEXP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InEXP (SublinearTTRed α) := by
  obtain ⟨A, hAe, hAnot⟩ := bvm99_non_majority_inE_exists hα0 hα1
  have hAexp : InEXP A := inE_subset_inEXP hAe
  have hBase : HasP2MeasureZero {H : Lang | SublinearTTRed α A H} :=
    bvm99_non_majority_exp_lang_hard_measure_zero hα0 hα1 hAexp hAnot
  have hHardE : HasP2MeasureZero (HardSetsOf InE (SublinearTTRed α)) :=
    hasP2MeasureZero_mono (fun _ hH => hH A hAe) hBase
  have hCompE : HasP2MeasureZero (CompleteSetsOf InE (SublinearTTRed α)) :=
    hasP2MeasureZero_mono (fun _ hH => hH.2) hHardE
  have hHardEXP : HasP2MeasureZero (HardSetsOf InEXP (SublinearTTRed α)) :=
    hasP2MeasureZero_mono (fun _ hH => hH A hAexp) hBase
  have hCompEXP : HasP2MeasureZero (CompleteSetsOf InEXP (SublinearTTRed α)) :=
    hasP2MeasureZero_mono (fun _ hH => hH.2) hHardEXP
  have hManyE : HasP2MeasureZero (HardSetsOf InE PolyManyOneRed) :=
    hasP2MeasureZero_mono (fun _ hH => boundedTTRed_imp_sublinearTTRed hα0
      (polyManyOneRed_imp_boundedTTRed_one (hH A hAe))) hBase
  have hManyEXP : HasP2MeasureZero (HardSetsOf InEXP PolyManyOneRed) :=
    hasP2MeasureZero_mono (fun _ hH => boundedTTRed_imp_sublinearTTRed hα0
      (polyManyOneRed_imp_boundedTTRed_one (hH A hAexp))) hBase
  have hBtt : ∀ k : ℕ, HasP2MeasureZero (HardSetsOf InE (BoundedTTRed k)) ∧
      HasP2MeasureZero (HardSetsOf InEXP (BoundedTTRed k)) := fun k =>
    ⟨hasP2MeasureZero_mono (fun _ hH => boundedTTRed_imp_sublinearTTRed hα0 (hH A hAe)) hBase,
      hasP2MeasureZero_mono (fun _ hH => boundedTTRed_imp_sublinearTTRed hα0 (hH A hAexp)) hBase⟩
  have hNonzero : ¬ HasP2MeasureZero
      {L : Lang | InEXP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InEXP (SublinearTTRed α)} := by
    intro hRem
    have hUnion : HasP2MeasureZero
        ({L : Lang | InEXP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InEXP (SublinearTTRed α)} ∪
          (InP ∪ CompleteSetsOf InEXP (SublinearTTRed α))) :=
      hasP2MeasureZero_union hRem (hasP2MeasureZero_union hasP2MeasureZero_inP hCompEXP)
    refine not_hasP2MeasureZero_inEXP (hasP2MeasureZero_mono ?_ hUnion)
    intro L hL
    by_cases hP : InP L
    · exact Or.inr (Or.inl hP)
    · by_cases hC : L ∈ CompleteSetsOf InEXP (SublinearTTRed α)
      · exact Or.inr (Or.inr hC)
      · exact Or.inl ⟨hL, hP, hC⟩
  have hExists : ∃ L : Lang, InEXP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InEXP (SublinearTTRed α) := by
    by_contra h
    push Not at h
    refine hNonzero (hasP2MeasureZero_mono ?_ (hasPMeasureZero_imp_hasP2MeasureZero hasPMeasureZero_empty))
    intro L ⟨hL, hP, hC⟩
    exact False.elim (hC (h L hL hP))
  exact ⟨hHardE, hCompE, hHardEXP, hCompEXP, ⟨hManyE, hManyEXP⟩, hBtt, hNonzero, hExists⟩

/-- Corollary of Flagship Theorem 1 for `≤_{O(\log n)-tt}^p` reductions: for every constant
`c : ℕ`, the `≤_{c · (\log₂(n+2)+1)-tt}^p`-hard sets for `E` and `EXP` have `p₂`-measure zero. -/
theorem bvm99_exp_log_tt_hard_measure_zero (c : ℕ) :
    HasP2MeasureZero (HardSetsOf InE (LogTTRed c)) ∧
    HasP2MeasureZero (CompleteSetsOf InE (LogTTRed c)) ∧
    HasP2MeasureZero (HardSetsOf InEXP (LogTTRed c)) ∧
    HasP2MeasureZero (CompleteSetsOf InEXP (LogTTRed c)) := by
  have hαPos : (0 : ℚ) < (1 / 2 : ℚ) := by norm_num
  have hα0 : (0 : ℚ) ≤ (1 / 2 : ℚ) := le_of_lt hαPos
  have hα1 : (1 / 2 : ℚ) < 1 := by norm_num
  have hMain := bvm99_exp_sublinear_tt_hard_measure_zero hα0 hα1
  have hHardE : HasP2MeasureZero (HardSetsOf InE (LogTTRed c)) :=
    hasP2MeasureZero_mono (fun _ hH A hA => logTTRed_imp_sublinearTTRed hαPos (hH A hA)) hMain.1
  have hHardEXP : HasP2MeasureZero (HardSetsOf InEXP (LogTTRed c)) :=
    hasP2MeasureZero_mono (fun _ hH A hA => logTTRed_imp_sublinearTTRed hαPos (hH A hA)) hMain.2.2.1
  exact ⟨hHardE, hasP2MeasureZero_mono (fun _ hH => hH.2) hHardE,
    hHardEXP, hasP2MeasureZero_mono (fun _ hH => hH.2) hHardEXP⟩

/-! ## Section 4: Flagship Theorem 2 — Conditional `NP` Hard-Set Measure Zero & Incompleteness -/

/-- **Flagship Theorem 2 (`bvm99_np_measure_nonzero_implies_np_hard_measure_zero`):**
Under the Lutz–Mayordomo hypothesis `μ_p(NP) ≠ 0` (`¬ HasPMeasureZero InNP`), for every rational
`0 ≤ α < 1`, the `≤_{n^α-tt}^p`-hard and `≤_{n^α-tt}^p`-complete sets for `NP` — and in
particular all `≤_m^p`-hard and `≤_{k-tt}^p`-hard sets for `NP` — have `p₂`-measure zero, and
`P ≠ NP` holds constructively via a language in `NP \ P`. -/
theorem bvm99_np_measure_nonzero_implies_np_hard_measure_zero {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hnp : ¬ HasPMeasureZero InNP) :
    HasP2MeasureZero (HardSetsOf InNP (SublinearTTRed α)) ∧
    HasP2MeasureZero (CompleteSetsOf InNP (SublinearTTRed α)) ∧
    HasP2MeasureZero (HardSetsOf InNP PolyManyOneRed) ∧
    (∀ k : ℕ, HasP2MeasureZero (HardSetsOf InNP (BoundedTTRed k))) ∧
    (∃ L : Lang, InNP L ∧ ¬ InP L) ∧
    InNP ≠ InP := by
  have hex : ∃ A : Lang, InNP A ∧ A ∉ bvm99MajTrappedSet α := by
    by_contra h
    push Not at h
    exact hnp (hasPMeasureZero_mono h (hasPMeasureZero_bvm99MajTrappedSet hα0 hα1))
  obtain ⟨A, hAnp, hAnot⟩ := hex
  have hBase : HasP2MeasureZero {H : Lang | SublinearTTRed α A H} :=
    bvm99_non_majority_exp_lang_hard_measure_zero hα0 hα1 (inNP_subset_inEXP hAnp) hAnot
  have hHardNP : HasP2MeasureZero (HardSetsOf InNP (SublinearTTRed α)) :=
    hasP2MeasureZero_mono (fun _ hH => hH A hAnp) hBase
  have hCompNP : HasP2MeasureZero (CompleteSetsOf InNP (SublinearTTRed α)) :=
    hasP2MeasureZero_mono (fun _ hH => hH.2) hHardNP
  have hManyNP : HasP2MeasureZero (HardSetsOf InNP PolyManyOneRed) :=
    hasP2MeasureZero_mono (fun _ hH => boundedTTRed_imp_sublinearTTRed hα0
      (polyManyOneRed_imp_boundedTTRed_one (hH A hAnp))) hBase
  have hBttNP : ∀ k : ℕ, HasP2MeasureZero (HardSetsOf InNP (BoundedTTRed k)) := fun k =>
    hasP2MeasureZero_mono (fun _ hH => boundedTTRed_imp_sublinearTTRed hα0 (hH A hAnp)) hBase
  have hSep : ∃ L : Lang, InNP L ∧ ¬ InP L := by
    by_contra h
    push Not at h
    exact hnp (hasPMeasureZero_mono h hasPMeasureZero_inP)
  have hNe : InNP ≠ InP := fun heq => hnp (heq ▸ hasPMeasureZero_inP)
  exact ⟨hHardNP, hCompNP, hManyNP, hBttNP, hSep, hNe⟩

/-- Corollary of Flagship Theorem 2 for `≤_{O(\log n)-tt}^p` reductions under `μ_p(NP) ≠ 0`. -/
theorem bvm99_np_log_tt_hard_measure_zero (c : ℕ) (hnp : ¬ HasPMeasureZero InNP) :
    HasP2MeasureZero (HardSetsOf InNP (LogTTRed c)) ∧
    HasP2MeasureZero (CompleteSetsOf InNP (LogTTRed c)) := by
  have hαPos : (0 : ℚ) < (1 / 2 : ℚ) := by norm_num
  have hMain := bvm99_np_measure_nonzero_implies_np_hard_measure_zero (le_of_lt hαPos) (by norm_num) hnp
  have hHard : HasP2MeasureZero (HardSetsOf InNP (LogTTRed c)) :=
    hasP2MeasureZero_mono (fun _ hH A hA => logTTRed_imp_sublinearTTRed hαPos (hH A hA)) hMain.1
  exact ⟨hHard, hasP2MeasureZero_mono (fun _ hH => hH.2) hHard⟩

/-- **Quantitative `p₂`-Incompleteness of `NP` (`bvm99_np_p2_measure_nonzero_quantitative_incompleteness`):**
Under `μ_{p₂}(NP) ≠ 0` (`¬ HasP2MeasureZero InNP`), which implies `μ_p(NP) ≠ 0`, for every
rational `0 ≤ α < 1` the `≤_{n^α-tt}^p`-hard and `≤_{n^α-tt}^p`-complete sets for `NP` have
`p₂`-measure zero, the non-trivial incomplete slice
`{L | InNP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InNP (SublinearTTRed α)}` has non-zero `p₂`-measure,
and in particular there exists an intermediate language in `NP \ P` that is not
`≤_{n^α-tt}^p`-complete for `NP`. -/
theorem bvm99_np_p2_measure_nonzero_quantitative_incompleteness {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hnp2 : ¬ HasP2MeasureZero InNP) :
    ¬ HasPMeasureZero InNP ∧
    HasP2MeasureZero (HardSetsOf InNP (SublinearTTRed α)) ∧
    HasP2MeasureZero (CompleteSetsOf InNP (SublinearTTRed α)) ∧
    ¬ HasP2MeasureZero {L : Lang | InNP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InNP (SublinearTTRed α)} ∧
    ∃ L : Lang, InNP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InNP (SublinearTTRed α) := by
  have hnp : ¬ HasPMeasureZero InNP := fun h => hnp2 (hasPMeasureZero_imp_hasP2MeasureZero h)
  have hMain := bvm99_np_measure_nonzero_implies_np_hard_measure_zero hα0 hα1 hnp
  have hNonzero : ¬ HasP2MeasureZero
      {L : Lang | InNP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InNP (SublinearTTRed α)} := by
    intro hRem
    have hUnion : HasP2MeasureZero
        ({L : Lang | InNP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InNP (SublinearTTRed α)} ∪
          (InP ∪ CompleteSetsOf InNP (SublinearTTRed α))) :=
      hasP2MeasureZero_union hRem (hasP2MeasureZero_union hasP2MeasureZero_inP hMain.2.1)
    refine hnp2 (hasP2MeasureZero_mono ?_ hUnion)
    intro L hL
    by_cases hP : InP L
    · exact Or.inr (Or.inl hP)
    · by_cases hC : L ∈ CompleteSetsOf InNP (SublinearTTRed α)
      · exact Or.inr (Or.inr hC)
      · exact Or.inl ⟨hL, hP, hC⟩
  have hExists : ∃ L : Lang, InNP L ∧ ¬ InP L ∧ L ∉ CompleteSetsOf InNP (SublinearTTRed α) := by
    by_contra h
    push Not at h
    refine hNonzero (hasP2MeasureZero_mono ?_ (hasPMeasureZero_imp_hasP2MeasureZero hasPMeasureZero_empty))
    intro L ⟨hL, hP, hC⟩
    exact False.elim (hC (h L hL hP))
  exact ⟨hnp, hMain.1, hMain.2.1, hNonzero, hExists⟩

end PNP.BvM99HardSetsMeasureZeroCore
