/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BvM99ClassMeasureAndBucketCore

/-!
# Buhrman–van Melkebeek (1999) Compiled Guard, Query-Simulation, and Martingale Subroutines

This module provides the compiled clocked `WordProg` primitives and reusable `foldNat` combinators
for Harry Buhrman and Dieter van Melkebeek, *"Hard Sets Are Hard to Find"*, *Journal of Computer
and System Sciences* **59**(2):327–345, 1999 (`doi:10.1006/jcss.1999.1650`), built on
`PNP.BvM99MeasureAndQueryHardnessCore` and `PNP.BvM99ClassMeasureAndBucketCore`.

## Main Results

1. **Active-Stage Products, Cantor Pairing, and Guarded Simulation (`Section 1`):**
   - `isMartingale_activeStageProduct`, `cantorPair`/`triRoot`/`encodeRed7`/`decodeRed7`,
     `cappedPow`, `bvm99Guard`, `simQ`, `simE`, `simQ_bounds`, and
     `simQ_simE_exact_of_sublinearTTRed`.
2. **Modular `WordProg` Compiler & Query-Subset Martingale Engine (`Section 2`):**
   - Typed `RunsIn` combinators, irreducible `progCodeSize`, and generic `foldNat` templates
     (`foldCountProg`, `foldAnyProg`, `foldAllProg`, `foldWordProg`, `foldListProg`, `foldFindProg`).
   - Closed 1-argument `WordProg` subroutines (`triRootProg`, `cantorUnpairProg`, `decodeRed7Prog`,
     `cappedPowProg`, `qBoundProg`, `bvm99GuardProg`, `simQRawProg`, `simERawProg`,
     `dedupFilterProg`, `wordListEqProg`, `combineAnswersProg`, and `querySubsetMartProg`) with
     explicit polynomial / linear-in-`|w|` fuel bounds consumed by
     `PNP.BvM99HardSetsMeasureZeroCore`.
-/

set_option autoImplicit false

namespace PNP.BvM99BucketCompilerCore

open scoped BigOperators
open PNP.BvM99MeasureAndQueryHardnessCore
open PNP.BvM99ClassMeasureAndBucketCore

/-! ## Section 1: Active-Stage Products, Cantor Pairing, and Guarded Simulation -/

/-- Generalized `stageProductMartingale` theorem allowing inactive stages (`active j = false`,
where `stageD j = 1`) interspersed between disjoint active intervals `[lo j, hi j)`. -/
theorem isMartingale_activeStageProduct {lo hi : ℕ → ℕ} {active : ℕ → Bool}
    {stageD : ℕ → RatMartingale} {K : ℕ → ℕ}
    (hd : ∀ j, IsMartingale (stageD j))
    (hinact : ∀ j, active j = false → ∀ w, stageD j w = 1)
    (hdisj : ∀ j₁ j₂, j₁ < j₂ → active j₁ = true → active j₂ = true → hi j₁ ≤ lo j₂)
    (hact_bounds : ∀ j, active j = true →
      lo j ≤ hi j ∧
      (∀ w, w.length ≤ lo j → stageD j w = 1) ∧
      (∀ w b, hi j ≤ w.length → stageD j (w ++ [b]) = stageD j w))
    (hKmono : ∀ m, K m ≤ K (m + 1))
    (hKcover : ∀ m j, K m ≤ j → active j = true → m + 1 ≤ lo j) :
    IsMartingale (stageProductMartingale stageD K) := by
  have hprod_nonneg : ∀ (s : Finset ℕ) (f : ℕ → ℚ), (∀ j ∈ s, 0 ≤ f j) → 0 ≤ ∏ j ∈ s, f j := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      exact mul_nonneg (hf a (Finset.mem_cons_self a s))
        (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))
  refine ⟨fun w => hprod_nonneg _ _ fun j _ => (hd j).1 w, fun w => ?_⟩
  set m := w.length
  have hlen0 : (w ++ [false]).length = m + 1 := by simp [m]
  have hlen1 : (w ++ [true]).length = m + 1 := by simp [m]
  unfold stageProductMartingale
  rw [hlen0, hlen1]
  have hpad : ∏ j ∈ Finset.range (K m), stageD j w =
      ∏ j ∈ Finset.range (K (m + 1)), stageD j w := by
    refine Finset.prod_subset (Finset.range_mono (hKmono m)) fun j _ hj => ?_
    have hge : K m ≤ j := by simpa [Finset.mem_range] using hj
    cases ha : active j with
    | false => exact hinact j ha w
    | true => exact (hact_bounds j ha).2.1 w (by have := hKcover m j hge ha; omega)
  rw [hpad]
  by_cases hact : ∃ j₀ ∈ Finset.range (K (m + 1)), active j₀ = true ∧ lo j₀ ≤ m ∧ m < hi j₀
  · rcases hact with ⟨j₀, hj₀mem, ha₀, hlo₀, hhi₀⟩
    have hother : ∀ j ∈ Finset.range (K (m + 1)), j ≠ j₀ →
        ∀ b, stageD j (w ++ [b]) = stageD j w := by
      intro j _ hne b
      cases ha : active j with
      | false => rw [hinact j ha, hinact j ha]
      | true =>
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hact_bounds j ha).2.2 w b (le_trans (hdisj j j₀ hlt ha ha₀) hlo₀)
        · have hle : m + 1 ≤ lo j := by have := hdisj j₀ j hgt ha₀ ha; omega
          rw [(hact_bounds j ha).2.1 (w ++ [b]) (by simp; omega),
            (hact_bounds j ha).2.1 w (by omega)]
    set rest := ∏ j ∈ (Finset.range (K (m + 1))).erase j₀, stageD j w
    have hprod_w : ∏ j ∈ Finset.range (K (m + 1)), stageD j w = stageD j₀ w * rest := by
      rw [← Finset.mul_prod_erase _ _ hj₀mem]
    have hprod_b : ∀ b, ∏ j ∈ Finset.range (K (m + 1)), stageD j (w ++ [b]) =
        stageD j₀ (w ++ [b]) * rest := by
      intro b
      rw [← Finset.mul_prod_erase _ _ hj₀mem]
      congr 1
      exact Finset.prod_congr rfl fun j hj =>
        hother j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj) b
    rw [hprod_w, hprod_b false, hprod_b true, ← add_mul, ← (hd j₀).2 w]
    ring
  · push Not at hact
    have hall : ∀ j ∈ Finset.range (K (m + 1)), ∀ b, stageD j (w ++ [b]) = stageD j w := by
      intro j hj b
      cases ha : active j with
      | false => rw [hinact j ha, hinact j ha]
      | true =>
        by_cases hle : lo j ≤ m
        · exact (hact_bounds j ha).2.2 w b (hact j hj ha hle)
        · rw [(hact_bounds j ha).2.1 (w ++ [b]) (by simp; omega),
            (hact_bounds j ha).2.1 w (by omega)]
    have h0 : ∏ j ∈ Finset.range (K (m + 1)), stageD j (w ++ [false]) =
        ∏ j ∈ Finset.range (K (m + 1)), stageD j w :=
      Finset.prod_congr rfl fun j hj => hall j hj false
    have h1 : ∏ j ∈ Finset.range (K (m + 1)), stageD j (w ++ [true]) =
        ∏ j ∈ Finset.range (K (m + 1)), stageD j w :=
      Finset.prod_congr rfl fun j hj => hall j hj true
    rw [h0, h1]
    ring

/-- Cantor pairing function `cantorPair a b = (a + b) * (a + b + 1) / 2 + b`. -/
def cantorPair (a b : ℕ) : ℕ :=
  (a + b) * (a + b + 1) / 2 + b

/-- Triangular root `triRoot n`: largest `s ≤ n` with `s * (s + 1) / 2 ≤ n`. -/
def triRoot (n : ℕ) : ℕ :=
  (List.range (n + 1)).foldl (fun acc s => if s * (s + 1) / 2 ≤ n then s else acc) 0

/-- First projection of `cantorPair`. -/
def cantorFst (n : ℕ) : ℕ :=
  let s := triRoot n
  s - (n - s * (s + 1) / 2)

/-- Second projection of `cantorPair`. -/
def cantorSnd (n : ℕ) : ℕ :=
  let s := triRoot n
  n - s * (s + 1) / 2

/-- Exact specification of `triRoot`, `cantorFst`, and `cantorSnd`. -/
theorem cantor_spec (a b n : ℕ) :
    (triRoot n) * (triRoot n + 1) / 2 ≤ n ∧
    n < (triRoot n + 1) * (triRoot n + 2) / 2 ∧
    cantorFst n ≤ n ∧ cantorSnd n ≤ n ∧
    cantorFst (cantorPair a b) = a ∧ cantorSnd (cantorPair a b) = b := by
  have htri : ∀ m k,
      let v := (List.range k).foldl (fun acc s => if s * (s + 1) / 2 ≤ m then s else acc) 0
      v * (v + 1) / 2 ≤ m ∧ v ≤ k ∧ ∀ s < k, s * (s + 1) / 2 ≤ m → s ≤ v := by
    intro m k
    induction k with
    | zero => refine ⟨by simp, by simp, fun s hs => by omega⟩
    | succ k ih =>
      dsimp only at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs with hk
      · exact ⟨hk, by omega, fun s hs _ => by omega⟩
      · refine ⟨ih.1, by omega, fun s hs hsp => ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
        · exact ih.2.2 s hlt hsp
        · exact absurd hsp hk
  have htr : ∀ m, (triRoot m) * (triRoot m + 1) / 2 ≤ m ∧
      m < (triRoot m + 1) * (triRoot m + 2) / 2 ∧ triRoot m ≤ m := by
    intro m
    have h : (triRoot m) * (triRoot m + 1) / 2 ≤ m ∧ triRoot m ≤ m + 1 ∧
        ∀ s < m + 1, s * (s + 1) / 2 ≤ m → s ≤ triRoot m := htri m (m + 1)
    have hle_m : triRoot m ≤ m := by
      rcases eq_or_ne (triRoot m) 0 with h0 | hne
      · omega
      · have hge1 : 1 ≤ triRoot m := Nat.pos_of_ne_zero hne
        have h1 : triRoot m ≤ (triRoot m) * (triRoot m + 1) / 2 := by
          have : 2 * triRoot m ≤ triRoot m * (triRoot m + 1) := by nlinarith
          omega
        exact le_trans h1 h.1
    have hlt : m < (triRoot m + 1) * (triRoot m + 2) / 2 := by
      by_contra hge; push Not at hge
      rcases lt_or_ge (triRoot m + 1) (m + 1) with hlt1 | hge1
      · have := h.2.2 (triRoot m + 1) hlt1 hge; omega
      · have hm0 : triRoot m = m := by omega
        rw [hm0] at hge
        have : 2 * (m + 1) ≤ (m + 1) * (m + 2) := by nlinarith
        omega
    exact ⟨h.1, hlt, hle_m⟩
  have hn := htr n
  have hpair_tri : triRoot (cantorPair a b) = a + b := by
    have hp := htr (cantorPair a b)
    set s := triRoot (cantorPair a b)
    have h1 : (a + b) * (a + b + 1) / 2 ≤ cantorPair a b := by unfold cantorPair; omega
    have h2 : cantorPair a b < (a + b + 1) * (a + b + 2) / 2 := by
      unfold cantorPair
      have htri_step : (a + b + 1) * (a + b + 2) / 2 = (a + b) * (a + b + 1) / 2 + (a + b + 1) := by
        have hmul : (a + b + 1) * (a + b + 2) = (a + b) * (a + b + 1) + 2 * (a + b + 1) := by ring
        rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      omega
    have hmono : ∀ x y, x < y → (x + 1) * (x + 2) / 2 ≤ y * (y + 1) / 2 := fun x y hxy =>
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono s (a + b) hlt; omega
    · have := hmono (a + b) s hgt; omega
  refine ⟨hn.1, hn.2.1, ?_, ?_, ?_, ?_⟩
  · unfold cantorFst; dsimp only; omega
  · unfold cantorSnd; dsimp only; omega
  · unfold cantorFst; dsimp only; rw [hpair_tri]; unfold cantorPair; omega
  · unfold cantorSnd; dsimp only; rw [hpair_tri]; unfold cantorPair; omega

/-- Encode a 7-tuple of reduction parameters `(code_q, code_e, C, cq, kq, ce, ke)` into `ℕ`. -/
def encodeRed7 (code_q code_e C cq kq ce ke : ℕ) : ℕ :=
  cantorPair code_q (cantorPair code_e (cantorPair C (cantorPair cq
    (cantorPair kq (cantorPair ce ke)))))

/-- Decode the 7 reduction parameters from `e : ℕ`. -/
def decodeRed7 (e : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let e1 := cantorSnd e
  let e2 := cantorSnd e1
  let e3 := cantorSnd e2
  let e4 := cantorSnd e3
  let e5 := cantorSnd e4
  (cantorFst e, cantorFst e1, cantorFst e2, cantorFst e3, cantorFst e4, cantorFst e5, cantorSnd e5)

/-- Exact round-trip and monotonicity bounds for `encodeRed7` / `decodeRed7`. -/
theorem decodeRed7_spec (code_q code_e C cq kq ce ke e : ℕ) :
    decodeRed7 (encodeRed7 code_q code_e C cq kq ce ke) = (code_q, code_e, C, cq, kq, ce, ke) ∧
    (decodeRed7 e).1 ≤ e ∧ (decodeRed7 e).2.1 ≤ e ∧ (decodeRed7 e).2.2.1 ≤ e ∧
    (decodeRed7 e).2.2.2.1 ≤ e ∧ (decodeRed7 e).2.2.2.2.1 ≤ e ∧
    (decodeRed7 e).2.2.2.2.2.1 ≤ e ∧ (decodeRed7 e).2.2.2.2.2.2 ≤ e := by
  have h := cantor_spec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold decodeRed7 encodeRed7
    simp only [(h _ _ 0).2.2.2.2.1, (h _ _ 0).2.2.2.2.2]
  · exact (h 0 0 e).2.2.1
  · exact le_trans (h 0 0 _).2.2.1 (h 0 0 e).2.2.2.1
  · exact le_trans (h 0 0 _).2.2.1 (le_trans (h 0 0 _).2.2.2.1 (h 0 0 e).2.2.2.1)
  · exact le_trans (h 0 0 _).2.2.1
      (le_trans (h 0 0 _).2.2.2.1 (le_trans (h 0 0 _).2.2.2.1 (h 0 0 e).2.2.2.1))
  · exact le_trans (h 0 0 _).2.2.1
      (le_trans (h 0 0 _).2.2.2.1 (le_trans (h 0 0 _).2.2.2.1
        (le_trans (h 0 0 _).2.2.2.1 (h 0 0 e).2.2.2.1)))
  · exact le_trans (h 0 0 _).2.2.1
      (le_trans (h 0 0 _).2.2.2.1 (le_trans (h 0 0 _).2.2.2.1
        (le_trans (h 0 0 _).2.2.2.1 (le_trans (h 0 0 _).2.2.2.1 (h 0 0 e).2.2.2.1))))
  · exact le_trans (h 0 0 _).2.2.2.1
      (le_trans (h 0 0 _).2.2.2.1 (le_trans (h 0 0 _).2.2.2.1
        (le_trans (h 0 0 _).2.2.2.1 (le_trans (h 0 0 _).2.2.2.1 (h 0 0 e).2.2.2.1))))

/-- Capped exponentiation `min (base ^ exp) (cap + 1)` via `foldl` over `List.range exp`,
preventing intermediate bit-length blowup when `exp` is large. -/
def cappedPow (base exp cap : ℕ) : ℕ :=
  (List.range exp).foldl (fun acc _ => let nx := acc * base; if cap < nx then cap + 1 else nx)
    (if cap < 1 then cap + 1 else 1)

/-- Exact characterization of `cappedPow base exp cap`. -/
theorem cappedPow_spec (base exp cap : ℕ) :
    cappedPow base exp cap ≤ cap + 1 ∧
    (cappedPow base exp cap ≤ cap ↔ base ^ exp ≤ cap) ∧
    (base ^ exp ≤ cap → cappedPow base exp cap = base ^ exp) := by
  have hgen : ∀ k,
      let v := (List.range k).foldl
        (fun acc _ => let nx := acc * base; if cap < nx then cap + 1 else nx)
        (if cap < 1 then cap + 1 else 1)
      v = min (base ^ k) (cap + 1) := by
    intro k
    induction k with
    | zero =>
      dsimp only; simp only [List.range_zero, List.foldl_nil, pow_zero]
      split_ifs <;> omega
    | succ k ih =>
      dsimp only at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, pow_succ]
      by_cases hle : base ^ k ≤ cap + 1
      · rw [min_eq_left hle]
        split_ifs <;> omega
      · rw [min_eq_right (by omega : cap + 1 ≤ base ^ k)]
        rcases eq_or_ne base 0 with rfl | hbnz
        · cases k <;> simp at hle ⊢
        · have h1 : cap + 1 ≤ (cap + 1) * base := Nat.le_mul_of_pos_right _ (by omega)
          have h2 : cap + 1 ≤ base ^ k * base :=
            le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
          split_ifs with hgt
          · omega
          · have : (cap + 1) * base = cap + 1 := by omega
            omega
  have heq := hgen exp
  change cappedPow base exp cap = min (base ^ exp) (cap + 1) at heq
  rw [heq]
  exact ⟨min_le_right _ _, ⟨fun h => by omega, fun h => by omega⟩, fun h => by omega⟩

/-- Elementary dominance: for every polynomial `c * (n + 1) ^ k`, `c * (n + 1) ^ k ≤ 2 ^ n`
for all sufficiently large `n`. -/
theorem poly_le_two_pow_self (c k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, c * (n + 1) ^ k ≤ 2 ^ n := by
  obtain ⟨M, hM⟩ := log2_pow_le_linear (k + 1)
  refine ⟨2 ^ (2 * (c + 1) * (M + 1) + 4) + 8, fun n hn => ?_⟩
  have hpow_pos : 1 ≤ 2 ^ (2 * (c + 1) * (M + 1) + 4) := Nat.one_le_two_pow
  have h2npos : 2 ^ n + 2 ≠ 0 := Nat.succ_ne_zero _
  have hlog_n : n ≤ Nat.log 2 (2 ^ n + 2) :=
    (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) h2npos).mpr (Nat.le_add_right _ _)
  have h1 : (n + 1) ^ (k + 1) ≤ M * (2 ^ n + 1) := by
    have hle : n + 1 ≤ Nat.log 2 (2 ^ n + 2) + 1 := by omega
    exact le_trans (Nat.pow_le_pow_left hle (k + 1)) (hM (2 ^ n))
  have h2 : M * (2 ^ n + 1) ≤ 2 * (M + 1) * 2 ^ n := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    calc M * (2 ^ n + 1) ≤ (M + 1) * (2 * 2 ^ n) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * (M + 1) * 2 ^ n := by ring
  have h3 : 2 * (M + 1) * (c * (n + 1) ^ k) ≤ (n + 1) ^ (k + 1) := by
    have hbig : 2 * (M + 1) * c ≤ n + 1 := by
      have : 2 * (c + 1) * (M + 1) + 4 ≤ 2 ^ (2 * (c + 1) * (M + 1) + 4) := nat_le_two_pow _
      have : 2 * (M + 1) * c ≤ 2 * (c + 1) * (M + 1) := by nlinarith
      omega
    calc 2 * (M + 1) * (c * (n + 1) ^ k) = (2 * (M + 1) * c) * (n + 1) ^ k := by ring
      _ ≤ (n + 1) * (n + 1) ^ k := Nat.mul_le_mul_right _ hbig
      _ = (n + 1) ^ (k + 1) := (pow_succ' _ _).symm
  exact Nat.le_of_mul_le_mul_left (le_trans h3 (le_trans h1 h2)) (by omega : 0 < 2 * (M + 1))

/-- Guard predicate ensuring reduction code `e` at input length `n` satisfies `e ≤ 2 ^ n`,
`6 * (qBound α C n + 1) ≤ n`, `cq * (n + 1) ^ kq ≤ 2 ^ n`, and `ce * (n + q + 1) ^ ke ≤ 2 ^ n`. -/
def bvm99Guard (α : ℚ) (e n : ℕ) : Bool :=
  let (_, _, C, cq, kq, ce, ke) := decodeRed7 e
  let q := qBound α C n
  let cap := 2 ^ n
  decide (e ≤ cap ∧ 6 * (q + 1) ≤ n ∧
    cq * cappedPow (n + 1) kq cap ≤ cap ∧
    ce * cappedPow (n + q + 1) ke cap ≤ cap)

/-- Exact consequences of `bvm99Guard α e n = true` and eventual truth for every fixed code `e`. -/
theorem bvm99Guard_spec {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) (e n : ℕ) :
    (bvm99Guard α e n = true →
      let (_, _, C, cq, kq, ce, ke) := decodeRed7 e
      let q := qBound α C n
      e ≤ 2 ^ n ∧ 6 * (q + 1) ≤ n ∧
      cq * (n + 1) ^ kq ≤ 2 ^ n ∧ ce * (n + q + 1) ^ ke ≤ 2 ^ n) ∧
    (∃ N₀ : ℕ, ∀ m ≥ N₀, bvm99Guard α e m = true) := by
  rcases hdec : decodeRed7 e with ⟨code_q, code_e, C, cq, kq, ce, ke⟩
  dsimp only
  constructor
  · intro hg
    unfold bvm99Guard at hg
    rw [hdec] at hg
    dsimp only at hg
    rcases of_decide_eq_true hg with ⟨he, h6, hfq, hfe⟩
    refine ⟨he, h6, ?_, ?_⟩
    · rcases eq_or_ne cq 0 with rfl | hne
      · simp
      · have hcp : cappedPow (n + 1) kq (2 ^ n) ≤ 2 ^ n := by
          have : 1 * cappedPow (n + 1) kq (2 ^ n) ≤ cq * cappedPow (n + 1) kq (2 ^ n) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hle := (cappedPow_spec (n + 1) kq (2 ^ n)).2.1.mp hcp
        rw [(cappedPow_spec (n + 1) kq (2 ^ n)).2.2 hle] at hfq
        exact hfq
    · rcases eq_or_ne ce 0 with rfl | hne
      · simp
      · have hcp : cappedPow (n + qBound α C n + 1) ke (2 ^ n) ≤ 2 ^ n := by
          have : 1 * cappedPow (n + qBound α C n + 1) ke (2 ^ n) ≤
              ce * cappedPow (n + qBound α C n + 1) ke (2 ^ n) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hle := (cappedPow_spec (n + qBound α C n + 1) ke (2 ^ n)).2.1.mp hcp
        rw [(cappedPow_spec (n + qBound α C n + 1) ke (2 ^ n)).2.2 hle] at hfe
        exact hfe
  · obtain ⟨N1, hN1⟩ := poly_le_two_pow_self cq kq
    obtain ⟨N2, hN2⟩ := poly_le_two_pow_self (ce * 2 ^ ke) ke
    let N0 := max (max (24 ^ α.den * (C + 1) + 12) e) (max N1 N2)
    refine ⟨N0, fun m hm => ?_⟩
    have hm1 : 24 ^ α.den * (C + 1) + 12 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    have hme : e ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
    have hmN1 : N1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have hmN2 : N2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    have h6 := (shortLen_sublinear_threshold hα0 hα1 C m hm1).1
    have hfq : cq * (m + 1) ^ kq ≤ 2 ^ m := hN1 m hmN1
    have hfe : ce * (m + qBound α C m + 1) ^ ke ≤ 2 ^ m := by
      have hmq : m + qBound α C m + 1 ≤ 2 * (m + 1) := by omega
      calc ce * (m + qBound α C m + 1) ^ ke
          ≤ ce * (2 * (m + 1)) ^ ke := Nat.mul_le_mul_left ce (Nat.pow_le_pow_left hmq ke)
        _ = (ce * 2 ^ ke) * (m + 1) ^ ke := by rw [Nat.mul_pow]; ring
        _ ≤ 2 ^ m := hN2 m hmN2
    unfold bvm99Guard
    rw [hdec]; dsimp only
    refine decide_eq_true ⟨le_trans hme (nat_le_two_pow m), h6, ?_, ?_⟩
    · rcases eq_or_ne cq 0 with rfl | hne
      · simp
      · have hle : (m + 1) ^ kq ≤ 2 ^ m := by
          have : 1 * (m + 1) ^ kq ≤ cq * (m + 1) ^ kq := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [(cappedPow_spec (m + 1) kq (2 ^ m)).2.2 hle]; exact hfq
    · rcases eq_or_ne ce 0 with rfl | hne
      · simp
      · have hle : (m + qBound α C m + 1) ^ ke ≤ 2 ^ m := by
          have : 1 * (m + qBound α C m + 1) ^ ke ≤ ce * (m + qBound α C m + 1) ^ ke :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        rw [(cappedPow_spec (m + qBound α C m + 1) ke (2 ^ m)).2.2 hle]; exact hfe

/-- Total guarded query-generator simulation for reduction code `e` at length `n`. -/
def simQ (α : ℚ) (e n : ℕ) (x : Word) : List Word :=
  let (code_q, _, C, cq, kq, _, _) := decodeRed7 e
  let q := qBound α C n
  let fq := cq * cappedPow (n + 1) kq (2 ^ n)
  match evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
  | some ⟨(.list vs, _), _⟩ => (vs.take q).map Val.toWord
  | _ => []

/-- Total guarded truth-table evaluator simulation for reduction code `e` at length `n`. -/
def simE (α : ℚ) (e n : ℕ) (x : Word) (bs : List Bool) : Bool :=
  let (_, code_e, C, _, _, ce, ke) := decodeRed7 e
  let q := qBound α C n
  let fe := ce * cappedPow (n + q + 1) ke (2 ^ n)
  match evalProgAux (fun _ => false) fe [.pair (.word x) (.word bs)] (decodeWordProg code_e) with
  | some ⟨(out, _), _⟩ => out.toBool
  | none => false

/-- Every word emitted by `simQ α e n x` has length bounded by `cq * cappedPow (n + 1) kq (2 ^ n)`,
and `(simQ α e n x).length ≤ qBound α C n` unconditionally. -/
theorem simQ_bounds (α : ℚ) (e n : ℕ) (x : Word) :
    let (_, _, C, cq, kq, _, _) := decodeRed7 e
    (simQ α e n x).length ≤ qBound α C n ∧
    ∀ y ∈ simQ α e n x, y.length ≤ cq * cappedPow (n + 1) kq (2 ^ n) := by
  rcases hdec : decodeRed7 e with ⟨code_q, code_e, C, cq, kq, ce, ke⟩
  dsimp only
  set q := qBound α C n
  set fq := cq * cappedPow (n + 1) kq (2 ^ n)
  unfold simQ
  rw [hdec]; dsimp only
  cases hev : evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
  | none => simp
  | some r =>
    have hvs := evalProgAux_valSize_le (fun _ => false) fq [.word x] (decodeWordProg code_q) r hev
    rcases r with ⟨⟨out, rem⟩, hrem⟩
    dsimp only at hvs
    cases out with
    | list vs =>
      refine ⟨by simp [List.length_take, q], fun y hy => ?_⟩
      simp only [List.mem_map] at hy
      rcases hy with ⟨v, hv, rfl⟩
      have hvmem : v ∈ vs := List.mem_of_mem_take hv
      have hv_le : valSize v ≤ valSize (.list vs) := by
        have hfold : ∀ (xs : List Val) (acc : ℕ),
            ∀ z ∈ xs, valSize z ≤ xs.foldl (fun a z => a + valSize z + 1) acc := by
          intro xs; induction xs with
          | nil => intro _ _ hz; cases hz
          | cons a xs ih =>
            intro acc z hz
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp hz with rfl | hmem
            · have hmono : ∀ (ys : List Val) (m : ℕ), m ≤ ys.foldl (fun a z => a + valSize z + 1) m := by
                intro ys; induction ys with
                | nil => intro m; exact le_refl m
                | cons b ys ihy =>
                  intro m; simp only [List.foldl_cons]
                  exact le_trans (by omega) (ihy _)
              exact le_trans (by omega) (hmono xs (acc + valSize z + 1))
            · exact ih (acc + valSize a + 1) z hmem
        simp only [valSize]
        exact hfold vs 1 v hvmem
      cases v with
      | word w =>
        have hwl : w.length + 1 = valSize (.word w) := by simp [valSize]
        have hfq' : valSize (.word w) ≤ fq := le_trans hv_le hvs
        simp only [Val.toWord]
        dsimp only [fq] at hfq'; omega
      | nat _ | bool _ | pair _ _ | list _ | rat _ => simp [Val.toWord]
    | nat _ | bool _ | word _ | pair _ _ | rat _ => simp

/-- For any genuine `SublinearTTRed α A H`, its encoded index `e` makes `simQ α e n` and
`simE α e n` agree verbatim with `Q` and `E` at every length `n` beyond the threshold. -/
theorem simQ_simE_exact_of_sublinearTTRed {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) {A H : Lang}
    (hred : SublinearTTRed α A H) :
    ∃ (e N₀ : ℕ), ∀ n ≥ N₀, bvm99Guard α e n = true ∧
      ∀ x : Word, x.length = n → A x = simE α e n x ((simQ α e n x).map H) := by
  rcases hred with ⟨bound, C, hbound, Q, E, Pq, Pe, cq, kq, ce, ke, hqof, heof, hlen, hQ, hE, hacc⟩
  let e := encodeRed7 (encodeWordProg Pq) (encodeWordProg Pe) C cq kq ce ke
  have hdec := (decodeRed7_spec (encodeWordProg Pq) (encodeWordProg Pe) C cq kq ce ke e).1
  obtain ⟨N1, hN1⟩ := (bvm99Guard_spec hα0 hα1 e 0).2
  let N₀ := max N1 (24 ^ α.den * (C + 1) + 12)
  refine ⟨e, N₀, fun n hn => ?_⟩
  have hg : bvm99Guard α e n = true := hN1 n (le_trans (le_max_left _ _) hn)
  have hgs := (bvm99Guard_spec hα0 hα1 e n).1 hg
  rw [hdec] at hgs
  have hbn : bound n ≤ qBound α C n :=
    (shortLen_sublinear_threshold hα0 hα1 C n (le_trans (le_max_right _ _) hn)).2 (bound n) (hbound n)
  refine ⟨hg, fun x hxn => ?_⟩
  have hql : (Q x).length ≤ qBound α C n := le_trans (hlen x) (hxn ▸ hbn)
  have hfq_eq : cq * cappedPow (n + 1) kq (2 ^ n) = cq * (n + 1) ^ kq := by
    rcases eq_or_ne cq 0 with rfl | hne
    · simp
    · have hle : (n + 1) ^ kq ≤ 2 ^ n := by
        have : 1 * (n + 1) ^ kq ≤ cq * (n + 1) ^ kq := Nat.mul_le_mul_right _ (by omega)
        omega
      rw [(cappedPow_spec (n + 1) kq (2 ^ n)).2.2 hle]
  have hfe_eq : ce * cappedPow (n + qBound α C n + 1) ke (2 ^ n) =
      ce * (n + qBound α C n + 1) ^ ke := by
    rcases eq_or_ne ce 0 with rfl | hne
    · simp
    · have hle : (n + qBound α C n + 1) ^ ke ≤ 2 ^ n := by
        have : 1 * (n + qBound α C n + 1) ^ ke ≤ ce * (n + qBound α C n + 1) ^ ke :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      rw [(cappedPow_spec (n + qBound α C n + 1) ke (2 ^ n)).2.2 hle]
  have hsimQ_eq : simQ α e n x = Q x := by
    unfold simQ; rw [hdec]; dsimp only; rw [hfq_eq, decodeWordProg_encodeWordProg]
    obtain ⟨⟨⟨v, r⟩, hr⟩, hev, hv, _⟩ := hQ x (cq * (n + 1) ^ kq) (by rw [hxn])
    dsimp only at hv; subst hv
    rw [hev]; dsimp only
    have htake : ((Q x).map Val.word).take (qBound α C n) = (Q x).map Val.word :=
      List.take_of_length_le (by simp [hql])
    rw [htake, List.map_map]
    have hcomp : Val.toWord ∘ Val.word = id := rfl
    simp [hcomp]
  have hsimE_eq : simE α e n x ((Q x).map H) = E x ((Q x).map H) := by
    unfold simE; rw [hdec]; dsimp only; rw [hfe_eq, decodeWordProg_encodeWordProg]
    have hcost : ce * (x.length + ((Q x).map H).length + 1) ^ ke ≤
        ce * (n + qBound α C n + 1) ^ ke := by
      simp only [List.length_map, hxn]
      exact Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by omega) ke)
    obtain ⟨⟨⟨v, r⟩, hr⟩, hev, hv, _⟩ := hE x ((Q x).map H) (by simp) _ hcost
    dsimp only at hv; subst hv
    rw [hev]; dsimp only; cases E x ((Q x).map H) <;> rfl
  rw [hsimQ_eq, hsimE_eq, hacc x]

/-! ## Section 2: Modular `WordProg` Bucket-Majority & Query-Subset Martingale Compiler -/

/-- Irreducible wrapper for `valSize (.nat (encodeWordProg p))`, preventing linear arithmetic
tactics from expanding huge nested Cantor encodings of concrete `WordProg` ASTs. -/
@[irreducible] def progCodeSize (p : WordProg) : ℕ :=
  valSize (.nat (encodeWordProg p))

/-- Unfolding equality for `progCodeSize`. -/
theorem progCodeSize_eq (p : WordProg) :
    progCodeSize p = valSize (.nat (encodeWordProg p)) := by
  unfold progCodeSize; rfl

/-- Convenience `RunsIn` rule for `.var i` with an explicit lookup equality. -/
theorem runsIn_var_eq {H : Oracle} {env : List Val} {i : ℕ} {v : Val}
    (h : env.getD i (.nat 0) = v) : RunsIn H (.var i) env v (valSize v + 1) :=
  h ▸ runsIn_var H env i

/-- Typed `RunsIn` combinators eliminating `evalUnaryOp` / `evalBinOp` unfolding boilerplate. -/
theorem runsIn_boolNot {H : Oracle} {env : List Val} {a : WordProg} {b : Bool} {ca : ℕ}
    (ha : RunsIn H a env (.bool b) ca) : RunsIn H (.unop .boolNot a) env (.bool (!b)) (ca + 2) := by
  simpa [evalUnaryOp, valSize] using runsIn_unop (op := .boolNot) ha

/-- Typed `RunsIn` combinator for `.natSucc`. -/
theorem runsIn_natSucc {H : Oracle} {env : List Val} {a : WordProg} {n ca : ℕ}
    (ha : RunsIn H a env (.nat n) ca) :
    RunsIn H (.unop .natSucc a) env (.nat (n + 1)) (ca + valSize (.nat (n + 1)) + 1) := by
  simpa [evalUnaryOp] using runsIn_unop (op := .natSucc) ha

/-- Typed `RunsIn` combinator for `.natPow2`. -/
theorem runsIn_natPow2 {H : Oracle} {env : List Val} {a : WordProg} {n ca : ℕ}
    (ha : RunsIn H a env (.nat n) ca) :
    RunsIn H (.unop .natPow2 a) env (.nat (2 ^ n)) (ca + valSize (.nat (2 ^ n)) + 1) := by
  simpa [evalUnaryOp] using runsIn_unop (op := .natPow2) ha

/-- Typed `RunsIn` combinator for `.wordToNat`. -/
theorem runsIn_wordToNat {H : Oracle} {env : List Val} {a : WordProg} {w : Word} {ca : ℕ}
    (ha : RunsIn H a env (.word w) ca) :
    RunsIn H (.unop .wordToNat a) env (.nat (wordToNat w))
      (ca + valSize (.nat (wordToNat w)) + 1) := by
  simpa [evalUnaryOp] using runsIn_unop (op := .wordToNat) ha

/-- Typed `RunsIn` combinator for `.natToWord`. -/
theorem runsIn_natToWord {H : Oracle} {env : List Val} {a : WordProg} {n ca : ℕ}
    (ha : RunsIn H a env (.nat n) ca) :
    RunsIn H (.unop .natToWord a) env (.word (natToWord n))
      (ca + valSize (.word (natToWord n)) + 1) := by
  simpa [evalUnaryOp] using runsIn_unop (op := .natToWord) ha

/-- Typed `RunsIn` combinator for `.wordLen`. -/
theorem runsIn_wordLen {H : Oracle} {env : List Val} {a : WordProg} {w : Word} {ca : ℕ}
    (ha : RunsIn H a env (.word w) ca) :
    RunsIn H (.unop .wordLen a) env (.nat w.length) (ca + valSize (.nat w.length) + 1) := by
  simpa [evalUnaryOp] using runsIn_unop (op := .wordLen) ha

/-- Typed `RunsIn` combinator for `.fst`. -/
theorem runsIn_fst {H : Oracle} {env : List Val} {a : WordProg} {va vb : Val} {ca : ℕ}
    (ha : RunsIn H a env (.pair va vb) ca) :
    RunsIn H (.unop .fst a) env va (ca + valSize va + 1) := by
  simpa [evalUnaryOp] using runsIn_unop (op := .fst) ha

/-- Typed `RunsIn` combinator for `.snd`. -/
theorem runsIn_snd {H : Oracle} {env : List Val} {a : WordProg} {va vb : Val} {ca : ℕ}
    (ha : RunsIn H a env (.pair va vb) ca) :
    RunsIn H (.unop .snd a) env vb (ca + valSize vb + 1) := by
  simpa [evalUnaryOp] using runsIn_unop (op := .snd) ha

/-- Typed `RunsIn` combinator for `.listLen`. -/
theorem runsIn_listLen {H : Oracle} {env : List Val} {a : WordProg} {xs : List Val} {ca : ℕ}
    (ha : RunsIn H a env (.list xs) ca) :
    RunsIn H (.unop .listLen a) env (.nat xs.length) (ca + valSize (.nat xs.length) + 1) := by
  simpa [evalUnaryOp] using runsIn_unop (op := .listLen) ha

/-- Typed `RunsIn` combinator for `.ratOfNat`. -/
theorem runsIn_ratOfNat {H : Oracle} {env : List Val} {a : WordProg} {n ca : ℕ}
    (ha : RunsIn H a env (.nat n) ca) :
    RunsIn H (.unop .ratOfNat a) env (.rat (n : ℚ)) (ca + valSize (.rat (n : ℚ)) + 1) := by
  simpa [evalUnaryOp] using runsIn_unop (op := .ratOfNat) ha

/-- Typed `RunsIn` combinator for `.boolAnd`. -/
theorem runsIn_boolAnd {H : Oracle} {env : List Val} {a b : WordProg} {ba bb : Bool} {ca cb : ℕ}
    (ha : RunsIn H a env (.bool ba) ca) (hb : RunsIn H b env (.bool bb) cb) :
    RunsIn H (.binop .boolAnd a b) env (.bool (ba && bb)) (ca + cb + 2) := by
  simpa [evalBinOp, valSize] using runsIn_binop (op := .boolAnd) ha hb

/-- Typed `RunsIn` combinator for `.boolOr`. -/
theorem runsIn_boolOr {H : Oracle} {env : List Val} {a b : WordProg} {ba bb : Bool} {ca cb : ℕ}
    (ha : RunsIn H a env (.bool ba) ca) (hb : RunsIn H b env (.bool bb) cb) :
    RunsIn H (.binop .boolOr a b) env (.bool (ba || bb)) (ca + cb + 2) := by
  simpa [evalBinOp, valSize] using runsIn_binop (op := .boolOr) ha hb

/-- Typed `RunsIn` combinator for `.boolEq`. -/
theorem runsIn_boolEq {H : Oracle} {env : List Val} {a b : WordProg} {ba bb : Bool} {ca cb : ℕ}
    (ha : RunsIn H a env (.bool ba) ca) (hb : RunsIn H b env (.bool bb) cb) :
    RunsIn H (.binop .boolEq a b) env (.bool (ba == bb)) (ca + cb + 2) := by
  simpa [evalBinOp, valSize] using runsIn_binop (op := .boolEq) ha hb

/-- Typed `RunsIn` combinator for `.natAdd`. -/
theorem runsIn_natAdd {H : Oracle} {env : List Val} {a b : WordProg} {na nb ca cb : ℕ}
    (ha : RunsIn H a env (.nat na) ca) (hb : RunsIn H b env (.nat nb) cb) :
    RunsIn H (.binop .natAdd a b) env (.nat (na + nb)) (ca + cb + valSize (.nat (na + nb)) + 1) := by
  simpa [evalBinOp] using runsIn_binop (op := .natAdd) ha hb

/-- Typed `RunsIn` combinator for `.natSub`. -/
theorem runsIn_natSub {H : Oracle} {env : List Val} {a b : WordProg} {na nb ca cb : ℕ}
    (ha : RunsIn H a env (.nat na) ca) (hb : RunsIn H b env (.nat nb) cb) :
    RunsIn H (.binop .natSub a b) env (.nat (na - nb)) (ca + cb + valSize (.nat (na - nb)) + 1) := by
  simpa [evalBinOp] using runsIn_binop (op := .natSub) ha hb

/-- Typed `RunsIn` combinator for `.natMul`. -/
theorem runsIn_natMul {H : Oracle} {env : List Val} {a b : WordProg} {na nb ca cb : ℕ}
    (ha : RunsIn H a env (.nat na) ca) (hb : RunsIn H b env (.nat nb) cb) :
    RunsIn H (.binop .natMul a b) env (.nat (na * nb)) (ca + cb + valSize (.nat (na * nb)) + 1) := by
  simpa [evalBinOp] using runsIn_binop (op := .natMul) ha hb

/-- Typed `RunsIn` combinator for `.natDiv`. -/
theorem runsIn_natDiv {H : Oracle} {env : List Val} {a b : WordProg} {na nb ca cb : ℕ}
    (ha : RunsIn H a env (.nat na) ca) (hb : RunsIn H b env (.nat nb) cb) :
    RunsIn H (.binop .natDiv a b) env (.nat (na / nb)) (ca + cb + valSize (.nat (na / nb)) + 1) := by
  simpa [evalBinOp] using runsIn_binop (op := .natDiv) ha hb

/-- Typed `RunsIn` combinator for `.natMod`. -/
theorem runsIn_natMod {H : Oracle} {env : List Val} {a b : WordProg} {na nb ca cb : ℕ}
    (ha : RunsIn H a env (.nat na) ca) (hb : RunsIn H b env (.nat nb) cb) :
    RunsIn H (.binop .natMod a b) env (.nat (na % nb)) (ca + cb + valSize (.nat (na % nb)) + 1) := by
  simpa [evalBinOp] using runsIn_binop (op := .natMod) ha hb

/-- Typed `RunsIn` combinator for `.natLt`. -/
theorem runsIn_natLt {H : Oracle} {env : List Val} {a b : WordProg} {na nb ca cb : ℕ}
    (ha : RunsIn H a env (.nat na) ca) (hb : RunsIn H b env (.nat nb) cb) :
    RunsIn H (.binop .natLt a b) env (.bool (decide (na < nb))) (ca + cb + 2) := by
  simpa [evalBinOp, valSize] using runsIn_binop (op := .natLt) ha hb

/-- Typed `RunsIn` combinator for `.natLe`. -/
theorem runsIn_natLe {H : Oracle} {env : List Val} {a b : WordProg} {na nb ca cb : ℕ}
    (ha : RunsIn H a env (.nat na) ca) (hb : RunsIn H b env (.nat nb) cb) :
    RunsIn H (.binop .natLe a b) env (.bool (decide (na ≤ nb))) (ca + cb + 2) := by
  simpa [evalBinOp, valSize] using runsIn_binop (op := .natLe) ha hb

/-- Typed `RunsIn` combinator for `.natEq`. -/
theorem runsIn_natEq {H : Oracle} {env : List Val} {a b : WordProg} {na nb ca cb : ℕ}
    (ha : RunsIn H a env (.nat na) ca) (hb : RunsIn H b env (.nat nb) cb) :
    RunsIn H (.binop .natEq a b) env (.bool (decide (na = nb))) (ca + cb + 2) := by
  simpa [evalBinOp, valSize] using runsIn_binop (op := .natEq) ha hb

/-- Typed `RunsIn` combinator for `.wordCons`. -/
theorem runsIn_wordCons {H : Oracle} {env : List Val} {a b : WordProg} {ba : Bool} {wb : Word}
    {ca cb : ℕ} (ha : RunsIn H a env (.bool ba) ca) (hb : RunsIn H b env (.word wb) cb) :
    RunsIn H (.binop .wordCons a b) env (.word (ba :: wb)) (ca + cb + wb.length + 3) := by
  refine runsIn_mono ?_ (by simpa [evalBinOp, valSize] using runsIn_binop (op := .wordCons) ha hb)
  omega

/-- Typed `RunsIn` combinator for `.wordAppend`. -/
theorem runsIn_wordAppend {H : Oracle} {env : List Val} {a b : WordProg} {wa wb : Word}
    {ca cb : ℕ} (ha : RunsIn H a env (.word wa) ca) (hb : RunsIn H b env (.word wb) cb) :
    RunsIn H (.binop .wordAppend a b) env (.word (wa ++ wb))
      (ca + cb + (wa.length + wb.length + 2)) := by
  simpa [evalBinOp, valSize, Nat.add_assoc] using runsIn_binop (op := .wordAppend) ha hb

/-- Typed `RunsIn` combinator for `.wordGet`. -/
theorem runsIn_wordGet {H : Oracle} {env : List Val} {a b : WordProg} {i : ℕ} {w : Word}
    {ca cb : ℕ} (ha : RunsIn H a env (.nat i) ca) (hb : RunsIn H b env (.word w) cb) :
    RunsIn H (.binop .wordGet a b) env (.bool (w.getD i false)) (ca + cb + 2) := by
  simpa [evalBinOp, valSize] using runsIn_binop (op := .wordGet) ha hb

/-- Typed `RunsIn` combinator for `.wordEq`. -/
theorem runsIn_wordEq {H : Oracle} {env : List Val} {a b : WordProg} {wa wb : Word}
    {ca cb : ℕ} (ha : RunsIn H a env (.word wa) ca) (hb : RunsIn H b env (.word wb) cb) :
    RunsIn H (.binop .wordEq a b) env (.bool (decide (wa = wb))) (ca + cb + 2) := by
  simpa [evalBinOp, valSize] using runsIn_binop (op := .wordEq) ha hb

/-- Typed `RunsIn` combinator for `.mkPair`. -/
theorem runsIn_mkPair {H : Oracle} {env : List Val} {a b : WordProg} {va vb : Val} {ca cb : ℕ}
    (ha : RunsIn H a env va ca) (hb : RunsIn H b env vb cb) :
    RunsIn H (.binop .mkPair a b) env (.pair va vb) (ca + cb + valSize va + valSize vb + 2) := by
  simpa [evalBinOp, valSize_pair, Nat.add_assoc] using runsIn_binop (op := .mkPair) ha hb

/-- Typed `RunsIn` combinator for `.listCons`. -/
theorem runsIn_listCons {H : Oracle} {env : List Val} {a b : WordProg} {va : Val} {xs : List Val}
    {ca cb : ℕ} (ha : RunsIn H a env va ca) (hb : RunsIn H b env (.list xs) cb) :
    RunsIn H (.binop .listCons a b) env (.list (va :: xs))
      (ca + cb + valSize va + valSize (.list xs) + 2) := by
  refine runsIn_mono ?_
    (by simpa [evalBinOp, valSize_list_cons] using runsIn_binop (op := .listCons) ha hb)
  omega

/-- Typed `RunsIn` combinator for `.listAppend`. -/
theorem runsIn_listAppend {H : Oracle} {env : List Val} {a b : WordProg} {xs ys : List Val}
    {ca cb : ℕ} (ha : RunsIn H a env (.list xs) ca) (hb : RunsIn H b env (.list ys) cb) :
    RunsIn H (.binop .listAppend a b) env (.list (xs ++ ys))
      (ca + cb + valSize (.list (xs ++ ys)) + 1) := by
  simpa [evalBinOp] using runsIn_binop (op := .listAppend) ha hb

/-- Typed `RunsIn` combinator for `.listGet`. -/
theorem runsIn_listGet {H : Oracle} {env : List Val} {a b : WordProg} {i : ℕ} {xs : List Val}
    {ca cb : ℕ} (ha : RunsIn H a env (.nat i) ca) (hb : RunsIn H b env (.list xs) cb) :
    RunsIn H (.binop .listGet a b) env (xs.getD i (.nat 0))
      (ca + cb + valSize (xs.getD i (.nat 0)) + 1) := by
  simpa [evalBinOp] using runsIn_binop (op := .listGet) ha hb

/-- Typed `RunsIn` combinator for `.ratMul`. -/
theorem runsIn_ratMul {H : Oracle} {env : List Val} {a b : WordProg} {qa qb : ℚ} {ca cb : ℕ}
    (ha : RunsIn H a env (.rat qa) ca) (hb : RunsIn H b env (.rat qb) cb) :
    RunsIn H (.binop .ratMul a b) env (.rat (qa * qb)) (ca + cb + valSize (.rat (qa * qb)) + 1) := by
  simpa [evalBinOp] using runsIn_binop (op := .ratMul) ha hb

/-- Typed `RunsIn` combinator for `.ratDiv`. -/
theorem runsIn_ratDiv {H : Oracle} {env : List Val} {a b : WordProg} {qa qb : ℚ} {ca cb : ℕ}
    (ha : RunsIn H a env (.rat qa) ca) (hb : RunsIn H b env (.rat qb) cb) :
    RunsIn H (.binop .ratDiv a b) env (.rat (qa / qb)) (ca + cb + valSize (.rat (qa / qb)) + 1) := by
  simpa [evalBinOp] using runsIn_binop (op := .ratDiv) ha hb

/-- Compact cost bound for `callPureProg` using `progCodeSize p` and `hp.valSize_le`. -/
theorem runsIn_callPureProg_le {H : Oracle} {env : List Val} {p fuelExpr argExpr : WordProg}
    {f cf ca : ℕ} {vx out : Val}
    (hf : RunsIn H fuelExpr env (.nat f) cf)
    (ha : RunsIn H argExpr env vx ca)
    (hp : RunsIn (fun _ => false) p [vx] out f) :
    RunsIn H (callPureProg p fuelExpr argExpr) env out
      (progCodeSize p + cf + ca + 3 * f + 6) := by
  rw [progCodeSize_eq]
  refine runsIn_mono ?_ (runsIn_callPureProg hf ha hp)
  have hout : valSize out ≤ f := hp.valSize_le
  have hpair : valSize (.pair (.bool true) out) = valSize out + 2 := by
    rw [valSize_pair, valSize_bool]; omega
  omega

/-- Elementary bit-size bound `valSize (.nat n) ≤ n + 1`. -/
theorem valSize_nat_le (n : ℕ) : valSize (.nat n) ≤ n + 1 := by
  simp only [valSize]; have := log2_le_self n; omega

/-- Simplified `polyFuelProg` cost bound replacing `valSize (.nat c)` with `c + 1` so tactics
never unfold opaque numeric constants inside `valSize`. -/
theorem polyFuelProg_cost_simple {cn n c k A P : ℕ}
    (h1 : 1 ≤ P) (hn : n + 1 ≤ A * P) (hcn : cn ≤ A * P) (hpow : (n + 1) ^ k ≤ A * P) :
    valSize (.nat c) + 1 +
      (k * (cn + valSize (.nat (n + 1)) + 1 + k * (Nat.log 2 (n + 1) + 2) + 4) + 3) +
      valSize (.nat (c * (n + 1) ^ k)) + 1 ≤
    (c * (A + 1) + k * (2 * A + 3 * k * A + 10) + 12) * P := by
  have h0 := polyFuelProg_cost_le (c := c) (k := k) h1 hn hcn hpow
  have hvc : valSize (.nat c) ≤ c + 1 := valSize_nat_le c
  have h1' : valSize (.nat c) + k * (2 * A + 3 * k * A + 10) + c * A + 10 ≤
      c * (A + 1) + k * (2 * A + 3 * k * A + 10) + 12 := by nlinarith
  exact le_trans h0 (Nat.mul_le_mul_right P h1')

/-- Exact bit-size of powers of two: `valSize (.nat (2 ^ k)) = k + 1`. -/
theorem valSize_nat_pow2 (k : ℕ) : valSize (.nat (2 ^ k)) = k + 1 := by
  simp [valSize, Nat.log_pow (by omega : 1 < 2)]

/-- `qBound α C n ≤ n` unconditionally. -/
theorem qBound_le (α : ℚ) (C n : ℕ) : qBound α C n ≤ n := by
  have hgen : ∀ k, (List.range k).foldl
      (fun acc q => if q ^ α.den ≤ C * (n + 1) ^ α.num.toNat then q else acc) 0 ≤ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs <;> omega
  have hgen' : ∀ k, (List.range (k + 1)).foldl
      (fun acc q => if q ^ α.den ≤ C * (n + 1) ^ α.num.toNat then q else acc) 0 ≤ k := by
    intro k; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h0 := hgen k
    split_ifs <;> omega
  exact hgen' n

/-- Exact `foldl` form of `maskOfBits`. -/
theorem maskOfBits_eq_foldl (len : ℕ) (f : ℕ → Bool) :
    (List.range len).foldl (fun acc i => if f i then acc + 2 ^ i else acc) 0 =
      maskOfBits len (fun j => f j.1) := by
  induction len with
  | zero => simp [maskOfBits]
  | succ len ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    simp only [maskOfBits, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> omega

/-- Closed 1-argument `WordProg` computing `triRoot n` from `[.nat n]`. -/
def triRootProg : WordProg :=
  .foldNat (.unop .natSucc (.var 0)) (.constNat 0)
    (.ite (.binop .natLe
        (.binop .natDiv (.binop .natMul (.var 0) (.unop .natSucc (.var 0))) (.constNat 2))
        (.var 2))
      (.var 0) (.var 1))

/-- `triRootProg` is oracle-free. -/
theorem triRootProg_isOracleFree : triRootProg.IsOracleFree := by
  refine ⟨trivial, trivial, ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial, trivial⟩⟩

/-- Quadratic fuel bound for `triRootProg`. -/
theorem runsIn_triRootProg (n : ℕ) :
    RunsIn (fun _ => false) triRootProg [.nat n] (.nat (triRoot n)) (64 * (n + 1) ^ 2) := by
  let acc : ℕ → ℕ := fun k =>
    (List.range k).foldl (fun a s => if s * (s + 1) / 2 ≤ n then s else a) 0
  have hacc_le : ∀ k ≤ n + 1, acc k ≤ n := by
    intro k hk; induction k with
    | zero => simp [acc]
    | succ k ih =>
      simp only [acc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs <;> have := ih (by omega) <;> omega
  have hstep : ∀ s < n + 1,
      RunsIn (fun _ => false)
        (.ite (.binop .natLe
            (.binop .natDiv (.binop .natMul (.var 0) (.unop .natSucc (.var 0))) (.constNat 2))
            (.var 2))
          (.var 0) (.var 1))
        [.nat s, .nat (acc s), .nat n] (.nat (acc (s + 1))) (32 * (n + 1)) := by
    intro s hs
    let env := [Val.nat s, Val.nat (acc s), Val.nat n]
    have hv0 : RunsIn (fun _ => false) (.var 0) env (.nat s) (valSize (.nat s) + 1) :=
      runsIn_var_eq rfl
    have hv1 : RunsIn (fun _ => false) (.var 1) env (.nat (acc s)) (valSize (.nat (acc s)) + 1) :=
      runsIn_var_eq rfl
    have hv2 : RunsIn (fun _ => false) (.var 2) env (.nat n) (valSize (.nat n) + 1) :=
      runsIn_var_eq rfl
    have hle := runsIn_natLe
      (runsIn_natDiv (runsIn_natMul hv0 (runsIn_natSucc hv0)) (runsIn_constNat _ env 2)) hv2
    have hite := runsIn_ite hle (fun _ => hv0) (fun _ => hv1)
    have hacc_eq : (if decide (s * (s + 1) / 2 ≤ n) then Val.nat s else Val.nat (acc s)) =
        Val.nat (acc (s + 1)) := by
      simp only [acc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases h : s * (s + 1) / 2 ≤ n <;> simp [h]
    rw [hacc_eq] at hite
    refine runsIn_mono ?_ hite
    have ha_le := hacc_le s (by omega)
    have hvs_s : valSize (.nat s) ≤ n + 1 := le_trans (valSize_nat_le s) (by omega)
    have hvs_s1 : valSize (.nat (s + 1)) ≤ n + 2 := le_trans (valSize_nat_le (s + 1)) (by omega)
    have hvs_a : valSize (.nat (acc s)) ≤ n + 1 := le_trans (valSize_nat_le _) (by omega)
    have hvs_n : valSize (.nat n) ≤ n + 1 := valSize_nat_le n
    have hvs_2 : valSize (.nat 2) ≤ 3 := valSize_nat_le 2
    have hvs_mul : valSize (.nat (s * (s + 1))) ≤ 2 * n + 4 := by
      simp only [valSize]
      have := log2_mul_le s (s + 1)
      have := log2_le_self s; have := log2_le_self (s + 1); omega
    have hvs_div : valSize (.nat (s * (s + 1) / 2)) ≤ 2 * n + 4 := by
      have : Nat.log 2 (s * (s + 1) / 2) ≤ Nat.log 2 (s * (s + 1)) :=
        Nat.log_mono_right (Nat.div_le_self _ 2)
      simp only [valSize] at hvs_mul ⊢; omega
    omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [.nat n] (.nat n) (valSize (.nat n) + 1) :=
    runsIn_var_eq rfl
  have hcnt := runsIn_natSucc hv0
  have hinit := runsIn_constNat (fun _ => false) [.nat n] 0
  have hfold := runsIn_foldNat_inv (fun k => .nat (acc k)) hcnt hinit hstep
  refine runsIn_mono ?_ hfold
  have hvs_n : valSize (.nat n) ≤ n + 1 := valSize_nat_le n
  have hvs_n1 : valSize (.nat (n + 1)) ≤ n + 2 := valSize_nat_le (n + 1)
  have hvs_0 : valSize (.nat 0) = 1 := by simp [valSize]
  have hsq : (n + 1) * (32 * (n + 1) + 1) ≤ 33 * (n + 1) ^ 2 := by nlinarith
  have hlin : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  nlinarith

/-- Closed 1-argument `WordProg` computing `.pair (.nat (cantorFst n)) (.nat (cantorSnd n))`
from `[.nat n]`. -/
def cantorUnpairProg : WordProg :=
  .letIn (callPureProg triRootProg (polyFuelProg 64 2 (.var 0)) (.var 0))
    (.letIn (.binop .natSub (.var 1)
        (.binop .natDiv (.binop .natMul (.var 0) (.unop .natSucc (.var 0))) (.constNat 2)))
      (.binop .mkPair (.binop .natSub (.var 1) (.var 0)) (.var 0)))

/-- Constant factor for `cantorUnpairProg`. -/
def cantorUnpairConst : ℕ :=
  progCodeSize triRootProg + 4096

/-- `cantorUnpairProg` is oracle-free. -/
theorem cantorUnpairProg_isOracleFree : cantorUnpairProg.IsOracleFree :=
  ⟨callPureProg_isOracleFree triRootProg (polyFuelProg_isOracleFree 64 2 trivial) trivial,
   ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩

/-- Quadratic fuel bound for `cantorUnpairProg`. -/
theorem runsIn_cantorUnpairProg (n : ℕ) :
    RunsIn (fun _ => false) cantorUnpairProg [.nat n]
      (.pair (.nat (cantorFst n)) (.nat (cantorSnd n)))
      (cantorUnpairConst * (n + 1) ^ 2) := by
  set s := triRoot n
  set b := cantorSnd n
  set a := cantorFst n
  have hspec := cantor_spec 0 0 n
  have hs_le : s ≤ n := by
    rcases eq_or_ne s 0 with h0 | hne
    · omega
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hne
      have h2s : 2 * s ≤ s * (s + 1) := by nlinarith
      have hdiv : s ≤ s * (s + 1) / 2 := by omega
      exact le_trans hdiv hspec.1
  have hv0 : RunsIn (fun _ => false) (.var 0) [.nat n] (.nat n) (valSize (.nat n) + 1) :=
    runsIn_var_eq rfl
  have hpf := runsIn_polyFuelProg hv0 64 2
  have htri := runsIn_callPureProg_le hpf hv0 (runsIn_triRootProg n)
  let env1 := [Val.nat s, Val.nat n]
  have h1v0 : RunsIn (fun _ => false) (.var 0) env1 (.nat s) (valSize (.nat s) + 1) :=
    runsIn_var_eq rfl
  have h1v1 : RunsIn (fun _ => false) (.var 1) env1 (.nat n) (valSize (.nat n) + 1) :=
    runsIn_var_eq rfl
  have hsub := runsIn_natSub h1v1
    (runsIn_natDiv (runsIn_natMul h1v0 (runsIn_natSucc h1v0)) (runsIn_constNat _ env1 2))
  change RunsIn (fun _ => false) _ env1 (.nat b) _ at hsub
  let env2 := [Val.nat b, Val.nat s, Val.nat n]
  have h2v0 : RunsIn (fun _ => false) (.var 0) env2 (.nat b) (valSize (.nat b) + 1) :=
    runsIn_var_eq rfl
  have h2v1 : RunsIn (fun _ => false) (.var 1) env2 (.nat s) (valSize (.nat s) + 1) :=
    runsIn_var_eq rfl
  have hfst := runsIn_natSub h2v1 h2v0
  change RunsIn (fun _ => false) _ env2 (.nat a) _ at hfst
  have hpair := runsIn_mkPair hfst h2v0
  have hfull := runsIn_letIn htri (runsIn_letIn hsub hpair)
  refine runsIn_mono ?_ hfull
  set P := (n + 1) ^ 2
  have h1P : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hn1P : n + 1 ≤ P := by dsimp only [P]; nlinarith
  have hvsn : valSize (.nat n) ≤ n + 1 := valSize_nat_le n
  have hvss : valSize (.nat s) ≤ n + 1 := le_trans (valSize_nat_le s) (by omega)
  have hvss1 : valSize (.nat (s + 1)) ≤ n + 2 := le_trans (valSize_nat_le (s + 1)) (by omega)
  have hvsb : valSize (.nat b) ≤ n + 1 := le_trans (valSize_nat_le b) (by have := hspec.2.2.2.1; omega)
  have hvsa : valSize (.nat a) ≤ n + 1 := le_trans (valSize_nat_le a) (by have := hspec.2.2.1; omega)
  have hvs2 : valSize (.nat 2) ≤ 3 := valSize_nat_le 2
  have hvsmul : valSize (.nat (s * (s + 1))) ≤ 2 * n + 4 := by
    simp only [valSize]
    have := log2_mul_le s (s + 1); have := log2_le_self s; have := log2_le_self (s + 1); omega
  have hvsdiv : valSize (.nat (s * (s + 1) / 2)) ≤ 2 * n + 4 := by
    have : Nat.log 2 (s * (s + 1) / 2) ≤ Nat.log 2 (s * (s + 1)) :=
      Nat.log_mono_right (Nat.div_le_self _ 2)
    simp only [valSize] at hvsmul ⊢; omega
  have hsub_eq : n - s * (s + 1) / 2 = b := rfl
  have ha_eq : s - b = a := rfl
  rw [hsub_eq, ha_eq]
  have hpf_le := polyFuelProg_cost_simple (cn := valSize (.nat n) + 1) (n := n) (c := 64) (k := 2)
    (A := 2) (P := P) h1P (by omega) (by omega) (by dsimp only [P]; omega)
  have hpe : progCodeSize triRootProg ≤ progCodeSize triRootProg * P := Nat.le_mul_of_pos_right _ h1P
  have hcu : cantorUnpairConst * P = progCodeSize triRootProg * P + 4096 * P := by
    dsimp only [cantorUnpairConst]; ring
  clear hv0 hpf htri h1v0 h1v1 hsub h2v0 h2v1 hfst hpair hfull hspec
  linarith [hpf_le, hpe, hcu, hvsn, hvss, hvss1, hvsb, hvsa, hvs2, hvsmul, hvsdiv, h1P, hn1P]

/-- Nested `Val.pair` representation of `decodeRed7 e`. -/
def decodeRed7Val (e : ℕ) : Val :=
  let (code_q, code_e, C, cq, kq, ce, ke) := decodeRed7 e
  .pair (.nat code_q) (.pair (.nat code_e) (.pair (.nat C) (.pair (.nat cq)
    (.pair (.nat kq) (.pair (.nat ce) (.nat ke))))))

/-- Closed 1-argument `WordProg` computing `decodeRed7Val e` from `[.nat e]`. -/
def decodeRed7Prog : WordProg :=
  let callU (arg : WordProg) : WordProg :=
    callPureProg cantorUnpairProg (polyFuelProg cantorUnpairConst 2 arg) arg
  .letIn (callU (.var 0))
    (.letIn (callU (.unop .snd (.var 0)))
      (.letIn (callU (.unop .snd (.var 0)))
        (.letIn (callU (.unop .snd (.var 0)))
          (.letIn (callU (.unop .snd (.var 0)))
            (.letIn (callU (.unop .snd (.var 0)))
              (.binop .mkPair (.unop .fst (.var 5))
                (.binop .mkPair (.unop .fst (.var 4))
                  (.binop .mkPair (.unop .fst (.var 3))
                    (.binop .mkPair (.unop .fst (.var 2))
                      (.binop .mkPair (.unop .fst (.var 1))
                        (.var 0)))))))))))

/-- Constant factor for `decodeRed7Prog`. -/
def decodeRed7Const : ℕ :=
  6 * progCodeSize cantorUnpairProg + 96 * cantorUnpairConst + 4096

/-- `decodeRed7Prog` is oracle-free. -/
theorem decodeRed7Prog_isOracleFree : decodeRed7Prog.IsOracleFree := by
  have hc : ∀ a : WordProg, a.IsOracleFree →
      (callPureProg cantorUnpairProg (polyFuelProg cantorUnpairConst 2 a) a).IsOracleFree :=
    fun _ ha => callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ ha) ha
  refine ⟨hc _ trivial, hc _ trivial, hc _ trivial, hc _ trivial, hc _ trivial, hc _ trivial,
    ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩

/-- Quadratic fuel bound for `decodeRed7Prog`. -/
theorem runsIn_decodeRed7Prog (e : ℕ) :
    RunsIn (fun _ => false) decodeRed7Prog [.nat e] (decodeRed7Val e)
      (decodeRed7Const * (e + 1) ^ 2) := by
  set e1 := cantorSnd e; set e2 := cantorSnd e1; set e3 := cantorSnd e2
  set e4 := cantorSnd e3; set e5 := cantorSnd e4
  set p0 : Val := .pair (.nat (cantorFst e)) (.nat e1)
  set p1 : Val := .pair (.nat (cantorFst e1)) (.nat e2)
  set p2 : Val := .pair (.nat (cantorFst e2)) (.nat e3)
  set p3 : Val := .pair (.nat (cantorFst e3)) (.nat e4)
  set p4 : Val := .pair (.nat (cantorFst e4)) (.nat e5)
  set p5 : Val := .pair (.nat (cantorFst e5)) (.nat (cantorSnd e5))
  have hc := cantor_spec 0 0
  have he1 : e1 ≤ e := (hc e).2.2.2.1
  have he2 : e2 ≤ e := le_trans (hc e1).2.2.2.1 he1
  have he3 : e3 ≤ e := le_trans (hc e2).2.2.2.1 he2
  have he4 : e4 ≤ e := le_trans (hc e3).2.2.2.1 he3
  have he5 : e5 ≤ e := le_trans (hc e4).2.2.2.1 he4
  have hfe : ∀ x ≤ e, cantorFst x ≤ e ∧ cantorSnd x ≤ e := fun x hx =>
    ⟨le_trans (hc x).2.2.1 hx, le_trans (hc x).2.2.2.1 hx⟩
  set P := (e + 1) ^ 2
  have h1P : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have he1P : e + 1 ≤ P := by dsimp only [P]; nlinarith
  have hvsp : ∀ x ≤ e, valSize (.pair (.nat (cantorFst x)) (.nat (cantorSnd x))) ≤ 2 * e + 3 := by
    intro x hx; rw [valSize_pair]
    have h1 := valSize_nat_le (cantorFst x); have h2 := valSize_nat_le (cantorSnd x)
    have := hfe x hx; omega
  have hstepU : ∀ (env : List Val) (x : ℕ) (arg : WordProg) (ca : ℕ),
      x ≤ e → ca ≤ 8 * P → RunsIn (fun _ => false) arg env (.nat x) ca →
      RunsIn (fun _ => false)
        (callPureProg cantorUnpairProg (polyFuelProg cantorUnpairConst 2 arg) arg) env
        (.pair (.nat (cantorFst x)) (.nat (cantorSnd x)))
        ((progCodeSize cantorUnpairProg + 14 * cantorUnpairConst + 512) * P) := by
    intro env x arg ca hx hca harg
    have hpf := runsIn_polyFuelProg harg cantorUnpairConst 2
    have hcall := runsIn_callPureProg_le hpf harg (runsIn_cantorUnpairProg x)
    refine runsIn_mono ?_ hcall
    have hpow : (x + 1) ^ 2 ≤ P := Nat.pow_le_pow_left (by omega) 2
    have hpf_le := polyFuelProg_cost_simple (cn := ca) (n := x) (c := cantorUnpairConst) (k := 2)
      (A := 8) (P := P) h1P (by omega) hca (by omega)
    have hmul : cantorUnpairConst * (x + 1) ^ 2 ≤ cantorUnpairConst * P :=
      Nat.mul_le_mul_left _ hpow
    have hpe : progCodeSize cantorUnpairProg ≤ progCodeSize cantorUnpairProg * P :=
      Nat.le_mul_of_pos_right _ h1P
    have hpf_exp : (cantorUnpairConst * (8 + 1) + 2 * (2 * 8 + 3 * 2 * 8 + 10) + 12) * P =
        9 * (cantorUnpairConst * P) + 160 * P := by ring
    have hrhs_exp : (progCodeSize cantorUnpairProg + 14 * cantorUnpairConst + 512) * P =
        progCodeSize cantorUnpairProg * P + 14 * (cantorUnpairConst * P) + 512 * P := by ring
    clear hpf hcall harg
    linarith [hpf_le, hpf_exp, hrhs_exp, hmul, hpe, hca, h1P]
  have hc0 := hstepU [.nat e] e (.var 0) (valSize (.nat e) + 1) (le_refl e)
    (by have := valSize_nat_le e; omega) (runsIn_var_eq rfl)
  have hsnd_call : ∀ (env : List Val) (a b : ℕ), a ≤ e → b ≤ e →
      env.getD 0 (.nat 0) = .pair (.nat a) (.nat b) →
      RunsIn (fun _ => false) (.unop .snd (.var 0)) env (.nat b) (8 * P) := by
    intro env a b ha hb hget
    refine runsIn_mono ?_ (runsIn_snd (runsIn_var_eq hget))
    rw [valSize_pair]
    have := valSize_nat_le a; have := valSize_nat_le b; omega
  have hc1 := hstepU [p0, .nat e] e1 (.unop .snd (.var 0)) (8 * P) he1 (le_refl _)
    (hsnd_call _ _ _ (hfe e (le_refl e)).1 he1 rfl)
  have hc2 := hstepU [p1, p0, .nat e] e2 (.unop .snd (.var 0)) (8 * P) he2 (le_refl _)
    (hsnd_call _ _ _ (hfe e1 he1).1 he2 rfl)
  have hc3 := hstepU [p2, p1, p0, .nat e] e3 (.unop .snd (.var 0)) (8 * P) he3 (le_refl _)
    (hsnd_call _ _ _ (hfe e2 he2).1 he3 rfl)
  have hc4 := hstepU [p3, p2, p1, p0, .nat e] e4 (.unop .snd (.var 0)) (8 * P) he4 (le_refl _)
    (hsnd_call _ _ _ (hfe e3 he3).1 he4 rfl)
  have hc5 := hstepU [p4, p3, p2, p1, p0, .nat e] e5 (.unop .snd (.var 0)) (8 * P) he5 (le_refl _)
    (hsnd_call _ _ _ (hfe e4 he4).1 he5 rfl)
  let env6 := [p5, p4, p3, p2, p1, p0, .nat e]
  have hfst_i : ∀ (i a b : ℕ), a ≤ e → b ≤ e → env6.getD i (.nat 0) = .pair (.nat a) (.nat b) →
      RunsIn (fun _ => false) (.unop .fst (.var i)) env6 (.nat a) (8 * P) := by
    intro i a b ha hb hget
    refine runsIn_mono ?_ (runsIn_fst (runsIn_var_eq hget))
    rw [valSize_pair]; have := valSize_nat_le a; have := valSize_nat_le b; omega
  have hf0 := hfst_i 5 _ _ (hfe e (le_refl e)).1 he1 rfl
  have hf1 := hfst_i 4 _ _ (hfe e1 he1).1 he2 rfl
  have hf2 := hfst_i 3 _ _ (hfe e2 he2).1 he3 rfl
  have hf3 := hfst_i 2 _ _ (hfe e3 he3).1 he4 rfl
  have hf4 := hfst_i 1 _ _ (hfe e4 he4).1 he5 rfl
  have hv5 : RunsIn (fun _ => false) (.var 0) env6 p5 (valSize p5 + 1) := runsIn_var_eq rfl
  have hp4 := runsIn_mkPair hf4 hv5
  have hp3 := runsIn_mkPair hf3 hp4
  have hp2 := runsIn_mkPair hf2 hp3
  have hp1 := runsIn_mkPair hf1 hp2
  have hp0 := runsIn_mkPair hf0 hp1
  have hbody := runsIn_letIn hc0 (runsIn_letIn hc1 (runsIn_letIn hc2
    (runsIn_letIn hc3 (runsIn_letIn hc4 (runsIn_letIn hc5 hp0)))))
  have hval : Val.pair (.nat (cantorFst e)) (.pair (.nat (cantorFst e1))
      (.pair (.nat (cantorFst e2)) (.pair (.nat (cantorFst e3))
        (.pair (.nat (cantorFst e4)) p5)))) = decodeRed7Val e := rfl
  rw [hval] at hbody
  refine runsIn_mono ?_ hbody
  have hvs_all : valSize p5 ≤ 2 * e + 3 := hvsp e5 he5
  have hvs_nat : ∀ x ≤ e, valSize (.nat x) ≤ e + 1 := fun x hx => le_trans (valSize_nat_le x) (by omega)
  have hvs_t4 : valSize (.pair (.nat (cantorFst e4)) p5) ≤ 3 * e + 5 := by
    rw [valSize_pair]; have := hvs_nat _ (hfe e4 he4).1; omega
  have hvs_t3 : valSize (.pair (.nat (cantorFst e3)) (.pair (.nat (cantorFst e4)) p5)) ≤ 4 * e + 7 := by
    rw [valSize_pair]; have := hvs_nat _ (hfe e3 he3).1; omega
  have hvs_t2 : valSize (.pair (.nat (cantorFst e2))
      (.pair (.nat (cantorFst e3)) (.pair (.nat (cantorFst e4)) p5))) ≤ 5 * e + 9 := by
    rw [valSize_pair]; have := hvs_nat _ (hfe e2 he2).1; omega
  have hvs_t1 : valSize (.pair (.nat (cantorFst e1)) (.pair (.nat (cantorFst e2))
      (.pair (.nat (cantorFst e3)) (.pair (.nat (cantorFst e4)) p5)))) ≤ 6 * e + 11 := by
    rw [valSize_pair]; have := hvs_nat _ (hfe e1 he1).1; omega
  have hvn0 := hvs_nat _ (hfe e (le_refl e)).1
  have hvn1 := hvs_nat _ (hfe e1 he1).1
  have hvn2 := hvs_nat _ (hfe e2 he2).1
  have hvn3 := hvs_nat _ (hfe e3 he3).1
  have hvn4 := hvs_nat _ (hfe e4 he4).1
  have hdc : decodeRed7Const * P =
      6 * (progCodeSize cantorUnpairProg * P) + 96 * (cantorUnpairConst * P) + 4096 * P := by
    dsimp only [decodeRed7Const]; ring
  have hstep_exp : (progCodeSize cantorUnpairProg + 14 * cantorUnpairConst + 512) * P =
      progCodeSize cantorUnpairProg * P + 14 * (cantorUnpairConst * P) + 512 * P := by ring
  rw [hdc, hstep_exp]
  clear hc0 hc1 hc2 hc3 hc4 hc5 hf0 hf1 hf2 hf3 hf4 hv5 hp0 hp1 hp2 hp3 hp4 hbody hstepU hsnd_call
    hfst_i hvsp hfe hc hdc hstep_exp
  omega

/-- Closed 1-argument `WordProg` computing `cappedPow base exp cap` from
`[.pair (.pair (.nat base) (.nat exp)) (.nat cap)]`. -/
def cappedPowProg : WordProg :=
  .foldNat (.unop .snd (.unop .fst (.var 0)))
    (.ite (.binop .natLt (.unop .snd (.var 0)) (.constNat 1))
      (.unop .natSucc (.unop .snd (.var 0))) (.constNat 1))
    (.letIn (.binop .natMul (.var 1) (.unop .fst (.unop .fst (.var 2))))
      (.ite (.binop .natLt (.unop .snd (.var 3)) (.var 0))
        (.unop .natSucc (.unop .snd (.var 3))) (.var 0)))

/-- `cappedPowProg` is oracle-free. -/
theorem cappedPowProg_isOracleFree : cappedPowProg.IsOracleFree :=
  ⟨trivial, ⟨⟨trivial, trivial⟩, trivial, trivial⟩,
   ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩⟩

/-- Logarithmic-in-cap fuel bound for `cappedPowProg`. -/
theorem runsIn_cappedPowProg (base exp cap : ℕ) :
    RunsIn (fun _ => false) cappedPowProg
      [.pair (.pair (.nat base) (.nat exp)) (.nat cap)]
      (.nat (cappedPow base exp cap))
      (64 * (exp + 1) * (Nat.log 2 base + Nat.log 2 exp + Nat.log 2 cap + 16)) := by
  set inp : Val := .pair (.pair (.nat base) (.nat exp)) (.nat cap)
  set S := Nat.log 2 base + Nat.log 2 exp + Nat.log 2 cap + 16
  have hvs_b : valSize (.nat base) + 4 ≤ S := by simp [valSize, S]; omega
  have hvs_e : valSize (.nat exp) + 4 ≤ S := by simp [valSize, S]; omega
  have hvs_c : valSize (.nat cap) + 4 ≤ S := by simp [valSize, S]; omega
  have hvs_c1 : valSize (.nat (cap + 1)) + 4 ≤ S := by
    have := log2_add_le cap 1; simp [valSize, S, Nat.log_one_right] at *; omega
  have hvs_be : valSize (.pair (.nat base) (.nat exp)) + 4 ≤ 2 * S := by rw [valSize_pair]; omega
  have hvs_inp : valSize inp ≤ 3 * S := by dsimp only [inp]; rw [valSize_pair]; omega
  let acc : ℕ → ℕ := fun k =>
    (List.range k).foldl (fun a _ => let nx := a * base; if cap < nx then cap + 1 else nx)
      (if cap < 1 then cap + 1 else 1)
  have hacc_le : ∀ k, acc k ≤ cap + 1 := by
    intro k; induction k with
    | zero => dsimp only [acc]; simp only [List.range_zero, List.foldl_nil]; split_ifs <;> omega
    | succ k ih =>
      simp only [acc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs <;> omega
  have hstep : ∀ i < exp,
      RunsIn (fun _ => false)
        (.letIn (.binop .natMul (.var 1) (.unop .fst (.unop .fst (.var 2))))
          (.ite (.binop .natLt (.unop .snd (.var 3)) (.var 0))
            (.unop .natSucc (.unop .snd (.var 3))) (.var 0)))
        [.nat i, .nat (acc i), inp] (.nat (acc (i + 1))) (40 * S) := by
    intro i hi
    let env1 := [Val.nat i, Val.nat (acc i), inp]
    have hv1 : RunsIn (fun _ => false) (.var 1) env1 (.nat (acc i)) (valSize (.nat (acc i)) + 1) :=
      runsIn_var_eq rfl
    have hv2 : RunsIn (fun _ => false) (.var 2) env1 inp (valSize inp + 1) := runsIn_var_eq rfl
    have hmul := runsIn_natMul hv1 (runsIn_fst (runsIn_fst hv2))
    set nx := acc i * base
    let env2 := [Val.nat nx, Val.nat i, Val.nat (acc i), inp]
    have h2v0 : RunsIn (fun _ => false) (.var 0) env2 (.nat nx) (valSize (.nat nx) + 1) :=
      runsIn_var_eq rfl
    have h2v3 : RunsIn (fun _ => false) (.var 3) env2 inp (valSize inp + 1) := runsIn_var_eq rfl
    have hcap := runsIn_snd h2v3
    have hite := runsIn_ite (runsIn_natLt hcap h2v0) (fun _ => runsIn_natSucc hcap) (fun _ => h2v0)
    have hlet := runsIn_letIn hmul hite
    have hacc_eq : (if decide (cap < nx) then Val.nat (cap + 1) else Val.nat nx) =
        Val.nat (acc (i + 1)) := by
      have hfold : acc (i + 1) = if cap < nx then cap + 1 else nx := by
        dsimp only [acc, nx]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold]
      by_cases h : cap < nx <;> simp [h]
    rw [hacc_eq] at hlet
    refine runsIn_mono ?_ hlet
    have hva : valSize (.nat (acc i)) ≤ S := by
      have h1 : Nat.log 2 (acc i) ≤ Nat.log 2 (cap + 1) := Nat.log_mono_right (hacc_le i)
      simp only [valSize] at hvs_c1 ⊢; omega
    have hvnx : valSize (.nat nx) ≤ 2 * S := by
      have h1 := log2_mul_le (acc i) base
      dsimp only [nx]; simp only [valSize] at hva hvs_b ⊢; omega
    omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hcnt := runsIn_snd (runsIn_fst hv0)
  have hcap0 := runsIn_snd hv0
  have hinit := runsIn_ite (runsIn_natLt hcap0 (runsIn_constNat _ [inp] 1))
    (fun _ => runsIn_natSucc hcap0)
    (fun _ => runsIn_constNat _ [inp] 1)
  have hinit_eq : (if decide (cap < 1) then Val.nat (cap + 1) else Val.nat 1) = .nat (acc 0) := by
    simp only [acc, List.range_zero, List.foldl_nil]
    by_cases h : cap < 1 <;> simp [h]
  rw [hinit_eq] at hinit
  have hfold := runsIn_foldNat_inv (fun k => .nat (acc k)) hcnt hinit hstep
  refine runsIn_mono ?_ hfold
  have hvs1 : valSize (.nat 1) = 1 := by simp [valSize]
  have h1S : 1 ≤ S := by dsimp only [S]; omega
  have hmax_init : max (valSize inp + 1 + valSize (.nat cap) + 1 + valSize (.nat (cap + 1)) + 1)
      (valSize (.nat 1) + 1) ≤ 5 * S := by omega
  have hmul_le : exp * (40 * S + 1) ≤ 41 * (exp + 1) * S := by nlinarith
  have h23 : 23 * S ≤ 23 * (exp + 1) * S := by nlinarith
  clear hv0 hcnt hcap0 hinit hfold hstep hacc_le
  linarith [hvs_b, hvs_e, hvs_c, hvs_c1, hvs_be, hvs_inp, hvs1, h1S, hmax_init, hmul_le, h23]

/-- Closed 1-argument `WordProg` computing `qBound α C n` from `[.pair (.nat C) (.nat n)]`. -/
def qBoundProg (α : ℚ) : WordProg :=
  .letIn (.binop .natMul (.unop .fst (.var 0))
      (powProg (.unop .natSucc (.unop .snd (.var 0))) α.num.toNat))
    (.foldNat (.unop .natSucc (.unop .snd (.var 1))) (.constNat 0)
      (.ite (.binop .natLe (powProg (.var 0) α.den) (.var 2)) (.var 0) (.var 1)))

/-- Constant factor for `qBoundProg α`. -/
def qBoundConst (α : ℚ) : ℕ :=
  (α.den + α.num.toNat + 4) ^ 2 * 64

/-- `qBoundProg α` is oracle-free. -/
theorem qBoundProg_isOracleFree (α : ℚ) : (qBoundProg α).IsOracleFree :=
  ⟨⟨trivial, powProg_isOracleFree (base := .unop .natSucc (.unop .snd (.var 0))) trivial _⟩,
   ⟨trivial, trivial, ⟨⟨powProg_isOracleFree (base := .var 0) trivial _, trivial⟩, trivial, trivial⟩⟩⟩

/-- Fuel bound for `qBoundProg α`. -/
theorem runsIn_qBoundProg (α : ℚ) (C n : ℕ) :
    RunsIn (fun _ => false) (qBoundProg α) [.pair (.nat C) (.nat n)] (.nat (qBound α C n))
      (qBoundConst α * (n + 1) * (Nat.log 2 C + n + 16)) := by
  set d := α.den
  set p := α.num.toNat
  set rhs := C * (n + 1) ^ p
  set S := Nat.log 2 C + n + 16
  set inp : Val := .pair (.nat C) (.nat n)
  have hvs_C : valSize (.nat C) + 4 ≤ S := by simp [valSize, S]; omega
  have hvs_n : valSize (.nat n) + 4 ≤ S := by have := valSize_nat_le n; omega
  have hvs_n1 : valSize (.nat (n + 1)) + 4 ≤ S := by have := valSize_nat_le (n + 1); omega
  have hvs_inp : valSize inp ≤ 2 * S := by dsimp only [inp]; rw [valSize_pair]; omega
  have hvs_rhs : valSize (.nat rhs) ≤ (p + 2) * S := by
    simp only [valSize, rhs]
    have h1 := log2_mul_le C ((n + 1) ^ p)
    have h2 := valSize_nat_pow_le (n + 1) p
    have h3 := log2_le_self (n + 1)
    simp only [valSize] at h2
    have h4 : p * (Nat.log 2 (n + 1) + 2) ≤ p * S := Nat.mul_le_mul_left p (by omega)
    have h5 : (p + 2) * S = p * S + 2 * S := by ring
    omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hrhs := runsIn_natMul (runsIn_fst hv0) (runsIn_powProg (runsIn_natSucc (runsIn_snd hv0)) p)
  let acc : ℕ → ℕ := fun k =>
    (List.range k).foldl (fun a q => if q ^ d ≤ rhs then q else a) 0
  have hacc_le : ∀ k ≤ n + 1, acc k ≤ n := by
    intro k hk; induction k with
    | zero => simp [acc]
    | succ k ih =>
      simp only [acc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs <;> have := ih (by omega) <;> omega
  have hstep : ∀ q < n + 1,
      RunsIn (fun _ => false)
        (.ite (.binop .natLe (powProg (.var 0) d) (.var 2)) (.var 0) (.var 1))
        [.nat q, .nat (acc q), .nat rhs, inp] (.nat (acc (q + 1)))
        ((d + p + 4) ^ 2 * 16 * S) := by
    intro q hq
    let env := [Val.nat q, Val.nat (acc q), Val.nat rhs, inp]
    have hqv : RunsIn (fun _ => false) (.var 0) env (.nat q) (valSize (.nat q) + 1) :=
      runsIn_var_eq rfl
    have hav : RunsIn (fun _ => false) (.var 1) env (.nat (acc q)) (valSize (.nat (acc q)) + 1) :=
      runsIn_var_eq rfl
    have hrv : RunsIn (fun _ => false) (.var 2) env (.nat rhs) (valSize (.nat rhs) + 1) :=
      runsIn_var_eq rfl
    have hite := runsIn_ite (runsIn_natLe (runsIn_powProg hqv d) hrv) (fun _ => hqv) (fun _ => hav)
    have hacc_eq : (if decide (q ^ d ≤ rhs) then Val.nat q else Val.nat (acc q)) =
        Val.nat (acc (q + 1)) := by
      simp only [acc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases h : q ^ d ≤ rhs <;> simp [h]
    rw [hacc_eq] at hite
    refine runsIn_mono ?_ hite
    have hvs_q : valSize (.nat q) ≤ S := le_trans (valSize_nat_le q) (by omega)
    have hvs_a : valSize (.nat (acc q)) ≤ S := le_trans (valSize_nat_le _) (by have := hacc_le q (by omega); omega)
    have hlogq : Nat.log 2 q ≤ S := le_trans (log2_le_self q) (by omega)
    have h1S : 1 ≤ S := by dsimp only [S]; omega
    have hqd_le : d * (valSize (.nat q) + 1 + d * (Nat.log 2 q + 2) + 4) + 3 ≤
        (d + 2) ^ 2 * 4 * S := by
      have h1 : d * (Nat.log 2 q + 2) ≤ d * (2 * S) := Nat.mul_le_mul_left d (by omega)
      have h2 : valSize (.nat q) + 1 + d * (Nat.log 2 q + 2) + 4 ≤ (2 * d + 6) * S := by
        have : (2 * d + 6) * S = 2 * d * S + 6 * S := by ring
        have : d * (2 * S) = 2 * d * S := by ring
        omega
      have h3 : d * (valSize (.nat q) + 1 + d * (Nat.log 2 q + 2) + 4) ≤ d * ((2 * d + 6) * S) :=
        Nat.mul_le_mul_left d h2
      have h4 : d * (2 * d + 6) + 3 ≤ (d + 2) ^ 2 * 4 := by nlinarith
      have h5 : (d * (2 * d + 6) + 3) * S ≤ (d + 2) ^ 2 * 4 * S := Nat.mul_le_mul_right S h4
      have h6 : d * ((2 * d + 6) * S) + 3 * S = (d * (2 * d + 6) + 3) * S := by ring
      omega
    have hdp : ((d + 2) ^ 2 * 4 + (p + 2) + 8) * S ≤ (d + p + 4) ^ 2 * 16 * S :=
      Nat.mul_le_mul_right S (by nlinarith)
    have hdp_exp : ((d + 2) ^ 2 * 4 + (p + 2) + 8) * S =
        (d + 2) ^ 2 * 4 * S + (p + 2) * S + 8 * S := by ring
    omega
  let env1 := [Val.nat rhs, inp]
  have h1v1 : RunsIn (fun _ => false) (.var 1) env1 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hcnt := runsIn_natSucc (runsIn_snd h1v1)
  have hinit := runsIn_constNat (fun _ => false) env1 0
  have hfold := runsIn_foldNat_inv (fun k => .nat (acc k)) hcnt hinit hstep
  have hfull := runsIn_letIn hrhs hfold
  refine runsIn_mono ?_ hfull
  have hvs0 : valSize (.nat 0) = 1 := by simp [valSize]
  have h1S : 1 ≤ S := by dsimp only [S]; omega
  have hlogn1 : Nat.log 2 (n + 1) ≤ S := le_trans (log2_le_self (n + 1)) (by omega)
  have hpp_le : p * (valSize inp + 1 + valSize (.nat n) + 1 + valSize (.nat (n + 1)) + 1 +
      p * (Nat.log 2 (n + 1) + 2) + 4) + 3 ≤ (p + 2) ^ 2 * 8 * S := by
    have h1 : p * (Nat.log 2 (n + 1) + 2) ≤ p * (2 * S) := Nat.mul_le_mul_left p (by omega)
    have h2 : valSize inp + 1 + valSize (.nat n) + 1 + valSize (.nat (n + 1)) + 1 +
        p * (Nat.log 2 (n + 1) + 2) + 4 ≤ (2 * p + 12) * S := by
      have : (2 * p + 12) * S = 2 * p * S + 12 * S := by ring
      have : p * (2 * S) = 2 * p * S := by ring
      omega
    have h3 : p * (valSize inp + 1 + valSize (.nat n) + 1 + valSize (.nat (n + 1)) + 1 +
        p * (Nat.log 2 (n + 1) + 2) + 4) ≤ p * ((2 * p + 12) * S) := Nat.mul_le_mul_left p h2
    have h4 : p * (2 * p + 12) + 3 ≤ (p + 2) ^ 2 * 8 := by nlinarith
    have h5 : (p * (2 * p + 12) + 3) * S ≤ (p + 2) ^ 2 * 8 * S := Nat.mul_le_mul_right S h4
    have h6 : p * ((2 * p + 12) * S) + 3 * S = (p * (2 * p + 12) + 3) * S := by ring
    omega
  have hmul_step : (n + 1) * ((d + p + 4) ^ 2 * 16 * S + 1) ≤ (d + p + 4) ^ 2 * 17 * (n + 1) * S := by
    have h1 : (d + p + 4) ^ 2 * 16 * S + 1 ≤ (d + p + 4) ^ 2 * 17 * S := by
      have : 1 ≤ (d + p + 4) ^ 2 * S := Nat.mul_pos (by positivity) h1S
      have : (d + p + 4) ^ 2 * 17 * S = (d + p + 4) ^ 2 * 16 * S + (d + p + 4) ^ 2 * S := by ring
      omega
    calc (n + 1) * ((d + p + 4) ^ 2 * 16 * S + 1)
        ≤ (n + 1) * ((d + p + 4) ^ 2 * 17 * S) := Nat.mul_le_mul_left _ h1
      _ = (d + p + 4) ^ 2 * 17 * (n + 1) * S := by ring
  have hdp_big : ((p + 2) ^ 2 * 8 + (p + 2) + 16) * S ≤ (d + p + 4) ^ 2 * 16 * S := by
    refine Nat.mul_le_mul_right S ?_
    have hsq : (p + 2) ^ 2 ≤ (d + p + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hlin : p + 2 ≤ (d + p + 4) ^ 2 := by nlinarith
    have h16 : 16 ≤ (d + p + 4) ^ 2 :=
      le_trans (by norm_num : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_left (by omega) 2)
    omega
  have hdp_exp : ((p + 2) ^ 2 * 8 + (p + 2) + 16) * S =
      (p + 2) ^ 2 * 8 * S + (p + 2) * S + 16 * S := by ring
  have hdp_n1 : (d + p + 4) ^ 2 * 16 * S ≤ (d + p + 4) ^ 2 * 16 * (n + 1) * S := by
    calc (d + p + 4) ^ 2 * 16 * S = (d + p + 4) ^ 2 * 16 * 1 * S := by ring
      _ ≤ (d + p + 4) ^ 2 * 16 * (n + 1) * S :=
          Nat.mul_le_mul_right S (Nat.mul_le_mul_left _ (by omega))
  have hqb_exp : qBoundConst α * (n + 1) * S =
      (d + p + 4) ^ 2 * 17 * (n + 1) * S + (d + p + 4) ^ 2 * 16 * (n + 1) * S +
      (d + p + 4) ^ 2 * 31 * (n + 1) * S := by
    dsimp only [qBoundConst, d, p]; ring
  clear hv0 hrhs hstep h1v1 hcnt hinit hfold hfull
  linarith [hvs_C, hvs_n, hvs_n1, hvs_inp, hvs_rhs, hvs0, h1S, hpp_le, hmul_step, hdp_big,
    hdp_exp, hdp_n1, hqb_exp]

/-- Closed 1-argument `WordProg` computing `bvm99Guard α e n` from `[.pair (.nat e) (.nat n)]`. -/
def bvm99GuardProg (α : ℚ) : WordProg :=
  .letIn (.unop .natPow2 (.unop .snd (.var 0)))
    (.ite (.binop .natLe (.unop .fst (.var 1)) (.var 0))
      (.letIn (callPureProg decodeRed7Prog
          (polyFuelProg decodeRed7Const 2 (.unop .fst (.var 1))) (.unop .fst (.var 1)))
        -- env: [dec7, cap, (e, n)]
        (.letIn (.unop .fst (.unop .snd (.unop .snd (.var 0))))
          -- env: [C, dec7, cap, (e, n)]
          (.letIn (callPureProg (qBoundProg α)
              (polyFuelProg (20 * qBoundConst α) 2 (.unop .snd (.var 3)))
              (.binop .mkPair (.var 0) (.unop .snd (.var 3))))
            -- env: [q, C, dec7, cap, (e, n)]
            (.letIn (callPureProg cappedPowProg
                (polyFuelProg 1280 2 (.var 3))
                (.binop .mkPair
                  (.binop .mkPair (.unop .natSucc (.unop .snd (.var 4)))
                    (.unop .fst (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.var 2)))))))
                  (.var 3)))
              -- env: [cp1, q, C, dec7, cap, (e, n)]
              (.letIn (callPureProg cappedPowProg
                  (polyFuelProg 1280 2 (.var 4))
                  (.binop .mkPair
                    (.binop .mkPair
                      (.unop .natSucc (.binop .natAdd (.unop .snd (.var 5)) (.var 1)))
                      (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.var 3))))))))
                    (.var 4)))
                -- env: [cp2, cp1, q, C, dec7, cap, (e, n)]
                (.binop .boolAnd
                  (.binop .natLe (.binop .natMul (.constNat 6) (.unop .natSucc (.var 2)))
                    (.unop .snd (.var 6)))
                  (.binop .boolAnd
                    (.binop .natLe
                      (.binop .natMul
                        (.unop .fst (.unop .snd (.unop .snd (.unop .snd (.var 4))))) (.var 1))
                      (.var 5))
                    (.binop .natLe
                      (.binop .natMul
                        (.unop .fst (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.var 4)))))))
                        (.var 0))
                      (.var 5)))))))))
      (.constBool false))

/-- Constant factor for `bvm99GuardProg α`. -/
def bvm99GuardConst (α : ℚ) : ℕ :=
  progCodeSize decodeRed7Prog + progCodeSize (qBoundProg α) + 2 * progCodeSize cappedPowProg +
  16 * decodeRed7Const + 320 * qBoundConst α + 65536

/-- `bvm99GuardProg α` is oracle-free. -/
theorem bvm99GuardProg_isOracleFree (α : ℚ) : (bvm99GuardProg α).IsOracleFree := by
  refine ⟨trivial, ⟨trivial, trivial⟩, ?_, trivial⟩
  refine ⟨callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) trivial,
    trivial,
    callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) ⟨trivial, trivial⟩,
    callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) ⟨⟨trivial, trivial⟩, trivial⟩,
    callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial)
      ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩

/-- Fuel bound for `bvm99GuardProg α` valid for ALL `(e, n)` (short-circuits when `2 ^ n < e`). -/
theorem runsIn_bvm99GuardProg (α : ℚ) (e n : ℕ) :
    RunsIn (fun _ => false) (bvm99GuardProg α) [.pair (.nat e) (.nat n)]
      (.bool (bvm99Guard α e n))
      (bvm99GuardConst α * (Nat.log 2 e + (2 ^ n + 1) ^ 3)) := by
  set B := 2 ^ n + 1
  set B2 := B ^ 2
  set B3 := B ^ 3
  set inp : Val := .pair (.nat e) (.nat n)
  have h1B : 1 ≤ B := Nat.succ_pos (2 ^ n)
  have h1B2 : 1 ≤ B2 := Nat.one_le_pow _ _ h1B
  have h1B3 : 1 ≤ B3 := Nat.one_le_pow _ _ h1B
  have hBB2 : B ≤ B2 := by dsimp only [B2]; nlinarith
  have hB2B3 : B2 ≤ B3 := by dsimp only [B2, B3]; nlinarith
  have hnB : n + 1 ≤ B := by have := nat_le_two_pow n; dsimp only [B]; omega
  have hvs_n : valSize (.nat n) ≤ B := le_trans (valSize_nat_le n) hnB
  have hvs_cap : valSize (.nat (2 ^ n)) ≤ B := by rw [valSize_nat_pow2]; exact hnB
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hcap0 := runsIn_natPow2 (runsIn_snd hv0)
  let env1 := [Val.nat (2 ^ n), inp]
  have h1v0 : RunsIn (fun _ => false) (.var 0) env1 (.nat (2 ^ n)) (valSize (.nat (2 ^ n)) + 1) :=
    runsIn_var_eq rfl
  have h1v1 : RunsIn (fun _ => false) (.var 1) env1 inp (valSize inp + 1) := runsIn_var_eq rfl
  have he1 := runsIn_fst h1v1
  have hcond := runsIn_natLe he1 h1v0
  set C_br := bvm99GuardConst α - 32
  have hthen : decide (e ≤ 2 ^ n) = true →
      RunsIn (fun _ => false)
        (.letIn (callPureProg decodeRed7Prog
            (polyFuelProg decodeRed7Const 2 (.unop .fst (.var 1))) (.unop .fst (.var 1)))
          (.letIn (.unop .fst (.unop .snd (.unop .snd (.var 0))))
            (.letIn (callPureProg (qBoundProg α)
                (polyFuelProg (20 * qBoundConst α) 2 (.unop .snd (.var 3)))
                (.binop .mkPair (.var 0) (.unop .snd (.var 3))))
              (.letIn (callPureProg cappedPowProg
                  (polyFuelProg 1280 2 (.var 3))
                  (.binop .mkPair
                    (.binop .mkPair (.unop .natSucc (.unop .snd (.var 4)))
                      (.unop .fst (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.var 2)))))))
                    (.var 3)))
                (.letIn (callPureProg cappedPowProg
                    (polyFuelProg 1280 2 (.var 4))
                    (.binop .mkPair
                      (.binop .mkPair
                        (.unop .natSucc (.binop .natAdd (.unop .snd (.var 5)) (.var 1)))
                        (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.var 3))))))))
                      (.var 4)))
                  (.binop .boolAnd
                    (.binop .natLe (.binop .natMul (.constNat 6) (.unop .natSucc (.var 2)))
                      (.unop .snd (.var 6)))
                    (.binop .boolAnd
                      (.binop .natLe
                        (.binop .natMul
                          (.unop .fst (.unop .snd (.unop .snd (.unop .snd (.var 4))))) (.var 1))
                        (.var 5))
                      (.binop .natLe
                        (.binop .natMul
                          (.unop .fst (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.var 4)))))))
                          (.var 0))
                        (.var 5)))))))))
        env1 (.bool (bvm99Guard α e n)) (C_br * B3) := by
    intro hle_b
    have he_le : e ≤ 2 ^ n := of_decide_eq_true hle_b
    rcases hdec : decodeRed7 e with ⟨code_q, code_e, C, cq, kq, ce, ke⟩
    have hsp := decodeRed7_spec 0 0 0 0 0 0 0 e
    rw [hdec] at hsp
    have hC_le : C ≤ 2 ^ n := le_trans hsp.2.2.2.1 he_le
    have hcq_le : cq ≤ 2 ^ n := le_trans hsp.2.2.2.2.1 he_le
    have hkq_le : kq ≤ 2 ^ n := le_trans hsp.2.2.2.2.2.1 he_le
    have hce_le : ce ≤ 2 ^ n := le_trans hsp.2.2.2.2.2.2.1 he_le
    have hke_le : ke ≤ 2 ^ n := le_trans hsp.2.2.2.2.2.2.2 he_le
    have hvs_le2n : ∀ x ≤ 2 ^ n, valSize (.nat x) ≤ B := fun x hx => by
      have : Nat.log 2 x ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hx
      simp only [valSize, Nat.log_pow (by omega : 1 < 2)] at *; omega
    have hvs_e : valSize (.nat e) ≤ B := hvs_le2n e he_le
    have hvs_inp : valSize inp ≤ 3 * B := by dsimp only [inp]; rw [valSize_pair]; omega
    have hdec_val : decodeRed7Val e =
        .pair (.nat code_q) (.pair (.nat code_e) (.pair (.nat C) (.pair (.nat cq)
          (.pair (.nat kq) (.pair (.nat ce) (.nat ke)))))) := by
      unfold decodeRed7Val; rw [hdec]
    set dv := decodeRed7Val e
    have hvs_dv : valSize dv ≤ 16 * B := by
      rw [hdec_val]; repeat rw [valSize_pair]
      have := hvs_le2n code_q (le_trans hsp.2.1 he_le)
      have := hvs_le2n code_e (le_trans hsp.2.2.1 he_le)
      have := hvs_le2n C hC_le; have := hvs_le2n cq hcq_le
      have := hvs_le2n kq hkq_le; have := hvs_le2n ce hce_le; have := hvs_le2n ke hke_le; omega
    have htail : ∀ a b : Val, valSize b ≤ valSize (.pair a b) := fun a b => by
      rw [valSize_pair]; omega
    -- Step 1: decodeRed7
    have hpf1 := runsIn_polyFuelProg he1 decodeRed7Const 2
    have hcall1 := runsIn_callPureProg_le hpf1 he1 (runsIn_decodeRed7Prog e)
    -- Step 2: extract C
    let env2 := [dv, Val.nat (2 ^ n), inp]
    have h2v0 : RunsIn (fun _ => false) (.var 0) env2
        (.pair (.nat code_q) (.pair (.nat code_e) (.pair (.nat C) (.pair (.nat cq)
          (.pair (.nat kq) (.pair (.nat ce) (.nat ke))))))) (valSize dv + 1) := by
      rw [← hdec_val]; exact runsIn_var_eq rfl
    have hC_ex : RunsIn (fun _ => false) (.unop .fst (.unop .snd (.unop .snd (.var 0))))
        env2 (.nat C) (64 * B) := by
      refine runsIn_mono ?_ (runsIn_fst (runsIn_snd (runsIn_snd h2v0)))
      have h1 : valSize (.pair (.nat code_e) (.pair (.nat C) (.pair (.nat cq)
          (.pair (.nat kq) (.pair (.nat ce) (.nat ke)))))) ≤ valSize dv := by
        rw [hdec_val]; exact htail _ _
      have h2 : valSize (.pair (.nat C) (.pair (.nat cq)
          (.pair (.nat kq) (.pair (.nat ce) (.nat ke))))) ≤ valSize dv := le_trans (htail _ _) h1
      have := hvs_le2n C hC_le; omega
    -- Step 3: qBound
    set q := qBound α C n
    have hq_le : q ≤ n := qBound_le α C n
    let env3 := [Val.nat C, dv, Val.nat (2 ^ n), inp]
    have h3v0 : RunsIn (fun _ => false) (.var 0) env3 (.nat C) (valSize (.nat C) + 1) :=
      runsIn_var_eq rfl
    have h3v3 : RunsIn (fun _ => false) (.var 3) env3 inp (valSize inp + 1) := runsIn_var_eq rfl
    have h3n := runsIn_snd h3v3
    have h3pair := runsIn_mkPair h3v0 h3n
    have hpf2 := runsIn_polyFuelProg h3n (20 * qBoundConst α) 2
    have hqb_run : RunsIn (fun _ => false) (qBoundProg α) [.pair (.nat C) (.nat n)] (.nat q)
        (20 * qBoundConst α * (n + 1) ^ 2) := by
      refine runsIn_mono ?_ (runsIn_qBoundProg α C n)
      have hlogC : Nat.log 2 C ≤ n := by
        have := Nat.log_mono_right (b := 2) hC_le; rwa [Nat.log_pow (by omega : 1 < 2)] at this
      calc qBoundConst α * (n + 1) * (Nat.log 2 C + n + 16)
          ≤ qBoundConst α * (n + 1) * (20 * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 20 * qBoundConst α * (n + 1) ^ 2 := by ring
    have hcall2 := runsIn_callPureProg_le hpf2 h3pair hqb_run
    -- Step 4: cp1 = cappedPow (n + 1) kq (2 ^ n)
    set cp1 := cappedPow (n + 1) kq (2 ^ n)
    let env4 := [Val.nat q, Val.nat C, dv, Val.nat (2 ^ n), inp]
    have h4v2 : RunsIn (fun _ => false) (.var 2) env4
        (.pair (.nat code_q) (.pair (.nat code_e) (.pair (.nat C) (.pair (.nat cq)
          (.pair (.nat kq) (.pair (.nat ce) (.nat ke))))))) (valSize dv + 1) := by
      rw [← hdec_val]; exact runsIn_var_eq rfl
    have h4v3 : RunsIn (fun _ => false) (.var 3) env4 (.nat (2 ^ n)) (valSize (.nat (2 ^ n)) + 1) :=
      runsIn_var_eq rfl
    have h4v4 : RunsIn (fun _ => false) (.var 4) env4 inp (valSize inp + 1) := runsIn_var_eq rfl
    have h4n1 := runsIn_natSucc (runsIn_snd h4v4)
    have h4kq : RunsIn (fun _ => false)
        (.unop .fst (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.var 2))))))
        env4 (.nat kq) (128 * B) := by
      refine runsIn_mono ?_ (runsIn_fst (runsIn_snd (runsIn_snd (runsIn_snd (runsIn_snd h4v2)))))
      have h1 : valSize (.pair (.nat code_e) (.pair (.nat C) (.pair (.nat cq)
          (.pair (.nat kq) (.pair (.nat ce) (.nat ke)))))) ≤ valSize dv := by
        rw [hdec_val]; exact htail _ _
      have h2 : valSize (.pair (.nat C) (.pair (.nat cq)
          (.pair (.nat kq) (.pair (.nat ce) (.nat ke))))) ≤ valSize dv := le_trans (htail _ _) h1
      have h3 : valSize (.pair (.nat cq) (.pair (.nat kq) (.pair (.nat ce) (.nat ke)))) ≤ valSize dv :=
        le_trans (htail _ _) h2
      have h4 : valSize (.pair (.nat kq) (.pair (.nat ce) (.nat ke))) ≤ valSize dv :=
        le_trans (htail _ _) h3
      have := hvs_le2n kq hkq_le; omega
    have h4arg := runsIn_mkPair (runsIn_mkPair h4n1 h4kq) h4v3
    have hpf3 := runsIn_polyFuelProg h4v3 1280 2
    have hcp1_run : RunsIn (fun _ => false) cappedPowProg
        [.pair (.pair (.nat (n + 1)) (.nat kq)) (.nat (2 ^ n))] (.nat cp1) (1280 * B2) := by
      refine runsIn_mono ?_ (runsIn_cappedPowProg (n + 1) kq (2 ^ n))
      have hlog1 : Nat.log 2 (n + 1) ≤ B := le_trans (log2_le_self (n + 1)) hnB
      have hlog2 : Nat.log 2 kq ≤ B := by
        have := Nat.log_mono_right (b := 2) hkq_le; rw [Nat.log_pow (by omega : 1 < 2)] at this; omega
      have hlog3 : Nat.log 2 (2 ^ n) ≤ B := by rw [Nat.log_pow (by omega : 1 < 2)]; omega
      have h20 : Nat.log 2 (n + 1) + Nat.log 2 kq + Nat.log 2 (2 ^ n) + 16 ≤ 20 * B := by omega
      have hkqB : kq + 1 ≤ B := by dsimp only [B]; omega
      calc 64 * (kq + 1) * (Nat.log 2 (n + 1) + Nat.log 2 kq + Nat.log 2 (2 ^ n) + 16)
          ≤ 64 * B * (20 * B) := Nat.mul_le_mul (Nat.mul_le_mul_left 64 hkqB) h20
        _ = 1280 * B2 := by dsimp only [B2]; ring
    have hcall3 := runsIn_callPureProg_le hpf3 h4arg hcp1_run
    -- Step 5: cp2 = cappedPow (n + q + 1) ke (2 ^ n)
    set cp2 := cappedPow (n + q + 1) ke (2 ^ n)
    let env5 := [Val.nat cp1, Val.nat q, Val.nat C, dv, Val.nat (2 ^ n), inp]
    have h5v1 : RunsIn (fun _ => false) (.var 1) env5 (.nat q) (valSize (.nat q) + 1) :=
      runsIn_var_eq rfl
    have h5v3 : RunsIn (fun _ => false) (.var 3) env5
        (.pair (.nat code_q) (.pair (.nat code_e) (.pair (.nat C) (.pair (.nat cq)
          (.pair (.nat kq) (.pair (.nat ce) (.nat ke))))))) (valSize dv + 1) := by
      rw [← hdec_val]; exact runsIn_var_eq rfl
    have h5v4 : RunsIn (fun _ => false) (.var 4) env5 (.nat (2 ^ n)) (valSize (.nat (2 ^ n)) + 1) :=
      runsIn_var_eq rfl
    have h5v5 : RunsIn (fun _ => false) (.var 5) env5 inp (valSize inp + 1) := runsIn_var_eq rfl
    have h5nq1 := runsIn_natSucc (runsIn_natAdd (runsIn_snd h5v5) h5v1)
    have h5ke : RunsIn (fun _ => false)
        (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.var 3)))))))
        env5 (.nat ke) (144 * B) := by
      refine runsIn_mono ?_
        (runsIn_snd (runsIn_snd (runsIn_snd (runsIn_snd (runsIn_snd (runsIn_snd h5v3))))))
      have h1 : valSize (.pair (.nat code_e) (.pair (.nat C) (.pair (.nat cq)
          (.pair (.nat kq) (.pair (.nat ce) (.nat ke)))))) ≤ valSize dv := by
        rw [hdec_val]; exact htail _ _
      have h2 : valSize (.pair (.nat C) (.pair (.nat cq)
          (.pair (.nat kq) (.pair (.nat ce) (.nat ke))))) ≤ valSize dv := le_trans (htail _ _) h1
      have h3 : valSize (.pair (.nat cq) (.pair (.nat kq) (.pair (.nat ce) (.nat ke)))) ≤ valSize dv :=
        le_trans (htail _ _) h2
      have h4 : valSize (.pair (.nat kq) (.pair (.nat ce) (.nat ke))) ≤ valSize dv :=
        le_trans (htail _ _) h3
      have h5 : valSize (.pair (.nat ce) (.nat ke)) ≤ valSize dv := le_trans (htail _ _) h4
      have := hvs_le2n ke hke_le; omega
    have h5arg := runsIn_mkPair (runsIn_mkPair h5nq1 h5ke) h5v4
    have hpf4 := runsIn_polyFuelProg h5v4 1280 2
    have hcp2_run : RunsIn (fun _ => false) cappedPowProg
        [.pair (.pair (.nat (n + q + 1)) (.nat ke)) (.nat (2 ^ n))] (.nat cp2) (1280 * B2) := by
      refine runsIn_mono ?_ (runsIn_cappedPowProg (n + q + 1) ke (2 ^ n))
      have hlog1 : Nat.log 2 (n + q + 1) ≤ 2 * B := le_trans (log2_le_self _) (by omega)
      have hlog2 : Nat.log 2 ke ≤ B := by
        have := Nat.log_mono_right (b := 2) hke_le; rw [Nat.log_pow (by omega : 1 < 2)] at this; omega
      have hlog3 : Nat.log 2 (2 ^ n) ≤ B := by rw [Nat.log_pow (by omega : 1 < 2)]; omega
      have h20 : Nat.log 2 (n + q + 1) + Nat.log 2 ke + Nat.log 2 (2 ^ n) + 16 ≤ 20 * B := by omega
      have hkeB : ke + 1 ≤ B := by dsimp only [B]; omega
      calc 64 * (ke + 1) * (Nat.log 2 (n + q + 1) + Nat.log 2 ke + Nat.log 2 (2 ^ n) + 16)
          ≤ 64 * B * (20 * B) := Nat.mul_le_mul (Nat.mul_le_mul_left 64 hkeB) h20
        _ = 1280 * B2 := by dsimp only [B2]; ring
    have hcall4 := runsIn_callPureProg_le hpf4 h5arg hcp2_run
    -- Step 6: final boolean conjunction
    let env6 := [Val.nat cp2, Val.nat cp1, Val.nat q, Val.nat C, dv, Val.nat (2 ^ n), inp]
    have h6v0 : RunsIn (fun _ => false) (.var 0) env6 (.nat cp2) (valSize (.nat cp2) + 1) :=
      runsIn_var_eq rfl
    have h6v1 : RunsIn (fun _ => false) (.var 1) env6 (.nat cp1) (valSize (.nat cp1) + 1) :=
      runsIn_var_eq rfl
    have h6v2 : RunsIn (fun _ => false) (.var 2) env6 (.nat q) (valSize (.nat q) + 1) :=
      runsIn_var_eq rfl
    have h6v4 : RunsIn (fun _ => false) (.var 4) env6
        (.pair (.nat code_q) (.pair (.nat code_e) (.pair (.nat C) (.pair (.nat cq)
          (.pair (.nat kq) (.pair (.nat ce) (.nat ke))))))) (valSize dv + 1) := by
      rw [← hdec_val]; exact runsIn_var_eq rfl
    have h6v5 : RunsIn (fun _ => false) (.var 5) env6 (.nat (2 ^ n)) (valSize (.nat (2 ^ n)) + 1) :=
      runsIn_var_eq rfl
    have h6v6 : RunsIn (fun _ => false) (.var 6) env6 inp (valSize inp + 1) := runsIn_var_eq rfl
    have h6c1 := runsIn_natLe
      (runsIn_natMul (runsIn_constNat _ env6 6) (runsIn_natSucc h6v2)) (runsIn_snd h6v6)
    have h6cq : RunsIn (fun _ => false)
        (.unop .fst (.unop .snd (.unop .snd (.unop .snd (.var 4)))))
        env6 (.nat cq) (112 * B) := by
      refine runsIn_mono ?_ (runsIn_fst (runsIn_snd (runsIn_snd (runsIn_snd h6v4))))
      have h1 : valSize (.pair (.nat code_e) (.pair (.nat C) (.pair (.nat cq)
          (.pair (.nat kq) (.pair (.nat ce) (.nat ke)))))) ≤ valSize dv := by
        rw [hdec_val]; exact htail _ _
      have h2 : valSize (.pair (.nat C) (.pair (.nat cq)
          (.pair (.nat kq) (.pair (.nat ce) (.nat ke))))) ≤ valSize dv := le_trans (htail _ _) h1
      have h3 : valSize (.pair (.nat cq) (.pair (.nat kq) (.pair (.nat ce) (.nat ke)))) ≤ valSize dv :=
        le_trans (htail _ _) h2
      have := hvs_le2n cq hcq_le; omega
    have h6ce : RunsIn (fun _ => false)
        (.unop .fst (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.unop .snd (.var 4)))))))
        env6 (.nat ce) (144 * B) := by
      refine runsIn_mono ?_
        (runsIn_fst (runsIn_snd (runsIn_snd (runsIn_snd (runsIn_snd (runsIn_snd h6v4))))))
      have h1 : valSize (.pair (.nat code_e) (.pair (.nat C) (.pair (.nat cq)
          (.pair (.nat kq) (.pair (.nat ce) (.nat ke)))))) ≤ valSize dv := by
        rw [hdec_val]; exact htail _ _
      have h2 : valSize (.pair (.nat C) (.pair (.nat cq)
          (.pair (.nat kq) (.pair (.nat ce) (.nat ke))))) ≤ valSize dv := le_trans (htail _ _) h1
      have h3 : valSize (.pair (.nat cq) (.pair (.nat kq) (.pair (.nat ce) (.nat ke)))) ≤ valSize dv :=
        le_trans (htail _ _) h2
      have h4 : valSize (.pair (.nat kq) (.pair (.nat ce) (.nat ke))) ≤ valSize dv :=
        le_trans (htail _ _) h3
      have h5 : valSize (.pair (.nat ce) (.nat ke)) ≤ valSize dv := le_trans (htail _ _) h4
      have := hvs_le2n ce hce_le; omega
    have h6res := runsIn_boolAnd h6c1
      (runsIn_boolAnd (runsIn_natLe (runsIn_natMul h6cq h6v1) h6v5)
        (runsIn_natLe (runsIn_natMul h6ce h6v0) h6v5))
    have hbool_eq :
        (decide (6 * (q + 1) ≤ n) && (decide (cq * cp1 ≤ 2 ^ n) && decide (ce * cp2 ≤ 2 ^ n))) =
        bvm99Guard α e n := by
      unfold bvm99Guard; rw [hdec]; dsimp only
      by_cases h1 : 6 * (q + 1) ≤ n <;> by_cases h2 : cq * cp1 ≤ 2 ^ n <;>
        by_cases h3 : ce * cp2 ≤ 2 ^ n <;> simp [he_le, h1, h2, h3, q, cp1, cp2]
    rw [hbool_eq] at h6res
    have hfull := runsIn_letIn hcall1 (runsIn_letIn hC_ex (runsIn_letIn hcall2
      (runsIn_letIn hcall3 (runsIn_letIn hcall4 h6res))))
    refine runsIn_mono ?_ hfull
    have h2B : 2 ≤ B := by dsimp only [B]; have := Nat.one_le_two_pow (n := n); omega
    have h4B2 : 4 * B ≤ 4 * B2 := Nat.mul_le_mul_left 4 hBB2
    have hpf1_le := polyFuelProg_cost_simple
      (cn := valSize inp + 1 + valSize (.nat e) + 1) (n := e) (c := decodeRed7Const) (k := 2)
      (A := 8) (P := B2) h1B2 (by omega) (by omega)
      (le_trans (Nat.pow_le_pow_left (by omega : e + 1 ≤ B) 2) (by dsimp only [B2]; omega))
    have hpf2_le := polyFuelProg_cost_simple
      (cn := valSize inp + 1 + valSize (.nat n) + 1) (n := n) (c := 20 * qBoundConst α) (k := 2)
      (A := 8) (P := B2) h1B2 (by omega) (by omega)
      (le_trans (Nat.pow_le_pow_left (by omega : n + 1 ≤ B) 2) (by dsimp only [B2]; omega))
    have hpf3_le := polyFuelProg_cost_simple
      (cn := valSize (.nat (2 ^ n)) + 1) (n := 2 ^ n) (c := 1280) (k := 2) (A := 8) (P := B2)
      h1B2 (by omega) (by omega) (by dsimp only [B2, B]; omega)
    have hvs_cp1 : valSize (.nat cp1) ≤ B + 2 := by
      have h1 : Nat.log 2 cp1 ≤ Nat.log 2 (2 ^ n + 1) :=
        Nat.log_mono_right (cappedPow_spec (n + 1) kq (2 ^ n)).1
      have h2 := log2_add_le (2 ^ n) 1
      rw [Nat.log_pow (by omega : 1 < 2), Nat.log_one_right] at h2
      simp only [valSize]; omega
    have hvs_cp2 : valSize (.nat cp2) ≤ B + 2 := by
      have h1 : Nat.log 2 cp2 ≤ Nat.log 2 (2 ^ n + 1) :=
        Nat.log_mono_right (cappedPow_spec (n + q + 1) ke (2 ^ n)).1
      have h2 := log2_add_le (2 ^ n) 1
      rw [Nat.log_pow (by omega : 1 < 2), Nat.log_one_right] at h2
      simp only [valSize]; omega
    have hvs_C : valSize (.nat C) ≤ B := hvs_le2n C hC_le
    have hvs_kq : valSize (.nat kq) ≤ B := hvs_le2n kq hkq_le
    have hvs_ke : valSize (.nat ke) ≤ B := hvs_le2n ke hke_le
    have hvs_q : valSize (.nat q) ≤ B := le_trans (valSize_nat_le q) (by omega)
    have hvs_q1 : valSize (.nat (q + 1)) ≤ 2 * B := le_trans (valSize_nat_le (q + 1)) (by omega)
    have hvs_6q : valSize (.nat (6 * (q + 1))) ≤ 8 * B := le_trans (valSize_nat_le _) (by omega)
    have hvs_m1 : valSize (.nat (cq * cp1)) ≤ 3 * B := by
      have h1 := log2_mul_le cq cp1; have h2 := hvs_le2n cq hcq_le
      simp only [valSize] at hvs_cp1 h2 ⊢; omega
    have hvs_m2 : valSize (.nat (ce * cp2)) ≤ 3 * B := by
      have h1 := log2_mul_le ce cp2; have h2 := hvs_le2n ce hce_le
      simp only [valSize] at hvs_cp2 h2 ⊢; omega
    have hvs_6 : valSize (.nat 6) ≤ 7 := valSize_nat_le 6
    have hvs_n1 : valSize (.nat (n + 1)) ≤ 2 * B := le_trans (valSize_nat_le (n + 1)) (by omega)
    have hvs_nq : valSize (.nat (n + q)) ≤ 2 * B := le_trans (valSize_nat_le _) (by omega)
    have hvs_nq1 : valSize (.nat (n + q + 1)) ≤ 3 * B := le_trans (valSize_nat_le _) (by omega)
    have hvs_p2a : valSize (.pair (.nat (n + 1)) (.nat kq)) ≤ 4 * B := by rw [valSize_pair]; omega
    have hvs_p3a : valSize (.pair (.nat (n + q + 1)) (.nat ke)) ≤ 5 * B := by rw [valSize_pair]; omega
    have hdec_e2 : decodeRed7Const * (e + 1) ^ 2 ≤ decodeRed7Const * B3 :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
        (Nat.mul_le_mul_left _ hB2B3)
    have hqb_n2 : 20 * qBoundConst α * (n + 1) ^ 2 ≤ 20 * (qBoundConst α * B3) := by
      have h1 : 20 * qBoundConst α * (n + 1) ^ 2 ≤ 20 * qBoundConst α * B3 :=
        le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
          (Nat.mul_le_mul_left _ hB2B3)
      simpa [Nat.mul_assoc] using h1
    have h1280_b2 : 1280 * (2 ^ n + 1) ^ 2 ≤ 1280 * B3 := Nat.mul_le_mul_left 1280 hB2B3
    have hpf1_b : (decodeRed7Const * (8 + 1) + 2 * (2 * 8 + 3 * 2 * 8 + 10) + 12) * B2 ≤
        9 * (decodeRed7Const * B3) + 200 * B3 := by
      have h1 : (decodeRed7Const * (8 + 1) + 2 * (2 * 8 + 3 * 2 * 8 + 10) + 12) * B2 ≤
          (9 * decodeRed7Const + 200) * B3 :=
        le_trans (Nat.mul_le_mul_right B2 (by omega)) (Nat.mul_le_mul_left _ hB2B3)
      have h2 : (9 * decodeRed7Const + 200) * B3 = 9 * (decodeRed7Const * B3) + 200 * B3 := by ring
      rwa [h2] at h1
    have hpf1_le' := le_trans hpf1_le hpf1_b
    have hpf2_b : (20 * qBoundConst α * (8 + 1) + 2 * (2 * 8 + 3 * 2 * 8 + 10) + 12) * B2 ≤
        180 * (qBoundConst α * B3) + 200 * B3 := by
      have h1 : (20 * qBoundConst α * (8 + 1) + 2 * (2 * 8 + 3 * 2 * 8 + 10) + 12) * B2 ≤
          (180 * qBoundConst α + 200) * B3 :=
        le_trans (Nat.mul_le_mul_right B2 (by omega)) (Nat.mul_le_mul_left _ hB2B3)
      have h2 : (180 * qBoundConst α + 200) * B3 = 180 * (qBoundConst α * B3) + 200 * B3 := by ring
      rwa [h2] at h1
    have hpf2_le' := le_trans hpf2_le hpf2_b
    have hpf3_le' := le_trans hpf3_le
      (le_trans (Nat.mul_le_mul_right B2 (by omega : 1280 * (8 + 1) + 2 * (2 * 8 + 3 * 2 * 8 + 10) + 12 ≤ 12000))
        (Nat.mul_le_mul_left 12000 hB2B3))
    have hpe1 : progCodeSize decodeRed7Prog ≤ progCodeSize decodeRed7Prog * B3 :=
      Nat.le_mul_of_pos_right _ h1B3
    have hpe2 : progCodeSize (qBoundProg α) ≤ progCodeSize (qBoundProg α) * B3 :=
      Nat.le_mul_of_pos_right _ h1B3
    have hpe3 : progCodeSize cappedPowProg ≤ progCodeSize cappedPowProg * B3 :=
      Nat.le_mul_of_pos_right _ h1B3
    have hC_br_ge : progCodeSize decodeRed7Prog + progCodeSize (qBoundProg α) +
        2 * progCodeSize cappedPowProg + 16 * decodeRed7Const + 320 * qBoundConst α + 65504 ≤
        C_br := by
      dsimp only [C_br, bvm99GuardConst]; omega
    have hB_le_B3 : B ≤ B3 := le_trans hBB2 hB2B3
    have hC_B3 : progCodeSize decodeRed7Prog * B3 + progCodeSize (qBoundProg α) * B3 +
        2 * (progCodeSize cappedPowProg * B3) + 16 * (decodeRed7Const * B3) +
        320 * (qBoundConst α * B3) + 65504 * B3 ≤ C_br * B3 := by
      have hdist : (progCodeSize decodeRed7Prog + progCodeSize (qBoundProg α) +
          2 * progCodeSize cappedPowProg + 16 * decodeRed7Const + 320 * qBoundConst α + 65504) * B3 =
          progCodeSize decodeRed7Prog * B3 + progCodeSize (qBoundProg α) * B3 +
          2 * (progCodeSize cappedPowProg * B3) + 16 * (decodeRed7Const * B3) +
          320 * (qBoundConst α * B3) + 65504 * B3 := by ring
      rw [← hdist]; exact Nat.mul_le_mul_right B3 hC_br_ge
    clear hpf1 hcall1 hC_ex hpf2 hqb_run hcall2 h4kq hpf3 hcp1_run hcall3 h5ke hpf4 hcp2_run hcall4
      h6c1 h6cq h6ce h6res hfull h2v0 h3v0 h3v3 h3n h3pair h4v2 h4v3 h4v4 h4n1 h4arg h5v1 h5v3
      h5v4 h5v5 h5nq1 h5arg h6v0 h6v1 h6v2 h6v4 h6v5 h6v6 hsp hdec_val htail hvs_le2n
      hpf1_le hpf2_le hpf3_le hpf1_b hpf2_b
    linarith [hpf1_le', hpf2_le', hpf3_le', h1280_b2, hvs_cp1, hvs_cp2, hvs_C, hvs_kq, hvs_ke,
      hvs_q, hvs_q1, hvs_6q, hvs_m1, hvs_m2, hvs_6, hvs_n1, hvs_nq, hvs_nq1, hvs_p2a, hvs_p3a,
      hdec_e2, hqb_n2, hvs_e, hvs_n, hvs_cap, hvs_inp, hvs_dv, hpe1, hpe2, hpe3,
      h1B, h1B2, h1B3, hBB2, hB2B3, hB_le_B3, hC_B3,
      Nat.zero_le (decodeRed7Const * B3), Nat.zero_le (qBoundConst α * B3)]
  have helse : decide (e ≤ 2 ^ n) = false →
      RunsIn (fun _ => false) (.constBool false) env1 (.bool (bvm99Guard α e n)) 4 := by
    intro hne
    have hgt : ¬(e ≤ 2 ^ n) := by simpa using hne
    have hgf : bvm99Guard α e n = false := by
      unfold bvm99Guard; rcases decodeRed7 e with ⟨_, _, _, _, _, _, _⟩; dsimp only; simp [hgt]
    rw [hgf]
    exact runsIn_mono (by simp) (runsIn_constBool _ env1 false)
  have hite := runsIn_ite hcond hthen helse
  have hite_eq : (if decide (e ≤ 2 ^ n) then Val.bool (bvm99Guard α e n)
      else Val.bool (bvm99Guard α e n)) = .bool (bvm99Guard α e n) := by
    split_ifs <;> rfl
  rw [hite_eq] at hite
  have htop := runsIn_letIn hcap0 hite
  refine runsIn_mono ?_ htop
  have hvs_e : valSize (.nat e) = Nat.log 2 e + 1 := by simp [valSize]
  have hvs_inp : valSize inp = Nat.log 2 e + 1 + valSize (.nat n) + 1 := by
    dsimp only [inp]; rw [valSize_pair, hvs_e]
  have hmax_le : max (C_br * B3) 4 ≤ C_br * B3 + 4 := by omega
  have hCbr_add : C_br * B3 + 32 * B3 = bvm99GuardConst α * B3 := by
    have : 32 ≤ bvm99GuardConst α := by dsimp only [bvm99GuardConst]; omega
    dsimp only [C_br]; rw [← Nat.add_mul, Nat.sub_add_cancel this]
  have hC32 : 32 ≤ bvm99GuardConst α := by dsimp only [bvm99GuardConst]; omega
  have hB_le_B3 : B ≤ B3 := le_trans hBB2 hB2B3
  nlinarith [hvs_e, hvs_inp, hvs_n, hvs_cap, hmax_le, hCbr_add, hC32, h1B3, hB_le_B3]

/-! ### Reusable `foldNat` Combinators and Compiled Bucket/Martingale Subroutines -/

/-- Exact additive law for `valSize` on list concatenation. -/
theorem valSize_list_append (xs ys : List Val) :
    valSize (.list (xs ++ ys)) + 1 = valSize (.list xs) + valSize (.list ys) := by
  induction xs with
  | nil => simp [valSize, Nat.add_comm]
  | cons x xs ih =>
    rw [List.cons_append, valSize_list_cons, valSize_list_cons]
    omega

/-- Bit-size bound for `Val.list` when every element has bit-size `≤ M`. -/
theorem valSize_list_uniform_le (xs : List Val) (M : ℕ) (hM : ∀ v ∈ xs, valSize v ≤ M) :
    valSize (.list xs) ≤ xs.length * (M + 1) + 1 := by
  induction xs with
  | nil => simp [valSize]
  | cons x xs ih =>
    rw [valSize_list_cons, List.length_cons]
    have hx := hM x (List.mem_cons_self ..)
    have htl := ih fun v hv => hM v (List.mem_cons_of_mem _ hv)
    nlinarith

/-- Generic `foldNat` counter computing `((List.range k).filter p).length`. -/
def foldCountProg (cntExpr predExpr : WordProg) : WordProg :=
  .foldNat cntExpr (.constNat 0)
    (.ite predExpr (.unop .natSucc (.var 1)) (.var 1))

/-- `RunsIn` rule for `foldCountProg`. -/
theorem runsIn_foldCountProg {H : Oracle} {env : List Val} {cntExpr predExpr : WordProg}
    {k cc cp : ℕ} (p : ℕ → Bool)
    (hc : RunsIn H cntExpr env (.nat k) cc)
    (hp : ∀ i < k, ∀ a ≤ i, RunsIn H predExpr (.nat i :: .nat a :: env) (.bool (p i)) cp) :
    RunsIn H (foldCountProg cntExpr predExpr) env (.nat ((List.range k).filter p).length)
      (cc + 2 + k * (cp + 2 * k + 10) + 1) := by
  let acc : ℕ → ℕ := fun m => ((List.range m).filter p).length
  have hacc_le : ∀ m, acc m ≤ m := fun m => le_trans (List.length_filter_le _ _) (by simp)
  have hstep : ∀ i < k,
      RunsIn H (.ite predExpr (.unop .natSucc (.var 1)) (.var 1))
        (.nat i :: .nat (acc i) :: env) (.nat (acc (i + 1))) (cp + 2 * k + 9) := by
    intro i hi
    have hv1 : RunsIn H (.var 1) (.nat i :: .nat (acc i) :: env) (.nat (acc i))
        (valSize (.nat (acc i)) + 1) := runsIn_var_eq rfl
    have hite := runsIn_ite (hp i hi (acc i) (hacc_le i))
      (fun _ => runsIn_natSucc hv1) (fun _ => hv1)
    have hEq : (if p i then Val.nat (acc i + 1) else Val.nat (acc i)) = .nat (acc (i + 1)) := by
      simp only [acc, List.range_succ, List.filter_append, List.length_append]
      cases hp : p i <;> simp [hp]
    rw [hEq] at hite
    refine runsIn_mono ?_ hite
    have h1 : valSize (.nat (acc i)) ≤ k := le_trans (valSize_nat_le _) (by have := hacc_le i; omega)
    have h2 : valSize (.nat (acc i + 1)) ≤ k + 1 :=
      le_trans (valSize_nat_le _) (by have := hacc_le i; omega)
    omega
  have hfold := runsIn_foldNat_inv (fun m => .nat (acc m)) hc
    (by simpa [acc] using runsIn_constNat H env 0) hstep
  refine runsIn_mono ?_ hfold
  have h0 : valSize (.nat 0) = 1 := by simp [valSize]
  have hmul : k * (cp + 2 * k + 9 + 1) = k * (cp + 2 * k + 10) := by ring
  omega

/-- Generic `foldNat` existential test computing `(List.range k).any p`. -/
def foldAnyProg (cntExpr predExpr : WordProg) : WordProg :=
  .foldNat cntExpr (.constBool false) (.binop .boolOr (.var 1) predExpr)

/-- `RunsIn` rule for `foldAnyProg`. -/
theorem runsIn_foldAnyProg {H : Oracle} {env : List Val} {cntExpr predExpr : WordProg}
    {k cc cp : ℕ} (p : ℕ → Bool)
    (hc : RunsIn H cntExpr env (.nat k) cc)
    (hp : ∀ i < k, ∀ b : Bool, RunsIn H predExpr (.nat i :: .bool b :: env) (.bool (p i)) cp) :
    RunsIn H (foldAnyProg cntExpr predExpr) env (.bool ((List.range k).any p))
      (cc + 2 + k * (cp + 6) + 1) := by
  let acc : ℕ → Bool := fun m => (List.range m).any p
  have hstep : ∀ i < k,
      RunsIn H (.binop .boolOr (.var 1) predExpr)
        (.nat i :: .bool (acc i) :: env) (.bool (acc (i + 1))) (cp + 5) := by
    intro i hi
    have hv1 : RunsIn H (.var 1) (.nat i :: .bool (acc i) :: env) (.bool (acc i))
        (valSize (.bool (acc i)) + 1) := runsIn_var_eq rfl
    have hor := runsIn_boolOr hv1 (hp i hi (acc i))
    have hEq : (acc i || p i) = acc (i + 1) := by
      simp [acc, List.range_succ, List.any_append]
    rw [hEq] at hor
    refine runsIn_mono ?_ hor
    rw [valSize_bool]; omega
  have hfold := runsIn_foldNat_inv (fun m => .bool (acc m)) hc
    (by simpa [acc] using runsIn_constBool H env false) hstep
  refine runsIn_mono ?_ hfold
  have hmul : k * (cp + 5 + 1) = k * (cp + 6) := by ring
  omega

/-- Generic `foldNat` universal test computing `(List.range k).all p`. -/
def foldAllProg (cntExpr predExpr : WordProg) : WordProg :=
  .foldNat cntExpr (.constBool true) (.binop .boolAnd (.var 1) predExpr)

/-- `RunsIn` rule for `foldAllProg`. -/
theorem runsIn_foldAllProg {H : Oracle} {env : List Val} {cntExpr predExpr : WordProg}
    {k cc cp : ℕ} (p : ℕ → Bool)
    (hc : RunsIn H cntExpr env (.nat k) cc)
    (hp : ∀ i < k, ∀ b : Bool, RunsIn H predExpr (.nat i :: .bool b :: env) (.bool (p i)) cp) :
    RunsIn H (foldAllProg cntExpr predExpr) env (.bool ((List.range k).all p))
      (cc + 2 + k * (cp + 6) + 1) := by
  let acc : ℕ → Bool := fun m => (List.range m).all p
  have hstep : ∀ i < k,
      RunsIn H (.binop .boolAnd (.var 1) predExpr)
        (.nat i :: .bool (acc i) :: env) (.bool (acc (i + 1))) (cp + 5) := by
    intro i hi
    have hv1 : RunsIn H (.var 1) (.nat i :: .bool (acc i) :: env) (.bool (acc i))
        (valSize (.bool (acc i)) + 1) := runsIn_var_eq rfl
    have hand := runsIn_boolAnd hv1 (hp i hi (acc i))
    have hEq : (acc i && p i) = acc (i + 1) := by
      simp [acc, List.range_succ, List.all_append]
    rw [hEq] at hand
    refine runsIn_mono ?_ hand
    rw [valSize_bool]; omega
  have hfold := runsIn_foldNat_inv (fun m => .bool (acc m)) hc
    (by simpa [acc] using runsIn_constBool H env true) hstep
  refine runsIn_mono ?_ hfold
  have hmul : k * (cp + 5 + 1) = k * (cp + 6) := by ring
  omega

/-- Generic `foldNat` word builder computing `(List.range k).map f`. -/
def foldWordProg (cntExpr bitExpr : WordProg) : WordProg :=
  .foldNat cntExpr .nilWord
    (.binop .wordAppend (.var 1) (.binop .wordCons bitExpr .nilWord))

/-- `RunsIn` rule for `foldWordProg`. -/
theorem runsIn_foldWordProg {H : Oracle} {env : List Val} {cntExpr bitExpr : WordProg}
    {k cc cb : ℕ} (f : ℕ → Bool)
    (hc : RunsIn H cntExpr env (.nat k) cc)
    (hf : ∀ i < k, ∀ w : Word, w.length = i →
      RunsIn H bitExpr (.nat i :: .word w :: env) (.bool (f i)) cb) :
    RunsIn H (foldWordProg cntExpr bitExpr) env (.word ((List.range k).map f))
      (cc + 2 + k * (cb + 2 * k + 12) + 1) := by
  let acc : ℕ → Word := fun m => (List.range m).map f
  have hstep : ∀ i < k,
      RunsIn H (.binop .wordAppend (.var 1) (.binop .wordCons bitExpr .nilWord))
        (.nat i :: .word (acc i) :: env) (.word (acc (i + 1))) (cb + 2 * k + 11) := by
    intro i hi
    have hv1 : RunsIn H (.var 1) (.nat i :: .word (acc i) :: env) (.word (acc i))
        (valSize (.word (acc i)) + 1) := runsIn_var_eq rfl
    have hcons := runsIn_wordCons (hf i hi (acc i) (by simp [acc])) (runsIn_nilWord H _)
    have happ := runsIn_wordAppend hv1 hcons
    have hEq : acc i ++ [f i] = acc (i + 1) := by simp [acc, List.range_succ]
    rw [hEq] at happ
    refine runsIn_mono ?_ happ
    have h1 : (acc i).length = i := by simp [acc]
    have h2 : valSize (.word (acc i)) = i + 1 := by simp [valSize, h1]
    simp only [h1, h2, List.length_singleton, List.length_nil]; omega
  have hfold := runsIn_foldNat_inv (fun m => .word (acc m)) hc
    (by simpa [acc] using runsIn_nilWord H env) hstep
  refine runsIn_mono ?_ hfold
  have hmul : k * (cb + 2 * k + 11 + 1) = k * (cb + 2 * k + 12) := by ring
  omega

/-- Generic `foldNat` list builder computing `(List.range k).map f`. -/
def foldListProg (cntExpr elemExpr : WordProg) : WordProg :=
  .foldNat cntExpr .nilList
    (.binop .listAppend (.var 1) (.binop .listCons elemExpr .nilList))

/-- `RunsIn` rule for `foldListProg` when every element has bit-size `≤ M`. -/
theorem runsIn_foldListProg {H : Oracle} {env : List Val} {cntExpr elemExpr : WordProg}
    {k cc ce M : ℕ} (f : ℕ → Val)
    (hc : RunsIn H cntExpr env (.nat k) cc)
    (hM : ∀ i < k, valSize (f i) ≤ M)
    (hf : ∀ i < k, ∀ xs : List Val, xs = (List.range i).map f →
      RunsIn H elemExpr (.nat i :: .list xs :: env) (f i) ce) :
    RunsIn H (foldListProg cntExpr elemExpr) env (.list ((List.range k).map f))
      (cc + 2 + k * (ce + 2 * (k + 1) * (M + 1) + 16) + 1) := by
  let acc : ℕ → List Val := fun m => (List.range m).map f
  have hvs_acc : ∀ m ≤ k, valSize (.list (acc m)) ≤ m * (M + 1) + 1 := fun m hm => by
    have := valSize_list_uniform_le (acc m) M fun v hv => by
      simp only [acc, List.mem_map, List.mem_range] at hv
      rcases hv with ⟨j, hj, rfl⟩; exact hM j (by omega)
    simpa [acc] using this
  have hstep : ∀ i < k,
      RunsIn H (.binop .listAppend (.var 1) (.binop .listCons elemExpr .nilList))
        (.nat i :: .list (acc i) :: env) (.list (acc (i + 1)))
        (ce + 2 * (k + 1) * (M + 1) + 15) := by
    intro i hi
    have hv1 : RunsIn H (.var 1) (.nat i :: .list (acc i) :: env) (.list (acc i))
        (valSize (.list (acc i)) + 1) := runsIn_var_eq rfl
    have hcons := runsIn_listCons (hf i hi (acc i) rfl) (runsIn_nilList H _)
    have happ := runsIn_listAppend hv1 hcons
    have hEq : acc i ++ [f i] = acc (i + 1) := by simp [acc, List.range_succ]
    rw [hEq] at happ
    refine runsIn_mono ?_ happ
    have h1 := hvs_acc i (by omega)
    have h2 := hvs_acc (i + 1) (by omega)
    have h3 := hM i hi
    have h4 : valSize (.list []) = 1 := by simp [valSize]
    have h5 : i * (M + 1) ≤ k * (M + 1) := Nat.mul_le_mul_right _ (by omega)
    have h6 : (i + 1) * (M + 1) ≤ (k + 1) * (M + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hfold := runsIn_foldNat_inv (fun m => .list (acc m)) hc
    (by simpa [acc] using runsIn_nilList H env) hstep
  refine runsIn_mono ?_ hfold
  have hmul : k * (ce + 2 * (k + 1) * (M + 1) + 15 + 1) = k * (ce + 2 * (k + 1) * (M + 1) + 16) := by
    ring
  omega

/-- Generic `foldNat` first-index finder computing `((List.range k).find? p).getD k`. -/
def foldFindProg (cntExpr predExpr : WordProg) : WordProg :=
  .letIn cntExpr
    (.foldNat (.var 0) (.var 0)
      (.ite (.binop .natEq (.var 1) (.var 2))
        (.ite predExpr (.var 0) (.var 1))
        (.var 1)))

/-- Exact `List.range` characterization of `foldFindProg`. -/
theorem foldFind_step_eq (k : ℕ) (p : ℕ → Bool) :
    (List.range k).foldl (fun a i => if a = k then if p i then i else a else a) k =
      ((List.range k).find? p).getD k := by
  have hgen : ∀ m ≤ k,
      (List.range m).foldl (fun a i => if a = k then if p i then i else a else a) k =
        ((List.range m).find? p).getD k := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        List.find?_append]
      cases hf : (List.range m).find? p with
      | none =>
        simp only [Option.getD_none, ↓reduceIte, Option.none_or, List.find?_cons]
        cases hp : p m <;> simp
      | some r =>
        have hr : r < m := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have hne : r ≠ k := by omega
        simp [hne]
  exact hgen k (le_refl k)

/-- `RunsIn` rule for `foldFindProg` (inside `predExpr`, env is `[.nat i, .nat acc, .nat k] ++ env`). -/
theorem runsIn_foldFindProg {H : Oracle} {env : List Val} {cntExpr predExpr : WordProg}
    {k cc cp : ℕ} (p : ℕ → Bool)
    (hc : RunsIn H cntExpr env (.nat k) cc)
    (hp : ∀ i < k, RunsIn H predExpr (.nat i :: .nat k :: .nat k :: env) (.bool (p i)) cp) :
    RunsIn H (foldFindProg cntExpr predExpr) env (.nat (((List.range k).find? p).getD k))
      (cc + 2 * k + 8 + k * (cp + 4 * k + 14) + 1) := by
  let acc : ℕ → ℕ := fun m =>
    (List.range m).foldl (fun a i => if a = k then if p i then i else a else a) k
  have hacc_le : ∀ m ≤ k, acc m ≤ k := by
    intro m hm; induction m with
    | zero => simp [acc]
    | succ m ih =>
      simp only [acc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs <;> have := ih (by omega) <;> omega
  let env1 := Val.nat k :: env
  have hstep : ∀ i < k,
      RunsIn H (.ite (.binop .natEq (.var 1) (.var 2)) (.ite predExpr (.var 0) (.var 1)) (.var 1))
        (.nat i :: .nat (acc i) :: env1) (.nat (acc (i + 1))) (cp + 4 * k + 13) := by
    intro i hi
    let envS := Val.nat i :: Val.nat (acc i) :: env1
    have hv0 : RunsIn H (.var 0) envS (.nat i) (valSize (.nat i) + 1) := runsIn_var_eq rfl
    have hv1 : RunsIn H (.var 1) envS (.nat (acc i)) (valSize (.nat (acc i)) + 1) := runsIn_var_eq rfl
    have hv2 : RunsIn H (.var 2) envS (.nat k) (valSize (.nat k) + 1) := runsIn_var_eq rfl
    have heq := runsIn_natEq hv1 hv2
    have hite := runsIn_ite heq
      (fun h => by
        have hak : acc i = k := of_decide_eq_true h
        have hp' : RunsIn H predExpr envS (.bool (p i)) cp := by
          dsimp only [envS, env1]; rw [hak]; exact hp i hi
        exact runsIn_ite hp' (fun _ => hv0) (fun _ => hv1))
      (fun _ => hv1)
    have hval : (if decide (acc i = k) then (if p i then Val.nat i else Val.nat (acc i))
        else Val.nat (acc i)) = .nat (acc (i + 1)) := by
      have hstep_acc : acc (i + 1) = if acc i = k then if p i then i else acc i else acc i := by
        dsimp only [acc]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep_acc]
      by_cases h1 : acc i = k
      · simp only [h1, decide_true, ↓reduceIte]; cases p i <;> simp
      · simp [h1]
    rw [hval] at hite
    refine runsIn_mono ?_ hite
    have h1 : valSize (.nat i) ≤ k := le_trans (valSize_nat_le i) (by omega)
    have h2 : valSize (.nat (acc i)) ≤ k + 1 :=
      le_trans (valSize_nat_le _) (by have := hacc_le i (by omega); omega)
    have h3 : valSize (.nat k) ≤ k + 1 := valSize_nat_le k
    omega
  have hv0 : RunsIn H (.var 0) env1 (.nat k) (valSize (.nat k) + 1) := runsIn_var_eq rfl
  have hfold := runsIn_foldNat_inv (fun m => .nat (acc m)) hv0 hv0 hstep
  have hacc_end : acc k = ((List.range k).find? p).getD k := foldFind_step_eq k p
  rw [hacc_end] at hfold
  have hlet := runsIn_letIn hc hfold
  refine runsIn_mono ?_ hlet
  have h3 : valSize (.nat k) ≤ k + 1 := valSize_nat_le k
  have hmul : k * (cp + 4 * k + 13 + 1) = k * (cp + 4 * k + 14) := by ring
  omega

/-- Closed 1-argument `WordProg` computing `simQ` from `[.pair (.pair (.nat code_q)
(.pair (.nat q) (.nat fq))) (.word x)]`. -/
def simQRawProg : WordProg :=
  .letIn (.simProg (.unop .fst (.unop .fst (.var 0)))
      (.unop .snd (.unop .snd (.unop .fst (.var 0)))) (.unop .snd (.var 0)))
    (.ite (.unop .fst (.var 0))
      (.letIn (.unop .snd (.var 0))
        (.ite (.binop .natLt (.constNat 0)
            (.unop .listLen (.binop .listCons (.constNat 0) (.var 0))))
          (foldListProg
            (.ite (.binop .natLt (.unop .listLen (.var 0))
                (.unop .fst (.unop .snd (.unop .fst (.var 2)))))
              (.unop .listLen (.var 0))
              (.unop .fst (.unop .snd (.unop .fst (.var 2)))))
            (.letIn (.binop .listGet (.var 0) (.var 2))
              (.ite (.binop .wordEq (.var 0) (.var 0)) (.var 0) .nilWord)))
          .nilList))
      .nilList)

/-- `simQRawProg` is oracle-free. -/
theorem simQRawProg_isOracleFree : simQRawProg.IsOracleFree :=
  ⟨⟨trivial, trivial, trivial⟩, trivial,
   ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial,
     ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, trivial, trivial⟩⟩, trivial⟩⟩,
    trivial⟩, trivial⟩

/-- Fuel bound for `simQRawProg` matching `simQ α e n x` whenever `bvm99Guard α e n = true` (and
valid for all `code_q, q, fq, x` with `q, fq, |x|, Nat.log 2 code_q ≤ B`). -/
theorem runsIn_simQRawProg (code_q q fq : ℕ) (x : Word) (B : ℕ)
    (h1B : 1 ≤ B) (hcode : Nat.log 2 code_q ≤ B) (hq : q ≤ B) (hfq : fq ≤ B) (hx : x.length ≤ B) :
    let res : List Word :=
      match evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
      | some ⟨(.list vs, _), _⟩ => (vs.take q).map Val.toWord
      | _ => []
    RunsIn (fun _ => false) simQRawProg
      [.pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq))) (.word x)]
      (.list (res.map Val.word)) (96 * (B + 1) ^ 3) := by
  intro res
  set inp : Val := .pair (.pair (.nat code_q) (.pair (.nat q) (.nat fq))) (.word x)
  have hvs_c : valSize (.nat code_q) ≤ B + 1 := by simp [valSize]; omega
  have hvs_q : valSize (.nat q) ≤ B + 1 := le_trans (valSize_nat_le q) (by omega)
  have hvs_fq : valSize (.nat fq) ≤ B + 1 := le_trans (valSize_nat_le fq) (by omega)
  have hvs_x : valSize (.word x) ≤ B + 1 := by simp [valSize]; omega
  have hvs_qfq : valSize (.pair (.nat q) (.nat fq)) ≤ 2 * B + 3 := by rw [valSize_pair]; omega
  have hvs_p1 : valSize (.pair (.nat code_q) (.pair (.nat q) (.nat fq))) ≤ 3 * B + 5 := by
    rw [valSize_pair]; omega
  have hvs_inp : valSize inp ≤ 4 * B + 7 := by dsimp only [inp]; rw [valSize_pair]; omega
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by nlinarith
  have hB2 : 2 * (B + 1) ^ 2 ≤ (B + 1) ^ 3 := by nlinarith
  have hB_sq : 4 ≤ (B + 1) ^ 2 := by nlinarith
  have hB_cu : 8 ≤ (B + 1) ^ 3 := by nlinarith
  have hB13 : B + 1 ≤ (B + 1) ^ 3 := by omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hsim := runsIn_simProg_any (runsIn_fst (runsIn_fst hv0))
    (runsIn_snd (runsIn_snd (runsIn_fst hv0))) (runsIn_snd hv0)
  set simRes := match evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
    | some ⟨(out, _), _⟩ => Val.pair (.bool true) out
    | none => Val.pair (.bool false) (.nat 0)
  change RunsIn (fun _ => false) _ [inp] simRes
    (_ + _ + _ + fq + valSize simRes + 1) at hsim
  have hsim_vs : valSize simRes ≤ B + 3 := by
    dsimp only [simRes]
    cases hev : evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
    | none => simp [valSize]
    | some r =>
      have hle := evalProgAux_valSize_le (fun _ => false) fq [.word x] (decodeWordProg code_q) r hev
      rcases r with ⟨⟨out, rem⟩, _⟩; dsimp only at hle
      rw [valSize_pair, valSize_bool]; omega
  let env1 := [simRes, inp]
  have h1v0 : RunsIn (fun _ => false) (.var 0) env1 simRes (valSize simRes + 1) := runsIn_var_eq rfl
  -- Split on `evalProgAux`.
  cases hev : evalProgAux (fun _ => false) fq [.word x] (decodeWordProg code_q) with
  | none =>
    have hsr : simRes = .pair (.bool false) (.nat 0) := by simp [simRes, hev]
    have hres : res = [] := by simp [res, hev]
    have h1v0' : RunsIn (fun _ => false) (.var 0) env1 (.pair (.bool false) (.nat 0))
        (valSize simRes + 1) := hsr ▸ h1v0
    rw [hres]; simp only [List.map_nil]
    refine runsIn_mono ?_ (runsIn_letIn hsim
      (runsIn_ite_false (runsIn_fst h1v0') (runsIn_nilList (fun _ => false) env1)))
    have hvs_f : valSize (.bool false) = 1 := valSize_bool false
    omega
  | some r =>
    have hle_out := evalProgAux_valSize_le (fun _ => false) fq [.word x] (decodeWordProg code_q) r hev
    rcases r with ⟨⟨out, rem⟩, hrem⟩
    dsimp only at hle_out
    have hsr : simRes = .pair (.bool true) out := by simp [simRes, hev]
    have h1v0' : RunsIn (fun _ => false) (.var 0) env1 (.pair (.bool true) out)
        (valSize simRes + 1) := hsr ▸ h1v0
    have hsnd1 := runsIn_snd h1v0'
    let env2 := [out, simRes, inp]
    have h2v0 : RunsIn (fun _ => false) (.var 0) env2 out (valSize out + 1) := runsIn_var_eq rfl
    have h2v2 : RunsIn (fun _ => false) (.var 2) env2 inp (valSize inp + 1) := runsIn_var_eq rfl
    have hcons0 := runsIn_binop (op := .listCons) (runsIn_constNat _ env2 0) h2v0
    have hlen0 := runsIn_unop (op := .listLen) hcons0
    have hlt0 := runsIn_binop (op := .natLt) (runsIn_constNat _ env2 0) hlen0
    cases out with
    | list vs =>
      have hres : res = (vs.take q).map Val.toWord := by simp [res, hev]
      have hvs_vs : valSize (.list vs) ≤ B := le_trans hle_out hfq
      have hvslen : vs.length ≤ B := by
        have : ∀ (xs : List Val), xs.length ≤ valSize (.list xs) := fun xs => by
          induction xs with
          | nil => simp [valSize]
          | cons v xs ih => rw [valSize_list_cons, List.length_cons]; have := valSize_pos v; omega
        exact le_trans (this vs) hvs_vs
      have hlt_val : evalBinOp .natLt (.nat 0)
          (evalUnaryOp .listLen (evalBinOp .listCons (.nat 0) (.list vs))) = .bool true := by
        simp [evalBinOp, evalUnaryOp]
      rw [hlt_val] at hlt0
      have hq2 := runsIn_fst (runsIn_snd (runsIn_fst h2v2))
      have hl2 := runsIn_listLen h2v0
      have hcnt := runsIn_ite (runsIn_natLt hl2 hq2) (fun _ => hl2) (fun _ => hq2)
      set k := min vs.length q
      have hk_eq : (if decide (vs.length < q) then Val.nat vs.length else Val.nat q) = .nat k := by
        dsimp only [k]
        by_cases h : vs.length < q
        · simp [h, Nat.min_eq_left (le_of_lt h)]
        · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]
      rw [hk_eq] at hcnt
      have hk_le : k ≤ B := le_trans (min_le_right _ _) hq
      have hf_step : ∀ i < k, ∀ xs : List Val, xs = (List.range i).map (fun j => .word (vs.getD j (.nat 0)).toWord) →
          RunsIn (fun _ => false)
            (.letIn (.binop .listGet (.var 0) (.var 2))
              (.ite (.binop .wordEq (.var 0) (.var 0)) (.var 0) .nilWord))
            (.nat i :: .list xs :: env2) (.word (vs.getD i (.nat 0)).toWord) (10 * B + 20) := by
        intro i hi xs _
        let envS := Val.nat i :: Val.list xs :: env2
        have hsv0 : RunsIn (fun _ => false) (.var 0) envS (.nat i) (valSize (.nat i) + 1) :=
          runsIn_var_eq rfl
        have hsv2 : RunsIn (fun _ => false) (.var 2) envS (.list vs) (valSize (.list vs) + 1) :=
          runsIn_var_eq rfl
        have hget := runsIn_listGet hsv0 hsv2
        set vi := vs.getD i (.nat 0)
        have hvi_le : valSize vi ≤ B := by
          have hi' : i < vs.length := lt_of_lt_of_le hi (min_le_left _ _)
          have hmem : vi ∈ vs := by
            dsimp only [vi]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
            exact List.getElem_mem hi'
          have hmem_le : ∀ (ys : List Val), ∀ z ∈ ys, valSize z ≤ valSize (.list ys) := fun ys => by
            induction ys with
            | nil => intro _ hz; cases hz
            | cons y ys ihy =>
              intro z hz; rw [valSize_list_cons]
              rcases List.mem_cons.mp hz with rfl | htl
              · omega
              · exact le_trans (ihy z htl) (by omega)
          exact le_trans (hmem_le vs vi hmem) hvs_vs
        let envS2 := vi :: envS
        have hs2v0 : RunsIn (fun _ => false) (.var 0) envS2 vi (valSize vi + 1) := runsIn_var_eq rfl
        have hweq := runsIn_binop (op := .wordEq) hs2v0 hs2v0
        have hite_w := runsIn_ite_val (t := .var 0) (vt := .word vi.toWord) (ve := .word [])
          (ct := valSize vi + 1) hweq
          (fun h => by
            rw [evalBinOp_wordEq_self_toBool] at h
            cases hvi : vi with
            | word w =>
              have hs2' : RunsIn (fun _ => false) (.var 0) envS2 (.word w) (valSize (.word w) + 1) :=
                hvi ▸ hs2v0
              simpa [Val.toWord] using hs2'
            | nat _ | bool _ | rat _ | pair _ _ | list _ => rw [hvi] at h; simp at h)
          (fun _ => runsIn_nilWord (fun _ => false) envS2)
        have hw_eq : (if (evalBinOp .wordEq vi vi).toBool then Val.word vi.toWord else Val.word []) =
            .word vi.toWord := by
          rw [evalBinOp_wordEq_self_toBool]; cases hvi : vi <;> simp [Val.toWord]
        rw [hw_eq] at hite_w
        have hlet_s := runsIn_letIn hget hite_w
        refine runsIn_mono ?_ hlet_s
        have hvi_i : valSize (.nat i) ≤ B + 1 := le_trans (valSize_nat_le i) (by omega)
        have hv_eq : valSize (evalBinOp .wordEq vi vi) = 1 := by
          cases hvi : vi <;> simp [evalBinOp, valSize]
        omega
      have hfl := runsIn_foldListProg (M := B) (fun j => .word (vs.getD j (.nat 0)).toWord)
        hcnt (fun j hj => by
          have hj' : j < vs.length := lt_of_lt_of_le hj (min_le_left _ _)
          have hmem : vs.getD j (.nat 0) ∈ vs := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; exact List.getElem_mem hj'
          have hmem_le : ∀ (ys : List Val), ∀ z ∈ ys, valSize z ≤ valSize (.list ys) := fun ys => by
            induction ys with
            | nil => intro _ hz; cases hz
            | cons y ys ihy =>
              intro z hz; rw [valSize_list_cons]
              rcases List.mem_cons.mp hz with rfl | htl
              · omega
              · exact le_trans (ihy z htl) (by omega)
          have hle1 := le_trans (hmem_le vs _ hmem) hvs_vs
          cases hgj : vs.getD j (.nat 0) with
          | word w => rw [hgj] at hle1; exact hle1
          | nat _ | bool _ | rat _ | pair _ _ | list _ => simp [Val.toWord, valSize]; omega)
        hf_step
      have hlist_eq : (List.range k).map (fun j => Val.word (vs.getD j (.nat 0)).toWord) =
          res.map Val.word := by
        rw [hres, List.map_map]
        apply List.ext_getElem
        · simp [k, Nat.min_comm]
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_range, List.getElem_take, Function.comp_apply]
          have hi' : i < vs.length := by simp [k] at hi1; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      rw [hlist_eq] at hfl
      refine runsIn_mono ?_ (runsIn_letIn hsim (runsIn_ite_true (runsIn_fst h1v0')
        (runsIn_letIn hsnd1 (runsIn_ite_true hlt0 hfl))))
      have h0 : valSize (.nat 0) = 1 := by simp [valSize]
      have hvs_c0 : valSize (evalBinOp .listCons (.nat 0) (.list vs)) = valSize (.list vs) + 2 := by
        simp only [evalBinOp, valSize_list_cons]; rw [h0]; omega
      have hvs_l0 : valSize (evalUnaryOp .listLen (evalBinOp .listCons (.nat 0) (.list vs))) ≤ B + 2 := by
        simp only [evalBinOp, evalUnaryOp, List.length_cons]
        exact le_trans (valSize_nat_le _) (by omega)
      have hvs_lvs : valSize (.nat vs.length) ≤ B + 1 := le_trans (valSize_nat_le _) (by omega)
      have hvs_t : valSize (.bool true) = 1 := valSize_bool true
      have hB4 : 4 * (B + 1) ≤ (B + 1) ^ 3 := by nlinarith
      have hk_mul : k * (10 * B + 20 + 2 * (k + 1) * (B + 1) + 16) ≤ 40 * (B + 1) ^ 3 := by
        have h1 : 2 * (k + 1) * (B + 1) ≤ 2 * (B + 1) ^ 2 := by
          calc 2 * (k + 1) * (B + 1) ≤ 2 * (B + 1) * (B + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
            _ = 2 * (B + 1) ^ 2 := by ring
        have h2 : 10 * B + 20 + 2 * (k + 1) * (B + 1) + 16 ≤ 40 * (B + 1) ^ 2 := by omega
        calc k * _ ≤ (B + 1) * (40 * (B + 1) ^ 2) := Nat.mul_le_mul (by omega) h2
          _ = 40 * (B + 1) ^ 3 := by ring
      clear hsim h1v0 h1v0' hsnd1 h2v0 h2v2 hcons0 hlen0 hlt0 hq2 hl2 hcnt hf_step hfl
      omega
    | nat n' | bool b' | word w' | rat q' | pair a' b' =>
      all_goals
        have hres : res = [] := by simp [res, hev]
        simp only [evalBinOp, evalUnaryOp] at hlt0
        rw [hres]; simp only [List.map_nil]
        refine runsIn_mono ?_ (runsIn_letIn hsim (runsIn_ite_true (runsIn_fst h1v0')
          (runsIn_letIn hsnd1 (runsIn_ite_false hlt0 (runsIn_nilList (fun _ => false) env2)))))
        have h0 : valSize (.nat 0) = 1 := by simp [valSize]
        have hvs_t : valSize (.bool true) = 1 := valSize_bool true
        have hvs_f : valSize (.bool false) = 1 := valSize_bool false
        have hvs_lt : valSize (.bool (decide (0 < 0))) = 1 := valSize_bool _
        omega

/-- Closed 1-argument `WordProg` computing `simE` from `[.pair (.pair (.nat code_e) (.nat fe))
(.pair (.word x) (.word bs))]`. -/
def simERawProg : WordProg :=
  .letIn (.simProg (.unop .fst (.unop .fst (.var 0)))
      (.unop .snd (.unop .fst (.var 0))) (.unop .snd (.var 0)))
    (.ite (.unop .fst (.var 0))
      (.ite (.unop .snd (.var 0)) (.constBool true) (.constBool false))
      (.constBool false))

/-- `simERawProg` is oracle-free. -/
theorem simERawProg_isOracleFree : simERawProg.IsOracleFree :=
  ⟨⟨trivial, trivial, trivial⟩, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩

/-- Linear fuel bound for `simERawProg`. -/
theorem runsIn_simERawProg (code_e fe : ℕ) (x : Word) (bs : List Bool) (B : ℕ)
    (_h1B : 1 ≤ B) (hcode : Nat.log 2 code_e ≤ B) (hfe : fe ≤ B)
    (hx : x.length ≤ B) (hbs : bs.length ≤ B) :
    let res : Bool :=
      match evalProgAux (fun _ => false) fe [.pair (.word x) (.word bs)] (decodeWordProg code_e) with
      | some ⟨(out, _), _⟩ => out.toBool
      | none => false
    RunsIn (fun _ => false) simERawProg
      [.pair (.pair (.nat code_e) (.nat fe)) (.pair (.word x) (.word bs))]
      (.bool res) (64 * (B + 1)) := by
  intro res
  set inp : Val := .pair (.pair (.nat code_e) (.nat fe)) (.pair (.word x) (.word bs))
  have hvs_c : valSize (.nat code_e) ≤ B + 1 := by simp [valSize]; omega
  have hvs_fe : valSize (.nat fe) ≤ B + 1 := le_trans (valSize_nat_le fe) (by omega)
  have hvs_x : valSize (.word x) ≤ B + 1 := by simp [valSize]; omega
  have hvs_bs : valSize (.word bs) ≤ B + 1 := by simp [valSize]; omega
  have hvs_p1 : valSize (.pair (.nat code_e) (.nat fe)) ≤ 2 * B + 3 := by rw [valSize_pair]; omega
  have hvs_p2 : valSize (.pair (.word x) (.word bs)) ≤ 2 * B + 3 := by rw [valSize_pair]; omega
  have hvs_inp : valSize inp ≤ 4 * B + 7 := by dsimp only [inp]; rw [valSize_pair]; omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hsim := runsIn_simProg_any (runsIn_fst (runsIn_fst hv0))
    (runsIn_snd (runsIn_fst hv0)) (runsIn_snd hv0)
  set simRes :=
    match evalProgAux (fun _ => false) fe [.pair (.word x) (.word bs)] (decodeWordProg code_e) with
    | some ⟨(out, _), _⟩ => Val.pair (.bool true) out
    | none => Val.pair (.bool false) (.nat 0)
  change RunsIn (fun _ => false) _ [inp] simRes
    (_ + _ + _ + fe + valSize simRes + 1) at hsim
  let env1 := [simRes, inp]
  have h1v0 : RunsIn (fun _ => false) (.var 0) env1 simRes (valSize simRes + 1) := runsIn_var_eq rfl
  cases hev : evalProgAux (fun _ => false) fe [.pair (.word x) (.word bs)] (decodeWordProg code_e) with
  | none =>
    have hsr : simRes = .pair (.bool false) (.nat 0) := by simp [simRes, hev]
    have hres : res = false := by simp [res, hev]
    have h1v0' : RunsIn (fun _ => false) (.var 0) env1 (.pair (.bool false) (.nat 0))
        (valSize simRes + 1) := hsr ▸ h1v0
    rw [hres]
    refine runsIn_mono ?_ (runsIn_letIn hsim
      (runsIn_ite_false (runsIn_fst h1v0') (runsIn_constBool _ env1 false)))
    have : valSize simRes = 3 := by rw [hsr, valSize_pair, valSize_bool]; simp [valSize]
    rw [valSize_bool]; omega
  | some r =>
    have hle_out := evalProgAux_valSize_le (fun _ => false) fe [.pair (.word x) (.word bs)]
      (decodeWordProg code_e) r hev
    rcases r with ⟨⟨out, rem⟩, hrem⟩; dsimp only at hle_out
    have hsr : simRes = .pair (.bool true) out := by simp [simRes, hev]
    have hres : res = out.toBool := by simp [res, hev]
    have h1v0' : RunsIn (fun _ => false) (.var 0) env1 (.pair (.bool true) out)
        (valSize simRes + 1) := hsr ▸ h1v0
    have hite_b := runsIn_ite_val (runsIn_snd h1v0')
      (fun _ => runsIn_constBool _ env1 true) (fun _ => runsIn_constBool _ env1 false)
    have hbv : (if out.toBool then Val.bool true else Val.bool false) = .bool res := by
      rw [hres]; cases out.toBool <;> rfl
    rw [hbv] at hite_b
    refine runsIn_mono ?_ (runsIn_letIn hsim (runsIn_ite_true (runsIn_fst h1v0') hite_b))
    have hvs_sr : valSize simRes ≤ B + 3 := by rw [hsr, valSize_pair, valSize_bool]; omega
    rw [valSize_bool]; omega

/-- Equivalence between `dedupWords (qs.filter p)` and a single fused `foldl` pass. -/
theorem dedupWords_filter_eq_foldl (qs : List Word) (p : Word → Bool) :
    dedupWords (qs.filter p) =
      qs.foldl (fun acc y => if p y && !acc.contains y then acc ++ [y] else acc) [] := by
  have hgen : ∀ (xs acc : List Word),
      (xs.filter p).foldl (fun a y => if a.contains y then a else a ++ [y]) acc =
        xs.foldl (fun a y => if p y && !a.contains y then a ++ [y] else a) acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.filter_cons, List.foldl_cons]
      cases hpx : p x with
      | false =>
        simp only [Bool.false_and, ↓reduceIte, Bool.false_eq_true]
        exact ih acc
      | true =>
        simp only [Bool.true_and, ↓reduceIte, List.foldl_cons]
        cases hc : acc.contains x with
        | true =>
          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
          exact ih acc
        | false =>
          simp only [↓reduceIte, Bool.not_false]
          exact ih (acc ++ [x])
  exact hgen qs []

/-- Closed 1-argument `WordProg` computing `shortQueries m qs` (`keepShort = true`) or
`longQueries m qs` (`keepShort = false`) from `[.pair (.pair (.bool keepShort) (.nat m))
(.list (qs.map Val.word))]`. -/
def dedupFilterProg : WordProg :=
  .foldNat (.unop .listLen (.unop .snd (.var 0))) .nilList
    (.letIn (.binop .listGet (.var 0) (.unop .snd (.var 2)))
      -- env: [y, i, acc, inp]
      (.ite (.binop .boolAnd
          (.ite (.unop .fst (.unop .fst (.var 3)))
            (.binop .natLe (.unop .wordLen (.var 0)) (.unop .snd (.unop .fst (.var 3))))
            (.binop .natLt (.unop .snd (.unop .fst (.var 3))) (.unop .wordLen (.var 0))))
          (.unop .boolNot
            (foldAnyProg (.unop .listLen (.var 2))
              (.binop .wordEq (.binop .listGet (.var 0) (.var 4)) (.var 2)))))
        (.binop .listAppend (.var 2) (.binop .listCons (.var 0) .nilList))
        (.var 2)))

/-- `dedupFilterProg` is oracle-free. -/
theorem dedupFilterProg_isOracleFree : dedupFilterProg.IsOracleFree := by
  simp [dedupFilterProg, foldAnyProg, WordProg.IsOracleFree]

/-- Quartic fuel bound for `dedupFilterProg`. -/
theorem runsIn_dedupFilterProg (keepShort : Bool) (m : ℕ) (qs : List Word) (B : ℕ)
    (h1B : 1 ≤ B) (hm : m ≤ B) (hql : qs.length ≤ B) (hwy : ∀ y ∈ qs, y.length ≤ B) :
    let res := if keepShort then shortQueries m qs else longQueries m qs
    RunsIn (fun _ => false) dedupFilterProg
      [.pair (.pair (.bool keepShort) (.nat m)) (.list (qs.map Val.word))]
      (.list (res.map Val.word)) (64 * (B + 1) ^ 4) := by
  intro res
  set inp : Val := .pair (.pair (.bool keepShort) (.nat m)) (.list (qs.map Val.word))
  let p : Word → Bool := fun y => if keepShort then decide (y.length ≤ m) else decide (m < y.length)
  let acc : ℕ → List Word := fun k =>
    (qs.take k).foldl (fun a y => if p y && !a.contains y then a ++ [y] else a) []
  have hacc_props : ∀ k ≤ qs.length,
      (acc k).length ≤ k ∧ ∀ y ∈ acc k, y.length ≤ B := by
    intro k hk; induction k with
    | zero => simp [acc]
    | succ k ih =>
      have hk' : k < qs.length := by omega
      have htake : qs.take (k + 1) = qs.take k ++ [qs[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk']; simp
      have hih := ih (by omega)
      dsimp only [acc] at hih ⊢
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs
      · refine ⟨by simp only [List.length_append, List.length_singleton]; exact Nat.succ_le_succ hih.1,
          fun y hy => ?_⟩
        rcases List.mem_append.mp hy with h1 | h2
        · exact hih.2 y h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hwy _ (List.getElem_mem hk')
      · exact ⟨Nat.le_succ_of_le hih.1, hih.2⟩
  have hvs_qs : valSize (.list (qs.map Val.word)) ≤ (B + 1) ^ 2 := by
    have := valSize_wordList_le qs B hwy; nlinarith
  have hvs_m : valSize (.nat m) ≤ B + 1 := le_trans (valSize_nat_le m) (by omega)
  have hvs_km : valSize (.pair (.bool keepShort) (.nat m)) ≤ B + 3 := by
    rw [valSize_pair, valSize_bool]; omega
  have hvs_inp : valSize inp ≤ (B + 1) ^ 2 + B + 4 := by
    dsimp only [inp]; rw [valSize_pair]; omega
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by nlinarith
  have hB2 : 2 * (B + 1) ^ 2 ≤ (B + 1) ^ 3 := by nlinarith
  have hB3 : 2 * (B + 1) ^ 3 ≤ (B + 1) ^ 4 := by nlinarith
  have hB_sq : 4 ≤ (B + 1) ^ 2 := by nlinarith
  have hB_cu : 8 ≤ (B + 1) ^ 3 := by nlinarith
  have hstep : ∀ i < qs.length,
      RunsIn (fun _ => false)
        (.letIn (.binop .listGet (.var 0) (.unop .snd (.var 2)))
          (.ite (.binop .boolAnd
              (.ite (.unop .fst (.unop .fst (.var 3)))
                (.binop .natLe (.unop .wordLen (.var 0)) (.unop .snd (.unop .fst (.var 3))))
                (.binop .natLt (.unop .snd (.unop .fst (.var 3))) (.unop .wordLen (.var 0))))
              (.unop .boolNot
                (foldAnyProg (.unop .listLen (.var 2))
                  (.binop .wordEq (.binop .listGet (.var 0) (.var 4)) (.var 2)))))
            (.binop .listAppend (.var 2) (.binop .listCons (.var 0) .nilList))
            (.var 2)))
        [.nat i, .list ((acc i).map Val.word), inp]
        (.list ((acc (i + 1)).map Val.word)) (32 * (B + 1) ^ 3) := by
    intro i hi
    set y := qs[i]
    have hy_len : y.length ≤ B := hwy y (List.getElem_mem hi)
    have hacc_i := hacc_props i (le_of_lt hi)
    have hacc_len : (acc i).length ≤ i := hacc_i.1
    have hvs_acc : valSize (.list ((acc i).map Val.word)) ≤ (B + 1) ^ 2 := by
      have := valSize_wordList_le (acc i) B hacc_i.2; nlinarith
    let envS := [Val.nat i, Val.list ((acc i).map Val.word), inp]
    have hv0 : RunsIn (fun _ => false) (.var 0) envS (.nat i) (valSize (.nat i) + 1) :=
      runsIn_var_eq rfl
    have hv2 : RunsIn (fun _ => false) (.var 2) envS inp (valSize inp + 1) := runsIn_var_eq rfl
    have hget := runsIn_listGet hv0 (runsIn_snd hv2)
    have hget_eq : (qs.map Val.word).getD i (.nat 0) = .word y := by
      have hi' : i < (qs.map Val.word).length := by simpa using hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', y]
    rw [hget_eq] at hget
    let envL := Val.word y :: envS
    have hlv0 : RunsIn (fun _ => false) (.var 0) envL (.word y) (valSize (.word y) + 1) :=
      runsIn_var_eq rfl
    have hlv2 : RunsIn (fun _ => false) (.var 2) envL (.list ((acc i).map Val.word))
        (valSize (.list ((acc i).map Val.word)) + 1) := runsIn_var_eq rfl
    have hlv3 : RunsIn (fun _ => false) (.var 3) envL inp (valSize inp + 1) := runsIn_var_eq rfl
    have hpy := runsIn_ite (runsIn_fst (runsIn_fst hlv3))
      (fun _ => runsIn_natLe (runsIn_wordLen hlv0) (runsIn_snd (runsIn_fst hlv3)))
      (fun _ => runsIn_natLt (runsIn_snd (runsIn_fst hlv3)) (runsIn_wordLen hlv0))
    have hpy_eq : (if keepShort then Val.bool (decide (y.length ≤ m))
        else Val.bool (decide (m < y.length))) = .bool (p y) := by
      dsimp only [p]; cases keepShort <;> rfl
    rw [hpy_eq] at hpy
    -- Membership scan via `foldAnyProg`
    let hasP : ℕ → Bool := fun j => decide ((acc i).getD j [] = y)
    have hscan := runsIn_foldAnyProg hasP (runsIn_listLen hlv2) (cp := 4 * (B + 1) ^ 2 + 8 * B + 20)
      (fun j hj b => by
        let envJ := Val.nat j :: Val.bool b :: envL
        have hjv0 : RunsIn (fun _ => false) (.var 0) envJ (.nat j) (valSize (.nat j) + 1) :=
          runsIn_var_eq rfl
        have hjv2 : RunsIn (fun _ => false) (.var 2) envJ (.word y) (valSize (.word y) + 1) :=
          runsIn_var_eq rfl
        have hjv4 : RunsIn (fun _ => false) (.var 4) envJ (.list ((acc i).map Val.word))
            (valSize (.list ((acc i).map Val.word)) + 1) := runsIn_var_eq rfl
        have hgj := runsIn_listGet hjv0 hjv4
        have hj' : j < (acc i).length := by simpa using hj
        have hgj_eq : ((acc i).map Val.word).getD j (.nat 0) = .word ((acc i).getD j []) := by
          have h1 : j < ((acc i).map Val.word).length := by simpa using hj'
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hj']
        rw [hgj_eq] at hgj
        refine runsIn_mono ?_ (runsIn_wordEq hgj hjv2)
        have hvs_j : valSize (.nat j) ≤ B + 1 := le_trans (valSize_nat_le j) (by omega)
        have hvs_y : valSize (.word y) ≤ B + 1 := by simp [valSize]; omega
        have hvs_aj : valSize (.word ((acc i).getD j [])) ≤ B + 1 := by
          have hmem : (acc i).getD j [] ∈ acc i := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; exact List.getElem_mem hj'
          have := hacc_i.2 _ hmem; simp only [valSize]; omega
        clear hv0 hv2 hget hlv0 hlv2 hlv3 hpy hjv0 hjv2 hjv4 hgj
        omega)
    have hcont_eq : (List.range ((acc i).map Val.word).length).any hasP = (acc i).contains y := by
      rw [List.length_map]
      cases hc : (acc i).contains y with
      | true =>
        have hmem : y ∈ acc i := List.contains_iff_mem.mp hc
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
        rw [List.any_eq_true]
        refine ⟨j, List.mem_range.mpr hj, ?_⟩
        simp [hasP, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hjeq]
      | false =>
        by_contra hne
        have htr : (List.range (acc i).length).any hasP = true := by
          cases h : (List.range (acc i).length).any hasP <;> simp_all
        rw [List.any_eq_true] at htr
        rcases htr with ⟨j, hj, hjeq⟩
        have hj' := List.mem_range.mp hj
        have heq : (acc i)[j] = y := by
          have := of_decide_eq_true hjeq
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] using this
        have hmem : y ∈ acc i := heq ▸ List.getElem_mem hj'
        have := List.contains_iff_mem.mpr hmem
        rw [this] at hc; cases hc
    rw [hcont_eq] at hscan
    have hcond := runsIn_boolAnd hpy (runsIn_boolNot hscan)
    have happ := runsIn_listAppend hlv2 (runsIn_listCons hlv0 (runsIn_nilList (fun _ => false) envL))
    have hite := runsIn_ite hcond (fun _ => happ) (fun _ => hlv2)
    have hacc_step : (if p y && !(acc i).contains y then
        Val.list ((acc i).map Val.word ++ [.word y])
        else Val.list ((acc i).map Val.word)) = .list ((acc (i + 1)).map Val.word) := by
      have htake : qs.take (i + 1) = qs.take i ++ [y] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp [y]
      have hstep_eq : acc (i + 1) = if p y && !(acc i).contains y then acc i ++ [y] else acc i := by
        dsimp only [acc]; rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep_eq]
      cases p y && !(acc i).contains y <;> simp
    rw [hacc_step] at hite
    have hlet := runsIn_letIn hget hite
    refine runsIn_mono ?_ hlet
    have hvs_i : valSize (.nat i) ≤ B + 1 := le_trans (valSize_nat_le i) (by omega)
    have hvs_y : valSize (.word y) ≤ B + 1 := by simp [valSize]; omega
    have hvs_yl : valSize (.nat y.length) ≤ B + 1 := le_trans (valSize_nat_le _) (by omega)
    have hvs_al : valSize (.nat ((acc i).map Val.word).length) ≤ B + 1 := by
      simp only [List.length_map]; exact le_trans (valSize_nat_le _) (by omega)
    have hvs_app : valSize (.list ((acc i).map Val.word ++ [.word y])) ≤ (B + 1) ^ 2 + B + 3 := by
      have := valSize_list_append ((acc i).map Val.word) [.word y]
      have h1 : valSize (.list [.word y]) = valSize (.word y) + 2 := by
        rw [valSize_list_cons]; simp [valSize]
      omega
    have hvs_nil : valSize (.list []) = 1 := by simp [valSize]
    have hvs_b : valSize (.bool keepShort) = 1 := valSize_bool _
    have hlen_acc : ((acc i).map Val.word).length ≤ B := by simp; omega
    have hscan_mul : ((acc i).map Val.word).length * (4 * (B + 1) ^ 2 + 8 * B + 20 + 6) ≤
        16 * (B + 1) ^ 3 := by
      have h1 : 4 * (B + 1) ^ 2 + 8 * B + 20 + 6 ≤ 16 * (B + 1) ^ 2 := by nlinarith
      calc ((acc i).map Val.word).length * _ ≤ (B + 1) * (16 * (B + 1) ^ 2) :=
            Nat.mul_le_mul (by omega) h1
        _ = 16 * (B + 1) ^ 3 := by ring
    clear hv0 hv2 hget hlv0 hlv2 hlv3 hpy hscan hcond happ hite hlet
    omega
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hcnt := runsIn_listLen (runsIn_snd hv0)
  have hfold := runsIn_foldNat_inv (fun k => .list ((acc k).map Val.word)) hcnt
    (by simpa [acc] using runsIn_nilList (fun _ => false) [inp])
    (fun i hi => hstep i (by simpa using hi))
  have hres_eq : acc (qs.map Val.word).length = res := by
    rw [List.length_map]
    have htake : qs.take qs.length = qs := List.take_length
    dsimp only [acc, res, shortQueries, longQueries]
    rw [htake, ← dedupWords_filter_eq_foldl]
    cases keepShort <;> rfl
  rw [hres_eq] at hfold
  refine runsIn_mono ?_ hfold
  have hvs_ql : valSize (.nat (qs.map Val.word).length) ≤ B + 1 := by
    simp only [List.length_map]; exact le_trans (valSize_nat_le _) (by omega)
  have hql_mul : (qs.map Val.word).length * (32 * (B + 1) ^ 3 + 1) ≤ 33 * (B + 1) ^ 4 := by
    have h1 : 32 * (B + 1) ^ 3 + 1 ≤ 33 * (B + 1) ^ 3 := by nlinarith
    calc (qs.map Val.word).length * _ ≤ (B + 1) * (33 * (B + 1) ^ 3) :=
          Nat.mul_le_mul (by simp; omega) h1
      _ = 33 * (B + 1) ^ 4 := by ring
  clear hv0 hcnt hfold hstep
  omega

/-- Closed 1-argument `WordProg` checking equality of two word lists from
`[.pair (.list (xs.map Val.word)) (.list (ys.map Val.word))]`. -/
def wordListEqProg : WordProg :=
  .ite (.binop .natEq (.unop .listLen (.unop .fst (.var 0))) (.unop .listLen (.unop .snd (.var 0))))
    (foldAllProg (.unop .listLen (.unop .fst (.var 0)))
      (.binop .wordEq
        (.binop .listGet (.var 0) (.unop .fst (.var 2)))
        (.binop .listGet (.var 0) (.unop .snd (.var 2)))))
    (.constBool false)

/-- `wordListEqProg` is oracle-free. -/
theorem wordListEqProg_isOracleFree : wordListEqProg.IsOracleFree := by
  simp [wordListEqProg, foldAllProg, WordProg.IsOracleFree]

/-- Cubic fuel bound for `wordListEqProg`. -/
theorem runsIn_wordListEqProg (xs ys : List Word) (B : ℕ) (h1B : 1 ≤ B)
    (hxl : xs.length ≤ B) (hyl : ys.length ≤ B)
    (hxs : ∀ w ∈ xs, w.length ≤ B) (hys : ∀ w ∈ ys, w.length ≤ B) :
    RunsIn (fun _ => false) wordListEqProg
      [.pair (.list (xs.map Val.word)) (.list (ys.map Val.word))]
      (.bool (decide (xs = ys))) (32 * (B + 1) ^ 3) := by
  set inp : Val := .pair (.list (xs.map Val.word)) (.list (ys.map Val.word))
  have hvs_x : valSize (.list (xs.map Val.word)) ≤ (B + 1) ^ 2 := by
    have := valSize_wordList_le xs B hxs; nlinarith
  have hvs_y : valSize (.list (ys.map Val.word)) ≤ (B + 1) ^ 2 := by
    have := valSize_wordList_le ys B hys; nlinarith
  have hvs_inp : valSize inp ≤ 2 * (B + 1) ^ 2 + 2 := by dsimp only [inp]; rw [valSize_pair]; nlinarith
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by nlinarith
  have hB2 : 2 * (B + 1) ^ 2 ≤ (B + 1) ^ 3 := by nlinarith
  have hB_sq : 4 ≤ (B + 1) ^ 2 := by nlinarith
  have hB_cu : 8 ≤ (B + 1) ^ 3 := by nlinarith
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hcond := runsIn_natEq (runsIn_listLen (runsIn_fst hv0)) (runsIn_listLen (runsIn_snd hv0))
  have hite := runsIn_ite hcond
    (fun hlen => by
      have hle : xs.length = ys.length := by
        have := of_decide_eq_true hlen; simpa using this
      let p : ℕ → Bool := fun i => decide (xs.getD i [] = ys.getD i [])
      have hall := runsIn_foldAllProg p (runsIn_listLen (runsIn_fst hv0))
        (cp := 8 * (B + 1) ^ 2 + 16)
        (fun i hi b => by
          let envS := [Val.nat i, Val.bool b, inp]
          have hsv0 : RunsIn (fun _ => false) (.var 0) envS (.nat i) (valSize (.nat i) + 1) :=
            runsIn_var_eq rfl
          have hsv2 : RunsIn (fun _ => false) (.var 2) envS inp (valSize inp + 1) := runsIn_var_eq rfl
          have hi' : i < xs.length := by simpa using hi
          have hiy : i < ys.length := hle ▸ hi'
          have hgx := runsIn_listGet hsv0 (runsIn_fst hsv2)
          have hgy := runsIn_listGet hsv0 (runsIn_snd hsv2)
          have hgx_eq : (xs.map Val.word).getD i (.nat 0) = .word (xs.getD i []) := by
            have h1 : i < (xs.map Val.word).length := by simpa using hi'
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hi']
          have hgy_eq : (ys.map Val.word).getD i (.nat 0) = .word (ys.getD i []) := by
            have h1 : i < (ys.map Val.word).length := by simpa using hiy
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hiy]
          rw [hgx_eq] at hgx; rw [hgy_eq] at hgy
          refine runsIn_mono ?_ (runsIn_wordEq hgx hgy)
          have hvs_i : valSize (.nat i) ≤ B + 1 := le_trans (valSize_nat_le i) (by omega)
          have hvs_xi : valSize (.word (xs.getD i [])) ≤ B + 1 := by
            have hm : xs.getD i [] ∈ xs := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem hi'
            have := hxs _ hm; simp only [valSize]; omega
          have hvs_yi : valSize (.word (ys.getD i [])) ≤ B + 1 := by
            have hm : ys.getD i [] ∈ ys := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiy]; exact List.getElem_mem hiy
            have := hys _ hm; simp only [valSize]; omega
          nlinarith)
      have hall_eq : (List.range (xs.map Val.word).length).all p = decide (xs = ys) := by
        rw [List.length_map]
        by_cases heq : xs = ys
        · subst heq; simp [p]
        · simp only [heq, decide_false]
          rw [List.all_eq_false]
          by_contra hne
          push Not at hne
          apply heq
          apply List.ext_getElem hle
          intro i hi1 hi2
          have hpi' := of_decide_eq_true (hne i (List.mem_range.mpr hi1))
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
            List.getElem?_eq_getElem hi2] using hpi'
      rw [hall_eq] at hall
      exact hall)
    (fun _ => runsIn_constBool (fun _ => false) [inp] false)
  have hval_eq : (if decide ((xs.map Val.word).length = (ys.map Val.word).length) then
      Val.bool (decide (xs = ys)) else Val.bool false) = .bool (decide (xs = ys)) := by
    by_cases h : xs.length = ys.length
    · simp [h]
    · have hne : xs ≠ ys := fun heq => h (congrArg List.length heq)
      simp [h, hne]
  rw [hval_eq] at hite
  refine runsIn_mono ?_ hite
  have hvs_xl : valSize (.nat (xs.map Val.word).length) ≤ B + 1 := by
    simp only [List.length_map]; exact le_trans (valSize_nat_le _) (by omega)
  have hvs_yl : valSize (.nat (ys.map Val.word).length) ≤ B + 1 := by
    simp only [List.length_map]; exact le_trans (valSize_nat_le _) (by omega)
  have hvs_f : valSize (.bool false) = 1 := valSize_bool false
  have hmul : (xs.map Val.word).length * (8 * (B + 1) ^ 2 + 16 + 6) ≤ 14 * (B + 1) ^ 3 := by
    have h1 : 8 * (B + 1) ^ 2 + 16 + 6 ≤ 14 * (B + 1) ^ 2 := by nlinarith
    calc (xs.map Val.word).length * _ ≤ (B + 1) * (14 * (B + 1) ^ 2) :=
          Nat.mul_le_mul (by simp; omega) h1
      _ = 14 * (B + 1) ^ 3 := by ring
  have hmax_le : max (valSize inp + 1 + valSize (.list (xs.map Val.word)) + 1 +
      valSize (.nat (xs.map Val.word).length) + 1 + 2 +
      (xs.map Val.word).length * (8 * (B + 1) ^ 2 + 16 + 6) + 1) 2 ≤
      20 * (B + 1) ^ 3 := by
    have h1 : valSize inp + 1 + valSize (.list (xs.map Val.word)) + 1 +
        valSize (.nat (xs.map Val.word).length) + 1 + 2 +
        (xs.map Val.word).length * (8 * (B + 1) ^ 2 + 16 + 6) + 1 ≤ 20 * (B + 1) ^ 3 := by
      clear hv0 hcond hite; omega
    omega
  clear hv0 hcond hite
  omega

/-- Exact characterization of `List.idxOf` on `Word` lists via `(List.range xs.length).find?`. -/
theorem idxOf_eq_range_find (xs : List Word) (y : Word) :
    xs.idxOf y = ((List.range xs.length).find? (fun j => decide (xs.getD j [] = y))).getD xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.idxOf_cons, List.length_cons]
    cases h : (a == y) with
    | true =>
      have ha : a = y := beq_iff_eq.mp h
      subst ha
      simp only [List.range_succ_eq_map, List.find?_cons, List.getD_cons_zero, decide_true,
        Option.getD_some, ↓reduceIte]
    | false =>
      have hne : a ≠ y := fun heq => by have := beq_iff_eq.mpr heq; rw [this] at h; cases h
      simp only [List.range_succ_eq_map, List.find?_cons, List.getD_cons_zero, hne, decide_false,
        List.find?_map, ih]
      have hfn : ((fun j => decide ((a :: xs).getD j [] = y)) ∘ Nat.succ) =
          (fun j => decide (xs.getD j [] = y)) := by
        funext j; simp
      rw [hfn]
      cases (List.range xs.length).find? (fun j => decide (xs.getD j [] = y)) <;> simp

/-- Helper `WordProg` expression for `maskBit maskExpr idxExpr`. -/
def maskBitExpr (maskExpr idxExpr : WordProg) : WordProg :=
  .binop .natEq
    (.binop .natMod (.binop .natDiv maskExpr (.unop .natPow2 idxExpr)) (.constNat 2))
    (.constNat 1)

/-- `maskBitExpr` is oracle-free whenever its arguments are. -/
theorem maskBitExpr_isOracleFree {m i : WordProg} (hm : m.IsOracleFree) (hi : i.IsOracleFree) :
    (maskBitExpr m i).IsOracleFree :=
  ⟨⟨⟨hm, hi⟩, trivial⟩, trivial⟩

/-- `RunsIn` rule for `maskBitExpr`. -/
theorem runsIn_maskBitExpr {H : Oracle} {env : List Val} {mExpr iExpr : WordProg}
    {mask idx cm ci : ℕ} (hm : RunsIn H mExpr env (.nat mask) cm)
    (hi : RunsIn H iExpr env (.nat idx) ci) :
    RunsIn H (maskBitExpr mExpr iExpr) env (.bool (maskBit mask idx))
      (cm + ci + idx + 2 * (Nat.log 2 mask + 1) + 20) := by
  have hp := runsIn_natPow2 hi
  have hd := runsIn_natDiv hm hp
  have hmod := runsIn_natMod hd (runsIn_constNat H env 2)
  have heq := runsIn_natEq hmod (runsIn_constNat H env 1)
  change RunsIn H (maskBitExpr mExpr iExpr) env (.bool (maskBit mask idx)) _ at heq
  refine runsIn_mono ?_ heq
  have h1 : valSize (.nat (2 ^ idx)) = idx + 1 := valSize_nat_pow2 idx
  have h2 : valSize (.nat (mask / 2 ^ idx)) ≤ Nat.log 2 mask + 1 := by
    simp only [valSize]; have := Nat.log_mono_right (b := 2) (Nat.div_le_self mask (2 ^ idx)); omega
  have h3 : valSize (.nat (mask / 2 ^ idx % 2)) ≤ 2 := by
    have : mask / 2 ^ idx % 2 < 2 := Nat.mod_lt _ (by omega)
    exact le_trans (valSize_nat_le _) (by omega)
  have h4 : valSize (.nat 2) ≤ 3 := valSize_nat_le 2
  have h5 : valSize (.nat 1) = 1 := by simp [valSize]
  omega

/-- Closed 1-argument `WordProg` computing `combineQueryAnswers m qs zMask uMask` from
`[.pair (.pair (.nat m) (.list (qs.map Val.word)))
  (.pair (.pair (.list (qs_s.map Val.word)) (.list (qs_l.map Val.word)))
    (.pair (.nat zMask) (.nat uMask)))]`
where `qs_s = shortQueries m qs` and `qs_l = longQueries m qs`. -/
def combineAnswersProg : WordProg :=
  foldWordProg (.unop .listLen (.unop .snd (.unop .fst (.var 0))))
    (.letIn (.binop .listGet (.var 0) (.unop .snd (.unop .fst (.var 2))))
      -- env: [y, i, acc, inp]
      (.ite (.binop .natLe (.unop .wordLen (.var 0)) (.unop .fst (.unop .fst (.var 3))))
        (maskBitExpr
          (.unop .fst (.unop .snd (.unop .snd (.var 3))))
          (foldFindProg (.unop .listLen (.unop .fst (.unop .fst (.unop .snd (.var 3)))))
            (.binop .wordEq
              (.binop .listGet (.var 0) (.unop .fst (.unop .fst (.unop .snd (.var 6)))))
              (.var 3))))
        (maskBitExpr
          (.unop .snd (.unop .snd (.unop .snd (.var 3))))
          (foldFindProg (.unop .listLen (.unop .snd (.unop .fst (.unop .snd (.var 3)))))
            (.binop .wordEq
              (.binop .listGet (.var 0) (.unop .snd (.unop .fst (.unop .snd (.var 6)))))
              (.var 3))))))

/-- `combineAnswersProg` is oracle-free. -/
theorem combineAnswersProg_isOracleFree : combineAnswersProg.IsOracleFree := by
  simp [combineAnswersProg, foldWordProg, foldFindProg, maskBitExpr, WordProg.IsOracleFree]

/-- Quartic fuel bound for `combineAnswersProg`. -/
theorem runsIn_combineAnswersProg (m : ℕ) (qs : List Word) (zMask uMask B : ℕ)
    (h1B : 1 ≤ B) (hm : m ≤ B) (hql : qs.length ≤ B) (hwy : ∀ y ∈ qs, y.length ≤ B)
    (hz : Nat.log 2 zMask ≤ B) (hu : Nat.log 2 uMask ≤ B) :
    let qs_s := shortQueries m qs
    let qs_l := longQueries m qs
    RunsIn (fun _ => false) combineAnswersProg
      [.pair (.pair (.nat m) (.list (qs.map Val.word)))
        (.pair (.pair (.list (qs_s.map Val.word)) (.list (qs_l.map Val.word)))
          (.pair (.nat zMask) (.nat uMask)))]
      (.word (combineQueryAnswers m qs zMask uMask)) (128 * (B + 1) ^ 4) := by
  intro qs_s qs_l
  have hsp := shortLongQueries_spec m qs
  have hqsl : qs_s.length ≤ B := le_trans hsp.2.1 hql
  have hqll : qs_l.length ≤ B := le_trans hsp.2.2.2.2.1 hql
  have hw_s : ∀ y ∈ qs_s, y.length ≤ B := fun y hy => hwy y ((hsp.2.2.1 y).mp hy).1
  have hw_l : ∀ y ∈ qs_l, y.length ≤ B := fun y hy => hwy y ((hsp.2.2.2.2.2 y).mp hy).1
  clear hsp
  let vq : Val := .list (qs.map Val.word)
  let vs : Val := .list (qs_s.map Val.word)
  let vl : Val := .list (qs_l.map Val.word)
  let p1 : Val := .pair (.nat m) vq
  let p2a : Val := .pair vs vl
  let p2b : Val := .pair (.nat zMask) (.nat uMask)
  let p2 : Val := .pair p2a p2b
  let inp : Val := .pair p1 p2
  have hvs_q : valSize vq ≤ (B + 1) ^ 2 := by have := valSize_wordList_le qs B hwy; nlinarith
  have hvs_s : valSize vs ≤ (B + 1) ^ 2 := by have := valSize_wordList_le qs_s B hw_s; nlinarith
  have hvs_l : valSize vl ≤ (B + 1) ^ 2 := by have := valSize_wordList_le qs_l B hw_l; nlinarith
  have hvs_m : valSize (.nat m) ≤ B + 1 := le_trans (valSize_nat_le m) (by omega)
  have hvs_z : valSize (.nat zMask) ≤ B + 1 := by simp [valSize]; omega
  have hvs_u : valSize (.nat uMask) ≤ B + 1 := by simp [valSize]; omega
  have hvs_p1 : valSize p1 ≤ (B + 1) ^ 2 + B + 2 := by dsimp only [p1]; rw [valSize_pair]; omega
  have hvs_p2a : valSize p2a ≤ 2 * (B + 1) ^ 2 + 1 := by dsimp only [p2a]; rw [valSize_pair]; omega
  have hvs_p2b : valSize p2b ≤ 2 * B + 3 := by dsimp only [p2b]; rw [valSize_pair]; omega
  have hvs_p2 : valSize p2 ≤ 2 * (B + 1) ^ 2 + 2 * B + 5 := by dsimp only [p2]; rw [valSize_pair]; omega
  have hvs_inp : valSize inp ≤ 3 * (B + 1) ^ 2 + 3 * B + 8 := by dsimp only [inp]; rw [valSize_pair]; omega
  simp only [inp, p1, p2, p2a, p2b, vq, vs, vl] at hvs_q hvs_s hvs_l hvs_p1 hvs_p2a hvs_p2b hvs_p2 hvs_inp
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by nlinarith
  have hB2 : 2 * (B + 1) ^ 2 ≤ (B + 1) ^ 3 := by nlinarith
  have hB3 : 2 * (B + 1) ^ 3 ≤ (B + 1) ^ 4 := by nlinarith
  have hB_sq : 4 ≤ (B + 1) ^ 2 := by nlinarith
  have hB_cu : 8 ≤ (B + 1) ^ 3 := by nlinarith
  let f : ℕ → Bool := fun i =>
    let y := qs.getD i []
    if y.length ≤ m then maskBit zMask (qs_s.idxOf y) else maskBit uMask (qs_l.idxOf y)
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hcnt := runsIn_listLen (runsIn_snd (runsIn_fst hv0))
  have hfw := runsIn_foldWordProg f hcnt (cb := 80 * (B + 1) ^ 3)
    (fun i hi w _ => by
      have hi' : i < qs.length := by simpa using hi
      set y := qs.getD i []
      have hy_mem : y ∈ qs := by
        dsimp only [y]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
        exact List.getElem_mem hi'
      have hy_len : y.length ≤ B := hwy y hy_mem
      let envS := [Val.nat i, Val.word w, inp]
      have hsv0 : RunsIn (fun _ => false) (.var 0) envS (.nat i) (valSize (.nat i) + 1) :=
        runsIn_var_eq rfl
      have hsv2 : RunsIn (fun _ => false) (.var 2) envS inp (valSize inp + 1) := runsIn_var_eq rfl
      have hget := runsIn_listGet hsv0 (runsIn_snd (runsIn_fst hsv2))
      have hget_eq : (qs.map Val.word).getD i (.nat 0) = .word y := by
        have h1 : i < (qs.map Val.word).length := by simpa using hi'
        simp [y, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hi']
      rw [hget_eq] at hget
      let envL := Val.word y :: envS
      have hlv0 : RunsIn (fun _ => false) (.var 0) envL (.word y) (valSize (.word y) + 1) :=
        runsIn_var_eq rfl
      have hlv3 : RunsIn (fun _ => false) (.var 3) envL inp (valSize inp + 1) := runsIn_var_eq rfl
      have hcond := runsIn_natLe (runsIn_wordLen hlv0) (runsIn_fst (runsIn_fst hlv3))
      -- Shared helper for `foldFindProg` on either `qs_s` (`fst`) or `qs_l` (`snd`).
      have hfind_gen : ∀ (useS : Bool),
          let tgt := if useS then qs_s else qs_l
          let getList := fun v : WordProg =>
            if useS then WordProg.unop .fst (.unop .fst (.unop .snd v))
            else WordProg.unop .snd (.unop .fst (.unop .snd v))
          RunsIn (fun _ => false)
            (foldFindProg (.unop .listLen (getList (.var 3)))
              (.binop .wordEq (.binop .listGet (.var 0) (getList (.var 6))) (.var 3)))
            envL (.nat (tgt.idxOf y)) (48 * (B + 1) ^ 3) := by
        intro useS
        dsimp only
        let tgt := if useS then qs_s else qs_l
        have htl : tgt.length ≤ B := by dsimp only [tgt]; cases useS <;> assumption
        have htw : ∀ w ∈ tgt, w.length ≤ B := by dsimp only [tgt]; cases useS <;> assumption
        have hvs_t : valSize (.list (tgt.map Val.word)) ≤ (B + 1) ^ 2 := by
          dsimp only [tgt]; cases useS <;> assumption
        have hgetL : ∀ {env : List Val} {v : WordProg} {c : ℕ},
            RunsIn (fun _ => false) v env inp c →
            RunsIn (fun _ => false)
              (if useS then WordProg.unop .fst (.unop .fst (.unop .snd v))
                else WordProg.unop .snd (.unop .fst (.unop .snd v)))
              env (.list (tgt.map Val.word))
              (c + valSize p2 + 1 + valSize p2a + 1 +
                valSize (.list (tgt.map Val.word)) + 1) := by
          intro env v c hv
          dsimp only [tgt]
          cases useS
          · simpa [p2, p2a, vl] using runsIn_snd (runsIn_fst (runsIn_snd hv))
          · simpa [p2, p2a, vs] using runsIn_fst (runsIn_fst (runsIn_snd hv))
        have hff := runsIn_foldFindProg
          (predExpr := .binop .wordEq
            (.binop .listGet (.var 0)
              (if useS then WordProg.unop .fst (.unop .fst (.unop .snd (.var 6)))
                else WordProg.unop .snd (.unop .fst (.unop .snd (.var 6)))))
            (.var 3))
          (fun j => decide (tgt.getD j [] = y))
          (runsIn_listLen (hgetL hlv3))
          (cp := 24 * (B + 1) ^ 2)
          (fun j hj => by
            have hj' : j < tgt.length := by simpa using hj
            let envJ := Val.nat j :: Val.nat (tgt.map Val.word).length ::
              Val.nat (tgt.map Val.word).length :: envL
            have hjv0 : RunsIn (fun _ => false) (.var 0) envJ (.nat j) (valSize (.nat j) + 1) := runsIn_var_eq rfl
            have hjv3 : RunsIn (fun _ => false) (.var 3) envJ (.word y) (valSize (.word y) + 1) := runsIn_var_eq rfl
            have hjv6 : RunsIn (fun _ => false) (.var 6) envJ inp (valSize inp + 1) := runsIn_var_eq rfl
            have hgj := runsIn_listGet hjv0 (hgetL hjv6)
            have hgj_eq : (tgt.map Val.word).getD j (.nat 0) = .word (tgt.getD j []) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj',
                Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hj', Option.getD_some]
            rw [hgj_eq] at hgj
            refine runsIn_mono ?_ (runsIn_wordEq hgj hjv3)
            have h1 : valSize (.nat j) ≤ B + 1 := le_trans (valSize_nat_le j) (by omega)
            have h2 : valSize (.word y) ≤ B + 1 := by simp only [valSize]; omega
            have h3 : valSize (.word (tgt.getD j [])) ≤ B + 1 := by
              have hm' : tgt.getD j [] ∈ tgt := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
                exact List.getElem_mem hj'
              have := htw _ hm'; simp only [valSize]; omega
            clear hv0 hcnt hsv0 hsv2 hget hlv0 hlv3 hcond hgetL hjv0 hjv3 hjv6 hgj hgj_eq f hwy
              hw_s hw_l htw
            simp only [inp, p1, p2, p2a, p2b, vq, vs, vl]; omega)
        have hidx_eq : ((List.range (tgt.map Val.word).length).find?
            (fun j => decide (tgt.getD j [] = y))).getD (tgt.map Val.word).length = tgt.idxOf y := by
          rw [List.length_map]; exact (idxOf_eq_range_find tgt y).symm
        rw [hidx_eq] at hff; refine runsIn_mono ?_ hff
        have h1 : valSize (.nat (tgt.map Val.word).length) ≤ B + 1 := by
          rw [List.length_map]; exact le_trans (valSize_nat_le _) (by omega)
        have h2 : (tgt.map Val.word).length ≤ B := by rw [List.length_map]; exact htl
        have h3 : (tgt.map Val.word).length *
            (24 * (B + 1) ^ 2 + 4 * (tgt.map Val.word).length + 14) ≤ 32 * (B + 1) ^ 3 := by
          clear hv0 hcnt hsv0 hsv2 hget hlv0 hlv3 hcond hgetL hff hidx_eq f hwy hw_s hw_l htw
          have ha : 24 * (B + 1) ^ 2 + 4 * (tgt.map Val.word).length + 14 ≤ 32 * (B + 1) ^ 2 := by omega
          calc (tgt.map Val.word).length * _ ≤ (B + 1) * (32 * (B + 1) ^ 2) :=
                Nat.mul_le_mul (Nat.le_succ_of_le h2) ha
            _ = 32 * (B + 1) ^ 3 := by ring
        clear hv0 hcnt hsv0 hsv2 hget hlv0 hlv3 hcond hgetL hff hidx_eq f hwy hw_s hw_l htw
        simp only [inp, p1, p2, p2a, p2b, vq, vs, vl]; omega
      have hfind_s := hfind_gen true
      have hfind_l := hfind_gen false
      simp only [↓reduceIte, Bool.false_eq_true] at hfind_s hfind_l
      have hite := runsIn_ite hcond
        (fun _ => runsIn_maskBitExpr (runsIn_fst (runsIn_snd (runsIn_snd hlv3))) hfind_s)
        (fun _ => runsIn_maskBitExpr (runsIn_snd (runsIn_snd (runsIn_snd hlv3))) hfind_l)
      have hval_eq : (if decide (y.length ≤ m) then Val.bool (maskBit zMask (qs_s.idxOf y))
          else Val.bool (maskBit uMask (qs_l.idxOf y))) = .bool (f i) := by
        dsimp only [f, y]
        by_cases h : (qs.getD i []).length ≤ m
        · simp only [h, decide_true, ↓reduceIte]
        · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true]
      rw [hval_eq] at hite
      have hlet := runsIn_letIn hget hite
      refine runsIn_mono ?_ hlet
      have h1 : valSize (.nat i) ≤ B + 1 := le_trans (valSize_nat_le i) (by omega)
      have h2 : valSize (.word y) ≤ B + 1 := by simp only [valSize]; omega
      have h3 : valSize (.nat y.length) ≤ B + 1 := le_trans (valSize_nat_le _) (by omega)
      have h4 : qs_s.idxOf y ≤ B := le_trans List.idxOf_le_length hqsl
      have h5 : qs_l.idxOf y ≤ B := le_trans List.idxOf_le_length hqll
      clear hv0 hcnt hsv0 hsv2 hget hlv0 hlv3 hcond hfind_gen hfind_s hfind_l hite hlet hval_eq
        hget_eq f hwy hw_s hw_l
      simp only [inp, p1, p2, p2a, p2b, vq, vs, vl]
      omega)
  have hres_eq : (List.range (qs.map Val.word).length).map f =
      combineQueryAnswers m qs zMask uMask := by
    rw [List.length_map]; unfold combineQueryAnswers
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, f]
      have hi' : i < qs.length := by simpa using hi1
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', qs_s, qs_l]
  rw [hres_eq] at hfw
  refine runsIn_mono ?_ hfw
  clear hv0 hcnt hfw hres_eq f hwy hw_s hw_l
  have hqlen : (qs.map Val.word).length ≤ B := by rw [List.length_map]; exact hql
  have h1 : valSize (.nat (qs.map Val.word).length) ≤ B + 1 :=
    le_trans (valSize_nat_le _) (Nat.succ_le_succ hqlen)
  have hmul : (qs.map Val.word).length *
      (80 * (B + 1) ^ 3 + 2 * (qs.map Val.word).length + 12) ≤ 96 * (B + 1) ^ 4 := by
    have ha : 80 * (B + 1) ^ 3 + 2 * (qs.map Val.word).length + 12 ≤ 96 * (B + 1) ^ 3 := by omega
    calc (qs.map Val.word).length * _ ≤ (B + 1) * (96 * (B + 1) ^ 3) :=
          Nat.mul_le_mul (Nat.le_succ_of_le hqlen) ha
      _ = 96 * (B + 1) ^ 4 := by ring
  simp only [inp, p1, p2, p2a, p2b, vq, vs, vl]
  omega

/-- Closed 1-argument `WordProg` computing `querySubsetMartingale qs P w` from
`[.pair (.pair (.list (qs.map Val.word)) (.word truthBits)) (.word w)]`, where
`truthBits.length = 2 ^ qs.length` encodes `P` via `maskOfBits`. Precomputes `knownBits` and
`ansBits` in one pass over `qs` so `w` is only read `qs.length` times. -/
def querySubsetMartProg : WordProg :=
  .letIn (foldWordProg (.unop .listLen (.unop .fst (.unop .fst (.var 0))))
      (.binop .natLt
        (.unop .wordToNat (.binop .listGet (.var 0) (.unop .fst (.unop .fst (.var 2)))))
        (.unop .wordLen (.unop .snd (.var 2)))))
    -- env: [knownBits, inp]
    (.letIn (foldWordProg (.unop .listLen (.unop .fst (.unop .fst (.var 1))))
        (.binop .wordGet
          (.unop .wordToNat (.binop .listGet (.var 0) (.unop .fst (.unop .fst (.var 3)))))
          (.unop .snd (.var 3))))
      -- env: [ansBits, knownBits, inp]
      (.letIn (foldCountProg (.unop .wordLen (.unop .snd (.unop .fst (.var 2))))
          (.binop .wordGet (.var 0) (.unop .snd (.unop .fst (.var 4)))))
        -- env: [total, ansBits, knownBits, inp]
        (.ite (.unop .natIsZero (.var 0))
          (.unop .ratOfNat (.constNat 1))
          (.letIn (foldCountProg (.unop .listLen (.unop .fst (.unop .fst (.var 3))))
              (.binop .wordGet (.var 0) (.var 4)))
            -- env: [known, total, ansBits, knownBits, inp]
            (.letIn (foldCountProg (.unop .wordLen (.unop .snd (.unop .fst (.var 4))))
                (.binop .boolAnd
                  (.binop .wordGet (.var 0) (.unop .snd (.unop .fst (.var 6))))
                  (foldAllProg (.unop .listLen (.unop .fst (.unop .fst (.var 6))))
                    (.binop .boolOr
                      (.unop .boolNot (.binop .wordGet (.var 0) (.var 7)))
                      (.binop .boolEq
                        (maskBitExpr (.var 2) (.var 0))
                        (.binop .wordGet (.var 0) (.var 6)))))))
              -- env: [matchCnt, known, total, ansBits, knownBits, inp]
              (.binop .ratDiv
                (.binop .ratMul
                  (.unop .ratOfNat (.unop .natPow2 (.var 1)))
                  (.unop .ratOfNat (.var 0)))
                (.unop .ratOfNat (.var 2))))))))

/-- `querySubsetMartProg` is oracle-free. -/
theorem querySubsetMartProg_isOracleFree : querySubsetMartProg.IsOracleFree := by
  simp [querySubsetMartProg, foldWordProg, foldCountProg, foldAllProg, maskBitExpr,
    WordProg.IsOracleFree]

/-- Exact bitmask bijection identity connecting `Finset.card` counts over `Fin qs.length → Bool`
to `List.range (2 ^ qs.length)` filter counts. -/
theorem finset_mask_card_eq_range_filter (k : ℕ) (P : (Fin k → Bool) → Bool) :
    (Finset.univ.filter fun u : Fin k → Bool => P u = true).card =
      ((List.range (2 ^ k)).filter fun m => P (fun j => maskBit m j.1)).length := by
  have hinj : Function.Injective (maskOfBits k) := fun u₁ u₂ heq => funext fun j => by
    have h1 := (maskOfBits_spec k u₁).2.1 j
    have h2 := (maskOfBits_spec k u₂).2.1 j
    rw [← h1, heq, h2]
  let emb : (Fin k → Bool) ↪ ℕ := ⟨maskOfBits k, hinj⟩
  rw [← Finset.card_map emb]
  have hnd : ((List.range (2 ^ k)).filter fun m => P (fun j => maskBit m j.1)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext m
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
    Function.Embedding.coeFn_mk, List.mem_toFinset, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(maskOfBits_spec k u).1, ?_⟩
    have hfun : (fun j : Fin k => maskBit (maskOfBits k u) j.1) = u :=
      funext fun j => (maskOfBits_spec k u).2.1 j
    rwa [hfun]
  · rintro ⟨hlt, hP⟩
    exact ⟨fun j => maskBit m j.1, hP, (maskOfBits_spec k (fun _ => false)).2.2 m hlt⟩

/-- Fuel bound for `querySubsetMartProg` that is linear in `w.length` and polynomial in `B`,
making it usable simultaneously in `p`-time and `p₂`-time martingales. -/
theorem runsIn_querySubsetMartProg (qs : List Word) (P : (Fin qs.length → Bool) → Bool)
    (truthBits : Word) (w : List Bool) (B : ℕ) (h1B : 1 ≤ B)
    (h2q : 2 ^ qs.length ≤ B) (hwy : ∀ y ∈ qs, y.length ≤ B)
    (htb_len : truthBits.length = 2 ^ qs.length)
    (htb_eq : ∀ m < 2 ^ qs.length, truthBits.getD m false = P (fun j => maskBit m j.1)) :
    RunsIn (fun _ => false) querySubsetMartProg
      [.pair (.pair (.list (qs.map Val.word)) (.word truthBits)) (.word w)]
      (.rat (querySubsetMartingale qs P w))
      (256 * (B + 1) ^ 4 + 32 * (B + 1) * (w.length + 1)) := by
  let k := qs.length
  have hk_le : k ≤ B := le_trans (nat_le_two_pow k) h2q
  have htb_le : truthBits.length ≤ B := htb_len ▸ h2q
  let vq : Val := .list (qs.map Val.word)
  let p1 : Val := .pair vq (.word truthBits)
  let inp : Val := .pair p1 (.word w)
  have hvs_q : valSize vq ≤ (B + 1) ^ 2 := by
    have := valSize_wordList_le qs B hwy; nlinarith
  have hvs_tb : valSize (.word truthBits) ≤ B + 1 := by simp [valSize]; omega
  have hvs_p1 : valSize p1 ≤ (B + 1) ^ 2 + B + 2 := by dsimp only [p1]; rw [valSize_pair]; omega
  have hvs_w : valSize (.word w) = w.length + 1 := by simp [valSize]
  have hvs_inp : valSize inp ≤ (B + 1) ^ 2 + B + w.length + 4 := by
    dsimp only [inp]; rw [valSize_pair, hvs_w]; omega
  have hvs_wtn : ∀ y ∈ qs, valSize (.nat (wordToNat y)) ≤ B + 2 := fun y hy => by
    have hb := (wordToNat_bounds y).2
    have hyl := hwy y hy
    have hpow : 2 ^ (y.length + 1) ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hlog : Nat.log 2 (wordToNat y) ≤ B + 1 := by
      have hle : wordToNat y ≤ 2 ^ (B + 1) := by omega
      have := Nat.log_mono_right (b := 2) hle
      rwa [Nat.log_pow (by omega : 1 < 2)] at this
    simp only [valSize]; omega
  have hB1 : 2 * (B + 1) ≤ (B + 1) ^ 2 := by nlinarith
  have hB2 : 2 * (B + 1) ^ 2 ≤ (B + 1) ^ 3 := by nlinarith
  have hB3 : 2 * (B + 1) ^ 3 ≤ (B + 1) ^ 4 := by nlinarith
  have hB_sq : 4 ≤ (B + 1) ^ 2 := by nlinarith
  have hB_cu : 8 ≤ (B + 1) ^ 3 := by nlinarith
  -- Step 1: `knownBits`
  let kbFn : ℕ → Bool := fun j => decide (wordToNat (qs.getD j []) < w.length)
  let knownBits : Word := (List.range k).map kbFn
  have hv0 : RunsIn (fun _ => false) (.var 0) [inp] inp (valSize inp + 1) := runsIn_var_eq rfl
  have hkb := runsIn_foldWordProg kbFn (runsIn_listLen (runsIn_fst (runsIn_fst hv0)))
    (cb := 6 * (B + 1) ^ 2 + 4 * w.length + 12 * B + 32)
    (fun j hj w_acc _ => by
      have hj' : j < k := by simpa using hj
      let envJ := [Val.nat j, Val.word w_acc, inp]
      have hjv0 : RunsIn (fun _ => false) (.var 0) envJ (.nat j) (valSize (.nat j) + 1) :=
        runsIn_var_eq rfl
      have hjv2 : RunsIn (fun _ => false) (.var 2) envJ inp (valSize inp + 1) := runsIn_var_eq rfl
      have hgj := runsIn_listGet hjv0 (runsIn_fst (runsIn_fst hjv2))
      have hgj_eq : (qs.map Val.word).getD j (.nat 0) = .word (qs.getD j []) := by
        have h1 : j < (qs.map Val.word).length := by simpa using hj'
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hj']
      rw [hgj_eq] at hgj
      refine runsIn_mono ?_ (runsIn_natLt (runsIn_wordToNat hgj) (runsIn_wordLen (runsIn_snd hjv2)))
      have hm : qs.getD j [] ∈ qs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; exact List.getElem_mem hj'
      have h1 : valSize (.nat j) ≤ B + 1 := le_trans (valSize_nat_le j) (by omega)
      have h2 : valSize (.word (qs.getD j [])) ≤ B + 1 := by
        have := hwy _ hm; simp only [valSize]; omega
      have h3 := hvs_wtn _ hm
      have h4 : valSize (.nat w.length) ≤ w.length + 1 := valSize_nat_le w.length
      clear hv0 hjv0 hjv2 hgj
      simp only [inp, p1, vq] at *
      omega)
  have hkb_eq : (List.range (qs.map Val.word).length).map kbFn = knownBits := by simp [knownBits, k]
  rw [hkb_eq] at hkb
  -- Step 2: `ansBits`
  let abFn : ℕ → Bool := fun j => w.getD (wordToNat (qs.getD j [])) false
  let ansBits : Word := (List.range k).map abFn
  let env1 := [Val.word knownBits, inp]
  have h1v1 : RunsIn (fun _ => false) (.var 1) env1 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hab := runsIn_foldWordProg abFn (runsIn_listLen (runsIn_fst (runsIn_fst h1v1)))
    (cb := 6 * (B + 1) ^ 2 + 4 * w.length + 12 * B + 32)
    (fun j hj w_acc _ => by
      have hj' : j < k := by simpa using hj
      let envJ := Val.nat j :: Val.word w_acc :: env1
      have hjv0 : RunsIn (fun _ => false) (.var 0) envJ (.nat j) (valSize (.nat j) + 1) :=
        runsIn_var_eq rfl
      have hjv3 : RunsIn (fun _ => false) (.var 3) envJ inp (valSize inp + 1) := runsIn_var_eq rfl
      have hgj := runsIn_listGet hjv0 (runsIn_fst (runsIn_fst hjv3))
      have hgj_eq : (qs.map Val.word).getD j (.nat 0) = .word (qs.getD j []) := by
        have h1 : j < (qs.map Val.word).length := by simpa using hj'
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hj']
      rw [hgj_eq] at hgj
      refine runsIn_mono ?_ (runsIn_wordGet (runsIn_wordToNat hgj) (runsIn_snd hjv3))
      have hm : qs.getD j [] ∈ qs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; exact List.getElem_mem hj'
      have h1 : valSize (.nat j) ≤ B + 1 := le_trans (valSize_nat_le j) (by omega)
      have h2 : valSize (.word (qs.getD j [])) ≤ B + 1 := by
        have := hwy _ hm; simp only [valSize]; omega
      have h3 := hvs_wtn _ hm
      clear hv0 hkb h1v1 hjv0 hjv3 hgj
      simp only [inp, p1, vq] at *
      omega)
  have hab_eq : (List.range (qs.map Val.word).length).map abFn = ansBits := by simp [ansBits, k]
  rw [hab_eq] at hab
  -- Step 3: `total`
  let env2 := [Val.word ansBits, Val.word knownBits, inp]
  have h2v2 : RunsIn (fun _ => false) (.var 2) env2 inp (valSize inp + 1) := runsIn_var_eq rfl
  set total := (Finset.univ.filter fun u : Fin k → Bool => P u = true).card
  have htot := runsIn_foldCountProg (fun m => truthBits.getD m false)
    (runsIn_wordLen (runsIn_snd (runsIn_fst h2v2)))
    (cp := 4 * (B + 1) ^ 2 + 2 * w.length + 12 * B + 20)
    (fun m hm a _ => by
      let envM := Val.nat m :: Val.nat a :: env2
      have hmv0 : RunsIn (fun _ => false) (.var 0) envM (.nat m) (valSize (.nat m) + 1) :=
        runsIn_var_eq rfl
      have hmv4 : RunsIn (fun _ => false) (.var 4) envM inp (valSize inp + 1) := runsIn_var_eq rfl
      refine runsIn_mono ?_ (runsIn_wordGet hmv0 (runsIn_snd (runsIn_fst hmv4)))
      have h1 : valSize (.nat m) ≤ B + 1 := le_trans (valSize_nat_le m) (by omega)
      nlinarith)
  have htot_eq : ((List.range truthBits.length).filter (fun m => truthBits.getD m false)).length =
      total := by
    dsimp only [total]
    rw [htb_len, finset_mask_card_eq_range_filter]
    congr 1; apply List.filter_congr
    intro m hm; exact htb_eq m (List.mem_range.mp hm)
  rw [htot_eq] at htot
  have htot_le : total ≤ B := by
    have : total ≤ Fintype.card (Fin k → Bool) := Finset.card_le_univ _
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at this
    exact le_trans this h2q
  let env3 := [Val.nat total, Val.word ansBits, Val.word knownBits, inp]
  have h3v0 : RunsIn (fun _ => false) (.var 0) env3 (.nat total) (valSize (.nat total) + 1) :=
    runsIn_var_eq rfl
  have h3v3 : RunsIn (fun _ => false) (.var 3) env3 inp (valSize inp + 1) := runsIn_var_eq rfl
  have hisz : RunsIn (fun _ => false) (.unop .natIsZero (.var 0)) env3
      (.bool (decide (total = 0))) (valSize (.nat total) + 3) := by
    simpa [evalUnaryOp, valSize] using runsIn_unop (op := .natIsZero) h3v0
  have hite := runsIn_ite hisz
    (fun _ => by
      have h1 := runsIn_ratOfNat (runsIn_constNat (fun _ => false) env3 1)
      simpa using h1)
    (fun _ => by
      -- Step 4: `known = queryKnownCount qs w`
      have hkn := runsIn_foldCountProg (fun j => knownBits.getD j false)
        (runsIn_listLen (runsIn_fst (runsIn_fst h3v3)))
        (cp := 4 * B + 12)
        (fun j hj a _ => by
          let envJ := Val.nat j :: Val.nat a :: env3
          have hjv0 : RunsIn (fun _ => false) (.var 0) envJ (.nat j) (valSize (.nat j) + 1) :=
            runsIn_var_eq rfl
          have hjv4 : RunsIn (fun _ => false) (.var 4) envJ (.word knownBits)
              (valSize (.word knownBits) + 1) := runsIn_var_eq rfl
          refine runsIn_mono ?_ (runsIn_wordGet hjv0 hjv4)
          have hj' : j < qs.length := by simpa using hj
          have hj_le : j ≤ B := by omega
          have h1 : valSize (.nat j) ≤ B + 1 := le_trans (valSize_nat_le j) (by omega)
          have h2 : valSize (.word knownBits) = k + 1 := by simp [valSize, knownBits]
          omega)
      have hkn_eq : ((List.range (qs.map Val.word).length).filter
          (fun j => knownBits.getD j false)).length = queryKnownCount qs w := by
        rw [List.length_map]
        unfold queryKnownCount
        have hinj : Function.Injective (Fin.val : Fin k → ℕ) := fun _ _ h => Fin.ext h
        let emb : Fin k ↪ ℕ := ⟨Fin.val, hinj⟩
        rw [← Finset.card_map emb]
        have hnd : ((List.range k).filter (fun j => knownBits.getD j false)).Nodup :=
          List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext j
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
          Function.Embedding.coeFn_mk, List.mem_toFinset, List.mem_filter, List.mem_range]
        constructor
        · rintro ⟨hjk, hkb'⟩
          refine ⟨⟨j, hjk⟩, ?_, rfl⟩
          simpa [knownBits, kbFn, k, List.getD_eq_getElem?_getD, List.getElem?_range hjk,
            List.getElem?_eq_getElem hjk] using hkb'
        · rintro ⟨jj, hjj, rfl⟩
          refine ⟨jj.2, ?_⟩
          simp only [knownBits, kbFn, k, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range jj.2, Option.map_some, Option.getD_some,
            List.getElem?_eq_getElem jj.2, decide_eq_true_eq]
          exact hjj
      rw [hkn_eq] at hkn
      -- Step 5: `matchCnt = querySubsetCount qs P w`
      let env4 := Val.nat (queryKnownCount qs w) :: env3
      have h4v4 : RunsIn (fun _ => false) (.var 4) env4 inp (valSize inp + 1) := runsIn_var_eq rfl
      let matchPred : ℕ → Bool := fun m =>
        truthBits.getD m false &&
        (List.range k).all fun j => !knownBits.getD j false || (maskBit m j == ansBits.getD j false)
      have hmc := runsIn_foldCountProg matchPred
        (runsIn_wordLen (runsIn_snd (runsIn_fst h4v4)))
        (cp := 36 * (B + 1) ^ 2 + 2 * w.length + 32)
        (fun m hm a _ => by
          let envM := Val.nat m :: Val.nat a :: env4
          have hmv0 : RunsIn (fun _ => false) (.var 0) envM (.nat m) (valSize (.nat m) + 1) :=
            runsIn_var_eq rfl
          have hmv6 : RunsIn (fun _ => false) (.var 6) envM inp (valSize inp + 1) := runsIn_var_eq rfl
          have htb_m := runsIn_wordGet hmv0 (runsIn_snd (runsIn_fst hmv6))
          have hall := runsIn_foldAllProg
            (fun j => !knownBits.getD j false || (maskBit m j == ansBits.getD j false))
            (runsIn_listLen (runsIn_fst (runsIn_fst hmv6)))
            (cp := 12 * B + 56)
            (fun j hj b => by
              let envJ := Val.nat j :: Val.bool b :: envM
              have hjv0 : RunsIn (fun _ => false) (.var 0) envJ (.nat j) (valSize (.nat j) + 1) :=
                runsIn_var_eq rfl
              have hjv2 : RunsIn (fun _ => false) (.var 2) envJ (.nat m) (valSize (.nat m) + 1) :=
                runsIn_var_eq rfl
              have hjv6 : RunsIn (fun _ => false) (.var 6) envJ (.word ansBits)
                  (valSize (.word ansBits) + 1) := runsIn_var_eq rfl
              have hjv7 : RunsIn (fun _ => false) (.var 7) envJ (.word knownBits)
                  (valSize (.word knownBits) + 1) := runsIn_var_eq rfl
              have hmb := runsIn_maskBitExpr hjv2 hjv0
              have hor := runsIn_boolOr (runsIn_boolNot (runsIn_wordGet hjv0 hjv7))
                (runsIn_boolEq hmb (runsIn_wordGet hjv0 hjv6))
              refine runsIn_mono ?_ hor
              have hj' : j < qs.length := by simpa using hj
              have hj_le : j ≤ B := by omega
              have h1 : valSize (.nat j) ≤ B + 1 := le_trans (valSize_nat_le j) (by omega)
              have h2 : valSize (.nat m) ≤ B + 1 := le_trans (valSize_nat_le m) (by omega)
              have h3 : Nat.log 2 m ≤ B := le_trans (log2_le_self m) (by omega)
              have h4 : valSize (.word knownBits) = k + 1 := by simp [valSize, knownBits]
              have h5 : valSize (.word ansBits) = k + 1 := by simp [valSize, ansBits]
              clear hv0 hkb hab htot hisz h1v1 h2v2 h3v0 h3v3 hkn h4v4 hmv0 hmv6 htb_m hjv0 hjv2
                hjv6 hjv7 hmb hor
              omega)
          have hall_eq : (List.range (qs.map Val.word).length).all
              (fun j => !knownBits.getD j false || (maskBit m j == ansBits.getD j false)) =
              (List.range k).all
              (fun j => !knownBits.getD j false || (maskBit m j == ansBits.getD j false)) := by
            simp [k]
          rw [hall_eq] at hall
          refine runsIn_mono ?_ (runsIn_boolAnd htb_m hall)
          have h1 : valSize (.nat m) ≤ B + 1 := le_trans (valSize_nat_le m) (by omega)
          have h2 : valSize (.nat (qs.map Val.word).length) ≤ B + 1 := by
            simp only [List.length_map]; exact le_trans (valSize_nat_le _) (by omega)
          have hmul : (qs.map Val.word).length * (12 * B + 56 + 6) ≤ 24 * (B + 1) ^ 2 := by
            have hb : (qs.map Val.word).length ≤ B := by simp; omega
            have h1' : 12 * B + 56 + 6 ≤ 24 * (B + 1) + 38 := by omega
            clear hv0 hkb hab htot hisz h1v1 h2v2 h3v0 h3v3 hkn h4v4 hmv0 hmv6 htb_m hall
            nlinarith
          clear hv0 hkb hab htot hisz h1v1 h2v2 h3v0 h3v3 hkn h4v4 hmv0 hmv6 htb_m hall
          simp only [inp, p1, vq] at *
          omega)
      have hmc_eq : ((List.range truthBits.length).filter matchPred).length =
          querySubsetCount qs P w := by
        rw [htb_len]
        unfold querySubsetCount
        let Q : (Fin qs.length → Bool) → Bool := fun u =>
          P u && decide (∀ j : Fin qs.length, wordToNat qs[j] < w.length →
            u j = w.getD (wordToNat qs[j]) false)
        have hQ_card : (Finset.univ.filter fun u : Fin qs.length → Bool =>
            P u = true ∧ ∀ j : Fin qs.length, wordToNat qs[j] < w.length →
              u j = w.getD (wordToNat qs[j]) false).card =
            (Finset.univ.filter fun u : Fin qs.length → Bool => Q u = true).card := by
          congr 1; ext u; simp [Q]
        rw [hQ_card, finset_mask_card_eq_range_filter]
        congr 1; apply List.filter_congr
        intro m hm
        have hm' := List.mem_range.mp hm
        simp only [matchPred, Q, htb_eq m hm']
        congr 1
        have hkj_all : ∀ j (hj : j < qs.length),
            knownBits.getD j false = decide (wordToNat qs[j] < w.length) := fun j hj => by
          simp only [knownBits, kbFn, k, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hj, Option.map_some, Option.getD_some, List.getElem?_eq_getElem hj]
        have haj_all : ∀ j (hj : j < qs.length),
            ansBits.getD j false = w.getD (wordToNat qs[j]) false := fun j hj => by
          rw [List.getD_eq_getElem?_getD]
          simp only [ansBits, abFn, k, List.getElem?_map, List.getElem?_range hj, Option.map_some,
            Option.getD_some]
          have hq : qs.getD j [] = qs[j] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          rw [hq]
        by_cases hall : ∀ j : Fin qs.length, wordToNat qs[j] < w.length →
            maskBit m j.1 = w.getD (wordToNat qs[j]) false
        · rw [decide_eq_true hall, List.all_eq_true]
          intro j hj
          have hj' : j < qs.length := List.mem_range.mp hj
          rw [hkj_all j hj', haj_all j hj']
          by_cases hlt : wordToNat qs[j] < w.length
          · simp [hlt, hall ⟨j, hj'⟩ hlt]
          · simp [hlt]
        · simp only [hall, decide_false]
          push Not at hall
          rcases hall with ⟨j, hlt, hne⟩
          rw [List.all_eq_false]
          refine ⟨j.1, List.mem_range.mpr j.2, ?_⟩
          rw [hkj_all j.1 j.2, haj_all j.1 j.2]
          have hlt' : wordToNat qs[j.1] < w.length := hlt
          have hne' : maskBit m j.1 ≠ w.getD (wordToNat qs[j.1]) false := hne
          simp only [hlt', decide_true, Bool.not_true, Bool.false_or, beq_iff_eq]
          exact hne'
      rw [hmc_eq] at hmc
      -- Step 6: final rational arithmetic
      let env5 := Val.nat (querySubsetCount qs P w) :: env4
      have h5v0 : RunsIn (fun _ => false) (.var 0) env5 (.nat (querySubsetCount qs P w))
          (valSize (.nat (querySubsetCount qs P w)) + 1) := runsIn_var_eq rfl
      have h5v1 : RunsIn (fun _ => false) (.var 1) env5 (.nat (queryKnownCount qs w))
          (valSize (.nat (queryKnownCount qs w)) + 1) := runsIn_var_eq rfl
      have h5v2 : RunsIn (fun _ => false) (.var 2) env5 (.nat total)
          (valSize (.nat total) + 1) := runsIn_var_eq rfl
      have hrat := runsIn_ratDiv
        (runsIn_ratMul (runsIn_ratOfNat (runsIn_natPow2 h5v1)) (runsIn_ratOfNat h5v0))
        (runsIn_ratOfNat h5v2)
      have hcast : ((2 ^ queryKnownCount qs w : ℕ) : ℚ) = (2 : ℚ) ^ queryKnownCount qs w := by
        push_cast; rfl
      rw [hcast] at hrat
      exact runsIn_letIn hkn (runsIn_letIn hmc hrat))
  have hval_eq : (if decide (total = 0) then Val.rat 1 else
      Val.rat ((2 : ℚ) ^ queryKnownCount qs w * (querySubsetCount qs P w : ℚ) / (total : ℚ))) =
      .rat (querySubsetMartingale qs P w) := by
    unfold querySubsetMartingale; dsimp only [total]
    by_cases h : (Finset.univ.filter fun u : Fin qs.length → Bool => P u = true).card = 0 <;>
      simp [h, k]
  rw [hval_eq] at hite
  refine runsIn_mono ?_ (runsIn_letIn hkb (runsIn_letIn hab (runsIn_letIn htot hite)))
  clear hv0 hkb hab htot hisz hite h1v1 h2v2 h3v0 h3v3
  -- Combine all cost bounds!
  have hkn_le : queryKnownCount qs w ≤ k := by
    unfold queryKnownCount; exact le_trans (Finset.card_le_univ _) (by simp [k])
  have hmc_le : querySubsetCount qs P w ≤ B := by
    unfold querySubsetCount
    have : (Finset.univ.filter fun u : Fin qs.length → Bool =>
        P u = true ∧ ∀ j : Fin qs.length, wordToNat qs[j] < w.length →
          u j = w.getD (wordToNat qs[j]) false).card ≤ Fintype.card (Fin k → Bool) :=
      Finset.card_le_univ _
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at this
    exact le_trans this h2q
  have hvs_tot : valSize (.nat total) ≤ B + 1 := le_trans (valSize_nat_le _) (by omega)
  have hvs_kn : valSize (.nat (queryKnownCount qs w)) ≤ B + 1 :=
    le_trans (valSize_nat_le _) (by omega)
  have hvs_mc : valSize (.nat (querySubsetCount qs P w)) ≤ B + 1 :=
    le_trans (valSize_nat_le _) (by omega)
  have hvs_2kn : valSize (.nat (2 ^ queryKnownCount qs w)) ≤ B + 1 := by
    rw [valSize_nat_pow2]; omega
  have hvs_rnat : ∀ m ≤ B, valSize (.rat (m : ℚ)) ≤ B + 3 := fun m hm => by
    simp only [valSize, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.log_one_right]
    have := log2_le_self m; omega
  have hvs_r2kn : valSize (.rat ((2 : ℚ) ^ queryKnownCount qs w)) ≤ B + 3 := by
    have h1 : (2 : ℚ) ^ queryKnownCount qs w = ((2 ^ queryKnownCount qs w : ℕ) : ℚ) := by push_cast; rfl
    rw [h1]; exact hvs_rnat _ (le_trans (Nat.pow_le_pow_right (by omega) hkn_le) h2q)
  have hvs_rmc := hvs_rnat _ hmc_le
  have hvs_rtot := hvs_rnat _ htot_le
  have hvs_rmul : valSize (.rat ((2 : ℚ) ^ queryKnownCount qs w * (querySubsetCount qs P w : ℚ))) ≤
      2 * B + 8 := le_trans (valSize_ratMul_le _ _) (by omega)
  have hvs_rdiv : valSize (.rat ((2 : ℚ) ^ queryKnownCount qs w * (querySubsetCount qs P w : ℚ) /
      (total : ℚ))) ≤ 3 * B + 13 := le_trans (valSize_ratDiv_le _ _) (by omega)
  have hvs_r1 : valSize (.rat 1) ≤ 4 := by simp [valSize]
  have hvs_kl : valSize (.nat (qs.map Val.word).length) ≤ B + 1 := by
    simp only [List.length_map]; exact le_trans (valSize_nat_le _) (by omega)
  have hvs_tbl : valSize (.nat truthBits.length) ≤ B + 1 := le_trans (valSize_nat_le _) (by omega)
  have hvs_1 : valSize (.nat 1) = 1 := by simp [valSize]
  have h_kb_mul : (qs.map Val.word).length *
      (6 * (B + 1) ^ 2 + 4 * w.length + 12 * B + 32 + 2 * (qs.map Val.word).length + 12) ≤
      24 * (B + 1) ^ 3 + 4 * ((B + 1) * w.length) := by
    have hlen : (qs.map Val.word).length ≤ B := by simp; omega
    have h1 : 6 * (B + 1) ^ 2 + 12 * B + 32 + 2 * (qs.map Val.word).length + 12 ≤ 24 * (B + 1) ^ 2 := by
      omega
    have h2 : (qs.map Val.word).length ≤ B + 1 := by omega
    calc (qs.map Val.word).length * _
        = (qs.map Val.word).length * (6 * (B + 1) ^ 2 + 12 * B + 32 +
            2 * (qs.map Val.word).length + 12) +
          (qs.map Val.word).length * (4 * w.length) := by ring
      _ ≤ (B + 1) * (24 * (B + 1) ^ 2) + (B + 1) * (4 * w.length) :=
          Nat.add_le_add (Nat.mul_le_mul h2 h1) (Nat.mul_le_mul_right _ h2)
      _ = 24 * (B + 1) ^ 3 + 4 * ((B + 1) * w.length) := by ring
  have h_tot_mul : truthBits.length *
      (4 * (B + 1) ^ 2 + 2 * w.length + 12 * B + 20 + 2 * truthBits.length + 10) ≤
      20 * (B + 1) ^ 3 + 2 * ((B + 1) * w.length) := by
    have h1 : 4 * (B + 1) ^ 2 + 12 * B + 20 + 2 * truthBits.length + 10 ≤ 20 * (B + 1) ^ 2 := by
      omega
    calc truthBits.length * _
        = truthBits.length * (4 * (B + 1) ^ 2 + 12 * B + 20 + 2 * truthBits.length + 10) +
          truthBits.length * (2 * w.length) := by ring
      _ ≤ (B + 1) * (20 * (B + 1) ^ 2) + (B + 1) * (2 * w.length) :=
          Nat.add_le_add (Nat.mul_le_mul (by omega) h1) (Nat.mul_le_mul_right _ (by omega))
      _ = 20 * (B + 1) ^ 3 + 2 * ((B + 1) * w.length) := by ring
  have h_kn_mul : (qs.map Val.word).length * (4 * B + 12 + 2 * (qs.map Val.word).length + 10) ≤
      16 * (B + 1) ^ 3 := by
    have hlen : (qs.map Val.word).length ≤ B := by simp; omega
    have h1 : 4 * B + 12 + 2 * (qs.map Val.word).length + 10 ≤ 16 * (B + 1) ^ 2 := by omega
    calc (qs.map Val.word).length * _ ≤ (B + 1) * (16 * (B + 1) ^ 2) :=
          Nat.mul_le_mul (by omega) h1
      _ = 16 * (B + 1) ^ 3 := by ring
  have h_mc_mul : truthBits.length *
      (36 * (B + 1) ^ 2 + 2 * w.length + 32 + 2 * truthBits.length + 10) ≤
      56 * (B + 1) ^ 3 + 2 * ((B + 1) * w.length) := by
    have h1 : 36 * (B + 1) ^ 2 + 32 + 2 * truthBits.length + 10 ≤ 56 * (B + 1) ^ 2 := by omega
    calc truthBits.length * _
        = truthBits.length * (36 * (B + 1) ^ 2 + 32 + 2 * truthBits.length + 10) +
          truthBits.length * (2 * w.length) := by ring
      _ ≤ (B + 1) * (56 * (B + 1) ^ 2) + (B + 1) * (2 * w.length) :=
          Nat.add_le_add (Nat.mul_le_mul (by omega) h1) (Nat.mul_le_mul_right _ (by omega))
      _ = 56 * (B + 1) ^ 3 + 2 * ((B + 1) * w.length) := by ring
  have hw_le : w.length ≤ (B + 1) * w.length := Nat.le_mul_of_pos_left _ (by omega)
  have hBw_exp : 32 * (B + 1) * (w.length + 1) = 32 * ((B + 1) * w.length) + 32 * (B + 1) := by ring
  clear hvs_rnat
  simp only [inp, p1, vq] at *
  rw [hBw_exp]
  omega

end PNP.BvM99BucketCompilerCore
