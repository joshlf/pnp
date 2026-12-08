/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Thathachar98HyperplanarPredicatesAndUpperBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Segment Coloring, Chebyshev Concentration, and Pseudo-Rectangles

Formalizes Lemmas 4 and 5 of Thathachar (1998, `doi:10.1145/276698.276881`) for syntactic
read-`k` branching programs:

1. **Pure Combinatorial & Coin-Space Concentration (`Section 1`):**
   - Exact finite product-measure counting on `ι → Bool` via subset induction (`constProbCard`).
   - Exponential-vs-linear monotonicity `two_pow_sub_one_le_linear` and ceiling-division bounds.
2. **Lemma 4: Balanced Segment Coloring via Chebyshev Concentration (`Section 2`):**
   - Formalizes the exact `2^{2k}` variance denominator (fixing the missing factor of `2^k` in
     the variance denominator of the printed lemma) and proves `lemma4_family_coloring` for any
     `t ≥ 2` disjoint `N`-sets (with `N ≥ 18 * t * 2^k` and threshold parameter
     `familyPParam t k = 36 * t * t * k * 2^k`), specializing at `t = 2` to
     `lemma4_segment_coloring` (`p = 144 * k * 2^k`, `N ≥ 36 * 2^k`) with clean `N ≤ p` (`M = 1`)
     vs `p < N` (`M = ⌈2 * k * N / p⌉`) case splitting.
3. **Pseudo-Rectangles, Greedy DAG Segmentation, & Lemma 5 (`Section 3`):**
   - Defines `PseudoRectangle`, greedy `SegSpec` walk segmentation (`reachVars` spans interleaved
     with boundary `.edge` jumps whenever `(reachVars ∩ allVars).card` exceeds `M`), `AM-GM`
     rectangle density bounds, and `lemma5_family_nbp_dense_pseudo_rectangle` /
     `lemma5_nbp_pseudo_rectangle_cover` / `lemma5_family_bp_partition`.
-/

set_option autoImplicit false

namespace PNP.Thathachar98

open scoped BigOperators

/-! ## Section 1: Numerical Inequalities and Finite Coin-Space Counting -/

/-- Canonical Chebyshev threshold parameter `p(k) = 144 * k * 2^k` for two-set segment
coloring (`Lemma 4`). -/
def pParam (k : Nat) : Nat :=
  144 * k * 2 ^ k

/-- Generalized Chebyshev threshold parameter `p(t, k) = 36 * t * t * k * 2^k` for `t`-family
segment coloring. Note that `familyPParam 2 k = pParam k`. -/
def familyPParam (t k : Nat) : Nat :=
  36 * t * t * k * 2 ^ k

/-- Specialization of `familyPParam` at `t = 2` coincides with `pParam k`. -/
theorem familyPParam_two (k : Nat) : familyPParam 2 k = pParam k := by
  dsimp [familyPParam, pParam]

/-- Minimum set size `18 * t * 2^k` ensuring Chebyshev failure probability `< 1 / (2 * t)` per
event. At `t = 2`, this equals `36 * 2^k`. -/
def familyNMin (t k : Nat) : Nat :=
  18 * t * 2 ^ k

/-- Specialization of `familyNMin` at `t = 2` equals `36 * 2^k`. -/
theorem familyNMin_two (k : Nat) : familyNMin 2 k = 36 * 2 ^ k := by
  dsimp [familyNMin]

private theorem mul_two_pow_sub_one_step (t : Nat) (ht : 1 ≤ t) :
    (t + 1) * (2 ^ t - 1) ≤ t * (2 ^ (t + 1) - 1) := by
  have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
  have h2tp : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow (t + 1) 2 (by decide)
  zify [h2t, h2tp]
  have hp : ((2 : Int) ^ (t + 1)) = 2 * (2 : Int) ^ t := by ring
  rw [hp]
  nlinarith [show (1 : Int) ≤ t by exact_mod_cast ht, show (1 : Int) ≤ 2 ^ t by exact_mod_cast h2t]

/-- Convexity comparison `k * (2^t - 1) ≤ t * (2^k - 1)` for all `0 ≤ t ≤ k` (`1 ≤ k`). -/
theorem two_pow_sub_one_le_linear {k t : Nat} (hk : 1 ≤ k) (htk : t ≤ k) :
    k * (2 ^ t - 1) ≤ t * (2 ^ k - 1) := by
  rcases Nat.eq_zero_or_pos t with rfl | htPos
  · simp
  · induction k with
    | zero => omega
    | succ k ih =>
        rcases Nat.eq_or_lt_of_le htk with rfl | hlt
        · exact le_rfl
        · have htk' : t ≤ k := Nat.lt_succ_iff.mp hlt
          have hk' : 1 ≤ k := le_trans htPos htk'
          have hIH := ih hk' htk'
          have hStep := mul_two_pow_sub_one_step k hk'
          have hMul : k * ((k + 1) * (2 ^ t - 1)) ≤ k * (t * (2 ^ (k + 1) - 1)) := by
            calc
              k * ((k + 1) * (2 ^ t - 1)) = (k + 1) * (k * (2 ^ t - 1)) := by ring
              _ ≤ (k + 1) * (t * (2 ^ k - 1)) := Nat.mul_le_mul_left (k + 1) hIH
              _ = t * ((k + 1) * (2 ^ k - 1)) := by ring
              _ ≤ t * (k * (2 ^ (k + 1) - 1)) := Nat.mul_le_mul_left t hStep
              _ = k * (t * (2 ^ (k + 1) - 1)) := by ring
          exact Nat.le_of_mul_le_mul_left hMul hk'

/-- Ceiling division identity `(⌈a / p⌉ - 1) * p < a` for positive `a, p`. -/
theorem ceilDiv_sub_one_mul_lt {a p : Nat} (ha : 0 < a) (_hp : 0 < p) :
    ((a + p - 1) / p - 1) * p < a := by
  by_cases hm : (a + p - 1) / p = 0
  · simp [hm, ha]
  · have hmPos : 1 ≤ (a + p - 1) / p := Nat.pos_of_ne_zero hm
    have hDiv := Nat.div_mul_le_self (a + p - 1) p
    calc
      ((a + p - 1) / p - 1) * p = ((a + p - 1) / p) * p - p := by
          rw [Nat.sub_mul, Nat.one_mul]
      _ ≤ (a + p - 1) - p := Nat.sub_le_sub_right hDiv p
      _ < a := by omega

/-- Ceiling division upper bound `a ≤ ⌈a / p⌉ * p` for positive `p`. -/
theorem ceilDiv_mul_ge (a p : Nat) (hp : 0 < p) :
    a ≤ ((a + p - 1) / p) * p := by
  have hMod : (a + p - 1) % p < p := Nat.mod_lt _ hp
  have hEq := Nat.div_add_mod (a + p - 1) p
  rw [Nat.mul_comm] at hEq
  omega

/-- Exact count of Boolean assignments `ω : ι → Bool` taking a fixed Boolean value `b` on
every coordinate in `C : Finset ι`. -/
theorem constProbCard {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Finset ι) (b : Bool) :
    (Finset.univ.filter (fun ω : ι → Bool => ∀ c ∈ C, ω c = b)).card =
      2 ^ (Fintype.card ι - C.card) := by
  classical
  induction C using Finset.induction_on with
  | empty =>
      simp [Fintype.card_bool]
  | @insert a S ha ih =>
      have hCardLe : (insert a S).card ≤ Fintype.card ι := Finset.card_le_univ _
      have hSCap : S.card + 1 ≤ Fintype.card ι := by simpa [ha] using hCardLe
      let F := Finset.univ.filter (fun ω : ι → Bool => ∀ c ∈ S, ω c = b)
      let FT := Finset.univ.filter (fun ω : ι → Bool => (∀ c ∈ S, ω c = b) ∧ ω a = b)
      let FF := Finset.univ.filter (fun ω : ι → Bool => (∀ c ∈ S, ω c = b) ∧ ω a ≠ b)
      have hFEq : F.card = FT.card + FF.card := by
        have h1 := Finset.card_filter_add_card_filter_not (s := F) (p := fun ω => ω a = b)
        have hT : F.filter (fun ω => ω a = b) = FT := by
          ext ω; simp [F, FT]
        have hF : F.filter (fun ω => ¬ ω a = b) = FF := by
          ext ω; simp [F, FF]
        rw [hT, hF] at h1
        exact h1.symm
      have hBij : FT.card = FF.card := by
        refine Finset.card_bij (fun ω _ => Function.update ω a (!b)) ?_ ?_ ?_
        · intro ω hω
          simp only [FT, FF, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
          refine ⟨?_, ?_⟩
          · intro c hc
            have hne : c ≠ a := fun hEq => ha (hEq ▸ hc)
            rw [Function.update_of_ne hne]
            exact hω.1 c hc
          · rw [Function.update_self]
            cases b <;> simp
        · intro ω1 _ ω2 _ hEq
          ext z
          by_cases hz : z = a
          · subst hz
            simp only [FT, Finset.mem_filter, Finset.mem_univ, true_and] at *
            have hAt := congrFun hEq z
            cases h1 : ω1 z <;> cases h2 : ω2 z <;> simp_all
          · have hAt := congrFun hEq z
            simpa [Function.update_of_ne hz] using hAt
        · intro ω hω
          simp only [FT, FF, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
          refine ⟨Function.update ω a b, ⟨?_, ?_⟩, ?_⟩
          · intro c hc
            have hne : c ≠ a := fun hEq => ha (hEq ▸ hc)
            rw [Function.update_of_ne hne]
            exact hω.1 c hc
          · rw [Function.update_self]
          · ext z
            by_cases hz : z = a
            · subst hz
              rw [Function.update_self]
              have hne : ω z = !b := by cases b <;> cases h : ω z <;> simp_all
              exact hne.symm
            · simp [Function.update_of_ne hz]
      have hFT_eq : FT = Finset.univ.filter (fun ω : ι → Bool => ∀ c ∈ insert a S, ω c = b) := by
        ext ω
        simp only [FT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hS, haEq⟩ c (rfl | hc)
          · exact haEq
          · exact hS c hc
        · intro hAll
          exact ⟨fun c hc => hAll c (Or.inr hc), hAll a (Or.inl rfl)⟩
      have hPow : Fintype.card ι - S.card = (Fintype.card ι - (S.card + 1)) + 1 := by omega
      have hDouble : 2 * FT.card = 2 * 2 ^ (Fintype.card ι - (S.card + 1)) := by
        calc
          2 * FT.card = FT.card + FF.card := by rw [← hBij]; ring
          _ = F.card := hFEq.symm
          _ = 2 ^ (Fintype.card ι - S.card) := ih
          _ = 2 ^ ((Fintype.card ι - (S.card + 1)) + 1) := by rw [hPow]
          _ = 2 * 2 ^ (Fintype.card ι - (S.card + 1)) := by rw [Nat.pow_succ]; ring
      rw [← hFT_eq, Finset.card_insert_of_notMem ha]
      omega

private theorem sum_filter_const_rat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Finset ι) (b : Bool) :
    (Finset.univ : Finset (ι → Bool)).sum
      (fun ω => if (∀ c ∈ C, ω c = b) then (1 : Rat) else 0) =
      (2 ^ (Fintype.card ι - C.card) : Rat) := by
  have h1 : (Finset.univ : Finset (ι → Bool)).sum
      (fun ω => if (∀ c ∈ C, ω c = b) then (1 : Rat) else 0) =
      ((Finset.univ.filter (fun ω : ι → Bool => ∀ c ∈ C, ω c = b)).card : Rat) := by
    rw [← Finset.sum_filter]
    simp
  rw [h1, constProbCard C b]
  norm_cast

/-! ## Section 2: Lemma 4 — Balanced Segment Coloring via Chebyshev Concentration -/

private abbrev CoinIdx (m n k : Nat) : Type :=
  Fin m ⊕ Fin n × Fin k

private def paddedCoin {m n : Nat} (k : Nat) (segs : Fin n → Finset (Fin m)) (v : Fin n) :
    Finset (CoinIdx m n k) :=
  (segs v).image Sum.inl ∪
    (Finset.univ.filter (fun j : Fin k => j.val < k - (segs v).card)).image
      (fun j => Sum.inr (v, j))

private theorem paddedCoin_card {m n k : Nat} {segs : Fin n → Finset (Fin m)}
    {v : Fin n} (hle : (segs v).card ≤ k) :
    (paddedCoin k segs v).card = k := by
  dsimp only [paddedCoin]
  have hDisj : Disjoint ((segs v).image Sum.inl)
      ((Finset.univ.filter (fun j : Fin k => j.val < k - (segs v).card)).image
        (fun j => Sum.inr (v, j))) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_image] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, hEq⟩
    cases hEq
  rw [Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injective _ Sum.inl_injective]
  have hInj : Function.Injective (fun j : Fin k => (Sum.inr (v, j) : CoinIdx m n k)) := by
    intro a b hab
    cases hab
    rfl
  rw [Finset.card_image_of_injective _ hInj]
  have hFilt : (Finset.univ.filter (fun j : Fin k => j.val < k - (segs v).card)).card =
      k - (segs v).card := by
    have hSub : k - (segs v).card ≤ k := Nat.sub_le k _
    let f : Fin (k - (segs v).card) → Fin k := fun j => ⟨j.val, by omega⟩
    have hfInj : Function.Injective f :=
      fun a b h => Fin.ext (congrArg (Fin.val : Fin k → Nat) h)
    have hEq : Finset.univ.filter (fun j : Fin k => j.val < k - (segs v).card) =
        Finset.univ.image f := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj
        exact ⟨⟨j.val, hj⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact a.isLt
    rw [hEq, Finset.card_image_of_injective _ hfInj, Finset.card_fin]
  rw [hFilt]
  omega

private theorem paddedCoin_inter_card {m n k : Nat} (segs : Fin n → Finset (Fin m))
    {u v : Fin n} (huv : u ≠ v) :
    (paddedCoin k segs u ∩ paddedCoin k segs v).card = (segs u ∩ segs v).card := by
  have hEq : paddedCoin k segs u ∩ paddedCoin k segs v = (segs u ∩ segs v).image Sum.inl := by
    ext x
    simp only [paddedCoin, Finset.mem_inter, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨(⟨r1, hr1, h1⟩ | ⟨j1, _, h1⟩), (⟨r2, hr2, h2⟩ | ⟨j2, _, h2⟩)⟩
      · have hEq : r1 = r2 := Sum.inl.inj (h1.trans h2.symm)
        subst hEq; subst h1
        exact ⟨r1, ⟨hr1, hr2⟩, rfl⟩
      · exact absurd (h1.trans h2.symm) (by simp)
      · exact absurd (h1.trans h2.symm) (by simp)
      · exfalso
        have hEq12 : Sum.inr (u, j1) = (Sum.inr (v, j2) : CoinIdx m n k) := h1.trans h2.symm
        cases hEq12
        exact huv rfl
    · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
      exact ⟨Or.inl ⟨r, hr1, rfl⟩, Or.inl ⟨r, hr2, rfl⟩⟩
  rw [hEq, Finset.card_image_of_injective _ Sum.inl_injective]

private theorem paddedCoin_union_card {m n k : Nat} {segs : Fin n → Finset (Fin m)}
    {u v : Fin n} (hu : (segs u).card ≤ k) (hv : (segs v).card ≤ k) (huv : u ≠ v) :
    (paddedCoin k segs u ∪ paddedCoin k segs v).card = 2 * k - (segs u ∩ segs v).card := by
  have h := Finset.card_union_add_card_inter (paddedCoin k segs u) (paddedCoin k segs v)
  rw [paddedCoin_card hu, paddedCoin_card hv, paddedCoin_inter_card segs huv] at h
  omega

private theorem varSegs_double_count {m n : Nat} (allVars S : Finset (Fin n))
    (hSsub : S ⊆ allVars) (segVars : Fin m → Finset (Fin n)) (M k : Nat)
    (hSegPerVar : ∀ v ∈ allVars, (Finset.univ.filter (fun r => v ∈ segVars r)).card ≤ k)
    (hVarPerSeg : ∀ r : Fin m, (segVars r ∩ allVars).card ≤ M) :
    S.sum (fun u => (S.erase u).sum (fun v =>
      ((Finset.univ.filter (fun r => u ∈ segVars r)) ∩
        (Finset.univ.filter (fun r => v ∈ segVars r))).card)) ≤
      S.card * k * (M - 1) := by
  let segs := fun w : Fin n => Finset.univ.filter (fun r : Fin m => w ∈ segVars r)
  have hInner : ∀ u ∈ S,
      (S.erase u).sum (fun v => (segs u ∩ segs v).card) ≤ k * (M - 1) := by
    intro u hu
    have huAll : u ∈ allVars := hSsub hu
    have hSwap : (S.erase u).sum (fun v => (segs u ∩ segs v).card) =
        (segs u).sum (fun r => ((S.erase u).filter (fun v => r ∈ segs v)).card) := by
      have h1 : (S.erase u).sum (fun v => (segs u ∩ segs v).card) =
          (S.erase u).sum (fun v => (segs u).sum (fun r => if r ∈ segs v then 1 else 0)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have hInter : (segs u ∩ segs v) = (segs u).filter (fun r => r ∈ segs v) := by
          ext r; simp [Finset.mem_inter, Finset.mem_filter]
        rw [hInter, Finset.card_filter]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.card_filter]
    rw [hSwap]
    have hPerR : ∀ r ∈ segs u, ((S.erase u).filter (fun v => r ∈ segs v)).card ≤ M - 1 := by
      intro r hr
      have huMem : u ∈ segVars r ∩ allVars := by
        simp only [segs, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Finset.mem_inter.mpr ⟨hr, huAll⟩
      have hSub : (S.erase u).filter (fun v => r ∈ segs v) ⊆ (segVars r ∩ allVars).erase u := by
        intro v hv
        simp only [segs, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨hv.1.1, Finset.mem_inter.mpr ⟨hv.2, hSsub hv.1.2⟩⟩
      calc
        ((S.erase u).filter (fun v => r ∈ segs v)).card ≤ ((segVars r ∩ allVars).erase u).card :=
          Finset.card_le_card hSub
        _ = (segVars r ∩ allVars).card - 1 := Finset.card_erase_of_mem huMem
        _ ≤ M - 1 := Nat.sub_le_sub_right (hVarPerSeg r) 1
    calc
      (segs u).sum (fun r => ((S.erase u).filter (fun v => r ∈ segs v)).card)
          ≤ (segs u).sum (fun _ => M - 1) := Finset.sum_le_sum hPerR
      _ = (segs u).card * (M - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * (M - 1) := Nat.mul_le_mul_right (M - 1) (hSegPerVar u huAll)
  calc
    S.sum (fun u => (S.erase u).sum (fun v => (segs u ∩ segs v).card))
        ≤ S.sum (fun _ => k * (M - 1)) := Finset.sum_le_sum hInner
    _ = S.card * (k * (M - 1)) := by rw [Finset.sum_const, smul_eq_mul]
    _ = S.card * k * (M - 1) := by ring

private theorem single_event_variance_sum {m n k N : Nat} (hk : 1 ≤ k) (hNPos : 0 < N)
    (allVars S : Finset (Fin n)) (hSsub : S ⊆ allVars) (hScard : S.card = N)
    (segVars : Fin m → Finset (Fin n)) (M : Nat) (hMPos : 1 ≤ M)
    (hSegPerVar : ∀ v ∈ allVars, (Finset.univ.filter (fun r => v ∈ segVars r)).card ≤ k)
    (hVarPerSeg : ∀ r : Fin m, (segVars r ∩ allVars).card ≤ M)
    (hnLarge : 2 * k ≤ m + n * k) (b : Bool) :
    let segs : Fin n → Finset (Fin m) := fun v => Finset.univ.filter (fun r => v ∈ segVars r)
    let hit : (CoinIdx m n k → Bool) → Fin n → Bool :=
      fun ω v => decide (∀ c ∈ paddedCoin k segs v, ω c = b)
    let μ : Rat := (N : Rat) / (2 : Rat) ^ k
    let T : Rat := ((2 : Rat) ^ Fintype.card (CoinIdx m n k))
    (Finset.univ : Finset (CoinIdx m n k → Bool)).sum
      (fun ω => (((S.filter (fun v => hit ω v = true)).card : Rat) - μ) ^ 2) ≤
      T / (2 : Rat) ^ (2 * k) * ((N : Rat) * ((2 : Rat) ^ k - 1) * (M : Rat)) := by
  intro segs hit μ T
  have h2Pos : (0 : Rat) < 2 := by norm_num
  have hPow2kPos : (0 : Rat) < (2 : Rat) ^ (2 * k) := by positivity
  have hPowkPos : (0 : Rat) < (2 : Rat) ^ k := by positivity
  have hCardIdx : Fintype.card (CoinIdx m n k) = m + n * k := by
    simp [CoinIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  let ind : (CoinIdx m n k → Bool) → Fin n → Rat :=
    fun ω v => if (∀ c ∈ paddedCoin k segs v, ω c = b) then 1 else 0
  have hXEq : ∀ ω : CoinIdx m n k → Bool,
      ((S.filter (fun v => hit ω v = true)).card : Rat) = S.sum (fun v => ind ω v) := by
    intro ω
    have hFilter : S.filter (fun v => hit ω v = true) =
        S.filter (fun v => ∀ c ∈ paddedCoin k segs v, ω c = b) := by
      ext v
      simp [hit, decide_eq_true_eq]
    rw [hFilter, Finset.card_filter]
    push_cast
    rfl
  have hSum1 : (Finset.univ : Finset (CoinIdx m n k → Bool)).sum
      (fun ω => S.sum (fun v => ind ω v)) = T * μ := by
    rw [Finset.sum_comm]
    have hTerm : ∀ u ∈ S,
        (Finset.univ : Finset (CoinIdx m n k → Bool)).sum (fun ω => ind ω u) = T / (2 : Rat) ^ k := by
      intro u hu
      have huCard : (paddedCoin k segs u).card = k := paddedCoin_card (hSegPerVar u (hSsub hu))
      rw [sum_filter_const_rat, huCard]
      have hkLe : k ≤ Fintype.card (CoinIdx m n k) := by omega
      dsimp only [T]
      have hPow : (2 : Rat) ^ (Fintype.card (CoinIdx m n k) - k) * (2 : Rat) ^ k =
          (2 : Rat) ^ Fintype.card (CoinIdx m n k) := by
        rw [← pow_add, Nat.sub_add_cancel hkLe]
      field_simp
      exact hPow
    rw [Finset.sum_congr rfl hTerm, Finset.sum_const, hScard, nsmul_eq_mul]
    dsimp only [μ]
    ring
  have hSumSq : (Finset.univ : Finset (CoinIdx m n k → Bool)).sum
      (fun ω => (S.sum (fun v => ind ω v)) ^ 2) =
      S.sum (fun u => S.sum (fun v =>
        (2 ^ (Fintype.card (CoinIdx m n k) - (paddedCoin k segs u ∪ paddedCoin k segs v).card) : Rat))) := by
    have hExpand : ∀ ω, (S.sum (fun v => ind ω v)) ^ 2 =
        S.sum (fun u => S.sum (fun v => ind ω u * ind ω v)) := by
      intro ω
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hExpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hProd : ∀ ω : CoinIdx m n k → Bool,
        ind ω u * ind ω v =
          if (∀ c ∈ paddedCoin k segs u ∪ paddedCoin k segs v, ω c = b) then (1 : Rat) else 0 := by
      intro ω
      dsimp only [ind]
      by_cases h1 : ∀ c ∈ paddedCoin k segs u, ω c = b <;>
        by_cases h2 : ∀ c ∈ paddedCoin k segs v, ω c = b
      · have h12 : ∀ c ∈ paddedCoin k segs u ∪ paddedCoin k segs v, ω c = b :=
          Finset.forall_mem_union.mpr ⟨h1, h2⟩
        have e1 : (if ∀ c ∈ paddedCoin k segs u, ω c = b then (1 : Rat) else 0) = 1 :=
          ite_eq_left_iff.mpr fun h => absurd h1 h
        have e2 : (if ∀ c ∈ paddedCoin k segs v, ω c = b then (1 : Rat) else 0) = 1 :=
          ite_eq_left_iff.mpr fun h => absurd h2 h
        have e12 : (if ∀ c ∈ paddedCoin k segs u ∪ paddedCoin k segs v, ω c = b
            then (1 : Rat) else 0) = 1 :=
          ite_eq_left_iff.mpr fun h => absurd h12 h
        rw [e1, e2, e12]
        ring
      · have hNot12 : ¬ ∀ c ∈ paddedCoin k segs u ∪ paddedCoin k segs v, ω c = b :=
          fun h => h2 (Finset.forall_mem_union.mp h).2
        have e1 : (if ∀ c ∈ paddedCoin k segs u, ω c = b then (1 : Rat) else 0) = 1 :=
          ite_eq_left_iff.mpr fun h => absurd h1 h
        have e2 : (if ∀ c ∈ paddedCoin k segs v, ω c = b then (1 : Rat) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => absurd h h2
        have e12 : (if ∀ c ∈ paddedCoin k segs u ∪ paddedCoin k segs v, ω c = b
            then (1 : Rat) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => absurd h hNot12
        rw [e1, e2, e12]
        ring
      · have hNot12 : ¬ ∀ c ∈ paddedCoin k segs u ∪ paddedCoin k segs v, ω c = b :=
          fun h => h1 (Finset.forall_mem_union.mp h).1
        have e1 : (if ∀ c ∈ paddedCoin k segs u, ω c = b then (1 : Rat) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => absurd h h1
        have e2 : (if ∀ c ∈ paddedCoin k segs v, ω c = b then (1 : Rat) else 0) = 1 :=
          ite_eq_left_iff.mpr fun h => absurd h2 h
        have e12 : (if ∀ c ∈ paddedCoin k segs u ∪ paddedCoin k segs v, ω c = b
            then (1 : Rat) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => absurd h hNot12
        rw [e1, e2, e12]
        ring
      · have hNot12 : ¬ ∀ c ∈ paddedCoin k segs u ∪ paddedCoin k segs v, ω c = b :=
          fun h => h1 (Finset.forall_mem_union.mp h).1
        have e1 : (if ∀ c ∈ paddedCoin k segs u, ω c = b then (1 : Rat) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => absurd h h1
        have e2 : (if ∀ c ∈ paddedCoin k segs v, ω c = b then (1 : Rat) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => absurd h h2
        have e12 : (if ∀ c ∈ paddedCoin k segs u ∪ paddedCoin k segs v, ω c = b
            then (1 : Rat) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => absurd h hNot12
        rw [e1, e2, e12]
        ring
    simp_rw [hProd]
    exact sum_filter_const_rat _ b
  have hVarExpand : (Finset.univ : Finset (CoinIdx m n k → Bool)).sum
      (fun ω => (((S.filter (fun v => hit ω v = true)).card : Rat) - μ) ^ 2) =
      (Finset.univ : Finset (CoinIdx m n k → Bool)).sum (fun ω => (S.sum (fun v => ind ω v)) ^ 2) -
        T * μ ^ 2 := by
    have hTerm : ∀ ω, (((S.filter (fun v => hit ω v = true)).card : Rat) - μ) ^ 2 =
        (S.sum (fun v => ind ω v)) ^ 2 - 2 * μ * (S.sum (fun v => ind ω v)) + μ ^ 2 := by
      intro ω
      rw [hXEq ω]
      ring
    simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hSum1]
    have hConst : (Finset.univ : Finset (CoinIdx m n k → Bool)).sum (fun _ => μ ^ 2) = T * μ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool]
      dsimp only [T]
      push_cast
      rfl
    rw [hConst]
    ring
  rw [hVarExpand, hSumSq]
  have hSplitDiag : S.sum (fun u => S.sum (fun v =>
      (2 ^ (Fintype.card (CoinIdx m n k) - (paddedCoin k segs u ∪ paddedCoin k segs v).card) : Rat))) =
      S.sum (fun u => (2 ^ (Fintype.card (CoinIdx m n k) - k) : Rat) +
        (S.erase u).sum (fun v =>
          (2 ^ (Fintype.card (CoinIdx m n k) - (2 * k - (segs u ∩ segs v).card)) : Rat))) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.add_sum_erase S _ hu]
    congr 1
    · have huCard : (paddedCoin k segs u).card = k := paddedCoin_card (hSegPerVar u (hSsub hu))
      rw [Finset.union_self, huCard]
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      have hvMem : v ∈ S := (Finset.mem_erase.mp hv).2
      rw [paddedCoin_union_card (hSegPerVar u (hSsub hu)) (hSegPerVar v (hSsub hvMem)) hne]
  rw [hSplitDiag, Finset.sum_add_distrib]
  have hDiagVal : S.sum (fun _ => (2 ^ (Fintype.card (CoinIdx m n k) - k) : Rat)) =
      (N : Rat) * T / (2 : Rat) ^ k := by
    rw [Finset.sum_const, hScard, nsmul_eq_mul]
    have hkLe : k ≤ Fintype.card (CoinIdx m n k) := by omega
    dsimp only [T]
    have hPow : (2 : Rat) ^ (Fintype.card (CoinIdx m n k) - k) * (2 : Rat) ^ k =
        (2 : Rat) ^ Fintype.card (CoinIdx m n k) := by
      rw [← pow_add, Nat.sub_add_cancel hkLe]
    field_simp
    exact hPow
  have hSubSplit : T * μ ^ 2 = (N : Rat) * T / (2 : Rat) ^ (2 * k) +
      S.sum (fun u => (S.erase u).sum (fun _ => T / (2 : Rat) ^ (2 * k))) := by
    have hConstInner : S.sum (fun u => (S.erase u).sum (fun _ => T / (2 : Rat) ^ (2 * k))) =
        ((N * (N - 1) : Nat) : Rat) * (T / (2 : Rat) ^ (2 * k)) := by
      have hEach : ∀ u ∈ S,
          (S.erase u).sum (fun _ => T / (2 : Rat) ^ (2 * k)) =
            ((N - 1 : Nat) : Rat) * (T / (2 : Rat) ^ (2 * k)) := by
        intro u hu
        rw [Finset.sum_const, Finset.card_erase_of_mem hu, hScard, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, hScard, nsmul_eq_mul]
      push_cast
      ring
    rw [hConstInner]
    dsimp only [μ]
    have hNGe : 1 ≤ N := hNPos
    have h2sq : (2 : Rat) ^ (2 * k) = ((2 : Rat) ^ k) ^ 2 := by rw [mul_comm, pow_mul]
    rw [h2sq]
    have hNatN : (N : Rat) + ((N * (N - 1) : Nat) : Rat) = (N : Rat) ^ 2 := by
      zify [hNGe]
      ring
    calc
      T * ((N : Rat) / (2 : Rat) ^ k) ^ 2 = (N : Rat) ^ 2 * (T / ((2 : Rat) ^ k) ^ 2) := by ring
      _ = ((N : Rat) + ((N * (N - 1) : Nat) : Rat)) * (T / ((2 : Rat) ^ k) ^ 2) := by rw [hNatN]
      _ = (N : Rat) * T / ((2 : Rat) ^ k) ^ 2 +
            ((N * (N - 1) : Nat) : Rat) * (T / ((2 : Rat) ^ k) ^ 2) := by ring
  have hDiagCombine : (N : Rat) * T / (2 : Rat) ^ k - (N : Rat) * T / (2 : Rat) ^ (2 * k) =
      T / (2 : Rat) ^ (2 * k) * ((N : Rat) * ((2 : Rat) ^ k - 1)) := by
    have h2sq : (2 : Rat) ^ (2 * k) = (2 : Rat) ^ k * (2 : Rat) ^ k := by rw [← pow_add, two_mul]
    rw [h2sq]
    field_simp
  have hOffCombine : S.sum (fun u => (S.erase u).sum (fun v =>
      (2 ^ (Fintype.card (CoinIdx m n k) - (2 * k - (segs u ∩ segs v).card)) : Rat))) -
      S.sum (fun u => (S.erase u).sum (fun _ => T / (2 : Rat) ^ (2 * k))) =
      T / (2 : Rat) ^ (2 * k) *
        S.sum (fun u => (S.erase u).sum (fun v => ((2 : Rat) ^ (segs u ∩ segs v).card - 1))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsuv : (segs u ∩ segs v).card ≤ k := by
      calc
        (segs u ∩ segs v).card ≤ (segs u).card := Finset.card_le_card Finset.inter_subset_left
        _ ≤ k := hSegPerVar u (hSsub hu)
    have hdLe : 2 * k - (segs u ∩ segs v).card ≤ Fintype.card (CoinIdx m n k) := by omega
    have hPow1 : (2 : Rat) ^ (Fintype.card (CoinIdx m n k) - (2 * k - (segs u ∩ segs v).card)) *
        (2 : Rat) ^ (2 * k - (segs u ∩ segs v).card) = T := by
      dsimp only [T]
      norm_cast
      rw [← pow_add, Nat.sub_add_cancel hdLe]
    have hPow2 : (2 : Rat) ^ (2 * k - (segs u ∩ segs v).card) * (2 : Rat) ^ (segs u ∩ segs v).card =
        (2 : Rat) ^ (2 * k) := by
      rw [← pow_add]
      congr 1
      omega
    have hTerm : (2 ^ (Fintype.card (CoinIdx m n k) - (2 * k - (segs u ∩ segs v).card)) : Rat) =
        T / (2 : Rat) ^ (2 * k) * (2 : Rat) ^ (segs u ∩ segs v).card := by
      have hpPos : (0 : Rat) < (2 : Rat) ^ (2 * k - (segs u ∩ segs v).card) := by positivity
      field_simp
      calc
        (2 ^ (Fintype.card (CoinIdx m n k) - (2 * k - (segs u ∩ segs v).card)) : Rat) *
            (2 : Rat) ^ (2 * k)
            = (2 ^ (Fintype.card (CoinIdx m n k) - (2 * k - (segs u ∩ segs v).card)) : Rat) *
                ((2 : Rat) ^ (2 * k - (segs u ∩ segs v).card) *
                  (2 : Rat) ^ (segs u ∩ segs v).card) := by rw [← hPow2]
        _ = ((2 ^ (Fintype.card (CoinIdx m n k) - (2 * k - (segs u ∩ segs v).card)) : Rat) *
              (2 : Rat) ^ (2 * k - (segs u ∩ segs v).card)) *
              (2 : Rat) ^ (segs u ∩ segs v).card := by ring
        _ = T * (2 : Rat) ^ (segs u ∩ segs v).card := by rw [hPow1]
    rw [hTerm]
    ring
  have hDouble := varSegs_double_count allVars S hSsub segVars M k hSegPerVar hVarPerSeg
  have hLinSum : (k : Rat) *
      S.sum (fun u => (S.erase u).sum (fun v => ((2 : Rat) ^ (segs u ∩ segs v).card - 1))) ≤
      ((N * k * (M - 1) : Nat) : Rat) * ((2 : Rat) ^ k - 1) := by
    rw [Finset.mul_sum]
    have hTerm : ∀ u ∈ S,
        (k : Rat) * (S.erase u).sum (fun v => ((2 : Rat) ^ (segs u ∩ segs v).card - 1)) ≤
          ((S.erase u).sum (fun v => (segs u ∩ segs v).card) : Rat) * ((2 : Rat) ^ k - 1) := by
      intro u hu
      rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun v _ => ?_
      have hsuv : (segs u ∩ segs v).card ≤ k := by
        calc
          (segs u ∩ segs v).card ≤ (segs u).card := Finset.card_le_card Finset.inter_subset_left
          _ ≤ k := hSegPerVar u (hSsub hu)
      have hLin := two_pow_sub_one_le_linear hk hsuv
      have h2s : 1 ≤ 2 ^ (segs u ∩ segs v).card := Nat.one_le_pow _ 2 (by decide)
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have hLinRat : (k : Rat) * (((2 ^ (segs u ∩ segs v).card - 1 : Nat) : Rat)) ≤
          ((segs u ∩ segs v).card : Rat) * (((2 ^ k - 1 : Nat) : Rat)) := by
        exact_mod_cast hLin
      simpa [Nat.cast_sub h2s, Nat.cast_sub h2k] using hLinRat
    calc
      S.sum (fun u =>
          (k : Rat) * (S.erase u).sum (fun v => ((2 : Rat) ^ (segs u ∩ segs v).card - 1)))
          ≤ S.sum (fun u =>
              ((S.erase u).sum (fun v => (segs u ∩ segs v).card) : Rat) * ((2 : Rat) ^ k - 1)) :=
            Finset.sum_le_sum hTerm
      _ = ((S.sum (fun u => (S.erase u).sum (fun v => (segs u ∩ segs v).card)) : Nat) : Rat) *
            ((2 : Rat) ^ k - 1) := by
          rw [← Finset.sum_mul]; push_cast; rfl
      _ ≤ ((N * k * (M - 1) : Nat) : Rat) * ((2 : Rat) ^ k - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ ?_
          · rw [← hScard]
            exact_mod_cast hDouble
          · have : (1 : Rat) ≤ (2 : Rat) ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by decide)
            linarith
  have hkPosRat : (0 : Rat) < k := by exact_mod_cast hk
  have hOffBound :
      S.sum (fun u => (S.erase u).sum (fun v => ((2 : Rat) ^ (segs u ∩ segs v).card - 1))) ≤
        (N : Rat) * ((M - 1 : Nat) : Rat) * ((2 : Rat) ^ k - 1) := by
    have hCast : ((N * k * (M - 1) : Nat) : Rat) = (k : Rat) * ((N : Rat) * ((M - 1 : Nat) : Rat)) := by
      push_cast; ring
    rw [hCast] at hLinSum
    nlinarith
  have hFinalSum :
      S.sum (fun _ => (2 ^ (Fintype.card (CoinIdx m n k) - k) : Rat)) +
        S.sum (fun u => (S.erase u).sum (fun v =>
          (2 ^ (Fintype.card (CoinIdx m n k) - (2 * k - (segs u ∩ segs v).card)) : Rat))) -
        T * μ ^ 2 ≤
        T / (2 : Rat) ^ (2 * k) * ((N : Rat) * ((2 : Rat) ^ k - 1) * (M : Rat)) := by
    rw [hDiagVal, hSubSplit]
    have hSplitDiff : (N : Rat) * T / (2 : Rat) ^ k +
        S.sum (fun u => (S.erase u).sum (fun v =>
          (2 ^ (Fintype.card (CoinIdx m n k) - (2 * k - (segs u ∩ segs v).card)) : Rat))) -
        ((N : Rat) * T / (2 : Rat) ^ (2 * k) +
          S.sum (fun u => (S.erase u).sum (fun _ => T / (2 : Rat) ^ (2 * k)))) =
        ((N : Rat) * T / (2 : Rat) ^ k - (N : Rat) * T / (2 : Rat) ^ (2 * k)) +
          (S.sum (fun u => (S.erase u).sum (fun v =>
            (2 ^ (Fintype.card (CoinIdx m n k) - (2 * k - (segs u ∩ segs v).card)) : Rat))) -
            S.sum (fun u => (S.erase u).sum (fun _ => T / (2 : Rat) ^ (2 * k)))) := by ring
    rw [hSplitDiff, hDiagCombine, hOffCombine]
    have hTPos : 0 ≤ T / (2 : Rat) ^ (2 * k) := by positivity
    have hMNat : (1 : Rat) + ((M - 1 : Nat) : Rat) = (M : Rat) := by
      zify [hMPos]; ring
    have hSumLe : (N : Rat) * ((2 : Rat) ^ k - 1) +
        S.sum (fun u => (S.erase u).sum (fun v => ((2 : Rat) ^ (segs u ∩ segs v).card - 1))) ≤
        (N : Rat) * ((2 : Rat) ^ k - 1) * (M : Rat) := by
      calc
        (N : Rat) * ((2 : Rat) ^ k - 1) +
            S.sum (fun u => (S.erase u).sum (fun v => ((2 : Rat) ^ (segs u ∩ segs v).card - 1)))
            ≤ (N : Rat) * ((2 : Rat) ^ k - 1) +
                (N : Rat) * ((M - 1 : Nat) : Rat) * ((2 : Rat) ^ k - 1) := by linarith [hOffBound]
        _ = (N : Rat) * ((2 : Rat) ^ k - 1) * (1 + ((M - 1 : Nat) : Rat)) := by ring
        _ = (N : Rat) * ((2 : Rat) ^ k - 1) * (M : Rat) := by rw [hMNat]
    calc
      T / (2 : Rat) ^ (2 * k) * ((N : Rat) * ((2 : Rat) ^ k - 1)) +
          T / (2 : Rat) ^ (2 * k) *
            S.sum (fun u => (S.erase u).sum (fun v => ((2 : Rat) ^ (segs u ∩ segs v).card - 1)))
          = T / (2 : Rat) ^ (2 * k) * ((N : Rat) * ((2 : Rat) ^ k - 1) +
              S.sum (fun u => (S.erase u).sum (fun v => ((2 : Rat) ^ (segs u ∩ segs v).card - 1)))) := by
            ring
      _ ≤ T / (2 : Rat) ^ (2 * k) * ((N : Rat) * ((2 : Rat) ^ k - 1) * (M : Rat)) :=
          mul_le_mul_of_nonneg_left hSumLe hTPos
  exact hFinalSum

private theorem bad_event_chebyshev_lt {m n k t N : Nat} (hk : 1 ≤ k) (ht : 2 ≤ t)
    (hNMin : familyNMin t k ≤ N)
    (allVars S : Finset (Fin n)) (hSsub : S ⊆ allVars) (hScard : S.card = N)
    (segVars : Fin m → Finset (Fin n))
    (hSegPerVar : ∀ v ∈ allVars, (Finset.univ.filter (fun r => v ∈ segVars r)).card ≤ k)
    (hVarPerSeg : ∀ r : Fin m, (segVars r ∩ allVars).card ≤
      if N ≤ familyPParam t k then 1 else (t * k * N + familyPParam t k - 1) / familyPParam t k)
    (b : Bool) :
    let segs : Fin n → Finset (Fin m) := fun v => Finset.univ.filter (fun r => v ∈ segVars r)
    let hit : (CoinIdx m n k → Bool) → Fin n → Bool :=
      fun ω v => decide (∀ c ∈ paddedCoin k segs v, ω c = b)
    let bad := Finset.univ.filter (fun ω : CoinIdx m n k → Bool =>
      (S.filter (fun v => hit ω v = true)).card * (3 * 2 ^ k) ≤ 2 * N)
    2 * t * bad.card < Fintype.card (CoinIdx m n k → Bool) := by
  intro segs hit bad
  let p := familyPParam t k
  let M := if N ≤ p then 1 else (t * k * N + p - 1) / p
  have hpPos : 0 < p :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) hk)
      (Nat.pow_pos (by decide))
  have h2kPos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hNPos : 0 < N := by
    have hPosMin : 0 < familyNMin t k :=
      Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) h2kPos
    exact Nat.lt_of_lt_of_le hPosMin hNMin
  have hnGe : N ≤ n := by
    calc
      N = S.card := hScard.symm
      _ ≤ Fintype.card (Fin n) := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  have hnLarge : 2 * k ≤ m + n * k := by
    have h2Le : 2 ≤ N := by
      have : 2 ≤ 18 * t * 2 ^ k := by
        have h1 : 1 ≤ 2 ^ k := h2kPos
        nlinarith
      exact le_trans this hNMin
    have hkLe : 2 * k ≤ 2 * k := le_rfl
    have hProd : 2 * k ≤ n * k := Nat.mul_le_mul_right k (le_trans h2Le hnGe)
    omega
  have hMPos : 1 ≤ M := by
    dsimp only [M]
    split_ifs with hle
    · exact le_rfl
    · have htk : 1 ≤ t * k * N := Nat.mul_pos (Nat.mul_pos (by omega) hk) hNPos
      have hNum : p ≤ t * k * N + p - 1 := by omega
      exact Nat.div_pos hNum hpPos
  have hVar : (Finset.univ : Finset (CoinIdx m n k → Bool)).sum
      (fun ω => (((S.filter (fun v => hit ω v = true)).card : Rat) - (N : Rat) / (2 : Rat) ^ k) ^ 2) ≤
      ((2 : Rat) ^ Fintype.card (CoinIdx m n k)) / (2 : Rat) ^ (2 * k) *
        ((N : Rat) * ((2 : Rat) ^ k - 1) * (M : Rat)) :=
    single_event_variance_sum hk hNPos allVars S hSsub hScard segVars M hMPos hSegPerVar
      hVarPerSeg hnLarge b
  let T : Rat := (2 : Rat) ^ Fintype.card (CoinIdx m n k)
  let μ : Rat := (N : Rat) / (2 : Rat) ^ k
  have hPowkPos : (0 : Rat) < (2 : Rat) ^ k := by positivity
  have hLowerBad : ∀ ω ∈ bad, (N : Rat) ^ 2 / (9 * (2 : Rat) ^ (2 * k)) ≤
      (((S.filter (fun v => hit ω v = true)).card : Rat) - μ) ^ 2 := by
    intro ω hω
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    have hRat : (((S.filter (fun v => hit ω v = true)).card : Rat)) * (3 * (2 : Rat) ^ k) ≤
        2 * (N : Rat) := by exact_mod_cast hω
    have h3kPos : (0 : Rat) < 3 * (2 : Rat) ^ k := by positivity
    have hDivBound : ((S.filter (fun v => hit ω v = true)).card : Rat) ≤
        2 * (N : Rat) / (3 * (2 : Rat) ^ k) := (le_div_iff₀ h3kPos).mpr hRat
    have hDiff : (N : Rat) / (3 * (2 : Rat) ^ k) ≤
        μ - ((S.filter (fun v => hit ω v = true)).card : Rat) := by
      dsimp only [μ]
      have hEq : (N : Rat) / (2 : Rat) ^ k = 3 * (N : Rat) / (3 * (2 : Rat) ^ k) := by
        field_simp
      have h3 : 3 * (N : Rat) / (3 * (2 : Rat) ^ k) = 3 * ((N : Rat) / (3 * (2 : Rat) ^ k)) := by
        ring
      have h2 : 2 * (N : Rat) / (3 * (2 : Rat) ^ k) = 2 * ((N : Rat) / (3 * (2 : Rat) ^ k)) := by
        ring
      rw [h2] at hDivBound
      rw [hEq, h3]
      linarith
    have hSq := pow_le_pow_left₀ (by positivity) hDiff 2
    have hPow2k : ((2 : Rat) ^ k) ^ 2 = (2 : Rat) ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hSqId : ((N : Rat) / (3 * (2 : Rat) ^ k)) ^ 2 =
        (N : Rat) ^ 2 / (9 * (2 : Rat) ^ (2 * k)) := by
      rw [div_pow, mul_pow, ← hPow2k]
      ring
    have hNegSq : (μ - ((S.filter (fun v => hit ω v = true)).card : Rat)) ^ 2 =
        (((S.filter (fun v => hit ω v = true)).card : Rat) - μ) ^ 2 := by ring
    rw [hSqId, hNegSq] at hSq
    exact hSq
  have hSumBad : (bad.card : Rat) * ((N : Rat) ^ 2 / (9 * (2 : Rat) ^ (2 * k))) ≤
      ((2 : Rat) ^ Fintype.card (CoinIdx m n k)) / (2 : Rat) ^ (2 * k) *
        ((N : Rat) * ((2 : Rat) ^ k - 1) * (M : Rat)) := by
    calc
      (bad.card : Rat) * ((N : Rat) ^ 2 / (9 * (2 : Rat) ^ (2 * k)))
          = bad.sum (fun _ => (N : Rat) ^ 2 / (9 * (2 : Rat) ^ (2 * k))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ bad.sum (fun ω => (((S.filter (fun v => hit ω v = true)).card : Rat) - μ) ^ 2) :=
            Finset.sum_le_sum hLowerBad
      _ ≤ (Finset.univ : Finset (CoinIdx m n k → Bool)).sum
            (fun ω => (((S.filter (fun v => hit ω v = true)).card : Rat) - μ) ^ 2) :=
            Finset.sum_le_univ_sum_of_nonneg (fun ω => sq_nonneg _)
      _ ≤ T / (2 : Rat) ^ (2 * k) * ((N : Rat) * ((2 : Rat) ^ k - 1) * (M : Rat)) := hVar
  have hMulBound : (2 * t : Rat) * (bad.card : Rat) * (N : Rat) ^ 2 ≤
      T * ((18 * t : Rat) * (N : Rat) * ((2 : Rat) ^ k - 1) * (M : Rat)) := by
    have h2kPosRat : (0 : Rat) < (2 : Rat) ^ (2 * k) := by positivity
    have h9 : (0 : Rat) < 9 * (2 : Rat) ^ (2 * k) := by positivity
    have hScaled := mul_le_mul_of_nonneg_left hSumBad
      (by positivity : (0 : Rat) ≤ (2 * t : Rat) * (9 * (2 : Rat) ^ (2 * k)))
    have hLHS : (2 * t : Rat) * (9 * (2 : Rat) ^ (2 * k)) *
        ((bad.card : Rat) * ((N : Rat) ^ 2 / (9 * (2 : Rat) ^ (2 * k)))) =
        (2 * t : Rat) * (bad.card : Rat) * (N : Rat) ^ 2 := by
      field_simp
    have hRHS : (2 * t : Rat) * (9 * (2 : Rat) ^ (2 * k)) *
        (T / (2 : Rat) ^ (2 * k) * ((N : Rat) * ((2 : Rat) ^ k - 1) * (M : Rat))) =
        T * ((18 * t : Rat) * (N : Rat) * ((2 : Rat) ^ k - 1) * (M : Rat)) := by
      field_simp
      ring
    linarith
  have hFactorStrict :
      (18 * t : Rat) * (N : Rat) * ((2 : Rat) ^ k - 1) * (M : Rat) < (N : Rat) ^ 2 := by
    have hNPosRat : (0 : Rat) < (N : Rat) := by exact_mod_cast hNPos
    have htPosRat : (0 : Rat) < (t : Rat) := by exact_mod_cast (by omega : 0 < t)
    have h2kSubLt : ((2 : Rat) ^ k - 1) < (2 : Rat) ^ k := by linarith
    have h2kGe1 : (1 : Rat) ≤ (2 : Rat) ^ k := by exact_mod_cast h2kPos
    have h2kSubNonneg : 0 ≤ (2 : Rat) ^ k - 1 := sub_nonneg.mpr h2kGe1
    by_cases hle : N ≤ p
    · have hMEq : M = 1 := by simp [M, hle]
      rw [hMEq]
      have hMinRat : (18 * t : Rat) * (2 : Rat) ^ k ≤ (N : Rat) := by
        exact_mod_cast (by simpa [familyNMin] using hNMin : 18 * t * 2 ^ k ≤ N)
      have hStrict1 : (18 * t : Rat) * (N : Rat) * ((2 : Rat) ^ k - 1) * ((1 : Nat) : Rat) <
          (18 * t : Rat) * (N : Rat) * (2 : Rat) ^ k := by
        have hPre : (0 : Rat) < (18 * t : Rat) * (N : Rat) := by positivity
        simpa [Nat.cast_one, mul_one] using mul_lt_mul_of_pos_left h2kSubLt hPre
      have hGeN2 : (18 * t : Rat) * (N : Rat) * (2 : Rat) ^ k ≤ (N : Rat) ^ 2 := by
        calc
          (18 * t : Rat) * (N : Rat) * (2 : Rat) ^ k
              = (N : Rat) * ((18 * t : Rat) * (2 : Rat) ^ k) := by ring
          _ ≤ (N : Rat) * (N : Rat) := mul_le_mul_of_nonneg_left hMinRat (le_of_lt hNPosRat)
          _ = (N : Rat) ^ 2 := by ring
      linarith
    · have hpLt : p < N := Nat.lt_of_not_ge hle
      have hMEq : M = (t * k * N + p - 1) / p := by simp [M, hle]
      have hMSub : ((M - 1 : Nat) : Rat) * (p : Rat) < (t * k * N : Nat) := by
        have htkNPos : 0 < t * k * N := Nat.mul_pos (Nat.mul_pos (by omega) hk) hNPos
        have hNat := ceilDiv_sub_one_mul_lt htkNPos hpPos
        rw [← hMEq] at hNat
        exact_mod_cast hNat
      have hpRat : (p : Rat) = 36 * (t : Rat) * (t : Rat) * (k : Rat) * (2 : Rat) ^ k := by
        dsimp [p, familyPParam]; push_cast; ring
      have hpLtRat : (p : Rat) < (N : Rat) := by exact_mod_cast hpLt
      have hkRat : (1 : Rat) ≤ (k : Rat) := by exact_mod_cast hk
      have htRat : (2 : Rat) ≤ (t : Rat) := by exact_mod_cast ht
      have hpPosRat : (0 : Rat) < (p : Rat) := by exact_mod_cast hpPos
      have hTerm1 : (18 * t : Rat) * (N : Rat) * ((2 : Rat) ^ k - 1) < (N : Rat) ^ 2 / 4 := by
        have h72 : 4 * (18 * (t : Rat) * (2 : Rat) ^ k) ≤ (p : Rat) := by
          have htk1 : (2 : Rat) ≤ (t : Rat) * (k : Rat) := by
            calc
              (2 : Rat) = 2 * 1 := by norm_num
              _ ≤ (t : Rat) * (k : Rat) := mul_le_mul htRat hkRat (by norm_num) (by positivity)
          have hCore : (4 * 18 : Rat) ≤ 36 * ((t : Rat) * (k : Rat)) := by linarith
          have hMul : (4 * 18 : Rat) * ((t : Rat) * (2 : Rat) ^ k) ≤
              (36 * ((t : Rat) * (k : Rat))) * ((t : Rat) * (2 : Rat) ^ k) :=
            mul_le_mul_of_nonneg_right hCore (by positivity)
          rw [hpRat]
          linarith
        have h1 : (18 * t : Rat) * (N : Rat) * ((2 : Rat) ^ k - 1) <
            (18 * t : Rat) * (N : Rat) * (2 : Rat) ^ k :=
          mul_lt_mul_of_pos_left h2kSubLt (by positivity)
        have h2 : 4 * ((18 * t : Rat) * (N : Rat) * (2 : Rat) ^ k) ≤ (p : Rat) * (N : Rat) := by
          have := mul_le_mul_of_nonneg_right h72 (le_of_lt hNPosRat)
          linarith
        have h3 : (p : Rat) * (N : Rat) < (N : Rat) * (N : Rat) :=
          mul_lt_mul_of_pos_right hpLtRat hNPosRat
        have h4 : (N : Rat) * (N : Rat) = (N : Rat) ^ 2 := by ring
        linarith
      have hMWrite : (M : Rat) = 1 + ((M - 1 : Nat) : Rat) := by zify [hMPos]; ring
      have hTerm2 : (18 * t : Rat) * (N : Rat) * ((2 : Rat) ^ k - 1) * ((M - 1 : Nat) : Rat) <
          (N : Rat) ^ 2 / 2 := by
        have hB : (18 * t : Rat) * (N : Rat) * ((2 : Rat) ^ k - 1) ≤
            (18 * t : Rat) * (N : Rat) * (2 : Rat) ^ k :=
          mul_le_mul_of_nonneg_left (le_of_lt h2kSubLt) (by positivity)
        have hC : 0 ≤ ((M - 1 : Nat) : Rat) * (p : Rat) := by positivity
        have hMulP : (18 * t : Rat) * (N : Rat) * ((2 : Rat) ^ k - 1) *
            (((M - 1 : Nat) : Rat) * (p : Rat)) <
            (18 * t : Rat) * (N : Rat) * (2 : Rat) ^ k * ((t * k * N : Nat) : Rat) := by
          calc
            (18 * t : Rat) * (N : Rat) * ((2 : Rat) ^ k - 1) * (((M - 1 : Nat) : Rat) * (p : Rat))
                ≤ (18 * t : Rat) * (N : Rat) * (2 : Rat) ^ k * (((M - 1 : Nat) : Rat) * (p : Rat)) :=
                  mul_le_mul_of_nonneg_right hB hC
            _ < (18 * t : Rat) * (N : Rat) * (2 : Rat) ^ k * ((t * k * N : Nat) : Rat) :=
                  mul_lt_mul_of_pos_left hMSub (by positivity)
        have hSimp : (18 * t : Rat) * (N : Rat) * (2 : Rat) ^ k * ((t * k * N : Nat) : Rat) =
            ((N : Rat) ^ 2 / 2) * (p : Rat) := by
          rw [hpRat]
          push_cast
          ring
        rw [hSimp] at hMulP
        have hAssoc : ((18 * t : Rat) * (N : Rat) * ((2 : Rat) ^ k - 1) * ((M - 1 : Nat) : Rat)) *
            (p : Rat) < ((N : Rat) ^ 2 / 2) * (p : Rat) := by
          linarith
        exact lt_of_mul_lt_mul_right hAssoc (le_of_lt hpPosRat)
      calc
        (18 * t : Rat) * (N : Rat) * ((2 : Rat) ^ k - 1) * (M : Rat)
            = (18 * t : Rat) * (N : Rat) * ((2 : Rat) ^ k - 1) +
                (18 * t : Rat) * (N : Rat) * ((2 : Rat) ^ k - 1) * ((M - 1 : Nat) : Rat) := by
              rw [hMWrite]; ring
        _ < (N : Rat) ^ 2 / 4 + (N : Rat) ^ 2 / 2 := add_lt_add hTerm1 hTerm2
        _ < (N : Rat) ^ 2 := by
              have : 0 < (N : Rat) ^ 2 := pow_pos hNPosRat 2
              linarith
  have hTPosRat : (0 : Rat) < T := by positivity
  have hNSqPos : (0 : Rat) < (N : Rat) ^ 2 := by
    have : (0 : Rat) < (N : Rat) := by exact_mod_cast hNPos
    positivity
  have hStrictRat : (2 * t : Rat) * (bad.card : Rat) * (N : Rat) ^ 2 < T * (N : Rat) ^ 2 :=
    lt_of_le_of_lt hMulBound (mul_lt_mul_of_pos_left hFactorStrict hTPosRat)
  have hLessRat : ((2 * t * bad.card : Nat) : Rat) < T := by
    have h1 : (2 * t : Rat) * (bad.card : Rat) < T := lt_of_mul_lt_mul_right hStrictRat (le_of_lt hNSqPos)
    simpa [Nat.cast_mul] using h1
  have hTRatEq : T = (Fintype.card (CoinIdx m n k → Bool) : Rat) := by
    dsimp only [T]
    rw [Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  rw [hTRatEq] at hLessRat
  exact_mod_cast hLessRat

/-- **Lemma 4 (Generalized `t`-Family Balanced Segment Coloring)**: given `t ≥ 2` disjoint
variable sets `sets : Fin t → Finset (Fin n)` of common cardinality `N ≥ 18 * t * 2^k` and a
system of `m` segments `segVars` where every variable in `⋃ i, sets i` appears in at most `k`
segments and every segment meets `⋃ i, sets i` in at most `M` variables (`1` when `N ≤ p`,
`⌈t * k * N / p⌉` when `p < N` with `p = 36 * t^2 * k * 2^k`), there exists a Boolean coloring
`χ : Fin m → Bool` inducing disjoint `U, W ⊆ ⋃ i, sets i` whose intersections with every
`sets i` satisfy `(U ∩ sets i).card * (3 * 2^k) > 2 * N` and `(W ∩ sets i).card * (3 * 2^k) > 2 * N`. -/
theorem lemma4_family_coloring {m n k t N : Nat} (hk : 1 ≤ k) (ht : 2 ≤ t)
    (hNMin : familyNMin t k ≤ N) (sets : Fin t → Finset (Fin n))
    (_hDisj : ∀ i j, i ≠ j → Disjoint (sets i) (sets j))
    (hCard : ∀ i, (sets i).card = N) (segVars : Fin m → Finset (Fin n))
    (hSegPerVar : ∀ v ∈ Finset.univ.biUnion sets,
      (Finset.univ.filter (fun r => v ∈ segVars r)).card ≤ k)
    (hVarPerSeg : ∀ r : Fin m, (segVars r ∩ Finset.univ.biUnion sets).card ≤
      if N ≤ familyPParam t k then 1 else (t * k * N + familyPParam t k - 1) / familyPParam t k) :
    ∃ (χ : Fin m → Bool) (U W : Finset (Fin n)),
      Disjoint U W ∧
      U ⊆ Finset.univ.biUnion sets ∧
      W ⊆ Finset.univ.biUnion sets ∧
      (∀ v ∈ U, ∀ r : Fin m, v ∈ segVars r → χ r = false) ∧
      (∀ v ∈ W, ∀ r : Fin m, v ∈ segVars r → χ r = true) ∧
      (∀ i : Fin t, 2 * N < (U ∩ sets i).card * (3 * 2 ^ k)) ∧
      (∀ i : Fin t, 2 * N < (W ∩ sets i).card * (3 * 2 ^ k)) := by
  let allVars : Finset (Fin n) := Finset.univ.biUnion sets
  let segs : Fin n → Finset (Fin m) := fun v => Finset.univ.filter (fun r => v ∈ segVars r)
  let badEvent : Fin t × Bool → Finset (CoinIdx m n k → Bool) := fun ⟨i, b⟩ =>
    Finset.univ.filter (fun ω =>
      ((sets i).filter (fun v => decide (∀ c ∈ paddedCoin k segs v, ω c = b) = true)).card *
        (3 * 2 ^ k) ≤ 2 * N)
  let allBad := (Finset.univ : Finset (Fin t × Bool)).biUnion badEvent
  have hEachBad : ∀ p : Fin t × Bool, 2 * t * (badEvent p).card <
      Fintype.card (CoinIdx m n k → Bool) := by
    rintro ⟨i, b⟩
    exact bad_event_chebyshev_lt hk ht hNMin allVars (sets i)
      (Finset.subset_biUnion_of_mem sets (Finset.mem_univ i)) (hCard i) segVars
      hSegPerVar hVarPerSeg b
  have hSumBad : allBad.card < Fintype.card (CoinIdx m n k → Bool) := by
    have hSub : allBad.card ≤ (Finset.univ : Finset (Fin t × Bool)).sum (fun p => (badEvent p).card) :=
      Finset.card_biUnion_le
    have hMul : 2 * t * allBad.card <
        2 * t * Fintype.card (CoinIdx m n k → Bool) := by
      calc
        2 * t * allBad.card
            ≤ 2 * t * (Finset.univ : Finset (Fin t × Bool)).sum (fun p => (badEvent p).card) :=
              Nat.mul_le_mul_left (2 * t) hSub
        _ = (Finset.univ : Finset (Fin t × Bool)).sum (fun p => 2 * t * (badEvent p).card) := by
              rw [Finset.mul_sum]
        _ < (Finset.univ : Finset (Fin t × Bool)).sum (fun _ => Fintype.card (CoinIdx m n k → Bool)) := by
              have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
              refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_
              intro p _
              exact hEachBad p
        _ = (2 * t) * Fintype.card (CoinIdx m n k → Bool) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                Fintype.card_bool, Nat.nsmul_eq_mul]
              ring
    exact Nat.lt_of_mul_lt_mul_left hMul
  have hGoodExists : ∃ ω : CoinIdx m n k → Bool, ω ∉ allBad := by
    by_contra hAll
    push Not at hAll
    have hUnivSub : (Finset.univ : Finset (CoinIdx m n k → Bool)) ⊆ allBad := fun ω _ => hAll ω
    have hCardGe := Finset.card_le_card hUnivSub
    rw [Finset.card_univ] at hCardGe
    omega
  rcases hGoodExists with ⟨ω, hωNotBad⟩
  let χ : Fin m → Bool := fun r => ω (Sum.inl r)
  let U : Finset (Fin n) := allVars.filter (fun v => ∀ c ∈ paddedCoin k segs v, ω c = false)
  let W : Finset (Fin n) := allVars.filter (fun v => ∀ c ∈ paddedCoin k segs v, ω c = true)
  refine ⟨χ, U, W, ?_, Finset.filter_subset _ allVars, Finset.filter_subset _ allVars,
    ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvU hvW
    simp only [U, W, Finset.mem_filter] at hvU hvW
    have hvCard : (paddedCoin k segs v).card = k := paddedCoin_card (hSegPerVar v hvU.1)
    have hNonempty : (paddedCoin k segs v).Nonempty := Finset.card_pos.mp (by omega)
    rcases hNonempty with ⟨c, hc⟩
    have hf := hvU.2 c hc
    have ht := hvW.2 c hc
    rw [hf] at ht
    cases ht
  · intro v hv r hr
    simp only [U, Finset.mem_filter] at hv
    have hrIn : r ∈ segs v := by simp [segs, hr]
    have hcIn : Sum.inl r ∈ paddedCoin k segs v :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl hrIn)
    exact hv.2 (Sum.inl r) hcIn
  · intro v hv r hr
    simp only [W, Finset.mem_filter] at hv
    have hrIn : r ∈ segs v := by simp [segs, hr]
    have hcIn : Sum.inl r ∈ paddedCoin k segs v :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl hrIn)
    exact hv.2 (Sum.inl r) hcIn
  · intro i
    have hNotI : ω ∉ badEvent (i, false) := fun hMem =>
      hωNotBad (Finset.mem_biUnion.mpr ⟨(i, false), Finset.mem_univ _, hMem⟩)
    simp only [badEvent, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hNotI
    have hEqFilter : U ∩ sets i = (sets i).filter
        (fun v => decide (∀ c ∈ paddedCoin k segs v, ω c = false) = true) := by
      ext v
      simp only [U, Finset.mem_inter, Finset.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨_, hAll⟩, hsi⟩
        exact ⟨hsi, hAll⟩
      · rintro ⟨hsi, hAll⟩
        exact ⟨⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hsi⟩, hAll⟩, hsi⟩
    rw [hEqFilter]
    exact hNotI
  · intro i
    have hNotI : ω ∉ badEvent (i, true) := fun hMem =>
      hωNotBad (Finset.mem_biUnion.mpr ⟨(i, true), Finset.mem_univ _, hMem⟩)
    simp only [badEvent, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hNotI
    have hEqFilter : W ∩ sets i = (sets i).filter
        (fun v => decide (∀ c ∈ paddedCoin k segs v, ω c = true) = true) := by
      ext v
      simp only [W, Finset.mem_inter, Finset.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨_, hAll⟩, hsi⟩
        exact ⟨hsi, hAll⟩
      · rintro ⟨hsi, hAll⟩
        exact ⟨⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hsi⟩, hAll⟩, hsi⟩
    rw [hEqFilter]
    exact hNotI

/-- **Lemma 4 (Two-Set Balanced Segment Coloring)**: specialization of `lemma4_family_coloring`
to two disjoint `N`-sets `A, B : Finset (Fin n)` with `N ≥ 36 * 2^k` and threshold `p = 144 * k * 2^k`. -/
theorem lemma4_segment_coloring {m n k N : Nat} (hk : 1 ≤ k) (hNMin : 36 * 2 ^ k ≤ N)
    (A B : Finset (Fin n)) (hDisjAB : Disjoint A B) (hCardA : A.card = N) (hCardB : B.card = N)
    (segVars : Fin m → Finset (Fin n))
    (hSegPerVar : ∀ v ∈ A ∪ B, (Finset.univ.filter (fun r => v ∈ segVars r)).card ≤ k)
    (hVarPerSeg : ∀ r : Fin m, (segVars r ∩ (A ∪ B)).card ≤
      if N ≤ pParam k then 1 else (2 * k * N + pParam k - 1) / pParam k) :
    ∃ (χ : Fin m → Bool) (U W : Finset (Fin n)),
      Disjoint U W ∧
      U ⊆ A ∪ B ∧
      W ⊆ A ∪ B ∧
      (∀ v ∈ U, ∀ r : Fin m, v ∈ segVars r → χ r = false) ∧
      (∀ v ∈ W, ∀ r : Fin m, v ∈ segVars r → χ r = true) ∧
      2 * N < (U ∩ A).card * (3 * 2 ^ k) ∧
      2 * N < (U ∩ B).card * (3 * 2 ^ k) ∧
      2 * N < (W ∩ A).card * (3 * 2 ^ k) ∧
      2 * N < (W ∩ B).card * (3 * 2 ^ k) := by
  let sets : Fin 2 → Finset (Fin n) := fun i => if i = 0 then A else B
  have hUnion : Finset.univ.biUnion sets = A ∪ B := by
    ext v
    simp only [sets, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (by simpa using hi)
      · exact Or.inr (by simpa using hi)
    · rintro (h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
  have hDisj : ∀ i j : Fin 2, i ≠ j → Disjoint (sets i) (sets j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hDisjAB
    · exact hDisjAB.symm
    · exact absurd rfl hij
  have hCard : ∀ i : Fin 2, (sets i).card = N := by
    intro i
    fin_cases i
    · exact hCardA
    · exact hCardB
  have hNMin2 : familyNMin 2 k ≤ N := by rw [familyNMin_two]; exact hNMin
  have hSeg2 : ∀ v ∈ Finset.univ.biUnion sets,
      (Finset.univ.filter (fun r => v ∈ segVars r)).card ≤ k := by
    rw [hUnion]; exact hSegPerVar
  have hVar2 : ∀ r : Fin m, (segVars r ∩ Finset.univ.biUnion sets).card ≤
      if N ≤ familyPParam 2 k then 1 else (2 * k * N + familyPParam 2 k - 1) / familyPParam 2 k := by
    intro r
    rw [hUnion, familyPParam_two]
    exact hVarPerSeg r
  rcases lemma4_family_coloring hk (le_rfl : 2 ≤ 2) hNMin2 sets hDisj hCard segVars hSeg2 hVar2 with
    ⟨χ, U, W, hDUW, hUsub, hWsub, hCU, hCW, hUAW, hWAW⟩
  rw [hUnion] at hUsub hWsub
  have hs0 : sets 0 = A := rfl
  have hs1 : sets 1 = B := rfl
  have h0U := hUAW 0; have h1U := hUAW 1; have h0W := hWAW 0; have h1W := hWAW 1
  rw [hs0] at h0U h0W
  rw [hs1] at h1U h1W
  refine ⟨χ, U, W, hDUW, hUsub, hWsub, hCU, hCW, h0U, h1U, h0W, h1W⟩

/-! ## Section 3: Pseudo-Rectangles, Greedy DAG Segmentation, and Lemma 5 -/

/-- Flip all sink outputs of a deterministic syntactic branching program without modifying its
underlying query DAG or rank ordering. -/
@[reducible] def SyntacticBP.neg {n : Nat} (B : SyntacticBP n) : SyntacticBP n where
  numVertices := B.numVertices
  start := B.start
  isSink := B.isSink
  var := B.var
  next := B.next
  out := fun u => !B.out u
  rank := B.rank
  rank_lt := B.rank_lt

private theorem SyntacticBP.neg_evalFrom {n : Nat} (B : SyntacticBP n) (x : BoolInput n) :
    ∀ m u, B.rank u ≤ m → B.neg.evalFrom x u = !B.evalFrom x u
  | 0, u, hu => by
      have hRank0 : B.rank u = 0 := Nat.eq_zero_of_le_zero hu
      have hSink : B.isSink u = true := by
        cases hs : B.isSink u with
        | true => rfl
        | false => have := B.rank_lt u false hs; omega
      have hSinkN : B.neg.isSink u = true := hSink
      rw [SyntacticBP.evalFrom_sink _ x hSinkN, SyntacticBP.evalFrom_sink B x hSink]
  | m + 1, u, hu => by
      by_cases hs : B.isSink u = false
      · have hNsN : B.neg.isSink u = false := hs
        rw [SyntacticBP.evalFrom_step _ x hNsN, SyntacticBP.evalFrom_step B x hs]
        have hlt := B.rank_lt u (x (B.var u)) hs
        exact SyntacticBP.neg_evalFrom B x m (B.next u (x (B.var u))) (by omega)
      · have hst : B.isSink u = true := Bool.eq_true_of_not_eq_false hs
        have hstN : B.neg.isSink u = true := hst
        rw [SyntacticBP.evalFrom_sink _ x hstN, SyntacticBP.evalFrom_sink B x hst]

/-- Negated branching program evaluates to `!B.eval x` on every input `x`. -/
theorem SyntacticBP.neg_eval {n : Nat} (B : SyntacticBP n) (x : BoolInput n) :
    B.neg.eval x = !B.eval x :=
  SyntacticBP.neg_evalFrom B x (B.rank B.start) B.start le_rfl

/-- Sink-output negation preserves syntactic read-`k`. -/
theorem SyntacticBP.neg_isReadK {n k : Nat} {B : SyntacticBP n} (hk : B.IsReadK k) :
    B.neg.IsReadK k := by
  intro u w tr hw v
  have hWalk : DetWalk B u w tr := by
    induction hw with
    | nil a => exact @DetWalk.nil _ B a
    | step b hNs hv _ ih => exact @DetWalk.step _ B _ _ _ b hNs hv _ ih
  exact hk u w tr hWalk v

/-- Sink-output negation preserves branching program size. -/
theorem SyntacticBP.neg_size {n : Nat} (B : SyntacticBP n) :
    B.neg.size = B.size := rfl

/-- Combinatorial pseudo-rectangle in `{0, 1}^n` determined by disjoint active variable
subsets `U, W`, fixed complement assignment `zC` on `C = univ \ (U ∪ W)`, and independent
Boolean projection fibers `AR ⊆ (U → Bool)` and `BR ⊆ (W → Bool)`. -/
structure PseudoRectangle (n : Nat) where
  -- First active variable half `U`.
  U : Finset (Fin n)
  -- Second active variable half `W`, disjoint from `U`.
  W : Finset (Fin n)
  -- Fixed complement variable subset `C`.
  C : Finset (Fin n)
  -- Disjointness invariant between `U` and `W`.
  hDisjUW : Disjoint U W
  -- Exact complement invariant `C = Finset.univ \ (U ∪ W)`.
  hCEq : C = Finset.univ \ (U ∪ W)
  -- Fixed Boolean values on `C`.
  zC : BoolInput n
  -- Projection fiber on `U`.
  AR : Finset (U → Bool)
  -- Projection fiber on `W`.
  BR : Finset (W → Bool)

/-- Membership of an input `x : BoolInput n` inside a `PseudoRectangle n`. -/
def PseudoRectangle.contains {n : Nat} (R : PseudoRectangle n) (x : BoolInput n) : Prop :=
  (∀ i ∈ R.C, x i = R.zC i) ∧ (fun u : R.U => x u.val) ∈ R.AR ∧ (fun w : R.W => x w.val) ∈ R.BR

instance instDecidablePredPseudoRectangleContains {n : Nat} (R : PseudoRectangle n) :
    DecidablePred R.contains :=
  fun x => inferInstanceAs (Decidable
    ((∀ i ∈ R.C, x i = R.zC i) ∧ (fun u : R.U => x u.val) ∈ R.AR ∧
      (fun w : R.W => x w.val) ∈ R.BR))

/-- Total cardinality `|AR| * |BR|` of inputs belonging to `R`. -/
def PseudoRectangle.boxCard {n : Nat} (R : PseudoRectangle n) : Nat :=
  R.AR.card * R.BR.card

/-- Exact equality between the filtered hypercube count of `R.contains` and `R.boxCard`. -/
theorem PseudoRectangle.card_contains {n : Nat} (R : PseudoRectangle n) :
    (Finset.univ.filter R.contains).card = R.boxCard := by
  dsimp only [PseudoRectangle.boxCard]
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun x _ => ((fun u : R.U => x u.val), (fun w : R.W => x w.val))) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PseudoRectangle.contains] at hx
    exact Finset.mem_product.mpr ⟨hx.2.1, hx.2.2⟩
  · intro x1 hx1 x2 hx2 hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PseudoRectangle.contains] at hx1 hx2
    have hU := Prod.mk.inj hEq |>.1
    have hW := Prod.mk.inj hEq |>.2
    funext i
    by_cases hiU : i ∈ R.U
    · exact congrFun hU ⟨i, hiU⟩
    · by_cases hiW : i ∈ R.W
      · exact congrFun hW ⟨i, hiW⟩
      · have hiC : i ∈ R.C := by
          rw [R.hCEq]
          simp [hiU, hiW]
        exact (hx1.1 i hiC).trans (hx2.1 i hiC).symm
  · rintro ⟨uA, wB⟩ hp
    rcases Finset.mem_product.mp hp with ⟨huA, hwB⟩
    let x : BoolInput n := fun i =>
      if hU : i ∈ R.U then uA ⟨i, hU⟩ else if hW : i ∈ R.W then wB ⟨i, hW⟩ else R.zC i
    refine ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, PseudoRectangle.contains]
      refine ⟨?_, ?_, ?_⟩
      · intro i hiC
        rw [R.hCEq] at hiC
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hiC
        simp [x, hiC.1, hiC.2]
      · have huEq : (fun u : R.U => x u.val) = uA := by
          funext u
          simp [x, u.2]
        simpa [huEq] using huA
      · have hwEq : (fun w : R.W => x w.val) = wB := by
          funext w
          have hwNotU : w.val ∉ R.U := Finset.disjoint_right.mp R.hDisjUW w.2
          simp [x, hwNotU, w.2]
        simpa [hwEq] using hwB
    · ext u
      · simp [x, u.2]
      · have hwNotU : u.val ∉ R.U := Finset.disjoint_right.mp R.hDisjUW u.2
        simp [x, hwNotU, u.2]

/-- Two-variable rational AM-GM inequality `4 * a * b ≤ (a + b)^2`. -/
theorem am_gm_two (a b : Rat) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  linarith [sq_nonneg (a - b)]

/-- AM-GM density bound on the product of `U`-density and `W`-density of a `PseudoRectangle`. -/
theorem PseudoRectangle.am_gm_density {n : Nat} (R : PseudoRectangle n) :
    4 * (((R.AR.card : Rat) / (2 : Rat) ^ R.U.card) *
        ((R.BR.card : Rat) / (2 : Rat) ^ R.W.card)) ≤
      ((R.AR.card : Rat) / (2 : Rat) ^ R.U.card +
        (R.BR.card : Rat) / (2 : Rat) ^ R.W.card) ^ 2 :=
  am_gm_two _ _

/-- Decidable reachability check along directed edges of `P` from `u` to `w`. -/
def SyntacticNBP.canReach {n : Nat} (P : SyntacticNBP n) (u w : Fin P.numVertices) : Bool :=
  if u = w then true
  else
    P.edges.attach.any fun ⟨e, he⟩ =>
      if hsrc : e.src = u then
        have : P.rank e.dst < P.rank u := by simpa [hsrc] using P.rank_lt e he
        P.canReach e.dst w
      else false
termination_by P.rank u

/-- Reflexivity of `SyntacticNBP.canReach`. -/
theorem SyntacticNBP.canReach_self {n : Nat} (P : SyntacticNBP n) (u : Fin P.numVertices) :
    P.canReach u u = true := by
  rw [SyntacticNBP.canReach]
  simp

/-- Exact correspondence between decidable DAG reachability `canReach` and `IsNBPWalk`. -/
theorem SyntacticNBP.canReach_iff {n : Nat} (P : SyntacticNBP n)
    (u w : Fin P.numVertices) :
    P.canReach u w = true ↔ ∃ tr, IsNBPWalk P u w tr := by
  constructor
  · intro h
    have hGen : ∀ m u0, P.rank u0 ≤ m → P.canReach u0 w = true → ∃ tr, IsNBPWalk P u0 w tr := by
      intro m
      induction m with
      | zero =>
          intro u0 hu0 hr
          rw [SyntacticNBP.canReach] at hr
          split_ifs at hr with hEq
          · exact ⟨[], hEq ▸ IsNBPWalk.nil u0⟩
          · rw [List.any_eq_true] at hr
            rcases hr with ⟨⟨e, he⟩, _, heRes⟩
            dsimp only at heRes
            split_ifs at heRes with hsrc
            have hlt := P.rank_lt e he
            rw [hsrc] at hlt
            omega
      | succ m ih =>
          intro u0 hu0 hr
          rw [SyntacticNBP.canReach] at hr
          split_ifs at hr with hEq
          · exact ⟨[], hEq ▸ IsNBPWalk.nil u0⟩
          · rw [List.any_eq_true] at hr
            rcases hr with ⟨⟨e, he⟩, _, heRes⟩
            dsimp only at heRes
            split_ifs at heRes with hsrc
            have hlt := P.rank_lt e he
            rw [hsrc] at hlt
            rcases ih e.dst (by omega) heRes with ⟨rest, hRest⟩
            exact ⟨e :: rest, hsrc ▸ IsNBPWalk.cons he hRest⟩
    exact hGen (P.rank u) u le_rfl h
  · rintro ⟨tr, hw⟩
    induction hw with
    | nil a => exact P.canReach_self a
    | @cons e _ _ he _ ih =>
        rw [SyntacticNBP.canReach]
        split_ifs with hEq
        · rfl
        · rw [List.any_eq_true]
          exact ⟨⟨e, he⟩, List.mem_attach _ _, by simp [ih]⟩

/-- Set of input coordinates queried by a single `NBPEdge` (singleton or empty). -/
def edgeVarFinset {numV n : Nat} (e : NBPEdge numV n) : Finset (Fin n) :=
  match e.label with
  | none => ∅
  | some (v, _) => {v}

/-- Cardinality of `edgeVarFinset` is at most `1`. -/
theorem edgeVarFinset_card_le_one {numV n : Nat} (e : NBPEdge numV n) :
    (edgeVarFinset e).card ≤ 1 := by
  dsimp only [edgeVarFinset]
  cases e.label with
  | none => simp
  | some vb => simp

/-- Exact Finset of all variable indices appearing on any edge reachable on some walk from `u`
to `w` in `P`. -/
def SyntacticNBP.reachVars {n : Nat} (P : SyntacticNBP n)
    (u w : Fin P.numVertices) : Finset (Fin n) :=
  ((P.edges.filter (fun e => P.canReach u e.src && P.canReach e.dst w)).filterMap
    (fun e => e.label.map Prod.fst)).toFinset

/-- Because `P` is a strict-rank DAG, no edge lies on a self-walk `u → u`, so `reachVars u u = ∅`. -/
theorem SyntacticNBP.reachVars_self {n : Nat} (P : SyntacticNBP n) (u : Fin P.numVertices) :
    P.reachVars u u = ∅ := by
  ext v
  simp only [SyntacticNBP.reachVars, List.mem_toFinset, List.mem_filterMap, List.mem_filter,
    Bool.and_eq_true, Finset.notMem_empty, iff_false, not_exists, not_and]
  rintro e ⟨he, h1, h2⟩ _
  rcases (P.canReach_iff u e.src).mp h1 with ⟨t1, hw1⟩
  rcases (P.canReach_iff e.dst u).mp h2 with ⟨t2, hw2⟩
  have hr1 := hw1.rank_le.1
  have hr2 := hw2.rank_le.1
  have hlt := P.rank_lt e he
  omega

/-- Every variable queried along any `IsNBPWalk P u w tr` belongs to `P.reachVars u w`. -/
theorem SyntacticNBP.mem_reachVars_of_walk {n : Nat} {P : SyntacticNBP n}
    {u w : Fin P.numVertices} {tr : List (NBPEdge P.numVertices n)}
    (hw : IsNBPWalk P u w tr) :
    ∀ v ∈ nbpWalkVars tr, v ∈ P.reachVars u w := by
  intro v hv
  dsimp only [nbpWalkVars] at hv
  rw [List.mem_filterMap] at hv
  rcases hv with ⟨e, heTr, heLab⟩
  have splitWalk : ∀ {a b : Fin P.numVertices} {l : List (NBPEdge P.numVertices n)},
      IsNBPWalk P a b l → e ∈ l →
      e ∈ P.edges ∧ P.canReach a e.src = true ∧ P.canReach e.dst b = true := by
    intro a b l hl heL
    induction hl with
    | nil _ => simp at heL
    | @cons e0 _ rest he0 hRest ih =>
        simp only [List.mem_cons] at heL
        rcases heL with rfl | heRest
        · refine ⟨he0, P.canReach_self _, (P.canReach_iff _ _).mpr ⟨rest, hRest⟩⟩
        · rcases ih heRest with ⟨hE, h1, h2⟩
          have hStep : P.canReach e0.src e.src = true := by
            rcases (P.canReach_iff e0.dst e.src).mp h1 with ⟨t1, ht1⟩
            exact (P.canReach_iff e0.src e.src).mpr ⟨e0 :: t1, IsNBPWalk.cons he0 ht1⟩
          exact ⟨hE, hStep, h2⟩
  rcases splitWalk hw heTr with ⟨heEdges, h1, h2⟩
  simp only [SyntacticNBP.reachVars, List.mem_toFinset, List.mem_filterMap, List.mem_filter,
    Bool.and_eq_true]
  exact ⟨e, ⟨heEdges, h1, h2⟩, heLab⟩

/-- Every variable `v ∈ P.reachVars u w` is witnessed by some valid walk `u → w` querying `v`. -/
theorem SyntacticNBP.exists_walk_var_of_mem_reachVars {n : Nat} {P : SyntacticNBP n}
    {u w : Fin P.numVertices} {v : Fin n} (hv : v ∈ P.reachVars u w) :
    ∃ tr, IsNBPWalk P u w tr ∧ 1 ≤ (nbpWalkVars tr).count v := by
  simp only [SyntacticNBP.reachVars, List.mem_toFinset, List.mem_filterMap, List.mem_filter,
    Bool.and_eq_true] at hv
  rcases hv with ⟨e, ⟨he, h1, h2⟩, hLab⟩
  rcases (P.canReach_iff u e.src).mp h1 with ⟨t1, hw1⟩
  rcases (P.canReach_iff e.dst w).mp h2 with ⟨t2, hw2⟩
  refine ⟨t1 ++ ([e] ++ t2), IsNBPWalk.append hw1 (IsNBPWalk.cons he hw2), ?_⟩
  rw [count_nbpWalkVars_append, count_nbpWalkVars_append]
  have hOne : (nbpWalkVars [e]).count v = 1 := by
    simp [nbpWalkVars, hLab]
  omega

/-- An item of a greedy DAG walk segmentation: either a multi-edge reachable span `.span u w`
collecting all variables on `u → w` walks, or a single jumping boundary edge `.edge e`. -/
inductive SegItem {n : Nat} (P : SyntacticNBP n) where
  -- Multi-edge span from vertex `u` to vertex `w`.
  | span (u w : Fin P.numVertices) : SegItem P
  -- Single boundary edge `e` where cumulative reachable variables cross threshold `M`.
  | edge (e : NBPEdge P.numVertices n) : SegItem P
  deriving DecidableEq

/-- Source vertex of a segmentation item. -/
def SegItem.src {n : Nat} {P : SyntacticNBP n} : SegItem P → Fin P.numVertices
  | .span u _ => u
  | .edge e => e.src

/-- Destination vertex of a segmentation item. -/
def SegItem.dst {n : Nat} {P : SyntacticNBP n} : SegItem P → Fin P.numVertices
  | .span _ w => w
  | .edge e => e.dst

/-- Static variable set associated with a segmentation item (`reachVars` or `{e.var}`). -/
def SegItem.vars {n : Nat} (P : SyntacticNBP n) : SegItem P → Finset (Fin n)
  | .span u w => P.reachVars u w
  | .edge e => edgeVarFinset e

/-- Greedy witness condition for a trace fragment matching a segmentation item: every intermediate
destination inside a `.span u w` stays at or below threshold `M`. -/
def IsGreedyWitness {n : Nat} (P : SyntacticNBP n) (allVars : Finset (Fin n)) (M : Nat) :
    SegItem P → List (NBPEdge P.numVertices n) → Prop
  | .span u w, t => IsNBPWalk P u w t ∧ ∀ e ∈ t, (P.reachVars u e.dst ∩ allVars).card ≤ M
  | .edge e, t => e ∈ P.edges ∧ t = [e]

private theorem isGreedyWitness_walk {n : Nat} {P : SyntacticNBP n} {allVars : Finset (Fin n)}
    {M : Nat} {item : SegItem P} {t : List (NBPEdge P.numVertices n)}
    (hw : IsGreedyWitness P allVars M item t) :
    IsNBPWalk P item.src item.dst t := by
  cases item with
  | span u w => exact hw.1
  | edge e =>
      rcases hw with ⟨he, rfl⟩
      exact IsNBPWalk.cons he (IsNBPWalk.nil e.dst)

private theorem isGreedyWitness_vars_subset {n : Nat} {P : SyntacticNBP n}
    {allVars : Finset (Fin n)} {M : Nat} {item : SegItem P}
    {t : List (NBPEdge P.numVertices n)} (hw : IsGreedyWitness P allVars M item t) :
    ∀ v ∈ nbpWalkVars t, v ∈ item.vars P := by
  cases item with
  | span u w => exact P.mem_reachVars_of_walk hw.1
  | edge e =>
      rcases hw with ⟨_, rfl⟩
      intro v hv
      simp only [nbpWalkVars, List.filterMap_cons, List.filterMap_nil] at hv
      dsimp only [SegItem.vars, edgeVarFinset]
      cases hLab : e.label with
      | none => simp [hLab] at hv
      | some vb =>
          simp only [hLab, Option.map_some, List.mem_singleton] at hv
          simp [hv]

/-- Canonical alternating inductive structure of a greedy DAG segmentation from `u` to `w`:
either a final `.span u w` with at most `M` active reachable variables, or `.span u mid :: .edge ej`
crossing `> M` at `ej.dst` followed by a greedy tail from `ej.dst` to `w`. -/
inductive GreedySpecShape {n : Nat} (P : SyntacticNBP n) (allVars : Finset (Fin n)) (M : Nat) :
    Fin P.numVertices → Fin P.numVertices → List (SegItem P) → Prop where
  -- Final span from `u` to `w` bounded by `M`.
  | lastSpan {u w : Fin P.numVertices} (hReach : P.canReach u w = true)
      (hSmall : (P.reachVars u w ∩ allVars).card ≤ M) :
      GreedySpecShape P allVars M u w [.span u w]
  -- Prefix span `.span u mid` followed by a threshold-crossing edge `.edge ej`.
  | cutStep {u mid : Fin P.numVertices} (ej : NBPEdge P.numVertices n)
      {w : Fin P.numVertices} {rest : List (SegItem P)}
      (hReach : P.canReach u mid = true)
      (hSmallMid : (P.reachVars u mid ∩ allVars).card ≤ M)
      (he : ej ∈ P.edges) (hSrc : ej.src = mid)
      (hJump : M < (P.reachVars u ej.dst ∩ allVars).card)
      (hRest : GreedySpecShape P allVars M ej.dst w rest) :
      GreedySpecShape P allVars M u w (.span u mid :: .edge ej :: rest)

private theorem greedySpecShape_bounds {n : Nat} {P : SyntacticNBP n}
    {allVars : Finset (Fin n)} {M : Nat} (hMPos : 1 ≤ M) :
    ∀ {u w spec}, GreedySpecShape P allVars M u w spec →
      ∀ r : Fin spec.length, ((spec.get r).vars P ∩ allVars).card ≤ M := by
  intro u w spec hSpec
  induction hSpec with
  | lastSpan _ hSmall =>
      intro r
      cases r using Fin.cases with
      | zero => exact hSmall
      | succ r1 => exact Fin.elim0 r1
  | cutStep ej _ hSmallMid _ _ _ _ ih =>
      intro r
      cases r using Fin.cases with
      | zero => exact hSmallMid
      | succ r1 =>
          cases r1 using Fin.cases with
          | zero =>
              have hLe1 := edgeVarFinset_card_le_one ej
              calc
                (edgeVarFinset ej ∩ allVars).card ≤ (edgeVarFinset ej).card :=
                  Finset.card_le_card Finset.inter_subset_left
                _ ≤ 1 := hLe1
                _ ≤ M := hMPos
          | succ r2 => exact ih r2

private theorem greedySpecShape_exists_witness {n : Nat} {P : SyntacticNBP n}
    {allVars : Finset (Fin n)} {M : Nat} :
    ∀ {u w spec}, GreedySpecShape P allVars M u w spec →
      ∀ (v : Fin n),
      ∃ tr : List (NBPEdge P.numVertices n), IsNBPWalk P u w tr ∧
        (Finset.univ.filter (fun r : Fin spec.length => v ∈ (spec.get r).vars P)).card ≤
          (nbpWalkVars tr).count v := by
  intro u w spec hSpec v
  induction hSpec with
  | @lastSpan u0 w0 hReach _ =>
      by_cases hv : v ∈ P.reachVars u0 w0
      · rcases P.exists_walk_var_of_mem_reachVars hv with ⟨tr, hWalk, hCnt⟩
        refine ⟨tr, hWalk, ?_⟩
        have hCardLe : (Finset.univ.filter
            (fun r : Fin ([SegItem.span u0 w0] : List (SegItem P)).length =>
              v ∈ (([SegItem.span u0 w0] : List (SegItem P)).get r).vars P)).card ≤ 1 := by
          calc
            _ ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
            _ = 1 := Fintype.card_fin 1
        omega
      · rcases (P.canReach_iff u0 w0).mp hReach with ⟨tr, hWalk⟩
        refine ⟨tr, hWalk, ?_⟩
        have hEmpty : (Finset.univ.filter
            (fun r : Fin ([SegItem.span u0 w0] : List (SegItem P)).length =>
              v ∈ (([SegItem.span u0 w0] : List (SegItem P)).get r).vars P)) = ∅ := by
          ext r
          cases r using Fin.cases with
          | zero => simp [SegItem.vars, hv]
          | succ r1 => exact Fin.elim0 r1
        rw [hEmpty, Finset.card_empty]
        exact Nat.zero_le _
  | @cutStep u0 mid ej w0 rest hReach _ he hSrc _ _ ih =>
      rcases ih with ⟨trRest, hwRest, hCntRest⟩
      have hMid : ∃ tMid, IsNBPWalk P u0 mid tMid ∧
          (if v ∈ P.reachVars u0 mid then 1 else 0) ≤ (nbpWalkVars tMid).count v := by
        by_cases hv : v ∈ P.reachVars u0 mid
        · rcases P.exists_walk_var_of_mem_reachVars hv with ⟨tMid, hwMid, hCntMid⟩
          exact ⟨tMid, hwMid, by simpa [hv] using hCntMid⟩
        · rcases (P.canReach_iff u0 mid).mp hReach with ⟨tMid, hwMid⟩
          exact ⟨tMid, hwMid, by simp [hv]⟩
      rcases hMid with ⟨tMid, hwMid, hCntMid⟩
      refine ⟨tMid ++ ([ej] ++ trRest), ?_, ?_⟩
      · exact IsNBPWalk.append hwMid (hSrc ▸ IsNBPWalk.cons he hwRest)
      · rw [count_nbpWalkVars_append, count_nbpWalkVars_append]
        have hEdgeCount : (if v ∈ edgeVarFinset ej then 1 else 0) ≤ (nbpWalkVars [ej]).count v := by
          by_cases hvE : v ∈ edgeVarFinset ej
          · simp only [hvE, ↓reduceIte]
            dsimp only [edgeVarFinset] at hvE
            cases hLab : ej.label with
            | none => simp [hLab] at hvE
            | some vb =>
                simp only [hLab, Finset.mem_singleton] at hvE
                subst hvE
                simp [nbpWalkVars, hLab]
          · simp [hvE]
        let F := Finset.univ.filter
          (fun r : Fin ((SegItem.span u0 mid :: SegItem.edge ej :: rest : List (SegItem P)).length) =>
            v ∈ ((SegItem.span u0 mid :: SegItem.edge ej :: rest : List (SegItem P)).get r).vars P)
        have hCardSplit : F.card ≤
            (if v ∈ P.reachVars u0 mid then 1 else 0) +
            (if v ∈ edgeVarFinset ej then 1 else 0) +
            (Finset.univ.filter (fun r : Fin rest.length => v ∈ (rest.get r).vars P)).card := by
          let f0 := Finset.univ.filter (fun r : Fin ((SegItem.span u0 mid :: SegItem.edge ej :: rest).length) =>
            r.val = 0 ∧ v ∈ P.reachVars u0 mid)
          let f1 := Finset.univ.filter (fun r : Fin ((SegItem.span u0 mid :: SegItem.edge ej :: rest).length) =>
            r.val = 1 ∧ v ∈ edgeVarFinset ej)
          let fRest := Finset.image (fun r : Fin rest.length => (⟨r.val + 2, by
              simp only [List.length_cons]; omega⟩ :
              Fin ((SegItem.span u0 mid :: SegItem.edge ej :: rest).length)))
            (Finset.univ.filter (fun r : Fin rest.length => v ∈ (rest.get r).vars P))
          have hSub : F ⊆ f0 ∪ (f1 ∪ fRest) := by
            intro r hr
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            cases r using Fin.cases with
            | zero =>
                apply Finset.mem_union_left
                simpa [f0, SegItem.vars] using hr
            | succ r1 =>
                cases r1 using Fin.cases with
                | zero =>
                    apply Finset.mem_union_right
                    apply Finset.mem_union_left
                    simpa [f1, SegItem.vars] using hr
                | succ r2 =>
                    apply Finset.mem_union_right
                    apply Finset.mem_union_right
                    simp only [fRest, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨r2, by simpa [SegItem.vars] using hr, Fin.ext (by simp)⟩
          have hf0 : f0.card ≤ if v ∈ P.reachVars u0 mid then 1 else 0 := by
            by_cases hvm : v ∈ P.reachVars u0 mid
            · simp only [hvm, ↓reduceIte]
              have hS : f0 ⊆ ({⟨0, by simp⟩} : Finset _) := by
                intro r hr; simp only [f0, Finset.mem_filter] at hr
                simp only [Finset.mem_singleton]
                exact Fin.ext hr.2.1
              exact le_trans (Finset.card_le_card hS) (by simp)
            · simp only [hvm, ↓reduceIte]
              have hE : f0 = ∅ := by ext r; simp [f0, hvm]
              simp [hE]
          have hf1 : f1.card ≤ if v ∈ edgeVarFinset ej then 1 else 0 := by
            by_cases hve : v ∈ edgeVarFinset ej
            · simp only [hve, ↓reduceIte]
              have hS : f1 ⊆ ({⟨1, by simp⟩} : Finset _) := by
                intro r hr; simp only [f1, Finset.mem_filter] at hr
                simp only [Finset.mem_singleton]
                exact Fin.ext hr.2.1
              exact le_trans (Finset.card_le_card hS) (by simp)
            · simp only [hve, ↓reduceIte]
              have hE : f1 = ∅ := by ext r; simp [f1, hve]
              simp [hE]
          have hfRest : fRest.card ≤
              (Finset.univ.filter (fun r : Fin rest.length => v ∈ (rest.get r).vars P)).card :=
            Finset.card_image_le
          calc
            F.card ≤ (f0 ∪ (f1 ∪ fRest)).card := Finset.card_le_card hSub
            _ ≤ f0.card + (f1 ∪ fRest).card := Finset.card_union_le _ _
            _ ≤ f0.card + (f1.card + fRest.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
            _ ≤ _ := Nat.le_trans (Nat.add_le_add hf0 (Nat.add_le_add hf1 hfRest)) (by omega)
        change F.card ≤ _
        omega

/-- Every `GreedySpecShape` of a syntactic read-`k` NBP queries any coordinate in at most `k`
distinct segments. -/
theorem greedySpecShape_chain_var_count_le_k {n k : Nat} {P : SyntacticNBP n}
    (hk : P.IsReadK k) {allVars : Finset (Fin n)} {M : Nat}
    {u w : Fin P.numVertices} {spec : List (SegItem P)}
    (hSpec : GreedySpecShape P allVars M u w spec) (v : Fin n) :
    (Finset.univ.filter (fun r : Fin spec.length => v ∈ (spec.get r).vars P)).card ≤ k := by
  rcases greedySpecShape_exists_witness hSpec v with ⟨tr, hWalk, hCnt⟩
  exact le_trans hCnt (hk u w tr hWalk v)

private theorem greedySpecShape_unique_of_eq_flatten {n : Nat} {P : SyntacticNBP n}
    {allVars : Finset (Fin n)} {M : Nat} :
    ∀ {u w spec1 spec2 : _} {ts1 ts2 : List (List (NBPEdge P.numVertices n))},
      GreedySpecShape P allVars M u w spec1 →
      GreedySpecShape P allVars M u w spec2 →
      List.Forall₂ (IsGreedyWitness P allVars M) spec1 ts1 →
      List.Forall₂ (IsGreedyWitness P allVars M) spec2 ts2 →
      ts1.flatten = ts2.flatten → spec1 = spec2 := by
  intro u w spec1 spec2 ts1 ts2 hSpec1
  induction hSpec1 generalizing spec2 ts1 ts2 with
  | lastSpan _ _ =>
      intro hSpec2 hF1 hF2 hFlat
      cases ts1 with
      | nil => cases hF1
      | cons t1 ts1' =>
          cases ts1' with
          | cons _ _ =>
              rcases hF1 with _ | ⟨_, hNil1⟩
              cases hNil1
          | nil =>
              rcases List.forall₂_cons.mp hF1 with ⟨hw1, _⟩
              cases hSpec2 with
              | lastSpan _ _ => rfl
              | cutStep ej2 _ _ _ _ hJump2 _ =>
                  cases ts2 with
                  | nil => cases hF2
                  | cons t2 ts2' =>
                      cases ts2' with
                      | nil =>
                          rcases List.forall₂_cons.mp hF2 with ⟨_, hNil2⟩
                          cases hNil2
                      | cons e2l ts2'' =>
                          rcases List.forall₂_cons.mp hF2 with ⟨_, hF2'⟩
                          rcases List.forall₂_cons.mp hF2' with ⟨⟨_, rfl⟩, _⟩
                          simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                            List.cons_append] at hFlat
                          have heMem : ej2 ∈ t1 := by rw [hFlat]; simp
                          have hLe := hw1.2 ej2 heMem
                          omega
  | @cutStep u0 mid1 ej1 w0 rest1 _ _ _ hSrc1 hJump1 _ ih =>
      intro hSpec2 hF1 hF2 hFlat
      cases ts1 with
      | nil => cases hF1
      | cons t1 ts1' =>
          cases ts1' with
          | nil =>
              rcases List.forall₂_cons.mp hF1 with ⟨_, hNil1⟩
              cases hNil1
          | cons e1l ts1Tail =>
              rcases List.forall₂_cons.mp hF1 with ⟨hw1Pref, hF1'⟩
              rcases List.forall₂_cons.mp hF1' with ⟨⟨_, rfl⟩, hF1Tail⟩
              cases hSpec2 with
              | lastSpan _ _ =>
                  cases ts2 with
                  | nil => cases hF2
                  | cons t2 ts2' =>
                      cases ts2' with
                      | cons _ _ =>
                          rcases List.forall₂_cons.mp hF2 with ⟨_, hNil2⟩
                          cases hNil2
                      | nil =>
                          rcases List.forall₂_cons.mp hF2 with ⟨hw2, _⟩
                          simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                            List.cons_append] at hFlat
                          have heMem : ej1 ∈ t2 := by rw [← hFlat]; simp
                          have hLe := hw2.2 ej1 heMem
                          omega
              | @cutStep _ mid2 ej2 _ rest2 _ _ _ hSrc2 hJump2 hRest2 =>
                  cases ts2 with
                  | nil => cases hF2
                  | cons t2 ts2' =>
                      cases ts2' with
                      | nil =>
                          rcases List.forall₂_cons.mp hF2 with ⟨_, hNil2⟩
                          cases hNil2
                      | cons e2l ts2Tail =>
                          rcases List.forall₂_cons.mp hF2 with ⟨hw2Pref, hF2'⟩
                          rcases List.forall₂_cons.mp hF2' with ⟨⟨_, rfl⟩, hF2Tail⟩
                          simp only [List.flatten_cons, List.cons_append, List.nil_append] at hFlat
                          have hLenEq : t1.length = t2.length := by
                            by_contra hNe
                            rcases Nat.lt_or_gt_of_ne hNe with hlt | hgt
                            · have hAt : (t1 ++ ej1 :: ts1Tail.flatten)[t1.length]? = some ej1 := by
                                simp
                              have hMem2 : ej1 ∈ t2 := by
                                have h2 : (t2 ++ ej2 :: ts2Tail.flatten)[t1.length]? = some ej1 :=
                                  hFlat ▸ hAt
                                have hGet := (List.getElem?_append_left hlt).symm.trans h2
                                exact List.mem_of_getElem? hGet
                              have hLe := hw2Pref.2 ej1 hMem2
                              omega
                            · have hAt : (t2 ++ ej2 :: ts2Tail.flatten)[t2.length]? = some ej2 := by
                                simp
                              have hMem1 : ej2 ∈ t1 := by
                                have h1 : (t1 ++ ej1 :: ts1Tail.flatten)[t2.length]? = some ej2 :=
                                  hFlat.symm ▸ hAt
                                have hGet := (List.getElem?_append_left hgt).symm.trans h1
                                exact List.mem_of_getElem? hGet
                              have hLe := hw1Pref.2 ej2 hMem1
                              omega
                          rcases List.append_inj hFlat hLenEq with ⟨_, hConsEq⟩
                          have hHead : ej1 = ej2 := (List.cons.inj hConsEq).1
                          have hRestFlat : ts1Tail.flatten = ts2Tail.flatten :=
                            (List.cons.inj hConsEq).2
                          subst hHead
                          have hMidEq : mid1 = mid2 := hSrc1.symm.trans hSrc2
                          subst hMidEq
                          have hTailEq := ih hRest2 hF1Tail hF2Tail hRestFlat
                          rw [hTailEq]

private def findJumpPrefix {n : Nat} (P : SyntacticNBP n) (allVars : Finset (Fin n))
    (M : Nat) (root : Fin P.numVertices) :
    List (NBPEdge P.numVertices n) →
      Option (List (NBPEdge P.numVertices n) × Fin P.numVertices ×
        NBPEdge P.numVertices n × List (NBPEdge P.numVertices n))
  | [] => none
  | e :: rest =>
      if M < (P.reachVars root e.dst ∩ allVars).card then
        some ([], e.src, e, rest)
      else
        match findJumpPrefix P allVars M root rest with
        | none => none
        | some (pref, mid, ej, suff) => some (e :: pref, mid, ej, suff)

private theorem findJumpPrefix_none {n : Nat} {P : SyntacticNBP n} {allVars : Finset (Fin n)}
    {M : Nat} {root : Fin P.numVertices} {tr : List (NBPEdge P.numVertices n)} :
    findJumpPrefix P allVars M root tr = none ↔
      ∀ e ∈ tr, (P.reachVars root e.dst ∩ allVars).card ≤ M := by
  induction tr with
  | nil => simp [findJumpPrefix]
  | cons e rest ih =>
      dsimp only [findJumpPrefix]
      by_cases hJump : M < (P.reachVars root e.dst ∩ allVars).card
      · simp [hJump]
      · simp only [hJump, ↓reduceIte]
        cases hRec : findJumpPrefix P allVars M root rest with
        | none =>
            have hAll := ih.mp hRec
            simp only [true_iff]
            intro e0 he0
            simp only [List.mem_cons] at he0
            rcases he0 with rfl | heRest
            · omega
            · exact hAll e0 heRest
        | some res =>
            rcases res with ⟨pref, mid, ej, suff⟩
            have hNotAll : ¬ ∀ e0 ∈ rest, (P.reachVars root e0.dst ∩ allVars).card ≤ M := by
              intro hAll
              have hN : findJumpPrefix P allVars M root rest = none := ih.mpr hAll
              simp [hRec] at hN
            constructor
            · intro hAbs; simp at hAbs
            · intro hAll
              exact absurd (fun e0 he0 => hAll e0 (List.mem_cons_of_mem e he0)) hNotAll

private theorem findJumpPrefix_some {n : Nat} {P : SyntacticNBP n} {allVars : Finset (Fin n)}
    {M : Nat} {root : Fin P.numVertices} :
    ∀ {u w : Fin P.numVertices} {tr pref suff : List (NBPEdge P.numVertices n)}
      {mid : Fin P.numVertices} {ej : NBPEdge P.numVertices n},
      IsNBPWalk P u w tr →
      findJumpPrefix P allVars M root tr = some (pref, mid, ej, suff) →
      M < (P.reachVars root ej.dst ∩ allVars).card ∧
        tr = pref ++ ej :: suff ∧
        IsNBPWalk P u mid pref ∧
        ej ∈ P.edges ∧
        ej.src = mid ∧
        IsNBPWalk P ej.dst w suff ∧
        (∀ e ∈ pref, (P.reachVars root e.dst ∩ allVars).card ≤ M) ∧
        (pref = [] → mid = u) ∧
        (∀ (hNe : pref ≠ []), (pref.getLast hNe).dst = mid) := by
  intro u w tr pref suff mid ej hw hSome
  induction hw generalizing pref suff mid ej with
  | nil u0 =>
      simp [findJumpPrefix] at hSome
  | @cons e0 w0 rest he0 hRest ih =>
      dsimp only [findJumpPrefix] at hSome
      by_cases hJump : M < (P.reachVars root e0.dst ∩ allVars).card
      · simp only [hJump, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hSome
        rcases hSome with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨hJump, rfl, IsNBPWalk.nil e0.src, he0, rfl, hRest,
          fun _ h => by simp at h, fun _ => rfl, fun h => absurd rfl h⟩
      · simp only [hJump, ↓reduceIte] at hSome
        cases hRec : findJumpPrefix P allVars M root rest with
        | none => simp [hRec] at hSome
        | some res =>
            rcases res with ⟨p', m', ej', s'⟩
            rw [hRec] at hSome
            simp only [Option.some.injEq, Prod.mk.injEq] at hSome
            rcases hSome with ⟨rfl, rfl, rfl, rfl⟩
            rcases ih hRec with ⟨hJ, hEq, hWp, hEj, hSrc, hWs, hLe, hNil, hLast⟩
            refine ⟨hJ, by simp [hEq], IsNBPWalk.cons he0 hWp, hEj, hSrc, hWs, ?_, ?_, ?_⟩
            · intro e1 he1
              simp only [List.mem_cons] at he1
              rcases he1 with rfl | he1
              · omega
              · exact hLe e1 he1
            · intro hAbs; simp at hAbs
            · intro hNe
              by_cases hpNil : p' = []
              · subst hpNil
                simp [hNil rfl]
              · have := hLast hpNil
                simpa [List.getLast_cons hpNil] using this

private theorem walk_end_reachVars_le {n : Nat} {P : SyntacticNBP n} {allVars : Finset (Fin n)}
    {M : Nat} (_hMPos : 1 ≤ M) {u w : Fin P.numVertices} {tr : List (NBPEdge P.numVertices n)}
    (hw : IsNBPWalk P u w tr) (hAll : ∀ e ∈ tr, (P.reachVars u e.dst ∩ allVars).card ≤ M) :
    (P.reachVars u w ∩ allVars).card ≤ M := by
  have hNilEq : ∀ {x y : Fin P.numVertices}, IsNBPWalk P x y [] → x = y := by
    intro x y h; cases h; rfl
  by_cases hNil : tr = []
  · subst hNil
    have hUW : u = w := hNilEq hw
    subst hUW
    rw [P.reachVars_self]
    simp
  · have hLastDst : ∀ {a b : Fin P.numVertices} {l : List (NBPEdge P.numVertices n)}
        (hl : l ≠ []), IsNBPWalk P a b l → (l.getLast hl).dst = b := by
      intro a b l hl hWl
      induction hWl with
      | nil _ => exact absurd rfl hl
      | @cons e0 b0 rest _ hR ih =>
          by_cases hRestNil : rest = []
          · subst hRestNil
            have hDst : e0.dst = b0 := hNilEq hR
            simp [hDst]
          · simpa [List.getLast_cons hRestNil] using ih hRestNil
    have hLastMem : tr.getLast hNil ∈ tr := List.getLast_mem hNil
    rw [← hLastDst hNil hw]
    exact hAll (tr.getLast hNil) hLastMem

private inductive ChainSpanBlocks {n : Nat} (P : SyntacticNBP n) :
    Fin P.numVertices → Fin P.numVertices → List (Fin P.numVertices × Fin P.numVertices) → Prop where
  | nil (u : Fin P.numVertices) : ChainSpanBlocks P u u []
  | cons {a b last : Fin P.numVertices} {rest : List (Fin P.numVertices × Fin P.numVertices)}
      (hReach : P.canReach a b = true) (hRest : ChainSpanBlocks P b last rest) :
      ChainSpanBlocks P a last ((a, b) :: rest)

private theorem chainSpanBlocks_exists_walk_count {n : Nat} {P : SyntacticNBP n} :
    ∀ {u last : Fin P.numVertices} {blocks : List (Fin P.numVertices × Fin P.numVertices)},
      ChainSpanBlocks P u last blocks → ∀ (v : Fin n),
      ∃ tr, IsNBPWalk P u last tr ∧
        blocks.countP (fun p => decide (v ∈ P.reachVars p.1 p.2)) ≤ (nbpWalkVars tr).count v := by
  intro u last blocks hChain v
  induction hChain with
  | nil u0 =>
      exact ⟨[], IsNBPWalk.nil u0, by simp⟩
  | @cons a b l0 rest hReach hRest ih =>
      rcases ih with ⟨trRest, hwRest, hCntRest⟩
      by_cases hv : v ∈ P.reachVars a b
      · rcases P.exists_walk_var_of_mem_reachVars hv with ⟨t1, hw1, hCnt1⟩
        refine ⟨t1 ++ trRest, IsNBPWalk.append hw1 hwRest, ?_⟩
        rw [count_nbpWalkVars_append, List.countP_cons]
        simp only [hv, decide_true, ↓reduceIte]
        omega
      · rcases (P.canReach_iff a b).mp hReach with ⟨t1, hw1⟩
        refine ⟨t1 ++ trRest, IsNBPWalk.append hw1 hwRest, ?_⟩
        rw [count_nbpWalkVars_append, List.countP_cons]
        simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega

private theorem greedy_seg_cut {n k : Nat} {P : SyntacticNBP n} (hk : P.IsReadK k)
    (allVars : Finset (Fin n)) {M : Nat} (hMPos : 1 ≤ M) :
    ∀ {u w : Fin P.numVertices} {tr : List (NBPEdge P.numVertices n)},
      IsNBPWalk P u w tr →
      ∃ (spec : List (SegItem P)) (ts : List (List (NBPEdge P.numVertices n))),
        GreedySpecShape P allVars M u w spec ∧
        List.Forall₂ (IsGreedyWitness P allVars M) spec ts ∧
        ts.flatten = tr ∧
        (spec.length = 1 ∨ ∃ bCount, spec.length = 2 * bCount + 1 ∧ bCount * (M + 1) ≤ k * allVars.card) := by
  have hMain : ∀ m {u w : Fin P.numVertices} {tr : List (NBPEdge P.numVertices n)},
      tr.length ≤ m → IsNBPWalk P u w tr →
      ∃ (spec : List (SegItem P)) (ts : List (List (NBPEdge P.numVertices n)))
        (last : Fin P.numVertices) (blocks : List (Fin P.numVertices × Fin P.numVertices)),
        GreedySpecShape P allVars M u w spec ∧
        List.Forall₂ (IsGreedyWitness P allVars M) spec ts ∧
        ts.flatten = tr ∧
        spec.length = 2 * blocks.length + 1 ∧
        ChainSpanBlocks P u last blocks ∧
        (∀ p ∈ blocks, M < (P.reachVars p.1 p.2 ∩ allVars).card) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro u w tr hLen hw
        cases hJump : findJumpPrefix P allVars M u tr with
        | none =>
            have hAll := findJumpPrefix_none.mp hJump
            have hSmall := walk_end_reachVars_le hMPos hw hAll
            have hReach : P.canReach u w = true := (P.canReach_iff u w).mpr ⟨tr, hw⟩
            refine ⟨[.span u w], [tr], u, [], GreedySpecShape.lastSpan hReach hSmall, ?_, ?_, ?_,
              ChainSpanBlocks.nil u, fun _ h => by simp at h⟩
            · exact List.Forall₂.cons ⟨hw, hAll⟩ List.Forall₂.nil
            · simp
            · rfl
        | some res =>
            rcases res with ⟨pref, mid, ej, suff⟩
            rcases findJumpPrefix_some hw hJump with
              ⟨hGt, hEq, hwPref, hEj, hSrc, hwSuff, hPrefLe, hNil, hLast⟩
            have hSmallMid : (P.reachVars u mid ∩ allVars).card ≤ M :=
              walk_end_reachVars_le hMPos hwPref hPrefLe
            have hReachMid : P.canReach u mid = true := (P.canReach_iff u mid).mpr ⟨pref, hwPref⟩
            have hSuffLen : suff.length < tr.length := by
              rw [hEq]
              simp only [List.length_append, List.length_cons]
              omega
            have hmPos : suff.length < m := lt_of_lt_of_le hSuffLen hLen
            rcases ih suff.length hmPos le_rfl hwSuff with
              ⟨spec', ts', last', blocks', hShape', hForall', hFlat', hSpecLen', hChain', hBlocksGt'⟩
            have hReachBlk : P.canReach u ej.dst = true :=
              (P.canReach_iff u ej.dst).mpr ⟨pref ++ [ej], IsNBPWalk.append hwPref
                (hSrc ▸ IsNBPWalk.cons hEj (IsNBPWalk.nil _))⟩
            refine ⟨.span u mid :: .edge ej :: spec', pref :: [ej] :: ts', last',
              (u, ej.dst) :: blocks',
              GreedySpecShape.cutStep ej hReachMid hSmallMid hEj hSrc hGt hShape',
              List.Forall₂.cons ⟨hwPref, hPrefLe⟩ (List.Forall₂.cons ⟨hEj, rfl⟩ hForall'),
              ?_, ?_, ChainSpanBlocks.cons hReachBlk hChain', ?_⟩
            · simp [hEq, hFlat']
            · simp only [List.length_cons, hSpecLen']
              ring
            · intro p hp
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp'
              · exact hGt
              · exact hBlocksGt' p hp'
  intro u w tr hw
  rcases hMain tr.length le_rfl hw with
    ⟨spec, ts, last, blocks, hShape, hForall, hFlat, hSpecLen, hChain, hBlocksGt⟩
  have hCountLe : ∀ v : Fin n,
      blocks.countP (fun p => decide (v ∈ P.reachVars p.1 p.2)) ≤ k := by
    intro v
    rcases chainSpanBlocks_exists_walk_count hChain v with ⟨trSpliced, hwSpliced, hCnt⟩
    exact le_trans hCnt (hk u last trSpliced hwSpliced v)
  have hSumLower : blocks.length * (M + 1) ≤
      blocks.foldr (fun p acc => (P.reachVars p.1 p.2 ∩ allVars).card + acc) 0 := by
    clear hCountLe hChain hSpecLen hFlat hForall hShape
    induction blocks with
    | nil => simp
    | cons p ps ih =>
        have hpGt := hBlocksGt p List.mem_cons_self
        have ih' := ih (fun q hq => hBlocksGt q (List.mem_cons_of_mem p hq))
        simp only [List.length_cons, List.foldr_cons]
        nlinarith
  have hSumEq : blocks.foldr (fun p acc => (P.reachVars p.1 p.2 ∩ allVars).card + acc) 0 =
      allVars.sum (fun v => blocks.countP (fun p => decide (v ∈ P.reachVars p.1 p.2))) := by
    clear hBlocksGt hCountLe hSumLower hChain hSpecLen hFlat hForall hShape
    induction blocks with
    | nil => simp
    | cons p ps ih =>
        simp only [List.foldr_cons, List.countP_cons]
        rw [ih, Finset.sum_add_distrib, Nat.add_comm]
        congr 1
        have hCard : (P.reachVars p.1 p.2 ∩ allVars).card =
            allVars.sum (fun v => if decide (v ∈ P.reachVars p.1 p.2) = true then 1 else 0) := by
          have hFilter : allVars.filter (fun v => v ∈ P.reachVars p.1 p.2) =
              P.reachVars p.1 p.2 ∩ allVars := by
            ext v; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
          rw [← hFilter, Finset.card_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp
        exact hCard
  have hTotal : blocks.length * (M + 1) ≤ k * allVars.card := by
    calc
      blocks.length * (M + 1)
          ≤ blocks.foldr (fun p acc => (P.reachVars p.1 p.2 ∩ allVars).card + acc) 0 := hSumLower
      _ = allVars.sum (fun v => blocks.countP (fun p => decide (v ∈ P.reachVars p.1 p.2))) := hSumEq
      _ ≤ allVars.sum (fun _ => k) := Finset.sum_le_sum fun v _ => hCountLe v
      _ = allVars.card * k := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ = k * allVars.card := by ring
  exact ⟨spec, ts, hShape, hForall, hFlat, Or.inr ⟨blocks.length, hSpecLen, hTotal⟩⟩

/-- Compact finite transition step encoding one segment of a greedy `SegSpec` chain from
its implied source vertex. -/
inductive NextSegStep (numV n : Nat) where
  -- Reachable vertex span step ending at `w`.
  | toVertex (w : Fin numV) : NextSegStep numV n
  -- Single boundary edge step landing at `dst` with optional `(var, bit)` label.
  | viaEdge (dst : Fin numV) (label : Option (Fin n × Bool)) : NextSegStep numV n
  deriving DecidableEq

instance instFintypeNextSegStep (numV n : Nat) : Fintype (NextSegStep numV n) where
  elems :=
    (Finset.univ.image NextSegStep.toVertex) ∪
      ((Finset.univ : Finset (Fin numV × Option (Fin n × Bool))).image
        (fun p => NextSegStep.viaEdge p.1 p.2))
  complete x := by
    cases x with
    | toVertex w => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))
    | viaEdge dst lab =>
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (dst, lab)))

/-- Exact cardinality of `NextSegStep numV n`: `numV + numV * (2 * n + 1)`. -/
theorem card_nextSegStep (numV n : Nat) :
    Fintype.card (NextSegStep numV n) = numV + numV * (2 * n + 1) := by
  have hDisj : Disjoint (Finset.univ.image (NextSegStep.toVertex : Fin numV → NextSegStep numV n))
      ((Finset.univ : Finset (Fin numV × Option (Fin n × Bool))).image
        (fun p => NextSegStep.viaEdge p.1 p.2)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_image] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, hEq⟩
    cases hEq
  have hInj1 : Function.Injective (NextSegStep.toVertex : Fin numV → NextSegStep numV n) := by
    intro a b h; cases h; rfl
  have hInj2 : Function.Injective
      (fun p : Fin numV × Option (Fin n × Bool) => NextSegStep.viaEdge p.1 p.2) := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h; cases h; rfl
  change ((Finset.univ.image NextSegStep.toVertex) ∪
    ((Finset.univ : Finset (Fin numV × Option (Fin n × Bool))).image
      (fun p => NextSegStep.viaEdge p.1 p.2))).card = numV + numV * (2 * n + 1)
  rw [Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injective _ hInj1,
    Finset.card_image_of_injective _ hInj2, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Canonical finite code space for greedy segment chains of length at most `L`. -/
abbrev SpecCode (numV n L : Nat) : Type :=
  Fin L → Option (NextSegStep numV n)

/-- Exact cardinality of `SpecCode numV n L`: `(1 + (numV + numV * (2 * n + 1))) ^ L`. -/
theorem card_specCode (numV n L : Nat) :
    Fintype.card (SpecCode numV n L) = (1 + (numV + numV * (2 * n + 1))) ^ L := by
  dsimp only [SpecCode]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_option, card_nextSegStep, Nat.add_comm _ 1]

/-- Decode a finite `SpecCode` back into an explicit `List (SegItem P)` starting at `cur`. -/
def decodeChain {n : Nat} (P : SyntacticNBP n) :
    {L : Nat} → Fin P.numVertices → SpecCode P.numVertices n L → List (SegItem P)
  | 0, _, _ => []
  | _ + 1, cur, c =>
      match c 0 with
      | none => []
      | some (.toVertex w) => .span cur w :: decodeChain P w (fun i => c i.succ)
      | some (.viaEdge dst lab) => .edge ⟨cur, dst, lab⟩ :: decodeChain P dst (fun i => c i.succ)

/-- Encode any `List (SegItem P)` into `SpecCode P.numVertices n L` padded with `none`. -/
def encodeSpec {n : Nat} (P : SyntacticNBP n) (L : Nat) (spec : List (SegItem P)) :
    SpecCode P.numVertices n L :=
  fun i =>
    if h : i.val < spec.length then
      match spec[i.val] with
      | .span _ w => some (.toVertex w)
      | .edge e => some (.viaEdge e.dst e.label)
    else none

private theorem decodeChain_encodeSpec_of_shape {n : Nat} {P : SyntacticNBP n}
    {allVars : Finset (Fin n)} {M : Nat} :
    ∀ {L : Nat} {u w : Fin P.numVertices} {spec : List (SegItem P)},
      GreedySpecShape P allVars M u w spec → spec.length ≤ L →
      decodeChain P u (encodeSpec P L spec) = spec := by
  intro L u w spec hSpec
  induction hSpec generalizing L with
  | @lastSpan u0 w0 _ _ =>
      intro hLen
      cases L with
      | zero => simp at hLen
      | succ L' =>
          have h0 : encodeSpec P (L' + 1) [.span u0 w0] 0 = some (.toVertex w0) := by
            simp [encodeSpec]
          have hTail : (fun i : Fin L' => encodeSpec P (L' + 1) [.span u0 w0] i.succ) =
              fun _ => none := by
            funext i
            simp [encodeSpec]
          dsimp only [decodeChain]
          rw [h0, hTail]
          cases L' with
          | zero => rfl
          | succ L'' => simp [decodeChain]
  | @cutStep u0 mid ej w0 rest _ _ _ hSrc _ _ ih =>
      intro hLen
      cases L with
      | zero => simp at hLen
      | succ L1 =>
          cases L1 with
          | zero => simp at hLen
          | succ L2 =>
              have h0 : encodeSpec P (L2 + 2) (.span u0 mid :: .edge ej :: rest) 0 =
                  some (.toVertex mid) := by
                simp [encodeSpec]
              have h1 : encodeSpec P (L2 + 2) (.span u0 mid :: .edge ej :: rest) (Fin.succ 0) =
                  some (.viaEdge ej.dst ej.label) := by
                simp [encodeSpec]
              have hEdgeEq : (⟨mid, ej.dst, ej.label⟩ : NBPEdge P.numVertices n) = ej := by
                cases ej
                simp only at hSrc
                subst hSrc
                rfl
              have hShift : (fun i : Fin L2 =>
                  encodeSpec P (L2 + 2) (.span u0 mid :: .edge ej :: rest) i.succ.succ) =
                  encodeSpec P L2 rest := by
                funext i
                simp [encodeSpec]
              have hLenRest : rest.length ≤ L2 := by
                simp only [List.length_cons] at hLen
                omega
              dsimp only [decodeChain]
              rw [h0]
              dsimp only
              rw [h1]
              dsimp only
              rw [hEdgeEq, hShift, ih hLenRest]

private theorem mergeU_eq_of_not_mem_W {n : Nat} {U W C : Finset (Fin n)}
    (hCEq : C = Finset.univ \ (U ∪ W)) {zC : BoolInput n} {uA : U → Bool}
    {x : BoolInput n} (hAgreeC : ∀ i ∈ C, x i = zC i) (hxU : ∀ u : U, uA u = x u.val)
    {v : Fin n} (hvNotW : v ∉ W) :
    (if h : v ∈ U then uA ⟨v, h⟩ else zC v) = x v := by
  by_cases hvU : v ∈ U
  · simp only [hvU, ↓reduceDIte]
    exact hxU ⟨v, hvU⟩
  · simp only [hvU, ↓reduceDIte]
    have hvC : v ∈ C := by rw [hCEq]; simp [hvU, hvNotW]
    exact (hAgreeC v hvC).symm

private theorem mergeW_eq_of_not_mem_U {n : Nat} {U W C : Finset (Fin n)}
    (hCEq : C = Finset.univ \ (U ∪ W)) {zC : BoolInput n} {wB : W → Bool}
    {x : BoolInput n} (hAgreeC : ∀ i ∈ C, x i = zC i) (hxW : ∀ w : W, wB w = x w.val)
    {v : Fin n} (hvNotU : v ∉ U) :
    (if h : v ∈ W then wB ⟨v, h⟩ else zC v) = x v := by
  by_cases hvW : v ∈ W
  · simp only [hvW, ↓reduceDIte]
    exact hxW ⟨v, hvW⟩
  · simp only [hvW, ↓reduceDIte]
    have hvC : v ∈ C := by rw [hCEq]; simp [hvNotU, hvW]
    exact (hAgreeC v hvC).symm

private theorem list_forall₂_of_get {α β : Type*} {R : α → β → Prop} {l : List α}
    (g : Fin l.length → β) (h : ∀ r : Fin l.length, R (l.get r) (g r)) :
    List.Forall₂ R l (List.ofFn g) := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.ofFn_succ, List.forall₂_cons]
      refine ⟨h 0, ih (fun r => g r.succ) (fun r => h r.succ)⟩

private theorem forall₂_greedy_flatten_walk {n : Nat} {P : SyntacticNBP n}
    {allVars : Finset (Fin n)} {M : Nat} :
    ∀ {u w : Fin P.numVertices} {spec : List (SegItem P)}
      {ts : List (List (NBPEdge P.numVertices n))},
      GreedySpecShape P allVars M u w spec →
      List.Forall₂ (IsGreedyWitness P allVars M) spec ts →
      IsNBPWalk P u w ts.flatten := by
  intro u w spec ts hSpec
  induction hSpec generalizing ts with
  | lastSpan _ _ =>
      intro hForall
      cases ts with
      | nil => cases hForall
      | cons t ts' =>
          cases ts' with
          | cons _ _ =>
              rcases hForall with _ | ⟨_, hNil⟩
              cases hNil
          | nil =>
              rcases List.forall₂_cons.mp hForall with ⟨hw, _⟩
              simpa using hw.1
  | @cutStep u0 mid ej w0 rest _ _ _ hSrc _ _ ih =>
      intro hForall
      cases ts with
      | nil => cases hForall
      | cons t1 ts' =>
          cases ts' with
          | nil =>
              rcases List.forall₂_cons.mp hForall with ⟨_, hNil⟩
              cases hNil
          | cons e1l tsTail =>
              rcases List.forall₂_cons.mp hForall with ⟨hwMid, hF1⟩
              rcases List.forall₂_cons.mp hF1 with ⟨⟨he, rfl⟩, hF2⟩
              simp only [List.flatten_cons, List.cons_append, List.nil_append]
              exact IsNBPWalk.append hwMid.1 (hSrc ▸ IsNBPWalk.cons he (ih hF2))

/-- **Family Group of Constant-Shape Pseudo-Rectangles (`RectGroup`)**: bundles one deterministic
output bit `bit`, one shared variable partition `(U, W, C)` satisfying heavy-set density across
all `t` sets, and a family of disjoint pseudo-rectangles `rects : (C → Bool) → PseudoRectangle n`
monochromatic for `bit`. -/
structure RectGroup (n : Nat) where
  -- Predicted Boolean output on every rectangle in this group.
  bit : Bool
  -- First active variable set `U`.
  U : Finset (Fin n)
  -- Second active variable set `W`, disjoint from `U`.
  W : Finset (Fin n)
  -- Fixed complement coordinate set `C = Finset.univ \ (U ∪ W)`.
  C : Finset (Fin n)
  -- Disjointness of `U` and `W`.
  hDisjUW : Disjoint U W
  -- Exact complement invariant `C = Finset.univ \ (U ∪ W)`.
  hCEq : C = Finset.univ \ (U ∪ W)
  -- Fiber pseudo-rectangle indexed by every assignment `f : C → Bool`.
  rects : (C → Bool) → PseudoRectangle n
  -- Every fiber pseudo-rectangle shares the exact group partition `(U, W, C)`.
  hShape : ∀ f, (rects f).U = U ∧ (rects f).W = W ∧ (rects f).C = C ∧
    (∀ i (hi : i ∈ C), (rects f).zC i = f ⟨i, hi⟩)
  -- Monochromaticity witness predicate: every `x ∈ rects f` satisfies the group property.
  evalAt : BoolInput n → Bool
  -- Every input contained in `rects f` satisfies `evalAt x = bit`.
  hMono : ∀ f x, (rects f).contains x → evalAt x = bit

/-- Partition summation identity for any finite list of `RectGroup`s forming an exact
partition of `{0, 1}^n`: summing any rational weight over `Finset.univ` equals summing
within each group and each fiber rectangle. -/
theorem rectGroups_sum_eq {n : Nat} (groups : List (RectGroup n))
    (hPart : ∀ x : BoolInput n,
      (groups.map fun g => (Finset.univ : Finset (g.C → Bool)).sum
        (fun f => if (g.rects f).contains x then (1 : Rat) else 0)).sum = 1)
    (w : BoolInput n → Rat) :
    (Finset.univ : Finset (BoolInput n)).sum w =
      (groups.map fun g => (Finset.univ : Finset (g.C → Bool)).sum
        (fun f => (Finset.univ.filter (g.rects f).contains).sum w)).sum := by
  have hSwapList : ∀ (gs : List (RectGroup n)),
      (gs.map fun g => (Finset.univ : Finset (g.C → Bool)).sum
        (fun f => (Finset.univ.filter (g.rects f).contains).sum w)).sum =
      (Finset.univ : Finset (BoolInput n)).sum (fun x =>
        w x * (gs.map fun g => (Finset.univ : Finset (g.C → Bool)).sum
          (fun f => if (g.rects f).contains x then (1 : Rat) else 0)).sum) := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        have hTerm : (Finset.univ : Finset (g.C → Bool)).sum
            (fun f => (Finset.univ.filter (g.rects f).contains).sum w) =
            (Finset.univ : Finset (BoolInput n)).sum (fun x =>
              w x * (Finset.univ : Finset (g.C → Bool)).sum
                (fun f => if (g.rects f).contains x then (1 : Rat) else 0)) := by
          have h1 : ∀ f : g.C → Bool,
              (Finset.univ.filter (g.rects f).contains).sum w =
                (Finset.univ : Finset (BoolInput n)).sum
                  (fun x => w x * if (g.rects f).contains x then (1 : Rat) else 0) := by
            intro f
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum]
        rw [hTerm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
  rw [hSwapList]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hPart x, mul_one]

/-- Internal record bundling the `(U, W, C)` variable partition, fiber pseudo-rectangles,
monochromaticity proof, and greedy trace correspondence constructed from one valid `SpecCode`. -/
private structure CodeGroupPack {n k t N L : Nat} (P : SyntacticNBP n)
    (sets : Fin t → Finset (Fin n)) (M : Nat) (bit : Bool) (evalAt : BoolInput n → Bool)
    (code : SpecCode P.numVertices n L) where
  -- First active variable set `U`.
  U : Finset (Fin n)
  -- Second active variable set `W`.
  W : Finset (Fin n)
  -- Fixed complement coordinate set `C`.
  C : Finset (Fin n)
  -- Disjointness between `U` and `W`.
  hDisjUW : Disjoint U W
  -- Complement invariant `C = Finset.univ \ (U ∪ W)`.
  hCEq : C = Finset.univ \ (U ∪ W)
  -- Inclusion of `U` in the family union.
  hUsub : U ⊆ Finset.univ.biUnion sets
  -- Inclusion of `W` in the family union.
  hWsub : W ⊆ Finset.univ.biUnion sets
  -- Heavy-set intersection bound for `U` across every family member.
  hHeavyU : ∀ i : Fin t, 2 * N < (U ∩ sets i).card * (3 * 2 ^ k)
  -- Heavy-set intersection bound for `W` across every family member.
  hHeavyW : ∀ i : Fin t, 2 * N < (W ∩ sets i).card * (3 * 2 ^ k)
  -- Fiber pseudo-rectangles indexed by fixed assignments `f : C → Bool`.
  rects : (C → Bool) → PseudoRectangle n
  -- Fiber partition invariants and complement assignment consistency.
  hShape : ∀ f, (rects f).U = U ∧ (rects f).W = W ∧ (rects f).C = C ∧
    (∀ i (hi : i ∈ C), (rects f).zC i = f ⟨i, hi⟩)
  -- Monochromaticity of every fiber rectangle on `evalAt = bit`.
  hMono : ∀ f x, (rects f).contains x → evalAt x = bit
  -- Extraction of a matching greedy witness factorization from rectangle membership.
  hWitnessOfContains : ∀ f x, (rects f).contains x →
    ∃ ts, List.Forall₂ (IsGreedyWitness P (Finset.univ.biUnion sets) M)
        (decodeChain P P.start code) ts ∧
      NBPTraceConsistent x ts.flatten
  -- Membership of any input whose consistent accepting trace factors along `code`.
  hContainsOfTrace : ∀ x ts,
    List.Forall₂ (IsGreedyWitness P (Finset.univ.biUnion sets) M)
      (decodeChain P P.start code) ts →
    NBPTraceConsistent x ts.flatten →
    (rects (fun c => x c.val)).contains x

private noncomputable def mkCodeGroupPack {n k t N : Nat} (hk : 1 ≤ k) (ht : 2 ≤ t)
    (hNMin : familyNMin t k ≤ N) (sets : Fin t → Finset (Fin n))
    (hDisj : ∀ i j, i ≠ j → Disjoint (sets i) (sets j))
    (hCard : ∀ i, (sets i).card = N)
    (P : SyntacticNBP n) (hReadK : P.IsReadK k) (M L : Nat) (hMPos : 1 ≤ M)
    (hML : M = if N ≤ familyPParam t k then 1 else
      (t * k * N + familyPParam t k - 1) / familyPParam t k)
    (bit : Bool) (evalAt : BoolInput n → Bool)
    (hAcceptEquiv : ∀ x, P.eval x ↔ evalAt x = bit)
    (code : SpecCode P.numVertices n L)
    (hValid : GreedySpecShape P (Finset.univ.biUnion sets) M P.start P.accept
        (decodeChain P P.start code) ∧
      encodeSpec P L (decodeChain P P.start code) = code) :
    CodeGroupPack (k := k) (N := N) P sets M bit evalAt code := by
  classical
  let allVars := Finset.univ.biUnion sets
  let spec := decodeChain P P.start code
  let segVars : Fin spec.length → Finset (Fin n) := fun r => (spec.get r).vars P
  have hSegPerVar : ∀ v ∈ allVars, (Finset.univ.filter (fun r => v ∈ segVars r)).card ≤ k :=
    fun v _ => greedySpecShape_chain_var_count_le_k hReadK hValid.1 v
  have hVarPerSeg : ∀ r : Fin spec.length, (segVars r ∩ allVars).card ≤
      if N ≤ familyPParam t k then 1 else (t * k * N + familyPParam t k - 1) / familyPParam t k := by
    intro r
    rw [← hML]
    exact greedySpecShape_bounds hMPos hValid.1 r
  have hEx : ∃ pCol : (Fin spec.length → Bool) × Finset (Fin n) × Finset (Fin n),
      Disjoint pCol.2.1 pCol.2.2 ∧
      pCol.2.1 ⊆ allVars ∧ pCol.2.2 ⊆ allVars ∧
      (∀ v ∈ pCol.2.1, ∀ r : Fin spec.length, v ∈ segVars r → pCol.1 r = false) ∧
      (∀ v ∈ pCol.2.2, ∀ r : Fin spec.length, v ∈ segVars r → pCol.1 r = true) ∧
      (∀ i : Fin t, 2 * N < (pCol.2.1 ∩ sets i).card * (3 * 2 ^ k)) ∧
      (∀ i : Fin t, 2 * N < (pCol.2.2 ∩ sets i).card * (3 * 2 ^ k)) := by
    rcases lemma4_family_coloring hk ht hNMin sets hDisj hCard segVars hSegPerVar hVarPerSeg with
      ⟨χ, U, W, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨(χ, U, W), h1, h2, h3, h4, h5, h6, h7⟩
  let pCol := Classical.choose hEx
  have hpSpec := Classical.choose_spec hEx
  let χ := pCol.1
  let U := pCol.2.1
  let W := pCol.2.2
  let C := Finset.univ \ (U ∪ W)
  have hDUW : Disjoint U W := hpSpec.1
  have hUsub : U ⊆ allVars := hpSpec.2.1
  have hWsub : W ⊆ allVars := hpSpec.2.2.1
  have hColU : ∀ v ∈ U, ∀ r : Fin spec.length, v ∈ segVars r → χ r = false := hpSpec.2.2.2.1
  have hColW : ∀ v ∈ W, ∀ r : Fin spec.length, v ∈ segVars r → χ r = true := hpSpec.2.2.2.2.1
  have hHeavyU : ∀ i : Fin t, 2 * N < (U ∩ sets i).card * (3 * 2 ^ k) := hpSpec.2.2.2.2.2.1
  have hHeavyW : ∀ i : Fin t, 2 * N < (W ∩ sets i).card * (3 * 2 ^ k) := hpSpec.2.2.2.2.2.2
  let zC : (C → Bool) → BoolInput n := fun f i => if h : i ∈ C then f ⟨i, h⟩ else false
  let rects : (C → Bool) → PseudoRectangle n := fun f =>
    { U := U
      W := W
      C := C
      hDisjUW := hDUW
      hCEq := rfl
      zC := zC f
      AR := Finset.univ.filter fun uA : U → Bool =>
        ∀ r : Fin spec.length, χ r = false →
          ∃ tr, IsGreedyWitness P allVars M (spec.get r) tr ∧
            NBPTraceConsistent (fun v => if h : v ∈ U then uA ⟨v, h⟩ else zC f v) tr
      BR := Finset.univ.filter fun wB : W → Bool =>
        ∀ r : Fin spec.length, χ r = true →
          ∃ tr, IsGreedyWitness P allVars M (spec.get r) tr ∧
            NBPTraceConsistent (fun v => if h : v ∈ W then wB ⟨v, h⟩ else zC f v) tr }
  have hShape : ∀ f, (rects f).U = U ∧ (rects f).W = W ∧ (rects f).C = C ∧
      (∀ i (hi : i ∈ C), (rects f).zC i = f ⟨i, hi⟩) := by
    intro f
    refine ⟨rfl, rfl, rfl, fun i hi => ?_⟩
    simp [rects, zC, hi]
  have hWit : ∀ f x, (rects f).contains x →
      ∃ ts, List.Forall₂ (IsGreedyWitness P allVars M) spec ts ∧ NBPTraceConsistent x ts.flatten := by
    intro f x hx
    rcases hx with ⟨hxC, hxA, hxB⟩
    simp only [rects, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    have hEach : ∀ r : Fin spec.length, ∃ tr,
        IsGreedyWitness P allVars M (spec.get r) tr ∧ NBPTraceConsistent x tr := by
      intro r
      by_cases hχ : χ r = false
      · rcases hxA r hχ with ⟨tr, hwT, hcT⟩
        refine ⟨tr, hwT, ?_⟩
        intro e he v b hLab
        have hvVars : v ∈ segVars r := by
          apply isGreedyWitness_vars_subset hwT v
          simp only [nbpWalkVars, List.mem_filterMap]
          exact ⟨e, he, by simp [hLab]⟩
        have hvNotW : v ∉ W := by
          intro hvW
          have hTrue := hColW v hvW r hvVars
          rw [hχ] at hTrue
          cases hTrue
        have hEqV := mergeU_eq_of_not_mem_W (rfl : C = Finset.univ \ (U ∪ W))
          (zC := zC f) (uA := fun u => x u.val) hxC (fun _ => rfl) hvNotW
        rw [← hEqV]
        exact hcT e he v b hLab
      · have hχT : χ r = true := Bool.eq_true_of_not_eq_false hχ
        rcases hxB r hχT with ⟨tr, hwT, hcT⟩
        refine ⟨tr, hwT, ?_⟩
        intro e he v b hLab
        have hvVars : v ∈ segVars r := by
          apply isGreedyWitness_vars_subset hwT v
          simp only [nbpWalkVars, List.mem_filterMap]
          exact ⟨e, he, by simp [hLab]⟩
        have hvNotU : v ∉ U := by
          intro hvU
          have hFalse := hColU v hvU r hvVars
          rw [hχT] at hFalse
          cases hFalse
        have hEqV := mergeW_eq_of_not_mem_U (rfl : C = Finset.univ \ (U ∪ W))
          (zC := zC f) (wB := fun w => x w.val) hxC (fun _ => rfl) hvNotU
        rw [← hEqV]
        exact hcT e he v b hLab
    let ts := List.ofFn (fun r : Fin spec.length => Classical.choose (hEach r))
    have hForall : List.Forall₂ (IsGreedyWitness P allVars M) spec ts :=
      list_forall₂_of_get _ (fun r => (Classical.choose_spec (hEach r)).1)
    have hCons : NBPTraceConsistent x ts.flatten := by
      intro e he v b hLab
      rw [List.mem_flatten] at he
      rcases he with ⟨t0, ht0, he0⟩
      simp only [ts, List.mem_ofFn] at ht0
      rcases ht0 with ⟨r, rfl⟩
      exact (Classical.choose_spec (hEach r)).2 e he0 v b hLab
    exact ⟨ts, hForall, hCons⟩
  have hMono : ∀ f x, (rects f).contains x → evalAt x = bit := by
    intro f x hx
    rcases hWit f x hx with ⟨ts, hForall, hCons⟩
    exact (hAcceptEquiv x).mp ⟨ts.flatten, forall₂_greedy_flatten_walk hValid.1 hForall, hCons⟩
  have hContainsOfTrace : ∀ x ts, List.Forall₂ (IsGreedyWitness P allVars M) spec ts →
      NBPTraceConsistent x ts.flatten → (rects (fun c => x c.val)).contains x := by
    intro x ts hForall hCons
    let f : C → Bool := fun c => x c.val
    have hAgreeC : ∀ i ∈ C, x i = zC f i := by
      intro i hi
      simp [zC, f, hi]
    refine ⟨hAgreeC, ?_, ?_⟩
    · simp only [rects, Finset.mem_filter, Finset.mem_univ, true_and]
      intro r hχ
      have hLen : spec.length = ts.length := List.Forall₂.length_eq hForall
      let tr := ts.get ⟨r.val, hLen ▸ r.isLt⟩
      have htWit : IsGreedyWitness P allVars M (spec.get r) tr :=
        List.forall₂_iff_get.mp hForall |>.2 r.val r.isLt (hLen ▸ r.isLt)
      have htMem : tr ∈ ts := List.get_mem _ _
      have htConsX : NBPTraceConsistent x tr := fun e he =>
        hCons e (List.mem_flatten.mpr ⟨tr, htMem, he⟩)
      refine ⟨tr, htWit, ?_⟩
      intro e he v b hLab
      have hvVars : v ∈ segVars r := by
        apply isGreedyWitness_vars_subset htWit v
        simp only [nbpWalkVars, List.mem_filterMap]
        exact ⟨e, he, by simp [hLab]⟩
      have hvNotW : v ∉ W := by
        intro hvW
        have hTrue := hColW v hvW r hvVars
        rw [hχ] at hTrue
        cases hTrue
      have hEqV := mergeU_eq_of_not_mem_W (rfl : C = Finset.univ \ (U ∪ W))
        (zC := zC f) (uA := fun u => x u.val) hAgreeC (fun _ => rfl) hvNotW
      change (if h : v ∈ U then (fun u : U => x u.val) ⟨v, h⟩ else zC f v) = b
      rw [hEqV]
      exact htConsX e he v b hLab
    · simp only [rects, Finset.mem_filter, Finset.mem_univ, true_and]
      intro r hχ
      have hLen : spec.length = ts.length := List.Forall₂.length_eq hForall
      let tr := ts.get ⟨r.val, hLen ▸ r.isLt⟩
      have htWit : IsGreedyWitness P allVars M (spec.get r) tr :=
        List.forall₂_iff_get.mp hForall |>.2 r.val r.isLt (hLen ▸ r.isLt)
      have htMem : tr ∈ ts := List.get_mem _ _
      have htConsX : NBPTraceConsistent x tr := fun e he =>
        hCons e (List.mem_flatten.mpr ⟨tr, htMem, he⟩)
      refine ⟨tr, htWit, ?_⟩
      intro e he v b hLab
      have hvVars : v ∈ segVars r := by
        apply isGreedyWitness_vars_subset htWit v
        simp only [nbpWalkVars, List.mem_filterMap]
        exact ⟨e, he, by simp [hLab]⟩
      have hvNotU : v ∉ U := by
        intro hvU
        have hFalse := hColU v hvU r hvVars
        rw [hχ] at hFalse
        cases hFalse
      have hEqV := mergeW_eq_of_not_mem_U (rfl : C = Finset.univ \ (U ∪ W))
        (zC := zC f) (wB := fun w => x w.val) hAgreeC (fun _ => rfl) hvNotU
      change (if h : v ∈ W then (fun w : W => x w.val) ⟨v, h⟩ else zC f v) = b
      rw [hEqV]
      exact htConsX e he v b hLab
  exact
    { U := U
      W := W
      C := C
      hDisjUW := hDUW
      hCEq := rfl
      hUsub := hUsub
      hWsub := hWsub
      hHeavyU := hHeavyU
      hHeavyW := hHeavyW
      rects := rects
      hShape := hShape
      hMono := hMono
      hWitnessOfContains := hWit
      hContainsOfTrace := hContainsOfTrace }

private theorem greedySpec_length_le_L {n k t N : Nat} (ht : 2 ≤ t)
    (allVars : Finset (Fin n)) (hAllCard : allVars.card = t * N)
    (specLen M L : Nat)
    (hCut : specLen = 1 ∨
      ∃ bCount, specLen = 2 * bCount + 1 ∧ bCount * (M + 1) ≤ k * allVars.card)
    (hML : M = if N ≤ familyPParam t k then 1 else
      (t * k * N + familyPParam t k - 1) / familyPParam t k)
    (hLL : L = if N ≤ familyPParam t k then t * k * familyPParam t k + 1 else 2 * familyPParam t k - 1)
    (hk : 1 ≤ k) :
    specLen ≤ L := by
  let p := familyPParam t k
  have hpPos : 0 < p :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) hk)
      (Nat.pow_pos (by decide))
  have h1LeL : 1 ≤ L := by
    rw [hLL]
    split_ifs <;> omega
  rcases hCut with rfl | ⟨bCount, rfl, hBound⟩
  · exact h1LeL
  · rw [hAllCard] at hBound
    by_cases hle : N ≤ familyPParam t k
    · have hM1 : M = 1 := by simp [hML, hle]
      have hL1 : L = t * k * familyPParam t k + 1 := by simp [hLL, hle]
      rw [hM1] at hBound
      have hLeP : k * (t * N) ≤ t * k * familyPParam t k := by
        calc
          k * (t * N) = (t * k) * N := by ring
          _ ≤ (t * k) * familyPParam t k := Nat.mul_le_mul_left _ hle
      omega
    · have hM2 : M = (t * k * N + p - 1) / p := by simp [hML, hle, p]
      have hL2 : L = 2 * p - 1 := by simp [hLL, hle, p]
      have hCeil := ceilDiv_mul_ge (t * k * N) p hpPos
      rw [← hM2] at hCeil
      have hMulLt : k * (t * N) < p * (M + 1) := by
        calc
          k * (t * N) = t * k * N := by ring
          _ ≤ M * p := hCeil
          _ = p * M := by ring
          _ < p * (M + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self M) hpPos
      have hBCountLt : bCount < p := by
        have h1 : bCount * (M + 1) < p * (M + 1) := lt_of_le_of_lt hBound hMulLt
        exact Nat.lt_of_mul_lt_mul_right h1
      omega

/-- **Lemma 5 (Parameterized Family Dense Pseudo-Rectangle Extraction for `NBP_k`)**: for
any syntactic read-`k` NBP `P`, any `t ≥ 2` disjoint `N`-sets `sets` (`N ≥ 18 * t * 2^k`), and
any nonempty subset `Acc ⊆ BoolInput n` accepted by `P`, there exists a monochromatic
accepting `PseudoRectangle n` (`R`) whose active halves `(R.U, R.W)` satisfy the `2 * N <
3 * 2^k * card` heavy-intersection bounds on every set in `sets` and whose cardinality covers
at least `Acc.card / (K * 2 ^ R.C.card)` inputs. -/
theorem lemma5_family_nbp_dense_pseudo_rectangle {n k t N : Nat} (hk : 1 ≤ k) (ht : 2 ≤ t)
    (hNMin : familyNMin t k ≤ N) (sets : Fin t → Finset (Fin n))
    (hDisj : ∀ i j, i ≠ j → Disjoint (sets i) (sets j))
    (hCard : ∀ i, (sets i).card = N)
    (P : SyntacticNBP n) (hReadK : P.IsReadK k)
    (Acc : Finset (BoolInput n)) (hAcc : ∀ x ∈ Acc, P.eval x) (hAccPos : 0 < Acc.card) :
    let p := familyPParam t k
    let L := if N ≤ p then t * k * p + 1 else 2 * p - 1
    let K := (1 + (P.numVertices + P.numVertices * (2 * n + 1))) ^ L
    ∃ R : PseudoRectangle n,
      (∀ x, R.contains x → P.eval x) ∧
      R.U ⊆ Finset.univ.biUnion sets ∧
      R.W ⊆ Finset.univ.biUnion sets ∧
      (∀ i : Fin t, 2 * N < (R.U ∩ sets i).card * (3 * 2 ^ k)) ∧
      (∀ i : Fin t, 2 * N < (R.W ∩ sets i).card * (3 * 2 ^ k)) ∧
      Acc.card ≤ K * 2 ^ R.C.card * R.boxCard := by
  classical
  intro p L K
  let allVars : Finset (Fin n) := Finset.univ.biUnion sets
  have hAllCard : allVars.card = t * N := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hDisj i j hij)]
    simp [hCard]
  have hNPos : 0 < N := by
    have hp : 0 < familyNMin t k :=
      Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos (by decide))
    exact lt_of_lt_of_le hp hNMin
  let M := if N ≤ p then 1 else (t * k * N + p - 1) / p
  have hpPos : 0 < p :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) hk)
      (Nat.pow_pos (by decide))
  have hMPos : 1 ≤ M := by
    dsimp only [M]
    split_ifs with hle
    · exact le_rfl
    · have htkN : 1 ≤ t * k * N := Nat.mul_pos (Nat.mul_pos (by omega) hk) hNPos
      exact Nat.div_pos (by omega) hpPos
  let ValidCode : SpecCode P.numVertices n L → Prop := fun code =>
    GreedySpecShape P allVars M P.start P.accept (decodeChain P P.start code) ∧
      encodeSpec P L (decodeChain P P.start code) = code
  let validCodes := (Finset.univ : Finset (SpecCode P.numVertices n L)).filter ValidCode
  let evalB : BoolInput n → Bool := fun x => decide (P.eval x)
  have hEquiv : ∀ x, P.eval x ↔ evalB x = true := fun x => by simp [evalB]
  let mkG := fun (c : { code // code ∈ validCodes }) =>
    mkCodeGroupPack hk ht hNMin sets hDisj hCard P hReadK M L hMPos rfl
      true evalB hEquiv c.1 (Finset.mem_filter.mp c.2).2
  have hCover : Acc.card ≤ validCodes.attach.sum (fun c =>
      (Finset.univ : Finset ((mkG c).C → Bool)).sum (fun f => ((mkG c).rects f).boxCard)) := by
    have hAccSub : Acc ⊆ validCodes.attach.biUnion (fun c =>
        (Finset.univ : Finset ((mkG c).C → Bool)).biUnion
          (fun f => Finset.univ.filter ((mkG c).rects f).contains)) := by
      intro x hxAcc
      rcases hAcc x hxAcc with ⟨tr, hw, hCons⟩
      rcases greedy_seg_cut hReadK allVars hMPos hw with ⟨spec, ts, hShape, hForall, hFlat, hCut⟩
      have hSpecLen := greedySpec_length_le_L ht allVars hAllCard spec.length M L hCut rfl rfl hk
      let code := encodeSpec P L spec
      have hDec : decodeChain P P.start code = spec :=
        decodeChain_encodeSpec_of_shape hShape hSpecLen
      have hcMem : code ∈ validCodes := by
        simp only [validCodes, Finset.mem_filter, Finset.mem_univ, true_and, ValidCode, hDec]
        exact ⟨hShape, rfl⟩
      let cAtt : { c // c ∈ validCodes } := ⟨code, hcMem⟩
      refine Finset.mem_biUnion.mpr ⟨cAtt, Finset.mem_attach _ cAtt, ?_⟩
      let g := mkG cAtt
      let f : g.C → Bool := fun v => x v.val
      refine Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hForall' : List.Forall₂ (IsGreedyWitness P (Finset.univ.biUnion sets) M)
          (decodeChain P P.start cAtt.1) ts := by
        rw [hDec]
        exact hForall
      exact g.hContainsOfTrace x ts hForall' (by rw [hFlat]; exact hCons)
    calc
      Acc.card ≤ (validCodes.attach.biUnion (fun c =>
          (Finset.univ : Finset ((mkG c).C → Bool)).biUnion
            (fun f => Finset.univ.filter ((mkG c).rects f).contains))).card :=
          Finset.card_le_card hAccSub
      _ ≤ validCodes.attach.sum (fun c =>
          ((Finset.univ : Finset ((mkG c).C → Bool)).biUnion
            (fun f => Finset.univ.filter ((mkG c).rects f).contains)).card) :=
          Finset.card_biUnion_le
      _ ≤ validCodes.attach.sum (fun c =>
          (Finset.univ : Finset ((mkG c).C → Bool)).sum
            (fun f => (Finset.univ.filter ((mkG c).rects f).contains).card)) := by
          refine Finset.sum_le_sum fun c _ => Finset.card_biUnion_le
      _ = validCodes.attach.sum (fun c =>
          (Finset.univ : Finset ((mkG c).C → Bool)).sum (fun f => ((mkG c).rects f).boxCard)) := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun f _ => ?_
          exact PseudoRectangle.card_contains _
  have hKPos : 0 < K := Nat.pow_pos (Nat.add_pos_left (by decide) _)
  have hValidLeK : validCodes.card ≤ K := by
    calc
      validCodes.card ≤ Fintype.card (SpecCode P.numVertices n L) := Finset.card_le_univ _
      _ = K := card_specCode P.numVertices n L
  by_contra hAllSmall
  push Not at hAllSmall
  have hCodeLt : ∀ c ∈ validCodes.attach,
      K * (Finset.univ : Finset ((mkG c).C → Bool)).sum
        (fun f => ((mkG c).rects f).boxCard) < Acc.card := by
    intro c _
    let g := mkG c
    have hPowPos : 0 < 2 ^ g.C.card := Nat.pow_pos (by decide)
    have hPerF : ∀ f : g.C → Bool, K * 2 ^ g.C.card * (g.rects f).boxCard < Acc.card := by
      intro f
      let R := g.rects f
      have hNot := hAllSmall R
        (fun x hx => (hEquiv x).mpr (g.hMono f x hx))
        ((g.hShape f).1.symm ▸ g.hUsub)
        ((g.hShape f).2.1.symm ▸ g.hWsub)
        (fun i => by have := g.hHeavyU i; rwa [(g.hShape f).1])
        (fun i => by have := g.hHeavyW i; rwa [(g.hShape f).2.1])
      simpa [R, (g.hShape f).2.2.1] using hNot
    have hSumF : 2 ^ g.C.card * (K * (Finset.univ : Finset (g.C → Bool)).sum
        (fun f => (g.rects f).boxCard)) < 2 ^ g.C.card * Acc.card := by
      calc
        2 ^ g.C.card * (K * (Finset.univ : Finset (g.C → Bool)).sum
            (fun f => (g.rects f).boxCard))
            = (Finset.univ : Finset (g.C → Bool)).sum
                (fun f => K * 2 ^ g.C.card * (g.rects f).boxCard) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ => by ring
        _ < (Finset.univ : Finset (g.C → Bool)).sum (fun _ => Acc.card) := by
              refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun f _ => hPerF f
        _ = 2 ^ g.C.card * Acc.card := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_coe, Nat.nsmul_eq_mul]
    exact Nat.lt_of_mul_lt_mul_left hSumF
  have hNonemptyCodes : validCodes.attach.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty, Finset.sum_empty] at hCover
    omega
  have hBig : K * validCodes.attach.sum (fun c =>
      (Finset.univ : Finset ((mkG c).C → Bool)).sum
        (fun f => ((mkG c).rects f).boxCard)) < K * Acc.card := by
    calc
      K * validCodes.attach.sum (fun c =>
          (Finset.univ : Finset ((mkG c).C → Bool)).sum (fun f => ((mkG c).rects f).boxCard))
          = validCodes.attach.sum (fun c =>
              K * (Finset.univ : Finset ((mkG c).C → Bool)).sum
                (fun f => ((mkG c).rects f).boxCard)) := by rw [Finset.mul_sum]
      _ < validCodes.attach.sum (fun _ => Acc.card) :=
            Finset.sum_lt_sum_of_nonempty hNonemptyCodes hCodeLt
      _ = validCodes.card * Acc.card := by
            rw [Finset.sum_const, Finset.card_attach, Nat.nsmul_eq_mul]
      _ ≤ K * Acc.card := Nat.mul_le_mul_right Acc.card hValidLeK
  have hFinal : validCodes.attach.sum (fun c =>
      (Finset.univ : Finset ((mkG c).C → Bool)).sum
        (fun f => ((mkG c).rects f).boxCard)) < Acc.card :=
    Nat.lt_of_mul_lt_mul_left hBig
  omega

/-- **Lemma 5 (Two-Set Dense Pseudo-Rectangle Extraction for `NBP_k`)**: specialization of
`lemma5_family_nbp_dense_pseudo_rectangle` at `t = 2` (`p = 144 * k * 2^k`, `N ≥ 36 * 2^k`). -/
theorem lemma5_nbp_pseudo_rectangle_cover {n k N : Nat} (hk : 1 ≤ k) (hNMin : 36 * 2 ^ k ≤ N)
    (A B : Finset (Fin n)) (hDisjAB : Disjoint A B) (hCardA : A.card = N) (hCardB : B.card = N)
    (P : SyntacticNBP n) (hReadK : P.IsReadK k)
    (Acc : Finset (BoolInput n)) (hAcc : ∀ x ∈ Acc, P.eval x) (hAccPos : 0 < Acc.card) :
    let p := pParam k
    let L := if N ≤ p then 2 * k * p + 1 else 2 * p - 1
    let K := (1 + (P.numVertices + P.numVertices * (2 * n + 1))) ^ L
    ∃ R : PseudoRectangle n,
      (∀ x, R.contains x → P.eval x) ∧
      R.U ⊆ A ∪ B ∧
      R.W ⊆ A ∪ B ∧
      2 * N < (R.U ∩ A).card * (3 * 2 ^ k) ∧
      2 * N < (R.U ∩ B).card * (3 * 2 ^ k) ∧
      2 * N < (R.W ∩ A).card * (3 * 2 ^ k) ∧
      2 * N < (R.W ∩ B).card * (3 * 2 ^ k) ∧
      Acc.card ≤ K * 2 ^ R.C.card * R.boxCard := by
  let sets : Fin 2 → Finset (Fin n) := fun i => if i = 0 then A else B
  have hUnion : Finset.univ.biUnion sets = A ∪ B := by
    ext v
    simp only [sets, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (by simpa using hi)
      · exact Or.inr (by simpa using hi)
    · rintro (h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
  have hDisj : ∀ i j : Fin 2, i ≠ j → Disjoint (sets i) (sets j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hDisjAB
    · exact hDisjAB.symm
    · exact absurd rfl hij
  have hCard : ∀ i : Fin 2, (sets i).card = N := by
    intro i; fin_cases i
    · exact hCardA
    · exact hCardB
  have hNMin2 : familyNMin 2 k ≤ N := by rw [familyNMin_two]; exact hNMin
  rcases lemma5_family_nbp_dense_pseudo_rectangle hk (le_rfl : 2 ≤ 2) hNMin2 sets hDisj hCard
      P hReadK Acc hAcc hAccPos with
    ⟨R, hEval, hUsub, hWsub, hHU, hHW, hCardBound⟩
  rw [hUnion] at hUsub hWsub
  rw [familyPParam_two] at hCardBound
  refine ⟨R, hEval, hUsub, hWsub, ?_, ?_, ?_, ?_, hCardBound⟩
  · exact hHU 0
  · exact hHU 1
  · exact hHW 0
  · exact hHW 1

/-- **Lemma 5 (Exact Monochromatic Pseudo-Rectangle Partition for Deterministic `BP_k`)**:
decomposes the entire Boolean hypercube `{0, 1}^n` for any deterministic syntactic read-`k`
branching program `B : SyntacticBP n` into at most `2 * K` constant-shape `RectGroup`s
(`bit ∈ {false, true}`) whose fibers partition `{0, 1}^n` exactly (`rectGroups_sum_eq`),
preserving `2 * N < card * (3 * 2^k)` on all `t` disjoint `N`-sets in BOTH `U` and `W`. -/
theorem lemma5_family_bp_partition {n k t N : Nat} (hk : 1 ≤ k) (ht : 2 ≤ t)
    (hNMin : familyNMin t k ≤ N) (sets : Fin t → Finset (Fin n))
    (hDisj : ∀ i j, i ≠ j → Disjoint (sets i) (sets j))
    (hCard : ∀ i, (sets i).card = N)
    (B : SyntacticBP n) (hReadK : B.IsReadK k) :
    let p := familyPParam t k
    let L := if N ≤ p then t * k * p + 1 else 2 * p - 1
    let S := B.numVertices + 1
    let K := (1 + (S + S * (2 * n + 1))) ^ L
    ∃ groups : List (RectGroup n),
      groups.length ≤ 2 * K ∧
      (∀ g ∈ groups, g.evalAt = B.eval ∧
        g.U ⊆ Finset.univ.biUnion sets ∧ g.W ⊆ Finset.univ.biUnion sets ∧
        (∀ i : Fin t, 2 * N < (g.U ∩ sets i).card * (3 * 2 ^ k)) ∧
        (∀ i : Fin t, 2 * N < (g.W ∩ sets i).card * (3 * 2 ^ k))) ∧
      (∀ x : BoolInput n,
        (groups.map fun g => (Finset.univ : Finset (g.C → Bool)).sum
          (fun f => if (g.rects f).contains x then (1 : Rat) else 0)).sum = 1) := by
  classical
  intro p L S K
  let allVars : Finset (Fin n) := Finset.univ.biUnion sets
  have hAllCard : allVars.card = t * N := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hDisj i j hij)]
    simp [hCard]
  have hNPos : 0 < N := by
    have hp : 0 < familyNMin t k :=
      Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos (by decide))
    exact lt_of_lt_of_le hp hNMin
  let M := if N ≤ p then 1 else (t * k * N + p - 1) / p
  have hpPos : 0 < p :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) hk)
      (Nat.pow_pos (by decide))
  have hMPos : 1 ≤ M := by
    dsimp only [M]
    split_ifs with hle
    · exact le_rfl
    · have htkN : 1 ≤ t * k * N := Nat.mul_pos (Nat.mul_pos (by omega) hk) hNPos
      exact Nat.div_pos (by omega) hpPos
  let P1 : SyntacticNBP n := B.toNBP
  let P0 : SyntacticNBP n := B.neg.toNBP
  have hRK1 : P1.IsReadK k := SyntacticBP.toNBP_isReadK hReadK
  have hRK0 : P0.IsReadK k := SyntacticBP.toNBP_isReadK (SyntacticBP.neg_isReadK hReadK)
  have hEq1 : ∀ x, P1.eval x ↔ B.eval x = true := fun x => SyntacticBP.toNBP_eval_iff B x
  have hEq0 : ∀ x, P0.eval x ↔ B.eval x = false := by
    intro x
    rw [SyntacticBP.toNBP_eval_iff B.neg x, SyntacticBP.neg_eval]
    cases B.eval x <;> simp
  let Valid1 : SpecCode P1.numVertices n L → Prop := fun code =>
    GreedySpecShape P1 allVars M P1.start P1.accept (decodeChain P1 P1.start code) ∧
      encodeSpec P1 L (decodeChain P1 P1.start code) = code
  let Valid0 : SpecCode P0.numVertices n L → Prop := fun code =>
    GreedySpecShape P0 allVars M P0.start P0.accept (decodeChain P0 P0.start code) ∧
      encodeSpec P0 L (decodeChain P0 P0.start code) = code
  let codes1 := (Finset.univ : Finset (SpecCode P1.numVertices n L)).filter Valid1
  let codes0 := (Finset.univ : Finset (SpecCode P0.numVertices n L)).filter Valid0
  let mkPack1 := fun (c : { code // code ∈ codes1 }) =>
    mkCodeGroupPack hk ht hNMin sets hDisj hCard P1 hRK1 M L hMPos rfl
      true B.eval hEq1 c.1 (Finset.mem_filter.mp c.2).2
  let mkPack0 := fun (c : { code // code ∈ codes0 }) =>
    mkCodeGroupPack hk ht hNMin sets hDisj hCard P0 hRK0 M L hMPos rfl
      false B.eval hEq0 c.1 (Finset.mem_filter.mp c.2).2
  let toGroup1 : ∀ c : { code // code ∈ codes1 }, RectGroup n := fun c =>
    let pk := mkPack1 c
    { bit := true
      U := pk.U
      W := pk.W
      C := pk.C
      hDisjUW := pk.hDisjUW
      hCEq := pk.hCEq
      rects := pk.rects
      hShape := pk.hShape
      evalAt := B.eval
      hMono := pk.hMono }
  let toGroup0 : ∀ c : { code // code ∈ codes0 }, RectGroup n := fun c =>
    let pk := mkPack0 c
    { bit := false
      U := pk.U
      W := pk.W
      C := pk.C
      hDisjUW := pk.hDisjUW
      hCEq := pk.hCEq
      rects := pk.rects
      hShape := pk.hShape
      evalAt := B.eval
      hMono := pk.hMono }
  let list1 := codes1.attach.toList.map toGroup1
  let list0 := codes0.attach.toList.map toGroup0
  refine ⟨list1 ++ list0, ?_, ?_, ?_⟩
  · have hC1 : codes1.card ≤ K := by
      calc
        codes1.card ≤ Fintype.card (SpecCode P1.numVertices n L) := Finset.card_le_univ _
        _ = K := by simpa [P1, S] using card_specCode P1.numVertices n L
    have hC0 : codes0.card ≤ K := by
      calc
        codes0.card ≤ Fintype.card (SpecCode P0.numVertices n L) := Finset.card_le_univ _
        _ = K := by simpa [P0, S] using card_specCode P0.numVertices n L
    simp only [list1, list0, List.length_append, List.length_map, Finset.length_toList,
      Finset.card_attach]
    omega
  · intro g hg
    simp only [List.mem_append, list1, list0, List.mem_map, Finset.mem_toList, Finset.mem_attach,
      true_and, Subtype.exists] at hg
    rcases hg with ⟨code, hc, rfl⟩ | ⟨code, hc, rfl⟩
    · let pk := mkPack1 ⟨code, hc⟩
      exact ⟨rfl, pk.hUsub, pk.hWsub, pk.hHeavyU, pk.hHeavyW⟩
    · let pk := mkPack0 ⟨code, hc⟩
      exact ⟨rfl, pk.hUsub, pk.hWsub, pk.hHeavyU, pk.hHeavyW⟩
  · intro x
    have hSumOfDisjoint : ∀ (P_nbp : SyntacticNBP n) (b_val : Bool)
        (hRK : P_nbp.IsReadK k) (hEqB : ∀ y, P_nbp.eval y ↔ B.eval y = b_val)
        (hUniq : ∀ {t1 t2}, IsNBPWalk P_nbp P_nbp.start P_nbp.accept t1 →
          IsNBPWalk P_nbp P_nbp.start P_nbp.accept t2 →
          NBPTraceConsistent x t1 → NBPTraceConsistent x t2 → t1 = t2)
        (codes : Finset (SpecCode P_nbp.numVertices n L))
        (hCodesEq : codes = (Finset.univ : Finset (SpecCode P_nbp.numVertices n L)).filter
          (fun code => GreedySpecShape P_nbp allVars M P_nbp.start P_nbp.accept
              (decodeChain P_nbp P_nbp.start code) ∧
            encodeSpec P_nbp L (decodeChain P_nbp P_nbp.start code) = code)),
        let mkSig := fun (c : { code // code ∈ codes }) =>
          mkCodeGroupPack hk ht hNMin sets hDisj hCard P_nbp hRK M L hMPos rfl
            b_val B.eval hEqB c.1
            (Finset.mem_filter.mp (Eq.mp (congrArg (fun S => c.1 ∈ S) hCodesEq) c.2)).2
        (codes.attach.toList.map fun c => (Finset.univ : Finset ((mkSig c).C → Bool)).sum
          (fun f => if ((mkSig c).rects f).contains x then (1 : Rat) else 0)).sum =
          if B.eval x = b_val then 1 else 0 := by
      intro P_nbp b_val hRK hEqB hUniq codes hCodesEq mkSig
      have hListMapSum : ∀ (l : List { code // code ∈ codes })
          (g : { code // code ∈ codes } → Rat),
          l.Nodup → (l.map g).sum = l.toFinset.sum g := by
        intro l g hNd
        induction l with
        | nil => simp
        | cons a as ih =>
            rcases List.nodup_cons.mp hNd with ⟨haNot, hNd'⟩
            have haFin : a ∉ as.toFinset := by simpa using haNot
            simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
              Finset.sum_insert haFin, ih hNd']
      have hListEqSum : (codes.attach.toList.map fun c =>
          (Finset.univ : Finset ((mkSig c).C → Bool)).sum
            (fun f => if ((mkSig c).rects f).contains x then (1 : Rat) else 0)).sum =
          codes.attach.sum (fun c =>
            (Finset.univ : Finset ((mkSig c).C → Bool)).sum
              (fun f => if ((mkSig c).rects f).contains x then (1 : Rat) else 0)) := by
        calc
          _ = codes.attach.toList.toFinset.sum (fun c =>
              (Finset.univ : Finset ((mkSig c).C → Bool)).sum
                (fun f => if ((mkSig c).rects f).contains x then (1 : Rat) else 0)) :=
              hListMapSum codes.attach.toList _ (Finset.nodup_toList _)
          _ = codes.attach.sum _ := by congr 1; ext c; simp
      rw [hListEqSum]
      by_cases hxB : B.eval x = b_val
      · simp only [hxB, ↓reduceIte]
        rcases (hEqB x).mpr hxB with ⟨trX, hwX, hConsX⟩
        rcases greedy_seg_cut hRK allVars hMPos hwX with ⟨specX, tsX, hShapeX, hForallX, hFlatX, hCutX⟩
        have hLenX := greedySpec_length_le_L ht allVars hAllCard specX.length M L hCutX rfl rfl hk
        let codeX := encodeSpec P_nbp L specX
        have hDecX : decodeChain P_nbp P_nbp.start codeX = specX :=
          decodeChain_encodeSpec_of_shape hShapeX hLenX
        have hcXMem : codeX ∈ codes := by
          rw [hCodesEq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hDecX]
          exact ⟨hShapeX, rfl⟩
        let cX : { code // code ∈ codes } := ⟨codeX, hcXMem⟩
        rw [Finset.sum_eq_single cX]
        · let fX : (mkSig cX).C → Bool := fun v => x v.val
          have hForallX' : List.Forall₂ (IsGreedyWitness P_nbp (Finset.univ.biUnion sets) M)
              (decodeChain P_nbp P_nbp.start cX.1) tsX := by
            rw [show decodeChain P_nbp P_nbp.start cX.1 = specX from hDecX]
            exact hForallX
          have hHitX : ((mkSig cX).rects fX).contains x :=
            (mkSig cX).hContainsOfTrace x tsX hForallX' (by rw [hFlatX]; exact hConsX)
          rw [Finset.sum_eq_single fX]
          · simp only [hHitX, ↓reduceIte]
          · intro f _ hfNe
            by_cases hHit : ((mkSig cX).rects f).contains x
            · exfalso
              apply hfNe
              funext v
              have hvZ := ((mkSig cX).hShape f).2.2.2 v.val v.2
              have hvEq : x v.val = ((mkSig cX).rects f).zC v.val := hHit.1 v.val v.2
              exact hvZ.symm.trans hvEq.symm
            · simp only [hHit, ↓reduceIte]
          · intro hfNot
            exact absurd (Finset.mem_univ fX) hfNot
        · intro c _ hNe
          refine Finset.sum_eq_zero fun f _ => ?_
          by_cases hHit : ((mkSig c).rects f).contains x
          · exfalso
            have hValidC : GreedySpecShape P_nbp (Finset.univ.biUnion sets) M P_nbp.start
                P_nbp.accept (decodeChain P_nbp P_nbp.start c.1) ∧
                encodeSpec P_nbp L (decodeChain P_nbp P_nbp.start c.1) = c.1 :=
              (Finset.mem_filter.mp (Eq.mp (congrArg (fun S => c.1 ∈ S) hCodesEq) c.2)).2
            rcases (mkSig c).hWitnessOfContains f x hHit with ⟨ts', hForall', hCons'⟩
            have hw' : IsNBPWalk P_nbp P_nbp.start P_nbp.accept ts'.flatten :=
              forall₂_greedy_flatten_walk hValidC.1 hForall'
            have hFlatEq : ts'.flatten = tsX.flatten :=
              (hUniq hw' hwX hCons' hConsX).trans hFlatX.symm
            have hSpecEq := greedySpecShape_unique_of_eq_flatten hValidC.1 hShapeX
              hForall' hForallX hFlatEq
            have hCodeEq : c.1 = codeX := by
              rw [← hValidC.2, hSpecEq]
            exact hNe (Subtype.ext hCodeEq)
          · simp only [hHit, ↓reduceIte]
        · intro hcNot
          exact absurd (Finset.mem_attach _ cX) hcNot
      · simp only [hxB, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun f _ => ?_
        by_cases hHit : ((mkSig c).rects f).contains x
        · exfalso
          exact hxB ((mkSig c).hMono f x hHit)
        · simp only [hHit, ↓reduceIte]
    have hL1 : (list1.map fun g => (Finset.univ : Finset (g.C → Bool)).sum
        (fun f => if (g.rects f).contains x then (1 : Rat) else 0)).sum =
        if B.eval x = true then 1 else 0 := by
      simpa [list1, toGroup1, mkPack1] using hSumOfDisjoint P1 true hRK1 hEq1
        (fun hw1 hw2 hc1 hc2 => SyntacticBP.toNBP_accept_walk_unique B x hw1 hw2 hc1 hc2)
        codes1 rfl
    have hL0 : (list0.map fun g => (Finset.univ : Finset (g.C → Bool)).sum
        (fun f => if (g.rects f).contains x then (1 : Rat) else 0)).sum =
        if B.eval x = false then 1 else 0 := by
      simpa [list0, toGroup0, mkPack0] using hSumOfDisjoint P0 false hRK0 hEq0
        (fun hw1 hw2 hc1 hc2 => SyntacticBP.toNBP_accept_walk_unique B.neg x hw1 hw2 hc1 hc2)
        codes0 rfl
    rw [List.map_append, List.sum_append, hL1, hL0]
    cases B.eval x <;> norm_num

