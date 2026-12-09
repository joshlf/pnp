/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DKP23KComparatorNetAndAccessCore

/-!
# Depth-3 Exact `k`-Comparator Arity and First Cubes Game

This module formalizes the exact arity characterization for depth-`3` `k`-sorting networks
from Dobrokhotova-Maikova, Kozachinskiy, and Podolskii (*Constant-Depth Sorting Networks*,
ITCS 2023, `https://doi.org/10.4230/LIPIcs.ITCS.2023.43`), Section 3:

1. **Modified Batcher depth-`3` construction & `n = 2` exception (`dkp23_depth3_upper_bound`):**
   for `n = 2k`, Layer 0 sorts each half `[0, k)` and `[k, 2k)`, Layer 1 sorts `A_even ∪ B_odd`
   and `A_odd ∪ B_even` (keeping both blocks of exact size `k`, unlike plain Batcher on
   `n = 6` which has arity `4 > 3`), and Layer 2 sorts `{2j, 2j + 1}`. Restricting odd `n` to
   `n = 2k - 1` yields arity `⌈n / 2⌉` for `n ≠ 2`, while `n = 2` requires arity `2`
   (`dkp23_n2_arity1_impossible`), giving exact optimal arity `max ((n + 1) / 2) (min n 2)`.
2. **First Cubes Game (`CubesState`, `CondA`, `CondB`, `dkp23_lemma9_cubes_prep`,
   `dkp23_lemma10_cubes_run`):** starting from `n ≥ 2m - 1` (`m = ⌈n / 2⌉`, `n ≥ 3`) cubes in
   stacks of height `≤ m - 1` with each color occurring `≤ m - 1` times, at most `⌊m / 2⌋ - 1`
   preparatory top removals establish invariants `(A)` and `(B)`, and the run phase maintains
   `(A)` and `(B)` (at least `2` distinct top colors at every step) down to `⌊m / 2⌋ + 1`
   remaining cubes (where `3 ≤ n → 2 ≤ m → 2 ≤ ⌊m / 2⌋ + 1`).
3. **Reduction from Layer-0/1 `KCompNet` to `CubesState` & Exact Depth-3 Theorem
   (`dkp23_theorem8_depth3_exact`):** replays the Cubes witness on layer-0 wire stacks via
   `dkp23_lemma6_growing_branch` to establish `max ((n + 1) / 2) (min n 2) ≤ N.arity` for every
   depth-`≤ 3` sorting network `N`.
-/

namespace PNP.DKP23Depth3CubesAndExactArityCore

open PNP.DKP23KComparatorNetAndAccessCore

/-! ## Section 1: Modified Batcher Depth-3 Construction and Small-`n` Witness -/

/-- Layer 0 of the modified Batcher depth-3 network on `2 * k` wires: sorts the two halves
`{0, ..., k - 1}` and `{k, ..., 2k - 1}` in blocks of size `k`. -/
def dkp23Depth3L0 (k : ℕ) : KCompLayer (2 * k) where
  block i := i.val / k

/-- Layer 1 of the modified Batcher depth-3 network on `2 * k` wires: pairs even-offset wires
in the first half (`i < k`, `i % 2 = 0`) with odd-offset wires in the second half
(`k ≤ i`, `(i - k) % 2 = 1`) as block `0`, and the complementary wires as block `1`, so every
block has exact size `k` even when `k` is odd. -/
def dkp23Depth3L1 (k : ℕ) : KCompLayer (2 * k) where
  block i := if i.val < k then i.val % 2 else 1 - (i.val - k) % 2

/-- Layer 2 of the modified Batcher depth-3 network on `2 * k` wires: compares adjacent wire
pairs `{2j, 2j + 1}` (`j < k`) in blocks of size `2`. -/
def dkp23Depth3L2 (k : ℕ) : KCompLayer (2 * k) where
  block i := i.val / 2

/-- Three-layer modified Batcher network on `2 * k` wires. -/
def dkp23Depth3EvenNet (k : ℕ) : KCompNet (2 * k) :=
  [dkp23Depth3L0 k, dkp23Depth3L1 k, dkp23Depth3L2 k]

/-- Exact depth `3` for `dkp23Depth3EvenNet k`. -/
theorem dkp23Depth3EvenNet_depth (k : ℕ) : (dkp23Depth3EvenNet k).depth = 3 := rfl

-- Helper: count of `Fin m` with `x.val % 2 = 0` is `(m + 1) / 2`.
private theorem card_fin_mod2_eq_zero (m : ℕ) :
    (Finset.univ.filter (fun x : Fin m => x.val % 2 = 0)).card = (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (Finset.univ.filter (fun x : Fin (m + 1) => x.val % 2 = 0)).card =
        (Finset.univ.filter (fun x : Fin m => x.val % 2 = 0)).card +
        (if m % 2 = 0 then 1 else 0) := by
      by_cases hm : m % 2 = 0
      · have heq : Finset.univ.filter (fun x : Fin (m + 1) => x.val % 2 = 0) =
            insert (Fin.last m) ((Finset.univ.filter (fun x : Fin m => x.val % 2 = 0)).map
              Fin.castSuccEmb) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_map, Fin.castSuccEmb_apply]
          constructor
          · intro hx
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp x.isLt) with hlt | heq
            · exact Or.inr ⟨⟨x.val, hlt⟩, by simpa using hx, Fin.ext rfl⟩
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | ⟨y, hy, rfl⟩)
            · simpa using hm
            · exact hy
        have hnot : Fin.last m ∉
            (Finset.univ.filter (fun x : Fin m => x.val % 2 = 0)).map Fin.castSuccEmb := by
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.castSuccEmb_apply, not_exists, not_and]
          intro y _ heq
          have hv := congrArg Fin.val heq
          simp at hv
          omega
        simp only [heq, Finset.card_insert_of_notMem hnot, Finset.card_map, hm, ↓reduceIte,
          add_comm]
      · have heq : Finset.univ.filter (fun x : Fin (m + 1) => x.val % 2 = 0) =
            (Finset.univ.filter (fun x : Fin m => x.val % 2 = 0)).map Fin.castSuccEmb := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castSuccEmb_apply]
          constructor
          · intro hx
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp x.isLt) with hlt | heq
            · exact ⟨⟨x.val, hlt⟩, by simpa using hx, Fin.ext rfl⟩
            · exact absurd (by simpa [heq] using hx) hm
          · rintro ⟨y, hy, rfl⟩
            exact hy
        simp only [heq, Finset.card_map, hm, ↓reduceIte, add_zero]
    rw [hsplit, ih]
    split_ifs <;> omega

-- Helper: count of `Fin m` with `x.val % 2 = 1` is `m / 2`.
private theorem card_fin_mod2_eq_one (m : ℕ) :
    (Finset.univ.filter (fun x : Fin m => x.val % 2 = 1)).card = m / 2 := by
  let E := Finset.univ.filter (fun x : Fin m => x.val % 2 = 0)
  let O := Finset.univ.filter (fun x : Fin m => x.val % 2 = 1)
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    omega
  have hunion : E ∪ O = Finset.univ := by
    ext x
    simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hsum : E.card + O.card = m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have he : E.card = (m + 1) / 2 := card_fin_mod2_eq_zero m
  change O.card = m / 2
  omega

/-- Arity of Layer 0 in `dkp23Depth3EvenNet k` is at most `k`. -/
theorem dkp23Depth3L0_arity_le (k : ℕ) : (dkp23Depth3L0 k).arity ≤ k := by
  rw [KCompLayer.arity_le_iff]
  intro b
  rw [KCompLayer.blockSize]
  by_cases hk : k = 0
  · subst hk
    have hemp : (dkp23Depth3L0 0).blockWires b = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i
      exact Fin.elim0 i
    rw [hemp, Finset.card_empty]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hcard : ((dkp23Depth3L0 k).blockWires b).card ≤ (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_le_card_of_injOn (fun i => ⟨i.val % k, Nat.mod_lt _ hk_pos⟩)
        (fun _ _ => Finset.mem_univ _) ?_
      intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_coe, KCompLayer.mem_blockWires] at hi₁ hi₂
      simp only [dkp23Depth3L0] at hi₁ hi₂
      have hm := congrArg Fin.val heq
      dsimp only at hm
      have hdiv : i₁.val / k = i₂.val / k := hi₁.trans hi₂.symm
      exact Fin.ext (by
        calc i₁.val = k * (i₁.val / k) + i₁.val % k := (Nat.div_add_mod i₁.val k).symm
          _ = k * (i₂.val / k) + i₂.val % k := by rw [hdiv, hm]
          _ = i₂.val := Nat.div_add_mod i₂.val k)
    simpa [Fintype.card_fin] using hcard

/-- Arity of Layer 1 in `dkp23Depth3EvenNet k` is at most `k`. -/
theorem dkp23Depth3L1_arity_le (k : ℕ) : (dkp23Depth3L1 k).arity ≤ k := by
  rw [KCompLayer.arity_le_iff]
  intro b
  rw [KCompLayer.blockSize]
  by_cases hk : k = 0
  · subst hk
    have hemp : (dkp23Depth3L1 0).blockWires b = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i
      exact Fin.elim0 i
    rw [hemp, Finset.card_empty]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hcard : ((dkp23Depth3L1 k).blockWires b).card ≤ (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_le_card_of_injOn (fun i => ⟨i.val % k, Nat.mod_lt _ hk_pos⟩)
        (fun _ _ => Finset.mem_univ _) ?_
      intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_coe, KCompLayer.mem_blockWires] at hi₁ hi₂
      simp only [dkp23Depth3L1] at hi₁ hi₂
      have hm := congrArg Fin.val heq
      dsimp only at hm
      by_cases h1 : i₁.val < k <;> by_cases h2 : i₂.val < k
      · simp only [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
        exact Fin.ext hm
      · have h2k : k ≤ i₂.val := Nat.le_of_not_lt h2
        have hm1 : i₁.val % k = i₁.val := Nat.mod_eq_of_lt h1
        have hm2 : i₂.val % k = i₂.val - k := by
          have : i₂.val - k < k := by omega
          rw [← Nat.mod_eq_of_lt this]
          have heq_sub : i₂.val = (i₂.val - k) + k := by omega
          conv_lhs => rw [heq_sub]
          simp
        rw [hm1, hm2] at hm
        simp only [h1, ↓reduceIte, h2] at hi₁ hi₂
        omega
      · have h1k : k ≤ i₁.val := Nat.le_of_not_lt h1
        have hm2 : i₂.val % k = i₂.val := Nat.mod_eq_of_lt h2
        have hm1 : i₁.val % k = i₁.val - k := by
          have : i₁.val - k < k := by omega
          rw [← Nat.mod_eq_of_lt this]
          have heq_sub : i₁.val = (i₁.val - k) + k := by omega
          conv_lhs => rw [heq_sub]
          simp
        rw [hm1, hm2] at hm
        simp only [h1, ↓reduceIte, h2] at hi₁ hi₂
        omega
      · have h1k : k ≤ i₁.val := Nat.le_of_not_lt h1
        have h2k : k ≤ i₂.val := Nat.le_of_not_lt h2
        have hm1 : i₁.val % k = i₁.val - k := by
          have : i₁.val - k < k := by omega
          rw [← Nat.mod_eq_of_lt this]
          have heq_sub : i₁.val = (i₁.val - k) + k := by omega
          conv_lhs => rw [heq_sub]
          simp
        have hm2 : i₂.val % k = i₂.val - k := by
          have : i₂.val - k < k := by omega
          rw [← Nat.mod_eq_of_lt this]
          have heq_sub : i₂.val = (i₂.val - k) + k := by omega
          conv_lhs => rw [heq_sub]
          simp
        rw [hm1, hm2] at hm
        exact Fin.ext (by omega)
    simpa [Fintype.card_fin] using hcard

/-- Arity of Layer 2 in `dkp23Depth3EvenNet k` is at most `min (2 * k) 2`. -/
theorem dkp23Depth3L2_arity_le (k : ℕ) : (dkp23Depth3L2 k).arity ≤ min (2 * k) 2 := by
  refine le_min (KCompLayer.arity_le_n _) ?_
  rw [KCompLayer.arity_le_iff]
  intro b
  rw [KCompLayer.blockSize]
  have hcard : ((dkp23Depth3L2 k).blockWires b).card ≤ (Finset.univ : Finset (Fin 2)).card := by
    refine Finset.card_le_card_of_injOn (fun i => ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
      (fun _ _ => Finset.mem_univ _) ?_
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_coe, KCompLayer.mem_blockWires] at hi₁ hi₂
    simp only [dkp23Depth3L2] at hi₁ hi₂
    have hm := congrArg Fin.val heq
    dsimp only at hm
    have hdiv : i₁.val / 2 = i₂.val / 2 := hi₁.trans hi₂.symm
    exact Fin.ext (by omega)
  simpa [Fintype.card_fin] using hcard

/-- Exact arity bound for `dkp23Depth3EvenNet k`: at most `max k (min (2 * k) 2)`
(so at most `k` whenever `k ≥ 2`, and `2` at `k = 1`). -/
theorem dkp23Depth3EvenNet_arity_le (k : ℕ) :
    (dkp23Depth3EvenNet k).arity ≤ max k (min (2 * k) 2) := by
  refine KCompNet.arity_le_of_layers (by omega) ?_
  intro L hL
  simp only [dkp23Depth3EvenNet, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · exact le_trans (dkp23Depth3L0_arity_le k) (le_max_left _ _)
  · exact le_trans (dkp23Depth3L1_arity_le k) (le_max_left _ _)
  · exact le_trans (dkp23Depth3L2_arity_le k) (le_max_right _ _)

-- Exact pair property of Layer 1 blocks: for every `j < k`, `{2*j, 2*j + 1}` contributes
-- exactly one wire to block `0` and one wire to block `1`.
private theorem dkp23Depth3L1_pair_sum (k j : ℕ) (hj : j < k) :
    (dkp23Depth3L1 k).block ⟨2 * j, by omega⟩ +
      (dkp23Depth3L1 k).block ⟨2 * j + 1, by omega⟩ = 1 ∧
    ((dkp23Depth3L1 k).block ⟨2 * j, by omega⟩ = 0 ∨
      (dkp23Depth3L1 k).block ⟨2 * j, by omega⟩ = 1) ∧
    ((dkp23Depth3L1 k).block ⟨2 * j + 1, by omega⟩ = 0 ∨
      (dkp23Depth3L1 k).block ⟨2 * j + 1, by omega⟩ = 1) := by
  simp only [dkp23Depth3L1]
  by_cases h1 : 2 * j < k <;> by_cases h2 : 2 * j + 1 < k
  · simp only [h1, ↓reduceIte, h2]
    omega
  · simp only [h1, ↓reduceIte, h2]
    have hkeq : k = 2 * j + 1 := by omega
    simp [hkeq]
  · omega
  · simp only [h1, ↓reduceIte, h2]
    omega

-- Exact rank in Layer 1: every wire `i : Fin (2 * k)` has `(dkp23Depth3L1 k).rankInBlock i = i.val / 2`.
private theorem dkp23Depth3L1_rankInBlock (k : ℕ) (i : Fin (2 * k)) :
    (dkp23Depth3L1 k).rankInBlock i = i.val / 2 := by
  rw [KCompLayer.rankInBlock_eq_card]
  set b := (dkp23Depth3L1 k).block i
  have hb01 : b = 0 ∨ b = 1 := by
    simp only [b, dkp23Depth3L1]
    split_ifs <;> omega
  set p := i.val / 2
  have hp_lt : p < k := by omega
  let S := ((dkp23Depth3L1 k).blockWires b).filter (fun j => j < i)
  have hbij : S.card = (Finset.univ : Finset (Fin p)).card := by
    refine Finset.card_bij
      (fun j hj => ⟨j.val / 2, by
        simp only [S, Finset.mem_filter] at hj
        have hlt : j.val < i.val := hj.2
        by_contra hge
        have hdiv_eq : j.val / 2 = p := by omega
        have hi_odd : i.val = 2 * p + 1 := by omega
        have hj_even : j.val = 2 * p := by omega
        have hpair := (dkp23Depth3L1_pair_sum k p hp_lt).1
        have hbj : (dkp23Depth3L1 k).block j = (dkp23Depth3L1 k).block i :=
          (KCompLayer.mem_blockWires _ _ _).mp hj.1
        have hj_eq : j = ⟨2 * p, by omega⟩ := Fin.ext hj_even
        have hi_eq : i = ⟨2 * p + 1, by omega⟩ := Fin.ext hi_odd
        have hj' : (dkp23Depth3L1 k).block j = (dkp23Depth3L1 k).block ⟨2 * p, by omega⟩ :=
          congrArg _ hj_eq
        have hi' : (dkp23Depth3L1 k).block i = (dkp23Depth3L1 k).block ⟨2 * p + 1, by omega⟩ :=
          congrArg _ hi_eq
        rw [hj', hi'] at hbj
        omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ heq => by
        simp only [S, Finset.mem_filter, KCompLayer.mem_blockWires] at hj₁ hj₂
        have hdiv : j₁.val / 2 = j₂.val / 2 := congrArg Fin.val heq
        by_contra hne
        have hlt_or : (j₁.val = 2 * (j₁.val / 2) ∧ j₂.val = 2 * (j₁.val / 2) + 1) ∨
            (j₂.val = 2 * (j₁.val / 2) ∧ j₁.val = 2 * (j₁.val / 2) + 1) := by
          have : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
          omega
        have hpair := (dkp23Depth3L1_pair_sum k (j₁.val / 2) (by omega)).1
        rcases hlt_or with ⟨e1, e2⟩ | ⟨e2, e1⟩
        · have hb1 : (dkp23Depth3L1 k).block j₁ = b := hj₁.1
          have hb2 : (dkp23Depth3L1 k).block j₂ = b := hj₂.1
          rw [show j₁ = ⟨2 * (j₁.val / 2), by omega⟩ from Fin.ext e1] at hb1
          rw [show j₂ = ⟨2 * (j₁.val / 2) + 1, by omega⟩ from Fin.ext e2] at hb2
          omega
        · have hb1 : (dkp23Depth3L1 k).block j₁ = b := hj₁.1
          have hb2 : (dkp23Depth3L1 k).block j₂ = b := hj₂.1
          rw [show j₁ = ⟨2 * (j₁.val / 2) + 1, by omega⟩ from Fin.ext e1] at hb1
          rw [show j₂ = ⟨2 * (j₁.val / 2), by omega⟩ from Fin.ext e2] at hb2
          omega)
      (fun q _ => by
        have hq_lt : q.val < k := by omega
        have hps := dkp23Depth3L1_pair_sum k q.val hq_lt
        by_cases h0 : (dkp23Depth3L1 k).block ⟨2 * q.val, by omega⟩ = b
        · refine ⟨⟨2 * q.val, by omega⟩, ?_, Fin.ext (by simp)⟩
          simp only [S, Finset.mem_filter, KCompLayer.mem_blockWires]
          exact ⟨h0, by change 2 * q.val < i.val; omega⟩
        · have h1 : (dkp23Depth3L1 k).block ⟨2 * q.val + 1, by omega⟩ = b := by omega
          refine ⟨⟨2 * q.val + 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
          simp only [S, Finset.mem_filter, KCompLayer.mem_blockWires]
          exact ⟨h1, by change 2 * q.val + 1 < i.val; omega⟩)
  simpa [S, p, Fintype.card_fin] using hbij

-- Exact rank in Layer 0 (`dkp23Depth3L0 k`).
private theorem dkp23Depth3L0_rankInBlock (k : ℕ) (i : Fin (2 * k)) :
    (dkp23Depth3L0 k).rankInBlock i = i.val % k := by
  have hk_pos : 0 < k := by have := i.isLt; omega
  have hidiv_le : i.val / k ≤ 1 := by
    have := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using i.isLt : i.val < k * 2)
    omega
  rw [KCompLayer.rankInBlock_eq_card]
  let S := ((dkp23Depth3L0 k).blockWires ((dkp23Depth3L0 k).block i)).filter (fun j => j < i)
  have hbij : S.card = (Finset.univ : Finset (Fin (i.val % k))).card := by
    refine Finset.card_bij
      (fun j hj => ⟨j.val % k, by
        simp only [S, Finset.mem_filter, KCompLayer.mem_blockWires, dkp23Depth3L0] at hj
        have hdiv : j.val / k = i.val / k := hj.1
        have hlt : j.val < i.val := hj.2
        have hj_eq := (Nat.div_add_mod j.val k).symm
        have hi_eq := (Nat.div_add_mod i.val k).symm
        rw [hj_eq, hi_eq, hdiv] at hlt
        exact Nat.lt_of_add_lt_add_left hlt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ heq => by
        simp only [S, Finset.mem_filter, KCompLayer.mem_blockWires, dkp23Depth3L0] at hj₁ hj₂
        have hm := congrArg Fin.val heq
        dsimp only at hm
        have hdiv : j₁.val / k = j₂.val / k := hj₁.1.trans hj₂.1.symm
        exact Fin.ext (by
          calc j₁.val = k * (j₁.val / k) + j₁.val % k := (Nat.div_add_mod j₁.val k).symm
            _ = k * (j₂.val / k) + j₂.val % k := by rw [hdiv, hm]
            _ = j₂.val := Nat.div_add_mod j₂.val k))
      (fun q _ => by
        have hq : q.val < k := Nat.lt_trans q.isLt (Nat.mod_lt _ hk_pos)
        have hbound : k * (i.val / k) + q.val < 2 * k := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hidiv_le with h0 | h1
          · rw [h0, Nat.mul_zero, Nat.zero_add]; omega
          · rw [h1, Nat.mul_one]; have : q.val < i.val % k := q.isLt; omega
        refine ⟨⟨k * (i.val / k) + q.val, hbound⟩, ?_, Fin.ext (by
            simp [Nat.mod_eq_of_lt hq])⟩
        simp only [S, Finset.mem_filter, KCompLayer.mem_blockWires, dkp23Depth3L0]
        have hdiv : (k * (i.val / k) + q.val) / k = i.val / k := by
          rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hq, add_zero]
        have hlt_val : k * (i.val / k) + q.val < i.val := by
          have hi_eq := (Nat.div_add_mod i.val k).symm
          have hq_lt : q.val < i.val % k := q.isLt
          omega
        exact ⟨hdiv, hlt_val⟩)
  simpa [S, Fintype.card_fin] using hbij

-- Exact rank in Layer 2 (`dkp23Depth3L2 k`).
private theorem dkp23Depth3L2_rankInBlock (k : ℕ) (i : Fin (2 * k)) :
    (dkp23Depth3L2 k).rankInBlock i = i.val % 2 := by
  rw [KCompLayer.rankInBlock_eq_card]
  by_cases hev : i.val % 2 = 0
  · have hemp : ((dkp23Depth3L2 k).blockWires ((dkp23Depth3L2 k).block i)).filter (fun j => j < i) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      simp only [Finset.mem_filter, KCompLayer.mem_blockWires, dkp23Depth3L2] at hj
      have hlt : j.val < i.val := hj.2
      omega
    rw [hemp, Finset.card_empty, hev]
  · have hodd : i.val % 2 = 1 := by omega
    have hsing : ((dkp23Depth3L2 k).blockWires ((dkp23Depth3L2 k).block i)).filter (fun j => j < i) =
        {⟨i.val - 1, by omega⟩} := by
      ext j
      simp only [Finset.mem_filter, KCompLayer.mem_blockWires, dkp23Depth3L2, Finset.mem_singleton]
      constructor
      · intro ⟨h1, h2⟩
        have hlt : j.val < i.val := h2
        exact Fin.ext (by dsimp only; omega)
      · rintro rfl
        exact ⟨by dsimp only; omega, by change i.val - 1 < i.val; omega⟩
    rw [hsing, Finset.card_singleton, hodd]

/-- Modified Batcher depth-3 network `dkp23Depth3EvenNet k` is a sorting network for every `k`. -/
theorem dkp23Depth3EvenNet_isKSortingNet (k : ℕ) : IsKSortingNet (dkp23Depth3EvenNet k) := by
  rw [k_zero_one_principle]
  intro v
  by_cases hk0 : k = 0
  · subst hk0
    intro i₁ i₂ _
    exact Fin.elim0 i₁
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  let v0 := (dkp23Depth3L0 k).eval v
  let v1 := (dkp23Depth3L1 k).eval v0
  let v2 := (dkp23Depth3L2 k).eval v1
  let a := (Finset.univ.filter (fun j : Fin (2 * k) => j.val < k ∧ v j = false)).card
  let b := (Finset.univ.filter (fun j : Fin (2 * k) => k ≤ j.val ∧ v j = false)).card
  have ha_le : a ≤ k := by
    have hsub : Finset.univ.filter (fun j : Fin (2 * k) => j.val < k ∧ v j = false) ⊆
        Finset.univ.filter (fun j : Fin (2 * k) => j.val < k) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.1
    have hcard : (Finset.univ.filter (fun j : Fin (2 * k) => j.val < k)).card =
        (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val k) h))
        (fun q _ => ⟨⟨q.val, by omega⟩, by simp [q.isLt], Fin.ext rfl⟩)
    exact le_trans (Finset.card_le_card hsub) (by simpa [Fintype.card_fin] using hcard.le)
  have hb_le : b ≤ k := by
    have hsub : Finset.univ.filter (fun j : Fin (2 * k) => k ≤ j.val ∧ v j = false) ⊆
        Finset.univ.filter (fun j : Fin (2 * k) => k ≤ j.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.1
    have hcard : (Finset.univ.filter (fun j : Fin (2 * k) => k ≤ j.val)).card =
        (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun j _ => ⟨j.val - k, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h => by
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact Fin.ext (by omega))
        (fun q _ => ⟨⟨k + q.val, by omega⟩, by simp, Fin.ext (by simp)⟩)
    exact le_trans (Finset.card_le_card hsub) (by simpa [Fintype.card_fin] using hcard.le)
  have hv0_lt : ∀ i : Fin (2 * k), i.val < k → v0 i = decide (a ≤ i.val) := by
    intro i hi
    simp only [v0, KCompLayer.eval_bool_eq_decide, dkp23Depth3L0_rankInBlock]
    have hblk : (dkp23Depth3L0 k).block i = 0 := by simp [dkp23Depth3L0, Nat.div_eq_of_lt hi]
    have hbw : ((dkp23Depth3L0 k).blockWires ((dkp23Depth3L0 k).block i)).filter
        (fun j => v j = false) =
        Finset.univ.filter (fun j : Fin (2 * k) => j.val < k ∧ v j = false) := by
      rw [hblk]
      ext j
      simp only [Finset.mem_filter, KCompLayer.mem_blockWires, dkp23Depth3L0, Finset.mem_univ,
        true_and]
      constructor
      · intro ⟨hdiv, hf⟩
        exact ⟨by
          by_contra hge
          have : 1 ≤ j.val / k := Nat.div_pos (Nat.le_of_not_lt hge) hk_pos
          omega, hf⟩
      · intro ⟨hj, hf⟩
        exact ⟨Nat.div_eq_of_lt hj, hf⟩
    rw [hbw, Nat.mod_eq_of_lt hi]
  have hv0_ge : ∀ i : Fin (2 * k), k ≤ i.val → v0 i = decide (b ≤ i.val - k) := by
    intro i hi
    simp only [v0, KCompLayer.eval_bool_eq_decide, dkp23Depth3L0_rankInBlock]
    have hblk : (dkp23Depth3L0 k).block i = 1 := by
      simp only [dkp23Depth3L0]
      have h1 : 1 ≤ i.val / k := Nat.div_pos hi hk_pos
      have h2 : i.val / k < 2 :=
        Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using i.isLt : i.val < k * 2)
      omega
    have hbw : ((dkp23Depth3L0 k).blockWires ((dkp23Depth3L0 k).block i)).filter
        (fun j => v j = false) =
        Finset.univ.filter (fun j : Fin (2 * k) => k ≤ j.val ∧ v j = false) := by
      rw [hblk]
      ext j
      simp only [Finset.mem_filter, KCompLayer.mem_blockWires, dkp23Depth3L0, Finset.mem_univ,
        true_and]
      constructor
      · intro ⟨hdiv, hf⟩
        exact ⟨by
          by_contra hlt
          have : j.val / k = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_le hlt)
          omega, hf⟩
      · intro ⟨hj, hf⟩
        have h1 : 1 ≤ j.val / k := Nat.div_pos hj hk_pos
        have h2 : j.val / k < 2 :=
          Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using j.isLt : j.val < k * 2)
        exact ⟨by omega, hf⟩
    have hmod : i.val % k = i.val - k := by
      have hsub_lt : i.val - k < k := by omega
      rw [← Nat.mod_eq_of_lt hsub_lt]
      conv_lhs => rw [show i.val = (i.val - k) + k by omega]
      simp
    rw [hbw, hmod]
  let z0 := (((dkp23Depth3L1 k).blockWires 0).filter (fun j => v0 j = false)).card
  let z1 := (((dkp23Depth3L1 k).blockWires 1).filter (fun j => v0 j = false)).card
  have hz0_eq : z0 = (a + 1) / 2 + b / 2 := by
    let S := ((dkp23Depth3L1 k).blockWires 0).filter (fun j => v0 j = false)
    let S1 := S.filter (fun j : Fin (2 * k) => j.val < k)
    let S2 := S.filter (fun j : Fin (2 * k) => k ≤ j.val)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2
      omega
    have hunion : S1 ∪ S2 = S := by
      ext j
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hj : j.val < k
        · exact Or.inl ⟨h, hj⟩
        · exact Or.inr ⟨h, Nat.le_of_not_lt hj⟩
    have hS1 : S1.card = (a + 1) / 2 := by
      rw [← card_fin_mod2_eq_zero a]
      refine Finset.card_bij (fun j hj => ⟨j.val, by
          simp only [S1, S, Finset.mem_filter, KCompLayer.mem_blockWires] at hj
          have hvj := hj.1.2
          rw [hv0_lt j hj.2, decide_eq_false_iff_not, not_le] at hvj
          exact hvj⟩)
        (fun j hj => by
          simp only [S1, S, Finset.mem_filter, KCompLayer.mem_blockWires, dkp23Depth3L1,
            Finset.mem_univ, true_and] at hj ⊢
          simpa [hj.2] using hj.1.1)
        (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val a) h))
        (fun q hq => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          have hqk : q.val < k := lt_of_lt_of_le q.isLt ha_le
          refine ⟨⟨q.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [S1, S, Finset.mem_filter, KCompLayer.mem_blockWires, dkp23Depth3L1, hqk,
            ↓reduceIte, hv0_lt ⟨q.val, by omega⟩ hqk, decide_eq_false_iff_not, not_le]
          exact ⟨⟨hq, q.isLt⟩, trivial⟩)
    have hS2 : S2.card = b / 2 := by
      rw [← card_fin_mod2_eq_one b]
      refine Finset.card_bij (fun j hj => ⟨j.val - k, by
          simp only [S2, S, Finset.mem_filter, KCompLayer.mem_blockWires] at hj
          have hvj := hj.1.2
          rw [hv0_ge j hj.2, decide_eq_false_iff_not, not_le] at hvj
          exact hvj⟩)
        (fun j hj => by
          simp only [S2, S, Finset.mem_filter, KCompLayer.mem_blockWires, dkp23Depth3L1,
            Finset.mem_univ, true_and] at hj ⊢
          have hn : ¬ j.val < k := Nat.not_lt.mpr hj.2
          have hblk := hj.1.1
          simp only [hn, ↓reduceIte] at hblk
          omega)
        (fun j₁ hj₁ j₂ hj₂ h => by
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact Fin.ext (by omega))
        (fun q hq => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          have hqk : q.val < k := lt_of_lt_of_le q.isLt hb_le
          refine ⟨⟨k + q.val, by omega⟩, ?_, Fin.ext (by simp)⟩
          have hge : ¬ k + q.val < k := by omega
          simp only [S2, S, Finset.mem_filter, KCompLayer.mem_blockWires, dkp23Depth3L1, hge,
            ↓reduceIte, hv0_ge ⟨k + q.val, by omega⟩ (by simp), decide_eq_false_iff_not, not_le]
          exact ⟨⟨by simp [hq], by simp [q.isLt]⟩, by simp⟩)
    change S.card = _
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hS1, hS2]
  have hz1_eq : z1 = a / 2 + (b + 1) / 2 := by
    let S := ((dkp23Depth3L1 k).blockWires 1).filter (fun j => v0 j = false)
    let S1 := S.filter (fun j : Fin (2 * k) => j.val < k)
    let S2 := S.filter (fun j : Fin (2 * k) => k ≤ j.val)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2
      omega
    have hunion : S1 ∪ S2 = S := by
      ext j
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hj : j.val < k
        · exact Or.inl ⟨h, hj⟩
        · exact Or.inr ⟨h, Nat.le_of_not_lt hj⟩
    have hS1 : S1.card = a / 2 := by
      rw [← card_fin_mod2_eq_one a]
      refine Finset.card_bij (fun j hj => ⟨j.val, by
          simp only [S1, S, Finset.mem_filter, KCompLayer.mem_blockWires] at hj
          have hvj := hj.1.2
          rw [hv0_lt j hj.2, decide_eq_false_iff_not, not_le] at hvj
          exact hvj⟩)
        (fun j hj => by
          simp only [S1, S, Finset.mem_filter, KCompLayer.mem_blockWires, dkp23Depth3L1,
            Finset.mem_univ, true_and] at hj ⊢
          simpa [hj.2] using hj.1.1)
        (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val a) h))
        (fun q hq => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          have hqk : q.val < k := lt_of_lt_of_le q.isLt ha_le
          refine ⟨⟨q.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [S1, S, Finset.mem_filter, KCompLayer.mem_blockWires, dkp23Depth3L1, hqk,
            ↓reduceIte, hv0_lt ⟨q.val, by omega⟩ hqk, decide_eq_false_iff_not, not_le]
          exact ⟨⟨hq, q.isLt⟩, trivial⟩)
    have hS2 : S2.card = (b + 1) / 2 := by
      rw [← card_fin_mod2_eq_zero b]
      refine Finset.card_bij (fun j hj => ⟨j.val - k, by
          simp only [S2, S, Finset.mem_filter, KCompLayer.mem_blockWires] at hj
          have hvj := hj.1.2
          rw [hv0_ge j hj.2, decide_eq_false_iff_not, not_le] at hvj
          exact hvj⟩)
        (fun j hj => by
          simp only [S2, S, Finset.mem_filter, KCompLayer.mem_blockWires, dkp23Depth3L1,
            Finset.mem_univ, true_and] at hj ⊢
          have hn : ¬ j.val < k := Nat.not_lt.mpr hj.2
          have hblk := hj.1.1
          simp only [hn, ↓reduceIte] at hblk
          omega)
        (fun j₁ hj₁ j₂ hj₂ h => by
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact Fin.ext (by omega))
        (fun q hq => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          have hqk : q.val < k := lt_of_lt_of_le q.isLt hb_le
          refine ⟨⟨k + q.val, by omega⟩, ?_, Fin.ext (by simp)⟩
          have hge : ¬ k + q.val < k := by omega
          simp only [S2, S, Finset.mem_filter, KCompLayer.mem_blockWires, dkp23Depth3L1, hge,
            ↓reduceIte, hv0_ge ⟨k + q.val, by omega⟩ (by simp), decide_eq_false_iff_not, not_le]
          exact ⟨⟨by simp [hq], by simp [q.isLt]⟩, by simp⟩)
    change S.card = _
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hS1, hS2]
  have hz_diff : z0 ≤ z1 + 1 ∧ z1 ≤ z0 + 1 := by omega
  have hv1_eq : ∀ i : Fin (2 * k),
      v1 i = decide ((if (dkp23Depth3L1 k).block i = 0 then z0 else z1) ≤ i.val / 2) := by
    intro i
    simp only [v1, KCompLayer.eval_bool_eq_decide, dkp23Depth3L1_rankInBlock]
    by_cases hb : (dkp23Depth3L1 k).block i = 0
    · simp [hb, z0]
    · have hb1 : (dkp23Depth3L1 k).block i = 1 := by
        simp only [dkp23Depth3L1] at hb ⊢
        split_ifs at hb ⊢ <;> omega
      simp [hb1, z1]
  have hv2_eq : ∀ i : Fin (2 * k), v2 i = decide (z0 + z1 ≤ i.val) := by
    intro i
    simp only [v2, KCompLayer.eval_bool_eq_decide, dkp23Depth3L2_rankInBlock]
    set p := i.val / 2
    have hp_lt : p < k := by omega
    let w0 : Fin (2 * k) := ⟨2 * p, by omega⟩
    let w1 : Fin (2 * k) := ⟨2 * p + 1, by omega⟩
    have hbw : (dkp23Depth3L2 k).blockWires ((dkp23Depth3L2 k).block i) = {w0, w1} := by
      ext j
      simp only [KCompLayer.mem_blockWires, dkp23Depth3L2, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hdiv
        have hpeq : j.val / 2 = p := hdiv
        rcases Nat.mod_two_eq_zero_or_one j.val with hm | hm
        · left; exact Fin.ext (by dsimp only [w0]; omega)
        · right; exact Fin.ext (by dsimp only [w1]; omega)
      · rintro (rfl | rfl)
        · dsimp only [w0]; omega
        · dsimp only [w1]; omega
    have hw_ne : w0 ≠ w1 := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [w0, w1] at hv
      omega
    have hps := dkp23Depth3L1_pair_sum k p hp_lt
    have hpair_cnt : (({w0, w1} : Finset (Fin (2 * k))).filter (fun j => v1 j = false)).card =
        (if p < z0 then 1 else 0) + (if p < z1 then 1 else 0) := by
      have hw0_div : w0.val / 2 = p := by dsimp only [w0]; simp
      have hw1_div : w1.val / 2 = p := by dsimp only [w1]; omega
      rcases hps.2.1 with h0a | h0a
      · change (dkp23Depth3L1 k).block w0 = 0 at h0a
        have h1b : (dkp23Depth3L1 k).block w1 = 1 := by
          have := hps.1
          change (dkp23Depth3L1 k).block w0 + (dkp23Depth3L1 k).block w1 = 1 at this
          omega
        have hv0w : v1 w0 = decide (z0 ≤ p) := by simpa [h0a, hw0_div] using hv1_eq w0
        have hv1w : v1 w1 = decide (z1 ≤ p) := by simpa [h1b, hw1_div] using hv1_eq w1
        by_cases hz0p : p < z0 <;> by_cases hz1p : p < z1
        · have hf0 : v1 w0 = false := by simp [hv0w, hz0p]
          have hf1 : v1 w1 = false := by simp [hv1w, hz1p]
          have hflt : ({w0, w1} : Finset (Fin (2 * k))).filter (fun j => v1 j = false) = {w0, w1} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor; exact And.left; rintro (rfl | rfl); exact ⟨Or.inl rfl, hf0⟩; exact ⟨Or.inr rfl, hf1⟩
          rw [hflt, Finset.card_pair hw_ne]
          simp [hz0p, hz1p]
        · have hf0 : v1 w0 = false := by simp [hv0w, hz0p]
          have hf1 : v1 w1 = true := by simp [hv1w, Nat.le_of_not_lt hz1p]
          have hflt : ({w0, w1} : Finset (Fin (2 * k))).filter (fun j => v1 j = false) = {w0} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hj⟩; rfl; rw [hf1] at hj; cases hj
            · rintro rfl; exact ⟨Or.inl rfl, hf0⟩
          rw [hflt, Finset.card_singleton]
          simp [hz0p, hz1p]
        · have hf0 : v1 w0 = true := by simp [hv0w, Nat.le_of_not_lt hz0p]
          have hf1 : v1 w1 = false := by simp [hv1w, hz1p]
          have hflt : ({w0, w1} : Finset (Fin (2 * k))).filter (fun j => v1 j = false) = {w1} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hj⟩; rw [hf0] at hj; cases hj; rfl
            · rintro rfl; exact ⟨Or.inr rfl, hf1⟩
          rw [hflt, Finset.card_singleton]
          simp [hz0p, hz1p]
        · have hf0 : v1 w0 = true := by simp [hv0w, Nat.le_of_not_lt hz0p]
          have hf1 : v1 w1 = true := by simp [hv1w, Nat.le_of_not_lt hz1p]
          have hflt : ({w0, w1} : Finset (Fin (2 * k))).filter (fun j => v1 j = false) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and]
            rintro (rfl | rfl) h <;> simp_all
          rw [hflt, Finset.card_empty]
          simp [hz0p, hz1p]
      · change (dkp23Depth3L1 k).block w0 = 1 at h0a
        have h1b : (dkp23Depth3L1 k).block w1 = 0 := by
          have := hps.1
          change (dkp23Depth3L1 k).block w0 + (dkp23Depth3L1 k).block w1 = 1 at this
          omega
        have hv0w : v1 w0 = decide (z1 ≤ p) := by simpa [h0a, hw0_div] using hv1_eq w0
        have hv1w : v1 w1 = decide (z0 ≤ p) := by simpa [h1b, hw1_div] using hv1_eq w1
        by_cases hz0p : p < z0 <;> by_cases hz1p : p < z1
        · have hf0 : v1 w0 = false := by simp [hv0w, hz1p]
          have hf1 : v1 w1 = false := by simp [hv1w, hz0p]
          have hflt : ({w0, w1} : Finset (Fin (2 * k))).filter (fun j => v1 j = false) = {w0, w1} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor; exact And.left; rintro (rfl | rfl); exact ⟨Or.inl rfl, hf0⟩; exact ⟨Or.inr rfl, hf1⟩
          rw [hflt, Finset.card_pair hw_ne]
          simp [hz0p, hz1p]
        · have hf0 : v1 w0 = true := by simp [hv0w, Nat.le_of_not_lt hz1p]
          have hf1 : v1 w1 = false := by simp [hv1w, hz0p]
          have hflt : ({w0, w1} : Finset (Fin (2 * k))).filter (fun j => v1 j = false) = {w1} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hj⟩; rw [hf0] at hj; cases hj; rfl
            · rintro rfl; exact ⟨Or.inr rfl, hf1⟩
          rw [hflt, Finset.card_singleton]
          simp [hz0p, hz1p]
        · have hf0 : v1 w0 = false := by simp [hv0w, hz1p]
          have hf1 : v1 w1 = true := by simp [hv1w, Nat.le_of_not_lt hz0p]
          have hflt : ({w0, w1} : Finset (Fin (2 * k))).filter (fun j => v1 j = false) = {w0} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hj⟩; rfl; rw [hf1] at hj; cases hj
            · rintro rfl; exact ⟨Or.inl rfl, hf0⟩
          rw [hflt, Finset.card_singleton]
          simp [hz0p, hz1p]
        · have hf0 : v1 w0 = true := by simp [hv0w, Nat.le_of_not_lt hz1p]
          have hf1 : v1 w1 = true := by simp [hv1w, Nat.le_of_not_lt hz0p]
          have hflt : ({w0, w1} : Finset (Fin (2 * k))).filter (fun j => v1 j = false) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and]
            rintro (rfl | rfl) h <;> simp_all
          rw [hflt, Finset.card_empty]
          simp [hz0p, hz1p]
    rw [hbw, hpair_cnt]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hi_div : 2 * p + i.val % 2 = i.val := Nat.div_add_mod i.val 2
    have hi_mod : i.val % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases hp0 : p < z0 <;> by_cases hp1 : p < z1 <;> simp [hp0, hp1] <;> omega
  intro i₁ i₂ hle
  change v2 i₁ ≤ v2 i₂
  rw [hv2_eq i₁, hv2_eq i₂]
  by_cases h1 : z0 + z1 ≤ i₁.val
  · have h2 : z0 + z1 ≤ i₂.val := le_trans h1 hle
    simp [h1, h2]
  · simp [h1]

/-- Depth-3 sorting network for arbitrary `n : ℕ` matching the exact arity `max ((n + 1) / 2) (min n 2)`.
For `n ≤ 1` the empty network sorts; for `n = 2` a single `2`-comparator sorts; and for
`n ≥ 3` we restrict `dkp23Depth3EvenNet ((n + 1) / 2)`. -/
def dkp23Depth3Net (n : ℕ) : KCompNet n :=
  if _h1 : n ≤ 1 then []
  else if _h2 : n = 2 then [⟨fun _ => 0⟩]
  else (dkp23Depth3EvenNet ((n + 1) / 2)).restrict n (by omega)

/-- **Depth-3 Upper Bound (`dkp23_depth3_upper_bound`, with `[DKP23-E2]` `n = 2` exception):**
for every `n : ℕ`, there exists a sorting network `N : KCompNet n` of depth at most `3` and arity
at most `max ((n + 1) / 2) (min n 2)` (`= ⌈n / 2⌉` for `n ≠ 2`, and `= 2` at `n = 2`). -/
theorem dkp23_depth3_upper_bound (n : ℕ) :
    ∃ N : KCompNet n, IsKSortingNet N ∧ N.depth ≤ 3 ∧
      N.arity ≤ max ((n + 1) / 2) (min n 2) := by
  have hsort : IsKSortingNet (dkp23Depth3Net n) := by
    rw [k_zero_one_principle]
    unfold dkp23Depth3Net
    split_ifs with h1 h2
    · intro v i₁ i₂ _
      exact le_of_eq (congrArg v (Fin.ext (by omega)))
    · subst h2
      intro v i₁ i₂ hle
      change KCompLayer.eval ⟨fun _ => 0⟩ v i₁ ≤ KCompLayer.eval ⟨fun _ => 0⟩ v i₂
      have hbw : (⟨fun _ => 0⟩ : KCompLayer 2).blockWires 0 = Finset.univ := by
        ext j; simp [KCompLayer.mem_blockWires]
      have hr0 : (⟨fun _ => 0⟩ : KCompLayer 2).rankInBlock 0 = 0 := by
        rw [KCompLayer.rankInBlock_eq_card]
        have hemp : ((⟨fun _ => 0⟩ : KCompLayer 2).blockWires 0).filter (fun j => j < 0) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          exact absurd (Finset.mem_filter.mp hj).2 (Nat.not_lt_zero j.val)
        rw [hemp, Finset.card_empty]
      have hr1 : (⟨fun _ => 0⟩ : KCompLayer 2).rankInBlock 1 = 1 := by
        rw [KCompLayer.rankInBlock_eq_card]
        have hsing : ((⟨fun _ => 0⟩ : KCompLayer 2).blockWires 0).filter (fun j => j < 1) = {0} := by
          ext j
          simp only [Finset.mem_filter, KCompLayer.mem_blockWires, Finset.mem_singleton]
          exact ⟨fun ⟨_, hj⟩ => Fin.ext (Nat.lt_one_iff.mp hj),
            by rintro rfl; exact ⟨trivial, by decide⟩⟩
        rw [hsing, Finset.card_singleton]
      rw [KCompLayer.eval_bool_eq_decide, KCompLayer.eval_bool_eq_decide]
      fin_cases i₁ <;> fin_cases i₂
      · exact le_rfl
      · simp only [hbw, Fin.mk_zero, Fin.mk_one, hr0, hr1]
        by_cases hc0 : (Finset.univ.filter (fun j : Fin 2 => v j = false)).card ≤ 0
        · have hc1 : (Finset.univ.filter (fun j : Fin 2 => v j = false)).card ≤ 1 := by omega
          simp [hc0, hc1]
        · simp [hc0]
      · exact absurd hle (by decide)
      · exact le_rfl
    · exact (k_zero_one_principle _).mp
        (IsKSortingNet.restrict (dkp23Depth3EvenNet_isKSortingNet ((n + 1) / 2)) (by omega))
  refine ⟨dkp23Depth3Net n, hsort, ?_, ?_⟩
  · unfold dkp23Depth3Net
    split_ifs
    · simp [KCompNet.depth]
    · simp [KCompNet.depth]
    · rw [KCompNet.depth_restrict, dkp23Depth3EvenNet_depth]
  · unfold dkp23Depth3Net
    split_ifs with h1 h2
    · simp only [KCompNet.arity, List.foldr_nil]
      omega
    · subst h2
      refine KCompNet.arity_le_of_layers (by omega) ?_
      intro L hL
      simp only [List.mem_singleton] at hL
      subst hL
      exact KCompLayer.arity_le_n _
    · have hk2 : 2 ≤ (n + 1) / 2 := by omega
      have hres := KCompNet.arity_restrict_le (dkp23Depth3EvenNet ((n + 1) / 2)) n (by omega)
      have hev := dkp23Depth3EvenNet_arity_le ((n + 1) / 2)
      omega

/-- **`[DKP23-E2]` Exact `n = 2` impossibility:** every `k`-sorting network on `2` wires has
arity `2` regardless of depth (`k = 1` cannot swap `(true, false)`). -/
theorem dkp23_n2_arity1_impossible {N : KCompNet 2} (hN : IsKSortingNet N) : 2 ≤ N.arity := by
  by_contra hlt
  have har1 : N.arity ≤ 1 := by omega
  have hid : ∀ (L : KCompLayer 2) (v : Fin 2 → Bool), L.arity ≤ 1 → L.eval v = v := by
    intro L v hL
    funext i
    rw [KCompLayer.eval_bool_eq_decide]
    have hsing : L.blockWires (L.block i) = {i} := by
      have hsz := L.blockSize_le_arity i
      have h1 : 1 ≤ L.blockSize (L.block i) :=
        Finset.card_pos.mpr ⟨i, (KCompLayer.mem_blockWires L (L.block i) i).mpr rfl⟩
      have hcard1 : (L.blockWires (L.block i)).card = 1 := by
        rw [← KCompLayer.blockSize]
        omega
      rcases Finset.card_eq_one.mp hcard1 with ⟨w, hw⟩
      have hi_mem : i ∈ L.blockWires (L.block i) := (KCompLayer.mem_blockWires _ _ _).mpr rfl
      rw [hw, Finset.mem_singleton] at hi_mem
      rw [hw, hi_mem]
    have hrk : L.rankInBlock i = 0 := by
      have := L.rankInBlock_lt_blockSize i
      have hsz : L.blockSize (L.block i) = 1 := by rw [KCompLayer.blockSize, hsing, Finset.card_singleton]
      omega
    rw [hsing, hrk]
    cases hv : v i <;> simp [hv]
  have hev_id : ∀ (M : KCompNet 2), M.arity ≤ 1 → ∀ v : Fin 2 → Bool, M.eval v = v := by
    intro M hM v
    induction M generalizing v with
    | nil => rfl
    | cons L rest ih =>
      have hL1 : L.arity ≤ 1 := le_trans (KCompNet.layer_arity_le List.mem_cons_self) hM
      have hrest1 : KCompNet.arity rest ≤ 1 :=
        KCompNet.arity_le_of_layers (by omega)
          (fun L' hL' => le_trans (KCompNet.layer_arity_le (List.mem_cons_of_mem L hL')) hM)
      rw [KCompNet.eval_cons, hid L v hL1]
      exact ih hrest1 v
  let v : Fin 2 → Bool := fun i => decide (i.val = 0)
  have hmono := (k_zero_one_principle N).mp hN v (show (⟨0, by decide⟩ : Fin 2) ≤ ⟨1, by decide⟩ by decide)
  rw [hev_id N har1 v] at hmono
  exact absurd hmono (by decide)

/-- Plain (unmodified) Batcher depth-`3` Layer 1 on `2 * k` wires pairs `A_even ∪ B_even`
and `A_odd ∪ B_odd`. -/
def plainBatcherDepth3Even (k : ℕ) : KCompNet (2 * k) :=
  [ ⟨fun i => i.val / k⟩,
    ⟨fun i => if i.val < k then i.val % 2 else (i.val - k) % 2⟩,
    ⟨fun i => i.val / 2⟩ ]

/-- At `n = 6` (`k = 3`), plain Batcher depth-3 requires arity `4 > 3 = ⌈6 / 2⌉`, witnessing
why `DKP '23`'s modified `A_even ∪ B_odd` pairing is needed for optimal arity `3`. -/
theorem plainBatcherDepth3Even_n6_arity_gt_three :
    (plainBatcherDepth3Even 3).arity = 4 ∧ 3 < (plainBatcherDepth3Even 3).arity := by
  decide

/-! ## Section 2: First Cubes Game (`CondA`, `CondB`, `Lemmas 9 & 10`) -/

/-- State of the First Cubes game: a list of stacks of colored cubes (`ℕ`), where the head of
each inner list is the top cube available to remove. -/
abbrev CubesState := List (List ℕ)

/-- Total number of cubes across all stacks in `st`. -/
def totalCubes (st : CubesState) : ℕ :=
  (st.map List.length).sum

/-- Set of distinct colors appearing at the top (`head?`) of nonempty stacks in `st`. -/
def topColors (st : CubesState) : Finset ℕ :=
  (st.filterMap List.head?).toFinset

/-- Total occurrences of color `c` across all stacks in `st`. -/
def colorCount (c : ℕ) (st : CubesState) : ℕ :=
  (st.map (List.count c)).sum

/-- Number of cubes in stack `s` whose color differs from `b`. -/
def nonColorInStack (b : ℕ) (s : List ℕ) : ℕ :=
  (s.filter (fun x => decide (x ≠ b))).length

/-- Sum of `f s` over all stack indices in `st` other than `idx`. -/
def sumEraseIdx (f : List ℕ → ℕ) (st : CubesState) (idx : ℕ) : ℕ :=
  ((st.take idx).map f).sum + ((st.drop (idx + 1)).map f).sum

/-- Number of cubes outside stack `idx` whose color differs from `b`. -/
def nonColorOutside (st : CubesState) (idx b : ℕ) : ℕ :=
  sumEraseIdx (nonColorInStack b) st idx

/-- Pop the top cube of stack `idx`, dropping that stack slot only if it had height `1`. -/
def popAt (st : CubesState) (idx : ℕ) : CubesState :=
  match st[idx]? with
  | none => st
  | some s =>
    match s with
    | [] => st
    | [_] => st.eraseIdx idx
    | _ :: t => st.set idx t

/-- Directed step removing the top cube of stack `idx`. -/
def CubeStepAt (idx : ℕ) (st st' : CubesState) : Prop :=
  ∃ hidx : idx < st.length, st[idx] ≠ [] ∧ st' = popAt st idx

/-- Existential step of the First Cubes game. -/
def CubeStep (st st' : CubesState) : Prop :=
  ∃ idx : ℕ, CubeStepAt idx st st'

/-- Replay a list of stack indices `picks` starting from `st`. -/
def replayCubes : CubesState → List ℕ → CubesState
  | st, [] => st
  | st, idx :: rest => replayCubes (popAt st idx) rest

/-- Nonempty normalized stacks with per-stack height and per-color multiplicity bounded by `m - 1`. -/
def ValidBounds (m : ℕ) (st : CubesState) : Prop :=
  (∀ s ∈ st, s ≠ [] ∧ s.length ≤ m - 1) ∧ (∀ c : ℕ, colorCount c st ≤ m - 1)

/-- For every tall stack (`m / 2 < s.length`) and every element `b = s[k]` within the top prefix
needed to reach `m / 2` (`1 ≤ k ≤ s.length - m / 2`), at least one cube `≠ b` lies outside `s`. -/
def NoTrappedTallStack (m : ℕ) (st : CubesState) : Prop :=
  ∀ (idx : ℕ) (hidx : idx < st.length), m / 2 < (st[idx]'hidx).length →
    ∀ k (hk : k < (st[idx]'hidx).length), 1 ≤ k → k ≤ (st[idx]'hidx).length - m / 2 →
      1 ≤ nonColorOutside st idx ((st[idx]'hidx)[k]'hk)

/-- Condition `(A)` for the First Cubes game: `ValidBounds m st`, and whenever `m / 2 + 1 < totalCubes st`,
there are at least `3` nonempty stacks and `NoTrappedTallStack m st` holds. -/
def CondA (m : ℕ) (st : CubesState) : Prop :=
  ValidBounds m st ∧ (m / 2 + 1 < totalCubes st → 3 ≤ st.length ∧ NoTrappedTallStack m st)

/-- Condition `(B)` for the First Cubes game: at least `2` distinct colors appear on stack tops. -/
def CondB (st : CubesState) : Prop :=
  2 ≤ (topColors st).card

-- Helper: every element of `l.set i v` either belonged to `l` or equals `v`.
private theorem mem_list_set {α : Type*} {l : List α} {i : ℕ} {v x : α}
    (hx : x ∈ l.set i v) : x ∈ l ∨ x = v := by
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨j, hj, rfl⟩
  by_cases hji : j = i
  · right; subst hji; exact List.getElem_set_self (by simpa using hj)
  · left
    have hj' : j < l.length := by simpa using hj
    have hget : (l.set i v)[j]'hj = l[j]'hj' := by simp [Ne.symm hji]
    rw [hget]
    exact List.getElem_mem hj'

-- Helper: indexing `l.set i v` at `j ≠ i` recovers `l[j]`.
private theorem getElem_set_ne {α : Type*} {l : List α} {i j : ℕ} {v : α}
    (hij : i ≠ j) {hj' : j < (l.set i v).length} :
    (l.set i v)[j]'hj' = l[j]'(by simpa using hj') := by
  simp [hij]

-- Helper: `l.count b = l.length` when every element of `l` equals `b`.
private theorem list_count_eq_len_of_all_eq {l : List ℕ} {b : ℕ}
    (h : ∀ x ∈ l, x = b) : l.count b = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.count_cons, List.length_cons]
    have ha : a = b := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    subst ha
    simp only [beq_self_eq_true, ↓reduceIte]
    omega

-- Helper: `s[1] = b` when `1 < s.length`, `s.tail ≠ []`, and `s.tail.head? = some b`.
private theorem getElem_one_of_tail_head {b : ℕ} {s : List ℕ} (h1 : 1 < s.length)
    (ht : s.tail ≠ []) (hh : s.tail.head? = some b) : s[1]'h1 = b := by
  cases s with
  | nil => simp at h1
  | cons x t =>
    cases t with
    | nil => simp at ht
    | cons y r =>
      simp only [List.tail_cons, List.head?_cons, Option.some.injEq] at hh
      simp [hh]

-- Helper: `((popAt st i)[u]'hu).length ≤ (st[v]'hv).length` for some `v < st.length`.
private theorem popAt_elem_len_le {st : CubesState} {i u : ℕ} (hi : i < st.length)
    (hu : u < (popAt st i).length) (hne : st[i]'hi ≠ []) :
    ∃ (v : ℕ) (hv : v < st.length), ((popAt st i)[u]'hu).length ≤ (st[v]'hv).length := by
  cases hsi : st[i]'hi with
  | nil => exact absurd hsi hne
  | cons a t =>
    cases t with
    | nil =>
      have hp : popAt st i = st.eraseIdx i := by
        simp [popAt, List.getElem?_eq_getElem hi, hsi]
      have hu_er : u < (st.eraseIdx i).length := by rw [← hp]; exact hu
      have heq_u : (popAt st i)[u]'hu = (st.eraseIdx i)[u]'hu_er := by simp [hp]
      have hget : (st.eraseIdx i)[u]'hu_er ∈ st.eraseIdx i := List.getElem_mem hu_er
      rcases List.mem_iff_getElem.mp (List.eraseIdx_subset hget) with ⟨v, hv, heq⟩
      exact ⟨v, hv, by rw [heq_u, heq]⟩
    | cons y t' =>
      have hp : popAt st i = st.set i (y :: t') := by
        simp [popAt, List.getElem?_eq_getElem hi, hsi]
      have hu_st : u < st.length := by rw [hp] at hu; simpa using hu
      refine ⟨u, hu_st, ?_⟩
      by_cases hui : u = i
      · subst hui
        have heq_s : (popAt st u)[u]'hu = y :: t' := by simp [hp]
        rw [heq_s, hsi]
        simp
      · have heq_s : (popAt st i)[u]'hu = st[u]'hu_st := by
          simp only [hp]
          exact getElem_set_ne (Ne.symm hui)
        rw [heq_s]

-- Helper: setting stack `i` preserves `sumEraseIdx f · i`.
private theorem sumEraseIdx_set_self (f : List ℕ → ℕ) (st : CubesState) (i : ℕ) (v : List ℕ) :
    sumEraseIdx f (st.set i v) i = sumEraseIdx f st i := by
  induction st generalizing i with
  | nil => simp [sumEraseIdx]
  | cons s rest ih =>
    cases i with
    | zero => simp [sumEraseIdx]
    | succ k =>
      simp only [List.set_cons_succ, sumEraseIdx, List.take_succ_cons, List.drop_succ_cons,
        List.map_cons, List.sum_cons]
      have := ih k
      simp only [sumEraseIdx] at this
      omega

-- Helper: for any `u ≠ j`, `f st[u] ≤ sumEraseIdx f st j`.
private theorem le_sumEraseIdx_of_ne (f : List ℕ → ℕ) {st : CubesState} {u j : ℕ}
    (hu : u < st.length) (hne : u ≠ j) :
    f (st[u]'hu) ≤ sumEraseIdx f st j := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hu_take : u < (st.take j).length := by simp only [List.length_take]; omega
    have hm : st[u]'hu ∈ st.take j := by
      rw [List.mem_iff_getElem]
      exact ⟨u, hu_take, by simp⟩
    have hle : f (st[u]'hu) ≤ ((st.take j).map f).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨st[u]'hu, hm, rfl⟩)
    simp only [sumEraseIdx]
    omega
  · have hu_drop : u - (j + 1) < (st.drop (j + 1)).length := by simp; omega
    have hget : (st.drop (j + 1))[u - (j + 1)]'hu_drop = st[u]'hu := by
      rw [List.getElem_drop]
      congr 1
      omega
    have hm : st[u]'hu ∈ st.drop (j + 1) := by
      rw [List.mem_iff_getElem]
      exact ⟨u - (j + 1), hu_drop, hget⟩
    have hle : f (st[u]'hu) ≤ ((st.drop (j + 1)).map f).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨st[u]'hu, hm, rfl⟩)
    simp only [sumEraseIdx]
    omega

-- Helper: two distinct indices `p ≠ q` in `xs` contribute at most `(xs.map f).sum`.
private theorem list_map_sum_pair_le {α : Type*} (xs : List α) (f : α → ℕ) {p q : ℕ}
    (hp : p < xs.length) (hq : q < xs.length) (hpq : p ≠ q) :
    f (xs[p]'hp) + f (xs[q]'hq) ≤ (xs.map f).sum := by
  induction xs generalizing p q with
  | nil => simp at hp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    cases p with
    | zero =>
      cases q with
      | zero => exact absurd rfl hpq
      | succ q' =>
        have hq' : q' < rest.length := by simp only [List.length_cons] at hq; omega
        have hle : f (rest[q']'hq') ≤ (rest.map f).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨rest[q']'hq', List.getElem_mem hq', rfl⟩)
        simpa using Nat.add_le_add_left hle (f x)
    | succ p' =>
      cases q with
      | zero =>
        have hp' : p' < rest.length := by simp only [List.length_cons] at hp; omega
        have hle : f (rest[p']'hp') ≤ (rest.map f).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨rest[p']'hp', List.getElem_mem hp', rfl⟩)
        have : f rest[p'] + f x ≤ f x + (List.map f rest).sum := by omega
        simpa using this
      | succ q' =>
        have hp' : p' < rest.length := by simp only [List.length_cons] at hp; omega
        have hq' : q' < rest.length := by simp only [List.length_cons] at hq; omega
        have hih := ih hp' hq' (by omega)
        simp only [List.getElem_cons_succ]
        omega

-- Helper: two distinct indices `u, v ≠ j` (`u ≠ v`) satisfy `f st[u] + f st[v] ≤ sumEraseIdx f st j`.
private theorem pair_le_sumEraseIdx (f : List ℕ → ℕ) {st : CubesState} {u v j : ℕ}
    (hu : u < st.length) (hv : v < st.length)
    (huj : u ≠ j) (hvj : v ≠ j) (huv : u ≠ v) :
    f (st[u]'hu) + f (st[v]'hv) ≤ sumEraseIdx f st j := by
  unfold sumEraseIdx
  rcases lt_or_gt_of_ne huj with hu_lt | hu_gt <;> rcases lt_or_gt_of_ne hvj with hv_lt | hv_gt
  · have hu' : u < (st.take j).length := by simp only [List.length_take]; omega
    have hv' : v < (st.take j).length := by simp only [List.length_take]; omega
    have hp := list_map_sum_pair_le (st.take j) f hu' hv' huv
    simp only [List.getElem_take] at hp
    omega
  · have hu_take : f (st[u]'hu) ≤ ((st.take j).map f).sum := by
      have hm : st[u]'hu ∈ st.take j :=
        List.mem_iff_getElem.mpr ⟨u, by simp only [List.length_take]; omega, by simp⟩
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, hm, rfl⟩)
    have hv_drop : f (st[v]'hv) ≤ ((st.drop (j + 1)).map f).sum := by
      have hm : st[v]'hv ∈ st.drop (j + 1) :=
        List.mem_iff_getElem.mpr ⟨v - (j + 1), by simp; omega,
          by rw [List.getElem_drop]; congr 1; omega⟩
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, hm, rfl⟩)
    omega
  · have hv_take : f (st[v]'hv) ≤ ((st.take j).map f).sum := by
      have hm : st[v]'hv ∈ st.take j :=
        List.mem_iff_getElem.mpr ⟨v, by simp only [List.length_take]; omega, by simp⟩
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, hm, rfl⟩)
    have hu_drop : f (st[u]'hu) ≤ ((st.drop (j + 1)).map f).sum := by
      have hm : st[u]'hu ∈ st.drop (j + 1) :=
        List.mem_iff_getElem.mpr ⟨u - (j + 1), by simp; omega,
          by rw [List.getElem_drop]; congr 1; omega⟩
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, hm, rfl⟩)
    omega
  · have hu' : u - (j + 1) < (st.drop (j + 1)).length := by simp; omega
    have hv' : v - (j + 1) < (st.drop (j + 1)).length := by simp; omega
    have hp := list_map_sum_pair_le (st.drop (j + 1)) f hu' hv' (by omega)
    have hgu : (st.drop (j + 1))[u - (j + 1)]'hu' = st[u]'hu := by
      rw [List.getElem_drop]; congr 1; omega
    have hgv : (st.drop (j + 1))[v - (j + 1)]'hv' = st[v]'hv := by
      rw [List.getElem_drop]; congr 1; omega
    rw [hgu, hgv] at hp
    omega

-- Helper: if `1 ≤ sumEraseIdx f st j`, some index `i ≠ j` has `1 ≤ f st[i]`.
private theorem exists_pos_of_one_le_sumEraseIdx (f : List ℕ → ℕ) {st : CubesState} {j : ℕ}
    (h1 : 1 ≤ sumEraseIdx f st j) :
    ∃ (i : ℕ) (hi : i < st.length), i ≠ j ∧ 1 ≤ f (st[i]'hi) := by
  have hex_mem : ∀ (l : List (List ℕ)), 1 ≤ (l.map f).sum → ∃ x ∈ l, 1 ≤ f x := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons] at hl
      by_cases ha : 1 ≤ f a
      · exact ⟨a, List.mem_cons_self, ha⟩
      · rcases ih (by omega) with ⟨x, hx, hfx⟩
        exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
  unfold sumEraseIdx at h1
  by_cases hlt : 1 ≤ ((st.take j).map f).sum
  · rcases hex_mem (st.take j) hlt with ⟨x, hx, hfx⟩
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hi_st : i < st.length := by simp only [List.length_take] at hi; omega
    have hij : i ≠ j := by simp only [List.length_take] at hi; omega
    exact ⟨i, hi_st, hij, by simpa using hfx⟩
  · rcases hex_mem (st.drop (j + 1)) (by omega) with ⟨x, hx, hfx⟩
    rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
    have hki : j + 1 + k < st.length := by simp only [List.length_drop] at hk; omega
    exact ⟨j + 1 + k, hki, by omega, by simpa [List.getElem_drop] using hfx⟩

-- Helper: `popAt st u` preserves every stack `i ≠ u` (possibly shifted down by `1`).
private theorem popAt_preserves_other {st : CubesState} {u i : ℕ} (hu : u < st.length)
    (hi : i < st.length) (hne : i ≠ u) (hu_ne : st[u]'hu ≠ []) :
    ∃ (i' : ℕ) (hi' : i' < (popAt st u).length), (popAt st u)[i']'hi' = st[i]'hi := by
  cases hsu : st[u]'hu with
  | nil => exact absurd hsu hu_ne
  | cons a t =>
    cases t with
    | nil =>
      have hp : popAt st u = st.eraseIdx u := by simp [popAt, List.getElem?_eq_getElem hu, hsu]
      rw [hp]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨i, by rw [List.length_eraseIdx_of_lt hu]; omega, ?_⟩
        exact List.getElem_eraseIdx_of_lt _ hlt
      · refine ⟨i - 1, by rw [List.length_eraseIdx_of_lt hu]; omega, ?_⟩
        rw [List.getElem_eraseIdx_of_ge _ (by omega)]
        congr 1; omega
    | cons y t' =>
      have hp : popAt st u = st.set u (y :: t') := by
        simp [popAt, List.getElem?_eq_getElem hu, hsu]
      rw [hp]
      exact ⟨i, by simp [hi], getElem_set_ne hne.symm⟩

-- Helper: `sumEraseIdx f st idx` complements `f (st[idx])`.
private theorem sum_eq_add_sumEraseIdx (f : List ℕ → ℕ) (st : CubesState)
    {idx : ℕ} (hidx : idx < st.length) :
    (st.map f).sum = f (st[idx]'hidx) + sumEraseIdx f st idx := by
  have hsplit : st = st.take idx ++ st[idx]'hidx :: st.drop (idx + 1) := by
    conv_lhs => rw [← List.take_append_drop idx st]
    congr 1
    exact List.cons_getElem_drop_succ.symm
  unfold sumEraseIdx
  conv_lhs => rw [hsplit]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

-- Helper: `List.count b s + nonColorInStack b s = s.length`.
private theorem count_add_nonColorInStack (b : ℕ) (s : List ℕ) :
    s.count b + nonColorInStack b s = s.length := by
  induction s with
  | nil => simp [nonColorInStack]
  | cons a t ih =>
    rw [nonColorInStack] at ih ⊢
    simp only [List.filter_cons, List.length_cons, List.count_cons]
    have hdec : decide (a ≠ b) = (if a = b then false else true) := by split_ifs <;> simp [*]
    by_cases h : a = b
    · subst h; simp only [hdec, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true]; omega
    · simp only [hdec, ↓reduceIte, h, beq_iff_eq, List.length_cons]; omega

-- Helper: `sumEraseIdx (List.count b) st idx + nonColorOutside st idx b = totalCubes st - st[idx].length`.
private theorem sumEraseIdx_count_add_nonColorOutside (st : CubesState) {idx : ℕ}
    (hidx : idx < st.length) (b : ℕ) :
    sumEraseIdx (List.count b) st idx + nonColorOutside st idx b =
      totalCubes st - (st[idx]'hidx).length := by
  have h1 := sum_eq_add_sumEraseIdx (List.count b) st hidx
  have h2 := sum_eq_add_sumEraseIdx (nonColorInStack b) st hidx
  have htot := sum_eq_add_sumEraseIdx List.length st hidx
  have hpart : ∀ l : CubesState, (l.map (List.count b)).sum + (l.map (nonColorInStack b)).sum =
      (l.map List.length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons s rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hs := count_add_nonColorInStack b s
      omega
  have hfull := hpart st
  have hs := count_add_nonColorInStack b (st[idx]'hidx)
  unfold nonColorOutside totalCubes
  omega

-- Helper: popping an element preserves `ValidBounds m`.
private theorem validBounds_popAt {m : ℕ} {st : CubesState} (hvb : ValidBounds m st)
    {idx : ℕ} (hidx : idx < st.length) : ValidBounds m (popAt st idx) := by
  have hs_mem : st[idx]'hidx ∈ st := List.getElem_mem hidx
  have hs_ne : st[idx]'hidx ≠ [] := (hvb.1 _ hs_mem).1
  cases hs : st[idx]'hidx with
  | nil => exact absurd hs hs_ne
  | cons a t =>
    cases t with
    | nil =>
      have hpop : popAt st idx = st.eraseIdx idx := by
        simp [popAt, List.getElem?_eq_getElem hidx, hs]
      rw [hpop]
      refine ⟨fun s hs' => hvb.1 s (List.eraseIdx_subset hs'), fun c => ?_⟩
      have hsub : colorCount c (st.eraseIdx idx) ≤ colorCount c st := by
        have h1 := sum_eq_add_sumEraseIdx (List.count c) st hidx
        have h2 : st.eraseIdx idx = st.take idx ++ st.drop (idx + 1) :=
          List.eraseIdx_eq_take_drop_succ st idx
        unfold colorCount at h1 ⊢
        change (st.map (List.count c)).sum = _ at h1
        rw [h2, List.map_append, List.sum_append]
        change sumEraseIdx (List.count c) st idx ≤ _
        omega
      exact le_trans hsub (hvb.2 c)
    | cons b t' =>
      have hpop : popAt st idx = st.set idx (b :: t') := by
        simp [popAt, List.getElem?_eq_getElem hidx, hs]
      rw [hpop]
      refine ⟨fun s hs' => ?_, fun c => ?_⟩
      · rcases mem_list_set hs' with hmem | rfl
        · exact hvb.1 s hmem
        · have hlen := (hvb.1 _ hs_mem).2
          rw [hs] at hlen
          exact ⟨List.cons_ne_nil _ _, by simp only [List.length_cons] at hlen ⊢; omega⟩
      · have h1 := sum_eq_add_sumEraseIdx (List.count c) st hidx
        have hidx' : idx < (st.set idx (b :: t')).length := by simp [hidx]
        have h2 := sum_eq_add_sumEraseIdx (List.count c) (st.set idx (b :: t')) hidx'
        have hsum_er := sumEraseIdx_set_self (List.count c) st idx (b :: t')
        have hcnt_le : ((st.set idx (b :: t'))[idx]'hidx').count c ≤ (st[idx]'hidx).count c := by
          rw [List.getElem_set_self]
          conv_rhs => rw [hs, List.count_cons]
          omega
        have hcc : colorCount c st ≤ m - 1 := hvb.2 c
        unfold colorCount at hcc ⊢
        omega

-- Helper: `totalCubes (popAt st idx) = totalCubes st - 1` when `idx < st.length` and `st[idx] ≠ []`.
private theorem totalCubes_popAt {st : CubesState} {idx : ℕ} (hidx : idx < st.length)
    (hne : st[idx]'hidx ≠ []) : totalCubes (popAt st idx) = totalCubes st - 1 := by
  have h1 := sum_eq_add_sumEraseIdx List.length st hidx
  cases hs : st[idx]'hidx with
  | nil => exact absurd hs hne
  | cons a t =>
    cases t with
    | nil =>
      have hpop : popAt st idx = st.eraseIdx idx := by
        simp [popAt, List.getElem?_eq_getElem hidx, hs]
      rw [hpop]
      have h2 : st.eraseIdx idx = st.take idx ++ st.drop (idx + 1) :=
        List.eraseIdx_eq_take_drop_succ st idx
      unfold totalCubes at h1 ⊢
      rw [h2, List.map_append, List.sum_append]
      change sumEraseIdx List.length st idx = _
      rw [hs] at h1
      simp only [List.length_singleton] at h1
      omega
    | cons b t' =>
      have hpop : popAt st idx = st.set idx (b :: t') := by
        simp [popAt, List.getElem?_eq_getElem hidx, hs]
      rw [hpop]
      have hidx' : idx < (st.set idx (b :: t')).length := by simp [hidx]
      have h2 := sum_eq_add_sumEraseIdx List.length (st.set idx (b :: t')) hidx'
      have hsum_er := sumEraseIdx_set_self List.length st idx (b :: t')
      rw [hsum_er, List.getElem_set_self] at h2
      rw [hs] at h1
      simp only [List.length_cons] at h1 h2
      unfold totalCubes
      omega

-- Helper: `3 ≤ st.length` when `ValidBounds m st` and `2 * (m - 1) < totalCubes st`.
private theorem three_le_length_of_total_gt {m : ℕ} {st : CubesState} (hvb : ValidBounds m st)
    (htot : 2 * (m - 1) < totalCubes st) : 3 ≤ st.length := by
  have hle : totalCubes st ≤ st.length * (m - 1) := by
    unfold totalCubes
    have hmap : ∀ (l : CubesState), (∀ s ∈ l, s ≠ [] ∧ s.length ≤ m - 1) →
        (l.map List.length).sum ≤ l.length * (m - 1) := by
      intro l hm
      induction l with
      | nil => simp
      | cons s rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hs := (hm s List.mem_cons_self).2
        have hih := ih (fun u hu => hm u (List.mem_cons_of_mem s hu))
        have hmul : (rest.length + 1) * (m - 1) = rest.length * (m - 1) + (m - 1) :=
          Nat.succ_mul rest.length (m - 1)
        omega
    exact hmap st hvb.1
  by_contra hlt
  have h2 : st.length ≤ 2 := by omega
  have hmul : st.length * (m - 1) ≤ 2 * (m - 1) := Nat.mul_le_mul_right _ h2
  omega

-- Helper: depth of leading `c₀` elements in stack `s`.
private def leadingCount (c₀ : ℕ) (s : List ℕ) : ℕ :=
  (s.takeWhile (fun x => decide (x = c₀))).length

private theorem leadingCount_le_length (c₀ : ℕ) (s : List ℕ) : leadingCount c₀ s ≤ s.length :=
  (List.takeWhile_prefix _).sublist.length_le

private theorem leadingCount_le_count (c₀ : ℕ) (s : List ℕ) : leadingCount c₀ s ≤ s.count c₀ := by
  induction s with
  | nil => simp [leadingCount]
  | cons a t ih =>
    simp only [leadingCount, List.takeWhile_cons, List.count_cons]
    by_cases h : a = c₀
    · subst h; simp only [decide_true, ↓reduceIte, List.length_cons, beq_self_eq_true]
      simp only [leadingCount] at ih
      omega
    · simp [h]

private theorem getElem_leadingCount_ne {c₀ : ℕ} {s : List ℕ} (hlt : leadingCount c₀ s < s.length) :
    s[leadingCount c₀ s]'hlt ≠ c₀ := by
  induction s with
  | nil => simp at hlt
  | cons a t ih =>
    by_cases h : a = c₀
    · subst h
      have hlc : leadingCount a (a :: t) = leadingCount a t + 1 := by
        simp [leadingCount]
      have ht : leadingCount a t < t.length := by
        rw [hlc] at hlt
        simp only [List.length_cons] at hlt
        omega
      have := ih ht
      simpa [hlc] using this
    · have hlc : leadingCount c₀ (a :: t) = 0 := by
        simp [leadingCount, h]
      simpa [hlc] using h

-- Helper: popping `d` elements when `d < st[idx].length` preserves `st.length`, replaces `st[idx]`
-- with `st[idx].drop d`, and leaves all other stacks unchanged.
private theorem replayCubes_replicate_popAt {st : CubesState} {idx d : ℕ}
    (hidx : idx < st.length) (hd : d < (st[idx]'hidx).length) :
    replayCubes st (List.replicate d idx) = st.set idx ((st[idx]'hidx).drop d) := by
  induction d generalizing st with
  | zero => simp [replayCubes]
  | succ d ih =>
    simp only [List.replicate_succ, replayCubes]
    have hs_len : 2 ≤ (st[idx]'hidx).length := by omega
    cases hs : st[idx]'hidx with
    | nil => rw [hs] at hs_len; simp at hs_len
    | cons a t =>
      cases t with
      | nil => rw [hs] at hs_len; simp at hs_len
      | cons b t' =>
        have hpop : popAt st idx = st.set idx (b :: t') := by
          simp [popAt, List.getElem?_eq_getElem hidx, hs]
        have hidx' : idx < (st.set idx (b :: t')).length := by simp [hidx]
        have hd' : d < ((st.set idx (b :: t'))[idx]'hidx').length := by
          rw [List.getElem_set_self]
          rw [hs] at hd
          simp only [List.length_cons] at hd ⊢
          omega
        rw [hpop, ih hidx' hd']
        rw [List.set_set]
        congr 1
        rw [List.getElem_set_self, List.drop_succ_cons]

-- Helper: `mem_topColors_iff` for any `st : CubesState` of nonempty lists.
private theorem mem_topColors_iff {st : CubesState} (_hne : ∀ s ∈ st, s ≠ []) (c : ℕ) :
    c ∈ topColors st ↔ ∃ (j : ℕ) (hj : j < st.length), (st[j]'hj).head? = some c := by
  simp only [topColors, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, hhead⟩
    rcases List.mem_iff_getElem.mp hs with ⟨j, hj, rfl⟩
    exact ⟨j, hj, hhead⟩
  · rintro ⟨j, hj, hhead⟩
    exact ⟨st[j]'hj, List.mem_iff_getElem.mpr ⟨j, hj, rfl⟩, hhead⟩

-- Helper: any two stacks with distinct heads witness `2 ≤ (topColors st).card`.
private theorem condB_of_two_tops {st : CubesState} {i₁ i₂ : ℕ}
    (h1 : i₁ < st.length) (h2 : i₂ < st.length)
    {c₁ c₂ : ℕ} (hc1 : (st[i₁]'h1).head? = some c₁) (hc2 : (st[i₂]'h2).head? = some c₂)
    (hne_c : c₁ ≠ c₂) (hne : ∀ s ∈ st, s ≠ []) : CondB st := by
  have hm1 : c₁ ∈ topColors st := (mem_topColors_iff hne c₁).mpr ⟨i₁, h1, hc1⟩
  have hm2 : c₂ ∈ topColors st := (mem_topColors_iff hne c₂).mpr ⟨i₂, h2, hc2⟩
  have hsub : ({c₁, c₂} : Finset ℕ) ⊆ topColors st := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hm1
    · rw [Finset.mem_singleton.mp hc]; exact hm2
  have hcard : ({c₁, c₂} : Finset ℕ).card = 2 := Finset.card_pair hne_c
  unfold CondB
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- **Lemma 9 (`dkp23_lemma9_cubes_prep`, with `3 ≤ n → 2 ≤ m`):**
from any initial valid `CubesState` with `2 * m - 1 ≤ totalCubes st₀` (`2 ≤ m`), at most
`m / 2 - 1` preparatory top removals produce a trace ending at a state `st` satisfying
`CondA m st`, `CondB st`, and `2 * m - m / 2 ≤ totalCubes st`. -/
theorem dkp23_lemma9_cubes_prep {m : ℕ} (hm : 2 ≤ m) {st₀ : CubesState}
    (hvb : ValidBounds m st₀) (htot : 2 * m - 1 ≤ totalCubes st₀) :
    ∃ picks : List ℕ,
      picks.length ≤ m / 2 - 1 ∧
      (∀ (t : ℕ) (ht : t < picks.length),
        CubeStepAt (picks[t]'ht)
          (replayCubes st₀ (picks.take t))
          (replayCubes st₀ (picks.take (t + 1)))) ∧
      CondA m (replayCubes st₀ picks) ∧
      CondB (replayCubes st₀ picks) ∧
      2 * m - m / 2 ≤ totalCubes (replayCubes st₀ picks) := by
  have hlen3 : 3 ≤ st₀.length := three_le_length_of_total_gt hvb (by omega)
  by_cases hB : CondB st₀
  · refine ⟨[], by simp, fun _ h => absurd h (Nat.not_lt_zero _), ⟨hvb, fun _ => ⟨hlen3, ?_⟩⟩,
        hB, by simp only [replayCubes]; omega⟩
    simp only [replayCubes]
    intro idx hidx _ k hk _ _
    have hsum := sumEraseIdx_count_add_nonColorOutside st₀ hidx ((st₀[idx]'hidx)[k]'hk)
    have h1 := sum_eq_add_sumEraseIdx (List.count ((st₀[idx]'hidx)[k]'hk)) st₀ hidx
    change colorCount ((st₀[idx]'hidx)[k]'hk) st₀ =
      (st₀[idx]'hidx).count ((st₀[idx]'hidx)[k]'hk) +
      sumEraseIdx (List.count ((st₀[idx]'hidx)[k]'hk)) st₀ idx at h1
    have hcnt_pos : 1 ≤ (st₀[idx]'hidx).count ((st₀[idx]'hidx)[k]'hk) :=
      List.count_pos_iff.mpr (List.getElem_mem hk)
    have hcc : colorCount ((st₀[idx]'hidx)[k]'hk) st₀ ≤ m - 1 := hvb.2 _
    have hlen_le : (st₀[idx]'hidx).length ≤ m - 1 := (hvb.1 _ (List.getElem_mem hidx)).2
    omega
  · -- All stacks have the same head color `c₀`.
    have hst0_ne : st₀ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h0_ne : st₀[0] ≠ [] := (hvb.1 _ (List.getElem_mem (by omega))).1
    cases hhd0 : (st₀[0]'(by omega)).head? with
    | none =>
      have : st₀[0]'(by omega) = [] := List.head?_eq_none_iff.mp hhd0
      exact absurd this h0_ne
    | some c₀ =>
      have hall_head : ∀ (j : ℕ) (hj : j < st₀.length), (st₀[j]'hj).head? = some c₀ := by
        intro j hj
        have hsj_ne : st₀[j]'hj ≠ [] := (hvb.1 _ (List.getElem_mem hj)).1
        cases hhdj : (st₀[j]'hj).head? with
        | none => exact absurd (List.head?_eq_none_iff.mp hhdj) hsj_ne
        | some cj =>
          by_contra hne_c
          have hcne : c₀ ≠ cj := fun heq => hne_c (congrArg some heq.symm)
          exact hB (condB_of_two_tops (by omega) hj hhd0 hhdj hcne (fun s hs => (hvb.1 s hs).1))
      -- Find a stack `idx₀` with a non-`c₀` cube at minimal depth `d ≤ m / 2 - 1`.
      have hex_idx : ∃ (idx₀ : ℕ) (hidx₀ : idx₀ < st₀.length),
          leadingCount c₀ (st₀[idx₀]'hidx₀) < (st₀[idx₀]'hidx₀).length ∧
          leadingCount c₀ (st₀[idx₀]'hidx₀) ≤ m / 2 - 1 := by
        by_contra hnone
        push Not at hnone
        have hall_lc : ∀ s ∈ st₀, leadingCount c₀ s = s.length ∨ m / 2 ≤ leadingCount c₀ s := by
          intro s hs
          rcases List.mem_iff_getElem.mp hs with ⟨j, hj, rfl⟩
          by_cases hlt : leadingCount c₀ (st₀[j]'hj) < (st₀[j]'hj).length
          · exact Or.inr (by have := hnone j hj hlt; omega)
          · exact Or.inl (le_antisymm (leadingCount_le_length _ _) (Nat.le_of_not_lt hlt))
        have hc_sum : ∀ l : CubesState,
            (∀ s ∈ l, s ≠ [] ∧ s.length ≤ m - 1) →
            (∀ s ∈ l, leadingCount c₀ s = s.length ∨ m / 2 ≤ leadingCount c₀ s) →
            (m / 2) * (l.filter (fun s => decide (leadingCount c₀ s < s.length))).length +
              ((l.filter (fun s => decide (leadingCount c₀ s = s.length))).map List.length).sum ≤
              (l.map (List.count c₀)).sum ∧
            (l.map List.length).sum ≤
              (m - 1) * (l.filter (fun s => decide (leadingCount c₀ s < s.length))).length +
              ((l.filter (fun s => decide (leadingCount c₀ s = s.length))).map List.length).sum := by
          intro l hl1 hl2
          induction l with
          | nil => simp
          | cons s rest ih =>
            have ih' := ih (fun u hu => hl1 u (List.mem_cons_of_mem _ hu))
              (fun u hu => hl2 u (List.mem_cons_of_mem _ hu))
            have hs1 := hl1 s List.mem_cons_self
            have hs2 := hl2 s List.mem_cons_self
            have hle_cnt := leadingCount_le_count c₀ s
            have hle_len := leadingCount_le_length c₀ s
            by_cases hlt : leadingCount c₀ s < s.length
            · have hnot_eq : ¬ leadingCount c₀ s = s.length := Nat.ne_of_lt hlt
              have hm_le : m / 2 ≤ leadingCount c₀ s := by
                rcases hs2 with heq | hge
                · exact absurd heq hnot_eq
                · exact hge
              simp only [List.filter_cons, decide_eq_true hlt, ↓reduceIte, List.length_cons,
                decide_eq_false hnot_eq, Bool.false_eq_true, List.map_cons, List.sum_cons,
                Nat.mul_succ]
              omega
            · have heq : leadingCount c₀ s = s.length := le_antisymm hle_len (Nat.le_of_not_lt hlt)
              simp only [List.filter_cons, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true heq, List.map_cons, List.sum_cons]
              omega
        rcases hc_sum st₀ hvb.1 hall_lc with ⟨hlow, hupp⟩
        set kMixed := (st₀.filter (fun s => decide (leadingCount c₀ s < s.length))).length
        set pureSum :=
          ((st₀.filter (fun s => decide (leadingCount c₀ s = s.length))).map List.length).sum
        have hcc : (st₀.map (List.count c₀)).sum ≤ m - 1 := hvb.2 c₀
        change totalCubes st₀ ≤ (m - 1) * kMixed + pureSum at hupp
        rcases Nat.lt_trichotomy kMixed 2 with hk2 | hk2 | hk2
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk2) with hk0 | hk1
          · have hk0' : kMixed = 0 := by omega
            rw [hk0'] at hlow hupp
            omega
          · rw [hk1] at hlow hupp
            omega
        · rw [hk2] at hlow hupp
          have h2m : m - 1 ≤ 2 * (m / 2) := by omega
          have hpure0 : pureSum = 0 := by nlinarith
          have hfilt_empty : st₀.filter (fun s => decide (leadingCount c₀ s = s.length)) = [] := by
            by_contra hne_f
            rcases List.exists_mem_of_ne_nil _ hne_f with ⟨s, hs⟩
            rw [List.mem_filter] at hs
            have hs_ne := (hvb.1 s hs.1).1
            have hmem_len : s.length ∈ (st₀.filter (fun s =>
                decide (leadingCount c₀ s = s.length))).map List.length :=
              List.mem_map.mpr ⟨s, List.mem_filter.mpr hs, rfl⟩
            have hle_sum : s.length ≤ pureSum := List.le_sum_of_mem hmem_len
            have hs_pos : 0 < s.length := List.length_pos_of_ne_nil hs_ne
            omega
          have hall_lt : ∀ s ∈ st₀, leadingCount c₀ s < s.length := by
            intro s hs
            by_contra hle
            have heq : leadingCount c₀ s = s.length :=
              le_antisymm (leadingCount_le_length _ _) (Nat.le_of_not_lt hle)
            have hmem : s ∈ st₀.filter (fun s => decide (leadingCount c₀ s = s.length)) :=
              List.mem_filter.mpr ⟨hs, by simp [heq]⟩
            rw [hfilt_empty] at hmem
            cases hmem
          have hfilt_all : st₀.filter (fun s => decide (leadingCount c₀ s < s.length)) = st₀ :=
            List.filter_eq_self.mpr fun s hs => decide_eq_true (hall_lt s hs)
          have hlen2 : st₀.length = 2 := by simpa [kMixed, hfilt_all] using hk2
          omega
        · have hge3 : 3 ≤ kMixed := hk2
          have hmul : (m / 2) * 3 ≤ (m / 2) * kMixed := Nat.mul_le_mul_left _ hge3
          have h2m : m - 1 ≤ 2 * (m / 2) := by omega
          have : 1 ≤ m / 2 := by omega
          nlinarith
      rcases hex_idx with ⟨idx₀, hidx₀, hlc_lt, hlc_le⟩
      set d := leadingCount c₀ (st₀[idx₀]'hidx₀)
      have hd_pos : 1 ≤ d := by
        have hhd := hall_head idx₀ hidx₀
        cases hs : st₀[idx₀]'hidx₀ with
        | nil => rw [hs] at hhd; cases hhd
        | cons a t =>
          rw [hs] at hhd
          simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          simp only [d, hs, leadingCount, List.takeWhile_cons, decide_true, ↓reduceIte,
            List.length_cons]
          omega
      refine ⟨List.replicate d idx₀, by simpa using hlc_le, ?_, ?_, ?_, ?_⟩
      · intro t ht
        simp only [List.length_replicate] at ht
        rw [List.getElem_replicate]
        simp only [List.take_replicate, Nat.min_eq_left (by omega : t ≤ d),
          Nat.min_eq_left (by omega : t + 1 ≤ d)]
        rw [replayCubes_replicate_popAt hidx₀ (by omega)]
        have hidx_t : idx₀ < (st₀.set idx₀ ((st₀[idx₀]'hidx₀).drop t)).length := by simp [hidx₀]
        refine ⟨hidx_t, ?_, ?_⟩
        · rw [List.getElem_set_self]
          exact List.ne_nil_of_length_pos (by simp; omega)
        · rw [replayCubes_replicate_popAt hidx₀ (by omega)]
          have h2len : 2 ≤ ((st₀.set idx₀ ((st₀[idx₀]'hidx₀).drop t))[idx₀]'hidx_t).length := by
            rw [List.getElem_set_self]; simp; omega
          cases hs_drop : ((st₀.set idx₀ ((st₀[idx₀]'hidx₀).drop t))[idx₀]'hidx_t) with
          | nil => rw [hs_drop] at h2len; simp at h2len
          | cons a rest =>
            cases rest with
            | nil => rw [hs_drop] at h2len; simp at h2len
            | cons b rest' =>
              simp only [popAt, List.getElem?_eq_getElem hidx_t, hs_drop, List.set_set]
              congr 1
              have heq_dr := congrArg List.tail hs_drop
              rw [List.getElem_set_self] at heq_dr
              simp only [List.tail_cons] at heq_dr
              have htail_drop : ∀ l : List ℕ, l.tail = l.drop 1 := fun l => by cases l <;> rfl
              rw [← heq_dr, htail_drop, List.drop_drop]
      · rw [replayCubes_replicate_popAt hidx₀ hlc_lt]
        set st1 := st₀.set idx₀ ((st₀[idx₀]'hidx₀).drop d)
        have hst1_len : st1.length = st₀.length := List.length_set
        have hst1_vb : ValidBounds m st1 := by
          have : ∀ k : ℕ, k ≤ d → ValidBounds m (replayCubes st₀ (List.replicate k idx₀)) := by
            intro k hk
            induction k with
            | zero => simpa [replayCubes] using hvb
            | succ k ih =>
              have hr := replayCubes_replicate_popAt hidx₀ (by omega : k < (st₀[idx₀]'hidx₀).length)
              have hr1 : replayCubes st₀ (List.replicate (k + 1) idx₀) =
                  popAt (replayCubes st₀ (List.replicate k idx₀)) idx₀ := by
                have hc : ∀ (x : ℕ) (s : CubesState) (l : List ℕ),
                    replayCubes s (l ++ [x]) = popAt (replayCubes s l) x := by
                  intro x s l
                  induction l generalizing s with
                  | nil => rfl
                  | cons y rest ihl => exact ihl (popAt s y)
                rw [show List.replicate (k + 1) idx₀ = List.replicate k idx₀ ++ [idx₀] from
                  List.replicate_succ', hc]
              rw [hr1]
              exact validBounds_popAt (ih (by omega)) (by rw [hr]; simp [hidx₀])
          simpa [replayCubes_replicate_popAt hidx₀ hlc_lt] using this d le_rfl
        refine ⟨hst1_vb, fun _ => ⟨by omega, ?_⟩⟩
        intro idx hidx htall k hk hk1 _
        by_cases heq_idx : idx = idx₀
        · subst heq_idx
          have hsum := sumEraseIdx_count_add_nonColorOutside st1 hidx ((st1[idx]'hidx)[k]'hk)
          have h1 := sum_eq_add_sumEraseIdx (List.count ((st1[idx]'hidx)[k]'hk)) st1 hidx
          change colorCount ((st1[idx]'hidx)[k]'hk) st1 =
            (st1[idx]'hidx).count ((st1[idx]'hidx)[k]'hk) +
            sumEraseIdx (List.count ((st1[idx]'hidx)[k]'hk)) st1 idx at h1
          have hcnt_pos : 1 ≤ (st1[idx]'hidx).count ((st1[idx]'hidx)[k]'hk) :=
            List.count_pos_iff.mpr (List.getElem_mem hk)
          have hcc : colorCount ((st1[idx]'hidx)[k]'hk) st1 ≤ m - 1 := hst1_vb.2 _
          have htot1 := sum_eq_add_sumEraseIdx List.length st1 hidx
          have htot0 := sum_eq_add_sumEraseIdx List.length st₀ hidx₀
          have hser := sumEraseIdx_set_self List.length st₀ idx ((st₀[idx]'hidx₀).drop d)
          change sumEraseIdx List.length st1 idx = sumEraseIdx List.length st₀ idx at hser
          have hlen0 : (st₀[idx]'hidx₀).length ≤ m - 1 := (hvb.1 _ (List.getElem_mem hidx₀)).2
          change totalCubes st1 = (st1[idx]'hidx).length + sumEraseIdx List.length st1 idx at htot1
          change totalCubes st₀ = (st₀[idx]'hidx₀).length + sumEraseIdx List.length st₀ idx at htot0
          omega
        · have hex_u : ∃ (u : ℕ) (hu : u < st1.length), u ≠ idx ∧
              ∃ x ∈ st1[u]'hu, x ≠ (st1[idx]'hidx)[k]'hk := by
            by_cases hcb : (st1[idx]'hidx)[k]'hk = c₀
            · refine ⟨idx₀, by omega, fun h => heq_idx h.symm, (st1[idx₀]'(by omega))[0]'(by
                simp only [st1, List.getElem_set_self, List.length_drop]; omega),
                List.getElem_mem _, ?_⟩
              have heq_el : (st1[idx₀]'(by omega))[0]'(by
                  simp only [st1, List.getElem_set_self, List.length_drop]; omega) =
                  (st₀[idx₀]'hidx₀)[d]'hlc_lt := by
                simp [st1, List.getElem_set_self]
              rw [heq_el, hcb]
              exact getElem_leadingCount_ne hlc_lt
            · have hex_w : ∃ w < st₀.length, w ≠ idx₀ ∧ w ≠ idx := by
                rcases Nat.lt_trichotomy idx 0 with h0 | rfl | h0
                · omega
                · by_cases h1 : idx₀ = 1
                  · exact ⟨2, by omega, by omega, by omega⟩
                  · exact ⟨1, by omega, by omega, by omega⟩
                · by_cases h0' : idx₀ = 0
                  · by_cases h1 : idx = 1
                    · exact ⟨2, by omega, by omega, by omega⟩
                    · exact ⟨1, by omega, by omega, by omega⟩
                  · exact ⟨0, by omega, by omega, by omega⟩
              rcases hex_w with ⟨w, hw, hw1, hw2⟩
              have hw_hd : (st1[w]'(by omega)).head? = some c₀ := by
                have hget : st1[w]'(by omega) = st₀[w]'hw := getElem_set_ne (Ne.symm hw1)
                rw [hget]
                exact hall_head w hw
              refine ⟨w, by omega, hw2, c₀, ?_, fun heq => hcb heq.symm⟩
              exact List.mem_of_head? hw_hd
          rcases hex_u with ⟨u, hu, hu_ne, x, hx_mem, hx_ne⟩
          have h1 : 1 ≤ nonColorInStack ((st1[idx]'hidx)[k]'hk) (st1[u]'hu) :=
            Nat.succ_le_of_lt (List.length_pos_of_mem (List.mem_filter.mpr ⟨hx_mem, decide_eq_true hx_ne⟩))
          have hmem_er := le_sumEraseIdx_of_ne (nonColorInStack ((st1[idx]'hidx)[k]'hk)) hu hu_ne
          exact le_trans h1 hmem_er
      · rw [replayCubes_replicate_popAt hidx₀ hlc_lt]
        set st1 := st₀.set idx₀ ((st₀[idx₀]'hidx₀).drop d)
        have hst1_ne : ∀ s ∈ st1, s ≠ [] := by
          intro s hs
          rcases mem_list_set hs with hmem | hnew
          · exact (hvb.1 s hmem).1
          · rw [hnew]
            exact List.ne_nil_of_length_pos (by simp; omega)
        have hhd1 : (st1[idx₀]'(by simp [st1, hidx₀])).head? =
            some ((st₀[idx₀]'hidx₀)[d]'hlc_lt) := by
          have hget : st1[idx₀]'(by simp [st1, hidx₀]) = (st₀[idx₀]'hidx₀).drop d := by
            simp only [st1, List.getElem_set_self]
          rw [hget, List.head?_drop]
          exact List.getElem?_eq_getElem hlc_lt
        have hj_other : ∃ j < st₀.length, j ≠ idx₀ := by
          by_cases h0 : idx₀ = 0
          · exact ⟨1, by omega, by omega⟩
          · exact ⟨0, by omega, by omega⟩
        rcases hj_other with ⟨j, hj, hj_ne⟩
        have hhd2 : (st1[j]'(by simp [st1, hj])).head? = some c₀ := by
          have hget : st1[j]'(by simp [st1, hj]) = st₀[j]'hj := by
            simp only [st1]; exact getElem_set_ne (Ne.symm hj_ne)
          rw [hget]
          exact hall_head j hj
        exact condB_of_two_tops (by simp [st1, hidx₀]) (by simp [st1, hj]) hhd1 hhd2
          (getElem_leadingCount_ne hlc_lt) hst1_ne
      · have htot_d : ∀ k : ℕ, k ≤ d →
            totalCubes (replayCubes st₀ (List.replicate k idx₀)) = totalCubes st₀ - k := by
          intro k hk
          induction k with
          | zero => simp [replayCubes]
          | succ k ih =>
            have hr := replayCubes_replicate_popAt hidx₀ (by omega : k < (st₀[idx₀]'hidx₀).length)
            have hc : ∀ (x : ℕ) (s : CubesState) (l : List ℕ),
                replayCubes s (l ++ [x]) = popAt (replayCubes s l) x := by
              intro x s l
              induction l generalizing s with
              | nil => rfl
              | cons y rest ihl => exact ihl (popAt s y)
            have hr1 : replayCubes st₀ (List.replicate (k + 1) idx₀) =
                popAt (replayCubes st₀ (List.replicate k idx₀)) idx₀ := by
              rw [show List.replicate (k + 1) idx₀ = List.replicate k idx₀ ++ [idx₀] from
                List.replicate_succ', hc]
            have hidx_rep : idx₀ < (replayCubes st₀ (List.replicate k idx₀)).length := by
              rw [hr]; simp [hidx₀]
            have hne_rep : (replayCubes st₀ (List.replicate k idx₀))[idx₀]'hidx_rep ≠ [] := by
              have hget : (replayCubes st₀ (List.replicate k idx₀))[idx₀]'hidx_rep =
                  (st₀[idx₀]'hidx₀).drop k := by
                simp only [hr, List.getElem_set_self]
              rw [hget]
              exact List.ne_nil_of_length_pos (by simp; omega)
            rw [hr1, totalCubes_popAt hidx_rep hne_rep, ih (by omega)]
            omega
        rw [htot_d d le_rfl]
        omega

-- Helper: exact `nonColorOutside` formula in terms of `totalCubes` and `colorCount`.
private theorem nonColorOutside_eq (st : CubesState) {idx : ℕ} (hidx : idx < st.length) (b : ℕ) :
    nonColorOutside st idx b =
      totalCubes st - (st[idx]'hidx).length - (colorCount b st - (st[idx]'hidx).count b) := by
  have h1 := sumEraseIdx_count_add_nonColorOutside st hidx b
  have h2 := sum_eq_add_sumEraseIdx (List.count b) st hidx
  change colorCount b st = (st[idx]'hidx).count b + sumEraseIdx (List.count b) st idx at h2
  omega

-- Helper: popping stack `i` (`length ≥ 2`) preserves length and updates `nonColorOutside` cleanly.
private theorem nonColorOutside_popAt_ge_two {st : CubesState} {i j : ℕ}
    (hi : i < st.length) (hj : j < st.length) (hne : j ≠ i) (h2 : 2 ≤ (st[i]'hi).length)
    (b : ℕ) :
    ∃ a t, st[i]'hi = a :: t ∧ t ≠ [] ∧ popAt st i = st.set i t ∧
      nonColorOutside (st.set i t) j b + (if a ≠ b then 1 else 0) = nonColorOutside st j b := by
  cases hs : st[i]'hi with
  | nil => rw [hs] at h2; simp at h2
  | cons a t =>
    cases t with
    | nil => rw [hs] at h2; simp at h2
    | cons x t' =>
      have hpop : popAt st i = st.set i (x :: t') := by
        simp [popAt, List.getElem?_eq_getElem hi, hs]
      have hj' : j < (st.set i (x :: t')).length := by simp [hj]
      have hi' : i < (st.set i (x :: t')).length := by simp [hi]
      have hgetj : (st.set i (x :: t'))[j]'hj' = st[j]'hj := getElem_set_ne hne.symm
      have htot := totalCubes_popAt hi (by rw [hs]; simp)
      rw [hpop] at htot
      have hlen_j1 : (st[j]'hj).length + 1 ≤ totalCubes st := by
        have htj := sum_eq_add_sumEraseIdx List.length st hj
        change totalCubes st = (st[j]'hj).length + sumEraseIdx List.length st j at htj
        have hle := le_sumEraseIdx_of_ne List.length hi hne.symm
        omega
      have hlen_j2 : (st[j]'hj).length ≤ totalCubes (st.set i (x :: t')) := by omega
      have hs1 := sumEraseIdx_count_add_nonColorOutside st hj b
      have hs2 := sumEraseIdx_count_add_nonColorOutside (st.set i (x :: t')) hj' b
      rw [hgetj] at hs2
      have hcj1 := sum_eq_add_sumEraseIdx (List.count b) st hj
      have hcj2 := sum_eq_add_sumEraseIdx (List.count b) (st.set i (x :: t')) hj'
      rw [hgetj] at hcj2
      change colorCount b st = (st[j]'hj).count b + sumEraseIdx (List.count b) st j at hcj1
      change colorCount b (st.set i (x :: t')) =
        (st[j]'hj).count b + sumEraseIdx (List.count b) (st.set i (x :: t')) j at hcj2
      have hcc1 := sum_eq_add_sumEraseIdx (List.count b) st hi
      have hcc2 := sum_eq_add_sumEraseIdx (List.count b) (st.set i (x :: t')) hi'
      have hser := sumEraseIdx_set_self (List.count b) st i (x :: t')
      rw [hser, List.getElem_set_self] at hcc2
      change colorCount b st = (st[i]'hi).count b + sumEraseIdx (List.count b) st i at hcc1
      change colorCount b (st.set i (x :: t')) =
        (x :: t').count b + sumEraseIdx (List.count b) st i at hcc2
      rw [hs, List.count_cons] at hcc1
      refine ⟨a, x :: t', rfl, List.cons_ne_nil _ _, hpop, ?_⟩
      by_cases hab : a = b
      · subst hab
        simp only [beq_self_eq_true, ↓reduceIte] at hcc1
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
        omega
      · have hbeq : (a == b) = false := beq_false_of_ne hab
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero] at hcc1
        simp only [ne_eq, hab, not_false_eq_true, ↓reduceIte]
        omega

-- Helper: if `CondB st` fails after popping `i`, then `st[i][0]` was unique among heads, all other
-- stacks share some head `b ≠ st[i][0]`, and if `st[i]` has `≥ 2` elements its 2nd element is `b`.
private theorem structure_of_not_condB_popAt {st : CubesState} (hB : CondB st)
    (hne : ∀ s ∈ st, s ≠ []) {i : ℕ} (hi : i < st.length)
    (hfail : ¬ CondB (popAt st i)) :
    ∃ a b : ℕ, a ≠ b ∧ (st[i]'hi).head? = some a ∧
      (∀ (u : ℕ) (hu : u < st.length), u ≠ i → (st[u]'hu).head? = some b) ∧
      (∀ t', (st[i]'hi).tail = t' → t' ≠ [] → t'.head? = some b) := by
  have hi_ne : st[i]'hi ≠ [] := hne _ (List.getElem_mem hi)
  cases hsi : st[i]'hi with
  | nil => exact absurd hsi hi_ne
  | cons a t =>
    have hhd_a : (st[i]'hi).head? = some a := by rw [hsi]; rfl
    have hother_ex : ∃ (u : ℕ) (hu : u < st.length), u ≠ i ∧
        ∃ b, (st[u]'hu).head? = some b ∧ a ≠ b := by
      by_contra hnone
      push Not at hnone
      have hsub : topColors st ⊆ {a} := by
        intro c hc
        rcases (mem_topColors_iff hne c).mp hc with ⟨u, hu, hhu⟩
        by_cases hui : u = i
        · subst hui; rw [hhd_a] at hhu; simp [Option.some.inj hhu.symm]
        · have heq := hnone u hu hui c hhu
          simp [heq.symm]
      have hcard : (topColors st).card ≤ 1 := le_trans (Finset.card_le_card hsub) (Finset.card_singleton a).le
      exact absurd hB (by simp [CondB]; omega)
    rcases hother_ex with ⟨u₀, hu₀, hu₀_ne, b, hhb, hab⟩
    have hall_other : ∀ (u : ℕ) (hu : u < st.length), u ≠ i → (st[u]'hu).head? = some b := by
      intro u hu hui
      have hu_ne : st[u]'hu ≠ [] := hne _ (List.getElem_mem hu)
      cases hsu : st[u]'hu with
      | nil => exact absurd hsu hu_ne
      | cons c _ =>
        have hhc : (st[u]'hu).head? = some c := by rw [hsu]; rfl
        by_contra hnc
        have hbc : b ≠ c := fun e => hnc (by simpa [hhc] using congrArg some e.symm)
        have hpop_ne : ∀ s ∈ popAt st i, s ≠ [] := by
          intro s hs
          cases ht : t with
          | nil =>
            have hp : popAt st i = st.eraseIdx i := by simp [popAt, List.getElem?_eq_getElem hi, hsi, ht]
            rw [hp] at hs
            exact hne s (List.eraseIdx_subset hs)
          | cons y t' =>
            have hp : popAt st i = st.set i (y :: t') := by
              simp [popAt, List.getElem?_eq_getElem hi, hsi, ht]
            rw [hp] at hs
            rcases mem_list_set hs with hmem | hnew
            · exact hne s hmem
            · rw [hnew]; exact List.cons_ne_nil _ _
        rcases popAt_preserves_other hi hu₀ hu₀_ne hi_ne with ⟨v1, hv1, hv1_eq⟩
        rcases popAt_preserves_other hi hu hui hi_ne with ⟨v2, hv2, hv2_eq⟩
        exact hfail (condB_of_two_tops hv1 hv2 (by rw [hv1_eq]; exact hhb)
          (by rw [hv2_eq]; exact hhc) hbc hpop_ne)
    refine ⟨a, b, hab, by rw [← hsi]; exact hhd_a, hall_other, fun t' ht' ht'_ne => ?_⟩
    cases ht_eq : t with
    | nil =>
      have ht_emp : (a :: t).tail = [] := by rw [List.tail_cons, ht_eq]
      rw [← ht', ht_emp] at ht'_ne
      exact absurd rfl ht'_ne
    | cons y rest =>
      have hpop : popAt st i = st.set i (y :: rest) := by
        simp [popAt, List.getElem?_eq_getElem hi, hsi, ht_eq]
      have ht'_eq : t' = y :: rest := by rw [← ht', List.tail_cons, ht_eq]
      rw [ht'_eq, List.head?_cons]
      have hpop_ne : ∀ s ∈ popAt st i, s ≠ [] := by
        intro s hs; rw [hpop] at hs
        rcases mem_list_set hs with hmem | hnew
        · exact hne s hmem
        · rw [hnew]; exact List.cons_ne_nil _ _
      by_contra hyb
      have hne_yb : y ≠ b := fun e => hyb (congrArg some e)
      have hv1 : i < (popAt st i).length := by rw [hpop]; simp [hi]
      have hv2 : u₀ < (popAt st i).length := by rw [hpop]; simp [hu₀]
      have h1 : ((popAt st i)[i]'hv1).head? = some y := by simp only [hpop, List.getElem_set_self]; rfl
      have h2 : ((popAt st i)[u₀]'hv2).head? = some b := by
        have hget : (popAt st i)[u₀]'hv2 = st[u₀]'hu₀ := by
          simp only [hpop]; exact getElem_set_ne hu₀_ne.symm
        rw [hget]; exact hhb
      exact hfail (condB_of_two_tops hv1 hv2 h1 h2 hne_yb hpop_ne)

-- Helper: pick a third index `w < st.length` distinct from `a` and `b` when `3 ≤ st.length`.
private theorem exists_third_idx {n : ℕ} (hn : 3 ≤ n) (a b : ℕ) :
    ∃ w < n, w ≠ a ∧ w ≠ b := by
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
  · refine ⟨1, by omega, by omega, by omega⟩
  · by_cases hb1 : b = 1
    · refine ⟨2, by omega, by omega, by omega⟩
    · refine ⟨1, by omega, by omega, by omega⟩
  · by_cases ha1 : a = 1
    · refine ⟨2, by omega, by omega, by omega⟩
    · refine ⟨1, by omega, by omega, by omega⟩
  · refine ⟨0, by omega, by omega, by omega⟩

/-- Single invariant-preserving step in `dkp23_lemma10_cubes_run`: whenever `2 ≤ m`, `CondA m st`,
`CondB st`, and `m / 2 + 1 < totalCubes st`, there exists a valid removal `st'` preserving
`CondA m st'` and `CondB st'`. -/
theorem dkp23_cubes_single_step {m : ℕ} (hm : 2 ≤ m) {st : CubesState}
    (hA : CondA m st) (hB : CondB st) (htot : m / 2 + 1 < totalCubes st) :
    ∃ idx : ℕ, CubeStepAt idx st (popAt st idx) ∧ CondA m (popAt st idx) ∧ CondB (popAt st idx) := by
  have hvb := hA.1
  have h3 := (hA.2 htot).1
  have hnt := (hA.2 htot).2
  have hne : ∀ s ∈ st, s ≠ [] := fun s hs => (hvb.1 s hs).1
  by_cases hex_tall : ∃ (j : ℕ) (hj : j < st.length), m / 2 < (st[j]'hj).length
  · -- At least one tall stack exists.
    by_cases hex_tall_safe : ∃ (j : ℕ) (hj : j < st.length),
        m / 2 < (st[j]'hj).length ∧ CondB (popAt st j)
    · rcases hex_tall_safe with ⟨j, hj, hj_tall, hjB⟩
      by_cases hntj : NoTrappedTallStack m (popAt st j)
      · have hj2 : 2 ≤ (st[j]'hj).length := by omega
        cases hsj : st[j]'hj with
        | nil => rw [hsj] at hj2; simp at hj2
        | cons a t =>
          cases t with
          | nil => rw [hsj] at hj2; simp at hj2
          | cons y t' =>
            have hpop : popAt st j = st.set j (y :: t') := by
              simp [popAt, List.getElem?_eq_getElem hj, hsj]
            refine ⟨j, ⟨hj, by rw [hsj]; simp, rfl⟩,
              ⟨validBounds_popAt hvb hj, fun _ => ⟨by rw [hpop]; simp [h3], hntj⟩⟩, hjB⟩
      · -- `popAt st j` broke `NoTrappedTallStack m` on some other tall stack `j' ≠ j`.
        have hj2 : 2 ≤ (st[j]'hj).length := by omega
        cases hsj : st[j]'hj with
        | nil => rw [hsj] at hj2; simp at hj2
        | cons a t =>
          cases t with
          | nil => rw [hsj] at hj2; simp at hj2
          | cons y t' =>
            have hpop_j : popAt st j = st.set j (y :: t') := by
              simp [popAt, List.getElem?_eq_getElem hj, hsj]
            rw [hpop_j] at hntj
            simp only [NoTrappedTallStack, not_forall, not_le, Nat.lt_one_iff] at hntj
            rcases hntj with ⟨j', hj', hj'_tall, k, hk, hk1, hk_le, hnco0⟩
            have hj'_st : j' < st.length := by simpa using hj'
            have hne_jj' : j' ≠ j := by
              intro hjj
              subst hjj
              have hk' : k + 1 < (st[j']'hj).length := by
                rw [List.getElem_set_self] at hk
                rw [hsj]
                simp only [List.length_cons] at hk ⊢
                omega
              have hk1' : 1 ≤ k + 1 := by omega
              have hk_le' : k + 1 ≤ (st[j']'hj).length - m / 2 := by
                rw [List.getElem_set_self] at hk_le
                rw [hsj]
                simp only [List.length_cons] at hk_le ⊢
                omega
              set b₀ := ((st.set j' (y :: t'))[j']'hj')[k]'hk
              have horig := hnt j' hj hj_tall (k + 1) hk' hk1' hk_le'
              have hser : nonColorOutside (st.set j' (y :: t')) j' b₀ = nonColorOutside st j' b₀ := by
                unfold nonColorOutside
                exact sumEraseIdx_set_self (nonColorInStack b₀) st j' (y :: t')
              have hel : b₀ = (st[j']'hj)[k + 1]'hk' := by
                simp only [b₀, List.getElem_set_self, hsj]
                rfl
              rw [hser, hel] at hnco0
              omega
            have hgetj' : (st.set j (y :: t'))[j']'hj' = st[j']'hj'_st := getElem_set_ne hne_jj'.symm
            set b := ((st.set j (y :: t'))[j']'hj')[k]'hk
            have hb_orig : (st[j']'hj'_st)[k]'(by simpa [hgetj'] using hk) = b := by
              simp [b, hgetj']
            have htall_j' : m / 2 < (st[j']'hj'_st).length := by simpa [hgetj'] using hj'_tall
            have hnco_orig := hnt j' hj'_st htall_j' k (by simpa [hgetj'] using hk) hk1
              (by simpa [hgetj'] using hk_le)
            rw [hb_orig] at hnco_orig
            rcases nonColorOutside_popAt_ge_two hj hj'_st hne_jj' hj2 b with
              ⟨a', t'', hsa', ht''_ne, hpop_eq, hnco_rel⟩
            have hpop_eq' : st.set j (y :: t') = st.set j t'' := by rw [← hpop_j, hpop_eq]
            have hif1 : (if a' ≠ b then 1 else 0) = 1 := by
              by_contra h0
              have : (if a' ≠ b then 1 else 0) = 0 := by split_ifs at h0 ⊢ <;> omega
              rw [this, ← hpop_eq', hnco0] at hnco_rel
              omega
            have ha_ne_b : a' ≠ b := by by_contra h; simp [h] at hif1
            -- Every cube outside `j'` except `a' = st[j][0]` equals `b`.
            have hser_all_b : sumEraseIdx (nonColorInStack b) (st.set j t'') j' = 0 := by
              rw [← hpop_eq']; exact hnco0
            have hall_u_b : ∀ (u : ℕ) (hu : u < st.length), u ≠ j → u ≠ j' →
                ∀ x ∈ st[u]'hu, x = b := by
              intro u hu huj huj' x hx
              by_contra hxb
              have hu' : u < (st.set j t'').length := by simp [hu]
              have hget_u : (st.set j t'')[u]'hu' = st[u]'hu := getElem_set_ne huj.symm
              have h1 : 1 ≤ nonColorInStack b ((st.set j t'')[u]'hu') := by
                rw [nonColorInStack, hget_u]
                exact Nat.succ_le_of_lt (List.length_pos_of_mem
                  (List.mem_filter.mpr ⟨hx, decide_eq_true hxb⟩))
              have hle := le_sumEraseIdx_of_ne (nonColorInStack b) hu' huj'
              omega
            have htail_j_b : ∀ x ∈ t'', x = b := by
              intro x hx
              by_contra hxb
              have hj_set : j < (st.set j t'').length := by simp [hj]
              have h1 : 1 ≤ nonColorInStack b ((st.set j t'')[j]'hj_set) := by
                rw [nonColorInStack, List.getElem_set_self]
                exact Nat.succ_le_of_lt (List.length_pos_of_mem
                  (List.mem_filter.mpr ⟨hx, decide_eq_true hxb⟩))
              have hle := le_sumEraseIdx_of_ne (nonColorInStack b) hj_set hne_jj'.symm
              omega
            rcases exists_third_idx h3 j j' with ⟨u₀, hu₀, hu₀j, hu₀j'⟩
            have hj'2 : 2 ≤ (st[j']'hj'_st).length := by omega
            cases hsj' : st[j']'hj'_st with
            | nil => rw [hsj'] at hj'2; simp at hj'2
            | cons a₁ rest₁ =>
              cases rest₁ with
              | nil => rw [hsj'] at hj'2; simp at hj'2
              | cons y₁ rest₁' =>
                have hpop_j' : popAt st j' = st.set j' (y₁ :: rest₁') := by
                  simp [popAt, List.getElem?_eq_getElem hj'_st, hsj']
                have hpop_j'_ne : ∀ s ∈ popAt st j', s ≠ [] := by
                  intro s hs; rw [hpop_j'] at hs
                  rcases mem_list_set hs with hm | hn
                  · exact hne s hm
                  · rw [hn]; exact List.cons_ne_nil _ _
                have hj'_B : CondB (popAt st j') := by
                  rw [hpop_j']
                  have hj_s : j < (st.set j' (y₁ :: rest₁')).length := by simp [hj]
                  have hu_s : u₀ < (st.set j' (y₁ :: rest₁')).length := by simp [hu₀]
                  have hget_js : (st.set j' (y₁ :: rest₁'))[j]'hj_s = st[j]'hj :=
                    getElem_set_ne hne_jj'
                  have hj_hd : ((st.set j' (y₁ :: rest₁'))[j]'hj_s).head? = some a' := by
                    rw [hget_js, hsa']; rfl
                  have hu_ne : st[u₀]'hu₀ ≠ [] := hne _ (List.getElem_mem hu₀)
                  cases hsu : st[u₀]'hu₀ with
                  | nil => exact absurd hsu hu_ne
                  | cons ub ut =>
                    have hub_eq : ub = b := hall_u_b u₀ hu₀ hu₀j hu₀j' ub (by rw [hsu]; simp)
                    have hget_us : (st.set j' (y₁ :: rest₁'))[u₀]'hu_s = st[u₀]'hu₀ :=
                      getElem_set_ne hu₀j'.symm
                    have hu_hd : ((st.set j' (y₁ :: rest₁'))[u₀]'hu_s).head? = some b := by
                      rw [hget_us, hsu, hub_eq]; rfl
                    exact condB_of_two_tops hj_s hu_s hj_hd hu_hd ha_ne_b
                      (by simpa [hpop_j'] using hpop_j'_ne)
                have hj'_nt : NoTrappedTallStack m (popAt st j') := by
                  rw [hpop_j']
                  intro j₁ hj₁ hj₁_tall k₁ hk₁ hk1₁ hk₁_le
                  have hj₁_st : j₁ < st.length := by simpa using hj₁
                  set c := ((st.set j' (y₁ :: rest₁'))[j₁]'hj₁)[k₁]'hk₁
                  by_cases hjj1 : j₁ = j
                  · subst hjj1
                    have hget_j : (st.set j' (y₁ :: rest₁'))[j₁]'hj₁ = st[j₁]'hj :=
                      getElem_set_ne hne_jj'
                    have hc_orig : (st[j₁]'hj)[k₁]'(by simpa [hget_j] using hk₁) = c := by
                      simp [c, hget_j]
                    by_cases hcb : c = b
                    · rw [hcb]
                      by_contra hge1
                      have hc_j : m / 2 ≤ (st[j₁]'hj).count b := by
                        rw [hsa', List.count_cons]
                        have ht_b : t''.count b = t''.length := list_count_eq_len_of_all_eq htail_j_b
                        have hlen_t : m / 2 ≤ t''.length := by
                          have := congrArg List.length hsa'
                          rw [List.length_cons] at this
                          omega
                        omega
                      have hc_u : 1 ≤ (st[u₀]'hu₀).count b := by
                        have hne_u := hne _ (List.getElem_mem hu₀)
                        cases hsu : st[u₀]'hu₀ with
                        | nil => exact absurd hsu hne_u
                        | cons ub ut =>
                          have hub : ub = b := hall_u_b u₀ hu₀ hu₀j hu₀j' ub (by rw [hsu]; simp)
                          rw [List.count_cons, hub, beq_self_eq_true]
                          simp
                      have h0 : nonColorOutside (st.set j' (y₁ :: rest₁')) j₁ b = 0 := by omega
                      have htail_j'_b : ∀ x ∈ (y₁ :: rest₁'), x = b := by
                        intro x hx
                        by_contra hxb
                        have hj'_s : j' < (st.set j' (y₁ :: rest₁')).length := by simp [hj'_st]
                        have h1 : 1 ≤ nonColorInStack b ((st.set j' (y₁ :: rest₁'))[j']'hj'_s) := by
                          rw [nonColorInStack, List.getElem_set_self]
                          exact Nat.succ_le_of_lt (List.length_pos_of_mem
                            (List.mem_filter.mpr ⟨hx, decide_eq_true hxb⟩))
                        have hle := le_sumEraseIdx_of_ne (nonColorInStack b) hj'_s hne_jj'
                        change nonColorInStack b _ ≤ nonColorOutside _ j₁ b at hle
                        omega
                      have hcnt_y1 : m / 2 ≤ (st[j']'hj'_st).count b := by
                        rw [hsj', List.count_cons]
                        have hlen_y : m / 2 ≤ (y₁ :: rest₁').length := by
                          have := congrArg List.length hsj'
                          rw [List.length_cons] at this
                          omega
                        have heq_b : (y₁ :: rest₁').count b = (y₁ :: rest₁').length :=
                          list_count_eq_len_of_all_eq htail_j'_b
                        omega
                      have htot_b : (st[j₁]'hj).count b + (st[j']'hj'_st).count b +
                          (st[u₀]'hu₀).count b ≤ colorCount b st := by
                        have hs1 := sum_eq_add_sumEraseIdx (List.count b) st hj
                        change colorCount b st =
                          (st[j₁]'hj).count b + sumEraseIdx (List.count b) st j₁ at hs1
                        have hpair := pair_le_sumEraseIdx (List.count b) hj'_st hu₀
                          hne_jj' hu₀j hu₀j'.symm
                        omega
                      have hcc_b := hvb.2 b
                      omega
                    · have hu_s : u₀ < (st.set j' (y₁ :: rest₁')).length := by simp [hu₀]
                      have h1 : 1 ≤ nonColorInStack c ((st.set j' (y₁ :: rest₁'))[u₀]'hu_s) := by
                        rw [nonColorInStack, getElem_set_ne hu₀j'.symm]
                        have hne_u := hne _ (List.getElem_mem hu₀)
                        cases hsu : st[u₀]'hu₀ with
                        | nil => exact absurd hsu hne_u
                        | cons ub ut =>
                          have hub : ub = b := hall_u_b u₀ hu₀ hu₀j hu₀j' ub (by rw [hsu]; simp)
                          exact Nat.succ_le_of_lt (List.length_pos_of_mem (List.mem_filter.mpr
                            ⟨by rw [hub]; exact List.mem_cons_self,
                             decide_eq_true (fun e => hcb e.symm)⟩))
                      have hle := le_sumEraseIdx_of_ne (nonColorInStack c) hu_s hu₀j
                      exact le_trans h1 hle
                  · have hj_s : j < (st.set j' (y₁ :: rest₁')).length := by simp [hj]
                    have hget_j : (st.set j' (y₁ :: rest₁'))[j]'hj_s = st[j]'hj :=
                      getElem_set_ne hne_jj'
                    have h1 : 1 ≤ nonColorInStack c ((st.set j' (y₁ :: rest₁'))[j]'hj_s) := by
                      rw [nonColorInStack, hget_j, hsa']
                      by_cases hca : a' = c
                      · obtain ⟨b₀, hb₀⟩ := List.exists_mem_of_ne_nil t'' ht''_ne
                        have hb₀_eq : b₀ = b := htail_j_b b₀ hb₀
                        exact Nat.succ_le_of_lt (List.length_pos_of_mem (List.mem_filter.mpr
                          ⟨List.mem_cons_of_mem _ hb₀,
                           decide_eq_true (by rw [hb₀_eq, ← hca]; exact ha_ne_b.symm)⟩))
                      · exact Nat.succ_le_of_lt (List.length_pos_of_mem (List.mem_filter.mpr
                          ⟨List.mem_cons_self, decide_eq_true hca⟩))
                    have hle := le_sumEraseIdx_of_ne (nonColorInStack c) hj_s (Ne.symm hjj1)
                    exact le_trans h1 hle
                refine ⟨j', ⟨hj'_st, by rw [hsj']; simp, rfl⟩,
                  ⟨validBounds_popAt hvb hj'_st, fun _ => ⟨by rw [hpop_j']; simp [h3], hj'_nt⟩⟩, hj'_B⟩
    · -- Case 2: At least one tall stack exists, yet NO tall stack `j` keeps `CondB (popAt st j)`.
      rcases hex_tall with ⟨j, hj, hj_tall⟩
      have hj_fail : ¬ CondB (popAt st j) := fun hc => hex_tall_safe ⟨j, hj, hj_tall, hc⟩
      rcases structure_of_not_condB_popAt hB hne hj hj_fail with
        ⟨a, b, hab, hj_hd, hall_other, hj_tail⟩
      have hj2 : 2 ≤ (st[j]'hj).length := by omega
      have hk1_lt : 1 < (st[j]'hj).length := by omega
      have hk1_le : 1 ≤ (st[j]'hj).length - m / 2 := by omega
      have h1_b : (st[j]'hj)[1]'hk1_lt = b := by
        have htail_ne : (st[j]'hj).tail ≠ [] := by
          cases hsj : st[j]'hj with
          | nil => rw [hsj] at hj2; simp at hj2
          | cons _ t => cases t with
            | nil => rw [hsj] at hj2; simp at hj2
            | cons _ _ => simp
        exact getElem_one_of_tail_head hk1_lt htail_ne (hj_tail _ rfl htail_ne)
      have hnco_pos : 1 ≤ nonColorOutside st j b := by
        simpa [h1_b] using hnt j hj hj_tall 1 hk1_lt (le_refl 1) hk1_le
      rcases exists_pos_of_one_le_sumEraseIdx (nonColorInStack b) hnco_pos with ⟨i, hi, hij, hi_pos⟩
      have hi_other_tall : ¬ m / 2 < (st[i]'hi).length := by
        intro hitall
        apply hex_tall_safe
        refine ⟨i, hi, hitall, ?_⟩
        rcases exists_third_idx h3 j i with ⟨w, hw, hwj, hwi⟩
        have hi_ne : st[i]'hi ≠ [] := hne _ (List.getElem_mem hi)
        rcases popAt_preserves_other hi hj hij.symm hi_ne with ⟨j', hj', hj'_eq⟩
        rcases popAt_preserves_other hi hw hwi hi_ne with ⟨w', hw', hw'_eq⟩
        have hpop_ne : ∀ s ∈ popAt st i, s ≠ [] :=
          fun s hs => ((validBounds_popAt hvb hi).1 s hs).1
        exact condB_of_two_tops hj' hw' (by rw [hj'_eq]; exact hj_hd)
          (by rw [hw'_eq]; exact hall_other w hw hwj) hab hpop_ne
      have hi2 : 2 ≤ (st[i]'hi).length := by
        have hi_ne : st[i]'hi ≠ [] := hne _ (List.getElem_mem hi)
        cases hsi : st[i]'hi with
        | nil => exact absurd hsi hi_ne
        | cons bi ti =>
          have hhd_b := hall_other i hi hij
          rw [hsi] at hhd_b
          simp only [List.head?_cons, Option.some.injEq] at hhd_b
          cases ti with
          | nil =>
            rw [hsi, hhd_b] at hi_pos
            simp [nonColorInStack] at hi_pos
          | cons _ _ => simp
      rcases nonColorOutside_popAt_ge_two hi hj hij.symm hi2 b with
        ⟨bi, ti, hsi, hti_ne, hpop_i, hnco_rel⟩
      have hbi_eq : bi = b := by
        have hhd_b := hall_other i hi hij
        rw [hsi] at hhd_b
        simpa using hhd_b
      have hpop_i_B : CondB (popAt st i) := by
        rcases exists_third_idx h3 j i with ⟨w, hw, hwj, hwi⟩
        have hi_ne : st[i]'hi ≠ [] := hne _ (List.getElem_mem hi)
        rcases popAt_preserves_other hi hj hij.symm hi_ne with ⟨j', hj', hj'_eq⟩
        rcases popAt_preserves_other hi hw hwi hi_ne with ⟨w', hw', hw'_eq⟩
        have hpop_ne : ∀ s ∈ popAt st i, s ≠ [] :=
          fun s hs => ((validBounds_popAt hvb hi).1 s hs).1
        exact condB_of_two_tops hj' hw' (by rw [hj'_eq]; exact hj_hd)
          (by rw [hw'_eq]; exact hall_other w hw hwj) hab hpop_ne
      have hpop_i_nt : NoTrappedTallStack m (popAt st i) := by
        rw [hpop_i]
        intro u hu hu_tall k hk hk1 hk_le
        have hu_st : u < st.length := by simpa using hu
        have hu_eq_j : u = j := by
          by_contra huj
          have hu_orig_tall : m / 2 < (st[u]'hu_st).length := by
            by_cases hui : u = i
            · subst hui; rw [List.getElem_set_self] at hu_tall
              have hlen_i : ti.length < (st[u]'hi).length := by
                have := congrArg List.length hsi; rw [List.length_cons] at this; omega
              omega
            · have hget_u := getElem_set_ne (l := st) (i := i) (j := u) (v := ti) (Ne.symm hui) (hj' := hu)
              rw [hget_u] at hu_tall
              exact hu_tall
          apply hex_tall_safe
          refine ⟨u, hu_st, hu_orig_tall, ?_⟩
          rcases exists_third_idx h3 j u with ⟨w, hw, hwj, hwu⟩
          have hu_ne : st[u]'hu_st ≠ [] := hne _ (List.getElem_mem hu_st)
          rcases popAt_preserves_other hu_st hj (Ne.symm huj) hu_ne with ⟨j', hj', hj'_eq⟩
          rcases popAt_preserves_other hu_st hw hwu hu_ne with ⟨w', hw', hw'_eq⟩
          have hpop_ne : ∀ s ∈ popAt st u, s ≠ [] :=
            fun s hs => ((validBounds_popAt hvb hu_st).1 s hs).1
          exact condB_of_two_tops hj' hw' (by rw [hj'_eq]; exact hj_hd)
            (by rw [hw'_eq]; exact hall_other w hw hwj) hab hpop_ne
        subst hu_eq_j
        have hget_j : (st.set i ti)[u]'hu = st[u]'hj := getElem_set_ne hij
        set c := ((st.set i ti)[u]'hu)[k]'hk
        by_cases hcb : c = b
        · have hnco_eq : nonColorOutside (st.set i ti) u b = nonColorOutside st u b := by
            have hif0 : (if bi ≠ b then 1 else 0) = 0 := by simp [hbi_eq]
            omega
          rw [hcb, hnco_eq]
          have horig := hnt u hj hj_tall k (by simpa [hget_j] using hk) hk1
            (by simpa [hget_j] using hk_le)
          have hceq : c = (st[u]'hj)[k]'(by simpa [hget_j] using hk) := by simp [c, hget_j]
          rw [← hceq, hcb] at horig
          exact horig
        · rcases exists_third_idx h3 u i with ⟨w, hw, hwu, hwi⟩
          have hw_s : w < (st.set i ti).length := by simp [hw]
          have h1 : 1 ≤ nonColorInStack c ((st.set i ti)[w]'hw_s) := by
            rw [nonColorInStack, getElem_set_ne hwi.symm]
            have hw_ne := hne _ (List.getElem_mem hw)
            cases hsw : st[w]'hw with
            | nil => exact absurd hsw hw_ne
            | cons wb wt =>
              have hwb : wb = b := by
                have hhd_w := hall_other w hw hwu
                rw [hsw] at hhd_w; simpa using hhd_w
              exact Nat.succ_le_of_lt (List.length_pos_of_mem (List.mem_filter.mpr
                ⟨by rw [hwb]; exact List.mem_cons_self,
                 decide_eq_true (fun e => hcb e.symm)⟩))
          exact le_trans h1 (le_sumEraseIdx_of_ne (nonColorInStack c) hw_s hwu)
      refine ⟨i, ⟨hi, by rw [hsi]; simp, rfl⟩,
        ⟨validBounds_popAt hvb hi, fun _ => ⟨by rw [hpop_i]; simp [h3], hpop_i_nt⟩⟩, hpop_i_B⟩
  · -- Case 3: No stack is tall (`∀ j, st[j].length ≤ m / 2`), so `NoTrappedTallStack` is vacuous.
    have hall_le : ∀ (j : ℕ) (hj : j < st.length), (st[j]'hj).length ≤ m / 2 := by
      intro j hj; by_contra hgt; exact hex_tall ⟨j, hj, Nat.lt_of_not_le hgt⟩
    have hvac : ∀ {i : ℕ} (hi : i < st.length), NoTrappedTallStack m (popAt st i) := by
      intro i hi u hu hu_tall
      exfalso
      rcases popAt_elem_len_le hi hu (hne _ (List.getElem_mem hi)) with ⟨v, hv, hle⟩
      have := hall_le v hv
      omega
    by_cases hsafe2 : ∃ (i : ℕ) (hi : i < st.length),
        2 ≤ (st[i]'hi).length ∧ CondB (popAt st i)
    · rcases hsafe2 with ⟨i, hi, hi2, hiB⟩
      have hlen_pop : (popAt st i).length = st.length := by
        cases hsi : st[i]'hi with
        | nil => rw [hsi] at hi2; simp at hi2
        | cons a t =>
          cases t with
          | nil => rw [hsi] at hi2; simp at hi2
          | cons y t' => simp [popAt, List.getElem?_eq_getElem hi, hsi]
      refine ⟨i, ⟨hi, hne _ (List.getElem_mem hi), rfl⟩,
        ⟨validBounds_popAt hvb hi, fun _ => ⟨by omega, hvac hi⟩⟩, hiB⟩
    · by_cases hex2 : ∃ (i₀ : ℕ) (hi₀ : i₀ < st.length), 2 ≤ (st[i₀]'hi₀).length
      · rcases hex2 with ⟨i₀, hi₀, hi₀2⟩
        have hi₀_fail : ¬ CondB (popAt st i₀) := fun hc => hsafe2 ⟨i₀, hi₀, hi₀2, hc⟩
        rcases structure_of_not_condB_popAt hB hne hi₀ hi₀_fail with
          ⟨a, b, hab, hi₀_hd, hall_other, _⟩
        have hall_other_len1 : ∀ (v : ℕ) (hv : v < st.length), v ≠ i₀ → (st[v]'hv).length = 1 := by
          intro v hv hvi
          have hv_pos : 1 ≤ (st[v]'hv).length := List.length_pos_of_ne_nil (hne _ (List.getElem_mem hv))
          by_contra hne1
          have hv2 : 2 ≤ (st[v]'hv).length := by omega
          apply hsafe2
          refine ⟨v, hv, hv2, ?_⟩
          rcases exists_third_idx h3 i₀ v with ⟨w, hw, hwi₀, hwv⟩
          have hv_ne : st[v]'hv ≠ [] := hne _ (List.getElem_mem hv)
          rcases popAt_preserves_other hv hi₀ hvi.symm hv_ne with ⟨i', hi', hi'_eq⟩
          rcases popAt_preserves_other hv hw hwv hv_ne with ⟨w', hw', hw'_eq⟩
          have hpop_ne : ∀ s ∈ popAt st v, s ≠ [] := fun s hs => ((validBounds_popAt hvb hv).1 s hs).1
          exact condB_of_two_tops hi' hw' (by rw [hi'_eq]; exact hi₀_hd)
            (by rw [hw'_eq]; exact hall_other w hw hwi₀) hab hpop_ne
        let u : ℕ := if i₀ = 0 then 1 else 0
        have hu : u < st.length := by dsimp [u]; split_ifs <;> omega
        have hui₀ : u ≠ i₀ := by dsimp [u]; split_ifs <;> omega
        have huB : CondB (popAt st u) := by
          rcases exists_third_idx h3 i₀ u with ⟨w, hw, hwi₀, hwu⟩
          have hu_ne : st[u]'hu ≠ [] := hne _ (List.getElem_mem hu)
          rcases popAt_preserves_other hu hi₀ hui₀.symm hu_ne with ⟨i', hi', hi'_eq⟩
          rcases popAt_preserves_other hu hw hwu hu_ne with ⟨w', hw', hw'_eq⟩
          have hpop_ne : ∀ s ∈ popAt st u, s ≠ [] := fun s hs => ((validBounds_popAt hvb hu).1 s hs).1
          exact condB_of_two_tops hi' hw' (by rw [hi'_eq]; exact hi₀_hd)
            (by rw [hw'_eq]; exact hall_other w hw hwi₀) hab hpop_ne
        have hu_condA : CondA m (popAt st u) := by
          refine ⟨validBounds_popAt hvb hu, fun htot_p => ⟨?_, hvac hu⟩⟩
          have htot_eq := totalCubes_popAt hu (hne _ (List.getElem_mem hu))
          have hlen4 : 4 ≤ st.length := by
            by_contra hlt4
            have hlen3 : st.length = 3 := by omega
            have hsum3 : totalCubes st ≤ m / 2 + 2 := by
              rcases List.length_eq_three.mp hlen3 with ⟨s0, s1, s2, rfl⟩
              have hsum_eq : totalCubes [s0, s1, s2] = s0.length + s1.length + s2.length := by
                simp [totalCubes]; omega
              have hs0_le := hall_le 0 (by simp)
              have hs1_le := hall_le 1 (by simp)
              have hs2_le := hall_le 2 (by simp)
              rcases (show i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 by simp at hi₀; omega) with rfl | rfl | rfl
              · have h1 := hall_other_len1 1 (by simp) (by omega)
                have h2 := hall_other_len1 2 (by simp) (by omega)
                simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hs0_le h1 h2
                omega
              · have h0 := hall_other_len1 0 (by simp) (by omega)
                have h2 := hall_other_len1 2 (by simp) (by omega)
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 hs1_le h2
                omega
              · have h0 := hall_other_len1 0 (by simp) (by omega)
                have h1 := hall_other_len1 1 (by simp) (by omega)
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 hs2_le
                omega
            omega
          cases hsu : st[u]'hu with
          | nil => exact absurd hsu (hne _ (List.getElem_mem hu))
          | cons ua ut =>
            cases ut with
            | nil =>
              have hp : popAt st u = st.eraseIdx u := by
                simp [popAt, List.getElem?_eq_getElem hu, hsu]
              rw [hp, List.length_eraseIdx_of_lt hu]; omega
            | cons _ _ =>
              simp [popAt, List.getElem?_eq_getElem hu, hsu]; omega
        exact ⟨u, ⟨hu, hne _ (List.getElem_mem hu), rfl⟩, hu_condA, huB⟩
      · -- Every stack has length `1`, so `totalCubes st = st.length`.
        have hall_len1 : ∀ (v : ℕ) (hv : v < st.length), (st[v]'hv).length = 1 := by
          intro v hv
          have hv_pos : 1 ≤ (st[v]'hv).length := List.length_pos_of_ne_nil (hne _ (List.getElem_mem hv))
          by_contra hne1
          exact hex2 ⟨v, hv, by omega⟩
        have htot_len : totalCubes st = st.length := by
          unfold totalCubes
          have hmap : ∀ l : CubesState, (∀ s ∈ l, s.length = 1) → (l.map List.length).sum = l.length := by
            intro l hl; induction l with
            | nil => simp
            | cons s r ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              rw [hl s List.mem_cons_self, ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))]
              omega
          exact hmap st fun s hs => by
            rcases List.mem_iff_getElem.mp hs with ⟨v, hv, rfl⟩
            exact hall_len1 v hv
        have hex_B : ∃ (i : ℕ) (hi : i < st.length), CondB (popAt st i) := by
          by_contra hnone
          push Not at hnone
          have h0_fail : ¬ CondB (popAt st 0) := hnone 0 (by omega)
          rcases structure_of_not_condB_popAt hB hne (by omega : 0 < st.length) h0_fail with
            ⟨a, b, hab, h0_hd, hall_other, _⟩
          have h1_ne : st[1]'(by omega) ≠ [] := hne _ (List.getElem_mem (by omega))
          rcases popAt_preserves_other (by omega : 1 < st.length) (by omega : 0 < st.length)
            (by omega) h1_ne with ⟨i0, hi0, hi0_eq⟩
          rcases popAt_preserves_other (by omega : 1 < st.length) (by omega : 2 < st.length)
            (by omega) h1_ne with ⟨i2, hi2, hi2_eq⟩
          have hpop_ne : ∀ s ∈ popAt st 1, s ≠ [] :=
            fun s hs => ((validBounds_popAt hvb (by omega : 1 < st.length)).1 s hs).1
          exact hnone 1 (by omega) (condB_of_two_tops hi0 hi2 (by rw [hi0_eq]; exact h0_hd)
            (by rw [hi2_eq]; exact hall_other 2 (by omega) (by omega)) hab hpop_ne)
        rcases hex_B with ⟨i, hi, hiB⟩
        refine ⟨i, ⟨hi, hne _ (List.getElem_mem hi), rfl⟩,
          ⟨validBounds_popAt hvb hi, fun htot_p => ⟨?_, hvac hi⟩⟩, hiB⟩
        have htot_eq := totalCubes_popAt hi (hne _ (List.getElem_mem hi))
        have hlen4 : 4 ≤ st.length := by omega
        cases hsi : st[i]'hi with
        | nil => exact absurd hsi (hne _ (List.getElem_mem hi))
        | cons ia it =>
          cases it with
          | nil =>
            have hp : popAt st i = st.eraseIdx i := by
              simp [popAt, List.getElem?_eq_getElem hi, hsi]
            rw [hp, List.length_eraseIdx_of_lt hi]; omega
          | cons _ _ =>
            simp [popAt, List.getElem?_eq_getElem hi, hsi]; omega

/-- **Lemma 10 (`dkp23_lemma10_cubes_run`, with `3 ≤ n → 2 ≤ m`):**
starting from any `st` satisfying `CondA m st`, `CondB st`, and `m / 2 + 1 ≤ totalCubes st`,
there exists a sequence of `totalCubes st - (m / 2 + 1)` single-cube removals reaching a
final state `st'` with `totalCubes st' = m / 2 + 1` where every intermediate state satisfies
`CondA m` and `CondB`. -/
theorem dkp23_lemma10_cubes_run {m : ℕ} (hm : 2 ≤ m) {st : CubesState}
    (hA : CondA m st) (hB : CondB st) (hge : m / 2 + 1 ≤ totalCubes st) :
    ∃ picks : List ℕ,
      picks.length = totalCubes st - (m / 2 + 1) ∧
      (∀ (t : ℕ) (ht : t < picks.length),
        CubeStepAt (picks[t]'ht)
          (replayCubes st (picks.take t))
          (replayCubes st (picks.take (t + 1)))) ∧
      (∀ t : ℕ, t ≤ picks.length →
        CondA m (replayCubes st (picks.take t)) ∧
        CondB (replayCubes st (picks.take t))) ∧
      totalCubes (replayCubes st picks) = m / 2 + 1 := by
  suffices hgen : ∀ (k : ℕ) (st : CubesState),
      CondA m st → CondB st → totalCubes st = m / 2 + 1 + k →
      ∃ picks : List ℕ,
        picks.length = k ∧
        (∀ (t : ℕ) (ht : t < picks.length),
          CubeStepAt (picks[t]'ht)
            (replayCubes st (picks.take t))
            (replayCubes st (picks.take (t + 1)))) ∧
        (∀ t : ℕ, t ≤ picks.length →
          CondA m (replayCubes st (picks.take t)) ∧
          CondB (replayCubes st (picks.take t))) ∧
        totalCubes (replayCubes st picks) = m / 2 + 1 by
    rcases hgen (totalCubes st - (m / 2 + 1)) st hA hB (by omega) with
      ⟨picks, hlen, hsteps, hinv, htot⟩
    exact ⟨picks, hlen, hsteps, hinv, htot⟩
  intro k
  induction k with
  | zero =>
    intro s hsA hsB hstot
    refine ⟨[], rfl, fun _ h => absurd h (Nat.not_lt_zero _), ?_, ?_⟩
    · intro t ht
      have : t = 0 := by simpa using ht
      subst this
      simpa [replayCubes] using ⟨hsA, hsB⟩
    · simpa [replayCubes] using hstot
  | succ k ih =>
    intro s hsA hsB hstot
    have hgt : m / 2 + 1 < totalCubes s := by omega
    rcases dkp23_cubes_single_step hm hsA hsB hgt with ⟨idx, hstep, hsA', hsB'⟩
    have htot' : totalCubes (popAt s idx) = m / 2 + 1 + k := by
      have ht_eq := totalCubes_popAt hstep.1 hstep.2.1
      rw [← hstep.2.2]
      omega
    rcases ih (popAt s idx) hsA' hsB' htot' with ⟨rest, hlen_r, hsteps_r, hinv_r, htot_r⟩
    refine ⟨idx :: rest, by simp [hlen_r], ?_, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero =>
        simpa [replayCubes] using hstep
      | succ t' =>
        have ht' : t' < rest.length := by simpa using ht
        simpa [replayCubes] using hsteps_r t' ht'
    · intro t ht
      cases t with
      | zero => simpa [replayCubes] using ⟨hsA, hsB⟩
      | succ t' =>
        have ht' : t' ≤ rest.length := by simpa using ht
        simpa [replayCubes] using hinv_r t' ht'
    · simpa [replayCubes] using htot_r

/-! ## Section 3: Wire-Stack Reduction & Exact Depth-3 Arity (`Theorem 8`) -/

section WireStackReduction

/-- List of stacks of concrete `Fin n` wires tracked during the depth-3 First Cubes game. -/
abbrev WireStacks (n : ℕ) := List (List (Fin n))

/-- Boolean wire assignment represented by a `WireStacks` state: wires remaining in some stack
are `false` (`0`), while removed wires are `true` (`1`). -/
def wireAssign {n : ℕ} (W : WireStacks n) : Fin n → Bool :=
  fun w => decide (w ∉ W.flatten)

/-- Removes the top wire of stack `idx` in `W` (dropping the stack if it becomes empty). -/
def popWireAt {n : ℕ} (W : WireStacks n) (idx : ℕ) : WireStacks n :=
  match W[idx]? with
  | none => W
  | some [] => W
  | some [_] => W.eraseIdx idx
  | some (_ :: y :: t) => W.set idx (y :: t)

/-- Replays a sequence of stack-pop indices on an initial `WireStacks` state. -/
def replayWires {n : ℕ} (W : WireStacks n) (picks : List ℕ) : WireStacks n :=
  picks.foldl popWireAt W

/-- Projects each wire stack onto its `L₁`-comparator block-color list for the Cubes game. -/
def cubeProjection {n : ℕ} (L₁ : KCompLayer n) (W : WireStacks n) : CubesState :=
  W.map (List.map L₁.block)

/-- Wire-stack invariant with respect to the first layer `L₀`: every stack is nonempty,
no wire occurs twice across all stacks, and each stack equals `((L₀.blockList b).take r).reverse`
for some `L₀`-block `b` and `1 ≤ r ≤ L₀.blockSize b`. -/
def WireValid {n : ℕ} (L₀ : KCompLayer n) (W : WireStacks n) : Prop :=
  (∀ s ∈ W, s ≠ []) ∧
  W.flatten.Nodup ∧
  (∀ s ∈ W, ∃ b r : ℕ, 1 ≤ r ∧ r ≤ L₀.blockSize b ∧ s = ((L₀.blockList b).take r).reverse)

-- Helper: `List.eraseIdx` commutes with `List.map`.
private theorem list_eraseIdx_map {α β : Type*} (f : α → β) (l : List α) (i : ℕ) :
    (l.eraseIdx i).map f = (l.map f).eraseIdx i := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ k => simp [ih k]

-- Helper: `List.set` commutes with `List.map`.
private theorem list_set_map {α β : Type*} (f : α → β) (l : List α) (i : ℕ) (v : α) :
    (l.set i v).map f = (l.map f).set i (f v) := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ k => simp [ih k]

-- Helper: `popWireAt` commutes with projecting wires to `L₁`-block colors.
private theorem cubeProjection_popWireAt {n : ℕ} (L₁ : KCompLayer n) (W : WireStacks n)
    {idx : ℕ} (hidx : idx < W.length) (hne : W[idx]'hidx ≠ []) :
    cubeProjection L₁ (popWireAt W idx) = popAt (cubeProjection L₁ W) idx := by
  have hidx' : idx < (cubeProjection L₁ W).length := by simpa [cubeProjection] using hidx
  have hget : (cubeProjection L₁ W)[idx]'hidx' = (W[idx]'hidx).map L₁.block := by
    simp [cubeProjection]
  cases hs : W[idx]'hidx with
  | nil => exact absurd hs hne
  | cons a t =>
    cases t with
    | nil =>
      simp only [popWireAt, List.getElem?_eq_getElem hidx, hs, popAt,
        List.getElem?_eq_getElem hidx', hget, List.map_cons, List.map_nil]
      exact list_eraseIdx_map _ _ _
    | cons b t' =>
      simp only [popWireAt, List.getElem?_eq_getElem hidx, hs, popAt,
        List.getElem?_eq_getElem hidx', hget, List.map_cons]
      exact list_set_map _ _ _ _

-- Helper: `replayWires` commutes with `cubeProjection` along any valid trace.
private theorem cubeProjection_replayWires {n : ℕ} (L₁ : KCompLayer n) (W : WireStacks n)
    (picks : List ℕ) :
    cubeProjection L₁ (replayWires W picks) = replayCubes (cubeProjection L₁ W) picks := by
  induction picks generalizing W with
  | nil => rfl
  | cons idx rest ih =>
    simp only [replayWires, replayCubes, List.foldl_cons] at ih ⊢
    by_cases hidx : idx < W.length
    · by_cases hne : W[idx]'hidx = []
      · have hp1 : popWireAt W idx = W := by
          simp [popWireAt, List.getElem?_eq_getElem hidx, hne]
        have hidx' : idx < (cubeProjection L₁ W).length := by simpa [cubeProjection] using hidx
        have hne' : (cubeProjection L₁ W)[idx]'hidx' = [] := by
          simp [cubeProjection, hne]
        have hp2 : popAt (cubeProjection L₁ W) idx = cubeProjection L₁ W := by
          simp [popAt, List.getElem?_eq_getElem hidx', hne']
        rw [hp1, hp2]
        exact ih W
      · rw [← cubeProjection_popWireAt L₁ W hidx hne]
        exact ih (popWireAt W idx)
    · have hp1 : popWireAt W idx = W := by
        have hnone : W[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hidx)
        simp [popWireAt, hnone]
      have hidx' : ¬ idx < (cubeProjection L₁ W).length := by simpa [cubeProjection] using hidx
      have hp2 : popAt (cubeProjection L₁ W) idx = cubeProjection L₁ W := by
        have hnone : (cubeProjection L₁ W)[idx]? = none :=
          List.getElem?_eq_none (Nat.le_of_not_lt hidx')
        simp [popAt, hnone]
      rw [hp1, hp2]
      exact ih W

-- Helper: popping `W[idx][0]` shifts `W.flatten` by a permutation removing `(W[idx]'hidx)[0]`.
private theorem flatten_popWireAt_perm {n : ℕ} (W : WireStacks n) {idx : ℕ}
    (hidx : idx < W.length) (hne : W[idx]'hidx ≠ []) :
    ((W[idx]'hidx)[0]'(List.length_pos_of_ne_nil hne) :: (popWireAt W idx).flatten).Perm
      W.flatten := by
  induction W generalizing idx with
  | nil => simp at hidx
  | cons s rest ih =>
    cases idx with
    | zero =>
      cases s with
      | nil => exact absurd rfl hne
      | cons a t =>
        cases t with
        | nil => simp [popWireAt]
        | cons y t' => simp [popWireAt]
    | succ k =>
      have hk : k < rest.length := by simp only [List.length_cons] at hidx; omega
      have hne_k : rest[k]'hk ≠ [] := hne
      have hp : popWireAt (s :: rest) (k + 1) = s :: popWireAt rest k := by
        cases hr : rest[k]'hk with
        | nil => exact absurd hr hne_k
        | cons a t =>
          cases t with
          | nil => simp [popWireAt, List.getElem?_eq_getElem hk, hr]
          | cons y t' => simp [popWireAt, List.getElem?_eq_getElem hk, hr]
      rw [hp]
      simp only [List.flatten_cons, List.getElem_cons_succ]
      have hperm := ih hk hne_k
      exact (List.perm_middle.symm).trans (hperm.append_left s)

-- Helper: popping `W[idx]` flips `wireAssign W` on `W[idx][0]` from `false` to `true`.
private theorem wireAssign_popWireAt {n : ℕ} {W : WireStacks n} (hnd : W.flatten.Nodup)
    {idx : ℕ} (hidx : idx < W.length) (hne : W[idx]'hidx ≠ []) :
    let w0 := (W[idx]'hidx)[0]'(List.length_pos_of_ne_nil hne)
    wireAssign W w0 = false ∧
    wireAssign (popWireAt W idx) = Function.update (wireAssign W) w0 true := by
  intro w0
  have hperm := flatten_popWireAt_perm W hidx hne
  have hnd' : (w0 :: (popWireAt W idx).flatten).Nodup := hperm.nodup_iff.mpr hnd
  have hw0_not : w0 ∉ (popWireAt W idx).flatten := (List.nodup_cons.mp hnd').1
  have hw0_in : w0 ∈ W.flatten := hperm.subset List.mem_cons_self
  refine ⟨by simp [wireAssign, hw0_in], ?_⟩
  funext w
  by_cases hw : w = w0
  · subst hw; simp [wireAssign, hw0_not]
  · rw [Function.update_of_ne hw]
    simp only [wireAssign]
    have hm : w ∈ (popWireAt W idx).flatten ↔ w ∈ W.flatten := by
      constructor
      · intro h; exact hperm.subset (List.mem_cons_of_mem _ h)
      · intro h
        rcases List.mem_cons.mp (hperm.symm.subset h) with rfl | hmem
        · exact absurd rfl hw
        · exact hmem
    simp [hm]

-- Helper: `popWireAt` preserves `WireValid L₀`.
private theorem wireValid_popWireAt {n : ℕ} {L₀ : KCompLayer n} {W : WireStacks n}
    (hv : WireValid L₀ W) {idx : ℕ} (hidx : idx < W.length) :
    WireValid L₀ (popWireAt W idx) := by
  have hne : W[idx]'hidx ≠ [] := hv.1 _ (List.getElem_mem hidx)
  have hperm := flatten_popWireAt_perm W hidx hne
  have hnd' : (popWireAt W idx).flatten.Nodup := (hperm.nodup_iff.mpr hv.2.1).of_cons
  cases hs : W[idx]'hidx with
  | nil => exact absurd hs hne
  | cons a t =>
    cases t with
    | nil =>
      have hp : popWireAt W idx = W.eraseIdx idx := by
        simp [popWireAt, List.getElem?_eq_getElem hidx, hs]
      rw [hp] at hnd' ⊢
      exact ⟨fun s hs' => hv.1 s (List.eraseIdx_subset hs'), hnd',
        fun s hs' => hv.2.2 s (List.eraseIdx_subset hs')⟩
    | cons y t' =>
      have hp : popWireAt W idx = W.set idx (y :: t') := by
        simp [popWireAt, List.getElem?_eq_getElem hidx, hs]
      have hs_rep := hv.2.2 _ (List.getElem_mem hidx)
      rcases hs_rep with ⟨b, r, hr1, hrb, hseq⟩
      have hlen_r : (W[idx]'hidx).length = r := by
        rw [hseq, List.length_reverse, List.length_take, L₀.blockList_length b]
        exact Nat.min_eq_left hrb
      have hr2 : 2 ≤ r := by
        rw [← hlen_r, hs]; simp
      have htake_eq : ((L₀.blockList b).take r) =
          (L₀.blockList b).take (r - 1) ++ [(L₀.blockList b)[r - 1]'(by
            rw [L₀.blockList_length b]; omega)] := by
        nth_rw 1 [show r = (r - 1) + 1 by omega]
        rw [List.take_add_one,
          List.getElem?_eq_getElem (by rw [L₀.blockList_length b]; omega),
          Option.toList_some]
      have hrev_eq : a :: y :: t' =
          (L₀.blockList b)[r - 1]'(by rw [L₀.blockList_length b]; omega) ::
          ((L₀.blockList b).take (r - 1)).reverse := by
        rw [← hs, hseq, htake_eq, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
      have hyt_eq : y :: t' = ((L₀.blockList b).take (r - 1)).reverse :=
        congrArg List.tail hrev_eq
      rw [hp] at hnd' ⊢
      refine ⟨fun s hs' => ?_, hnd', fun s hs' => ?_⟩
      · rcases mem_list_set hs' with hm | rfl
        · exact hv.1 s hm
        · exact List.cons_ne_nil _ _
      · rcases mem_list_set hs' with hm | rfl
        · exact hv.2.2 s hm
        · exact ⟨b, r - 1, by omega, by omega, hyt_eq⟩

-- Helper: under `WireValid L₀ W`, `L₀.eval (wireAssign W) = wireAssign W`.
private theorem eval_wireAssign_eq_self {n : ℕ} {L₀ : KCompLayer n} {W : WireStacks n}
    (hv : WireValid L₀ W) : L₀.eval (wireAssign W) = wireAssign W := by
  refine L₀.eval_of_block_monotone (wireAssign W) fun i j hij_b hij => ?_
  by_cases hj : wireAssign W j = true
  · simp [hj]
  · have hj_f : wireAssign W j = false := Bool.eq_false_of_not_eq_true hj
    have hj_in : j ∈ W.flatten := by
      simp only [wireAssign, decide_eq_false_iff_not, not_not] at hj_f
      exact hj_f
    rcases List.mem_flatten.mp hj_in with ⟨s, hs_W, hj_s⟩
    rcases hv.2.2 s hs_W with ⟨b, r, hr1, hrb, hseq⟩
    have hj_take : j ∈ (L₀.blockList b).take r := by
      rw [hseq, List.mem_reverse] at hj_s; exact hj_s
    rcases List.mem_take_iff_getElem.mp hj_take with ⟨kj, hkj, rfl⟩
    have hkj_len : kj < (L₀.blockList b).length := by
      rw [L₀.blockList_length b]; omega
    have hb_eq : L₀.block ((L₀.blockList b)[kj]'hkj_len) = b :=
      (L₀.mem_blockList b _).mp (List.getElem_mem hkj_len)
    have hbi : L₀.block i = b := hij_b.trans hb_eq
    have hrank_eq : L₀.rankInBlock ((L₀.blockList b)[kj]'hkj_len) = kj := by
      have hlen_rk : L₀.rankInBlock ((L₀.blockList b)[kj]'hkj_len) < (L₀.blockList b).length := by
        rw [L₀.blockList_length b]
        have hrk := L₀.rankInBlock_lt_blockSize ((L₀.blockList b)[kj]'hkj_len)
        rwa [hb_eq] at hrk
      have heq_el : (L₀.blockList b)[L₀.rankInBlock ((L₀.blockList b)[kj]'hkj_len)]'hlen_rk =
          (L₀.blockList b)[kj]'hkj_len := by
        have hbl := L₀.blockList_getElem_rankInBlock ((L₀.blockList b)[kj]'hkj_len)
        simpa [hb_eq] using hbl
      exact (List.Nodup.getElem_inj_iff (L₀.blockList_nodup b)).mp heq_el
    have hrank_le : L₀.rankInBlock i ≤ kj := by
      rw [← hrank_eq]
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_of_lt ((L₀.rankInBlock_lt_iff hij_b).mpr hlt)
    have hri_lt : L₀.rankInBlock i < r := by omega
    have hri_len : L₀.rankInBlock i < (L₀.blockList b).length := by
      rw [L₀.blockList_length b]; omega
    have hi_take : i ∈ (L₀.blockList b).take r := by
      refine List.mem_take_iff_getElem.mpr ⟨L₀.rankInBlock i, by simp [hri_lt, hri_len], ?_⟩
      have hbl := L₀.blockList_getElem_rankInBlock i
      simpa [hbi] using hbl
    have hi_s : i ∈ s := by rw [hseq, List.mem_reverse]; exact hi_take
    have hi_in : i ∈ W.flatten := List.mem_flatten.mpr ⟨s, hs_W, hi_s⟩
    have hi_f : wireAssign W i = false := by simp [wireAssign, hi_in]
    rw [hi_f]
    exact Bool.false_le _

-- Helper: any top color `c ∈ topColors (cubeProjection L₁ W)` grants access to a wire `out_c` in
-- `L₁.blockWires c` at layer `2` of `[L₀, L₁, L₂]`.
private theorem access_at_two_of_mem_topColors {n : ℕ} (L₀ L₁ L₂ : KCompLayer n)
    {W : WireStacks n} (hv : WireValid L₀ W)
    {c : ℕ} (hc : c ∈ topColors (cubeProjection L₁ W)) :
    ∃ out : Fin n, L₁.block out = c ∧ HasAccess [L₀, L₁, L₂] 2 out (wireAssign W) := by
  have hne_proj : ∀ s ∈ cubeProjection L₁ W, s ≠ [] := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨w, hw, rfl⟩
    simp [hv.1 w hw]
  rcases (mem_topColors_iff hne_proj c).mp hc with ⟨idx, hidx', hhd⟩
  have hidx : idx < W.length := by simpa [cubeProjection] using hidx'
  have hw_ne : W[idx]'hidx ≠ [] := hv.1 _ (List.getElem_mem hidx)
  let j := (W[idx]'hidx)[0]'(List.length_pos_of_ne_nil hw_ne)
  have hj_blk : L₁.block j = c := by
    have hget_proj : (cubeProjection L₁ W)[idx]'hidx' = (W[idx]'hidx).map L₁.block := by
      simp [cubeProjection]
    cases hs : W[idx]'hidx with
    | nil => exact absurd hs hw_ne
    | cons a t =>
      simp only [hget_proj, hs, List.map_cons, List.head?_cons, Option.some.injEq] at hhd
      simpa [j, hs] using hhd
  rcases wireAssign_popWireAt hv.2.1 hidx hw_ne with ⟨hj0, hupd⟩
  have hv_next : WireValid L₀ (popWireAt W idx) := wireValid_popWireAt hv hidx
  have heval_L0_0 : L₀.eval (wireAssign W) = wireAssign W := eval_wireAssign_eq_self hv
  have heval_L0_1 : L₀.eval (Function.update (wireAssign W) j true) =
      Function.update (wireAssign W) j true := by
    rw [← hupd]
    exact eval_wireAssign_eq_self hv_next
  set S := (L₁.blockWires c).filter (fun w => wireAssign W w = false)
  have hj_S : j ∈ S := Finset.mem_filter.mpr ⟨(L₁.mem_blockWires c j).mpr hj_blk, hj0⟩
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j, hj_S⟩
  have hS_le : S.card ≤ L₁.blockSize c := Finset.card_filter_le _ _
  rcases L₁.rankInBlock_surj_on_block c (S.card - 1) (by omega) with ⟨out, hout_bw, hout_rk⟩
  have hout_blk : L₁.block out = c := (L₁.mem_blockWires c out).mp hout_bw
  have hpref0 : KCompNet.evalPrefix ([L₀, L₁, L₂] : KCompNet n) 2 (wireAssign W) out = false := by
    rw [KCompNet.evalPrefix_succ ([L₀, L₁, L₂] : KCompNet n) (a := 1) (ha := by simp [KCompNet.depth]),
      KCompNet.evalPrefix_succ ([L₀, L₁, L₂] : KCompNet n) (a := 0) (ha := by simp [KCompNet.depth]),
      KCompNet.evalPrefix_zero]
    change L₁.eval (L₀.eval (wireAssign W)) out = false
    rw [heval_L0_0, L₁.eval_bool_eq_decide, hout_blk, hout_rk]
    change decide (S.card ≤ S.card - 1) = false
    exact decide_eq_false (by omega)
  have hpref1 : KCompNet.evalPrefix ([L₀, L₁, L₂] : KCompNet n) 2
      (Function.update (wireAssign W) j true) out = true := by
    rw [KCompNet.evalPrefix_succ ([L₀, L₁, L₂] : KCompNet n) (a := 1) (ha := by simp [KCompNet.depth]),
      KCompNet.evalPrefix_succ ([L₀, L₁, L₂] : KCompNet n) (a := 0) (ha := by simp [KCompNet.depth]),
      KCompNet.evalPrefix_zero]
    change L₁.eval (L₀.eval (Function.update (wireAssign W) j true)) out = true
    rw [heval_L0_1, L₁.eval_bool_eq_decide, hout_blk, hout_rk]
    have hS_upd : (L₁.blockWires c).filter (fun w => Function.update (wireAssign W) j true w = false) =
        S.erase j := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase, S]
      by_cases hwj : w = j
      · subst hwj; simp
      · simp [hwj]
    rw [hS_upd, Finset.card_erase_of_mem hj_S]
    exact decide_eq_true le_rfl
  exact ⟨out, hout_blk, hpref0, j, hj0, hpref1⟩

-- Helper: `CondB (cubeProjection L₁ W)` forces at least `2` accessible cells at layer `2`.
private theorem two_le_accessCells_of_condB {n : ℕ} (L₀ L₁ L₂ : KCompLayer n)
    {W : WireStacks n} (hv : WireValid L₀ W) (hB : CondB (cubeProjection L₁ W)) :
    2 ≤ (accessCells ([L₀, L₁, L₂] : KCompNet n) 2 (wireAssign W)).card := by
  unfold CondB at hB
  have hcard : 1 < (topColors (cubeProjection L₁ W)).card := by omega
  rcases Finset.one_lt_card.mp hcard with ⟨c₁, hc₁, c₂, hc₂, hcne⟩
  rcases access_at_two_of_mem_topColors L₀ L₁ L₂ hv hc₁ with ⟨w₁, hw₁_b, hw₁_acc⟩
  rcases access_at_two_of_mem_topColors L₀ L₁ L₂ hv hc₂ with ⟨w₂, hw₂_b, hw₂_acc⟩
  have hwne : w₁ ≠ w₂ := fun e => hcne (hw₁_b.symm.trans ((congrArg L₁.block e).trans hw₂_b))
  have hm1 : w₁ ∈ accessCells ([L₀, L₁, L₂] : KCompNet n) 2 (wireAssign W) := by
    simp only [accessCells, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hw₁_acc
  have hm2 : w₂ ∈ accessCells ([L₀, L₁, L₂] : KCompNet n) 2 (wireAssign W) := by
    simp only [accessCells, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hw₂_acc
  have hsub : ({w₁, w₂} : Finset (Fin n)) ⊆
      accessCells ([L₀, L₁, L₂] : KCompNet n) 2 (wireAssign W) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hm1
    · rw [Finset.mem_singleton.mp hw]; exact hm2
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hwne] at h2
  exact h2

-- Helper: flattening `cubeProjection L₁ W` equals mapping `L₁.block` over `W.flatten`.
private theorem cubeProjection_flatten {n : ℕ} (L₁ : KCompLayer n) (W : WireStacks n) :
    (cubeProjection L₁ W).flatten = W.flatten.map L₁.block := by
  unfold cubeProjection
  induction W with
  | nil => rfl
  | cons s r ih =>
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]

-- Helper: `colorCount c st` equals `st.flatten.count c`.
private theorem colorCount_eq_flatten_count (c : ℕ) (st : CubesState) :
    colorCount c st = st.flatten.count c := by
  unfold colorCount
  induction st with
  | nil => rfl
  | cons s r ih =>
    rw [List.map_cons, List.sum_cons, List.flatten_cons, List.count_append, ih]

-- Helper: `totalCubes st` equals `st.flatten.length`.
private theorem totalCubes_eq_flatten_length (st : CubesState) :
    totalCubes st = st.flatten.length := by
  unfold totalCubes
  induction st with
  | nil => rfl
  | cons s r ih =>
    rw [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, ih]

/-- **DKP '23 Theorem 8 Lower Bound (`dkp23_depth3_lower_bound`):**
every depth-`≤ 3` `k`-sorting network on `n ≥ 3` wires must have arity at least `⌈n / 2⌉`. -/
theorem dkp23_depth3_lower_bound {n : ℕ} (hn : 3 ≤ n) {N : KCompNet n}
    (hN : IsKSortingNet N) (hd : N.depth ≤ 3) :
    (n + 1) / 2 ≤ N.arity := by
  by_cases hd2 : N.depth ≤ 2
  · have heq := dkp23_prop7_depth_le_two_eq_n hN hd2
    omega
  · have hd3 : N.depth = 3 := by omega
    rw [KCompNet.depth] at hd3
    rcases N with _ | ⟨L₀, N1⟩; · simp at hd3
    rcases N1 with _ | ⟨L₁, N2⟩; · simp at hd3
    rcases N2 with _ | ⟨L₂, N3⟩; · simp at hd3
    have hN3 : N3 = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hd3; omega)
    subst hN3
    by_contra har_lt
    set m : ℕ := (n + 1) / 2
    have hm2 : 2 ≤ m := by dsimp [m]; omega
    have har_le : KCompNet.arity ([L₀, L₁, L₂] : KCompNet n) ≤ m - 1 := by omega
    have hL0_le : L₀.arity ≤ m - 1 :=
      le_trans (KCompNet.layer_arity_le (N := ([L₀, L₁, L₂] : KCompNet n)) List.mem_cons_self)
        har_le
    have hL1_le : L₁.arity ≤ m - 1 :=
      le_trans (KCompNet.layer_arity_le (N := ([L₀, L₁, L₂] : KCompNet n))
        (List.mem_cons_of_mem L₀ List.mem_cons_self)) har_le
    let bList : List ℕ := (Finset.univ.image L₀.block).toList
    have hbList_nd : bList.Nodup := Finset.nodup_toList _
    let W₀ : WireStacks n := bList.map (fun b => (L₀.blockList b).reverse)
    have hW₀_ne : ∀ s ∈ W₀, s ≠ [] := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨b, hb, rfl⟩
      have hb_img : b ∈ Finset.univ.image L₀.block := Finset.mem_toList.mp hb
      rcases Finset.mem_image.mp hb_img with ⟨i, _, rfl⟩
      intro hemp
      have hlen := congrArg List.length hemp
      simp only [List.length_reverse, List.length_nil, L₀.blockList_length] at hlen
      have hpos : 0 < L₀.blockSize (L₀.block i) :=
        Finset.card_pos.mpr ⟨i, by simp⟩
      omega
    have hW₀_flat_perm : W₀.flatten.Perm (List.finRange n) := by
      refine List.perm_of_nodup_nodup_toFinset_eq ?_ (List.nodup_finRange n) ?_
      · rw [List.nodup_flatten]
        refine ⟨?_, ?_⟩
        · intro s hs
          rcases List.mem_map.mp hs with ⟨b, _, rfl⟩
          exact List.nodup_reverse.mpr (L₀.blockList_nodup b)
        · have hmap_pw : (bList.map (fun b => (L₀.blockList b).reverse)).Pairwise
              (fun s₁ s₂ => ∀ x ∈ s₁, x ∉ s₂) := by
            rw [List.pairwise_map]
            refine hbList_nd.pairwise_of_forall_ne fun b₁ _ b₂ _ hbne x hx1 hx2 => ?_
            rw [List.mem_reverse, L₀.mem_blockList] at hx1 hx2
            exact hbne (hx1.symm.trans hx2)
          exact hmap_pw.imp fun h => List.disjoint_left.mpr h
      · ext w
        simp only [List.mem_toFinset, List.mem_flatten, List.mem_finRange, iff_true, W₀]
        refine ⟨(L₀.blockList (L₀.block w)).reverse,
          List.mem_map.mpr ⟨L₀.block w, Finset.mem_toList.mpr (Finset.mem_image.mpr
            ⟨w, Finset.mem_univ w, rfl⟩), rfl⟩, ?_⟩
        rw [List.mem_reverse, L₀.mem_blockList]
    have hW₀_nd : W₀.flatten.Nodup :=
      hW₀_flat_perm.nodup_iff.mpr (List.nodup_finRange n)
    have hW₀_valid : WireValid L₀ W₀ := by
      refine ⟨hW₀_ne, hW₀_nd, fun s hs => ?_⟩
      rcases List.mem_map.mp hs with ⟨b, hb, rfl⟩
      have hb_img : b ∈ Finset.univ.image L₀.block := Finset.mem_toList.mp hb
      rcases Finset.mem_image.mp hb_img with ⟨i, _, rfl⟩
      have hpos : 1 ≤ L₀.blockSize (L₀.block i) :=
        Finset.card_pos.mpr ⟨i, by simp⟩
      refine ⟨L₀.block i, L₀.blockSize (L₀.block i), hpos, le_rfl, ?_⟩
      rw [← L₀.blockList_length, List.take_length]
    let st₀ := cubeProjection L₁ W₀
    have hst₀_vb : ValidBounds m st₀ := by
      refine ⟨fun s hs => ?_, fun c => ?_⟩
      · rcases List.mem_map.mp hs with ⟨w, hw, rfl⟩
        refine ⟨by simp [hW₀_ne w hw], ?_⟩
        rcases hW₀_valid.2.2 w hw with ⟨b, r, _, hrb, rfl⟩
        simp only [List.length_map, List.length_reverse, List.length_take, L₀.blockList_length]
        exact le_trans (min_le_of_left_le hrb) (le_trans (L₀.blockSize_all_le_arity b) hL0_le)
      · rw [colorCount_eq_flatten_count, cubeProjection_flatten]
        have hcnt_perm : (W₀.flatten.map L₁.block).count c = ((List.finRange n).map L₁.block).count c :=
          (hW₀_flat_perm.map L₁.block).count_eq c
        rw [hcnt_perm]
        have hcnt_bs : ((List.finRange n).map L₁.block).count c = L₁.blockSize c := by
          have hcf : ∀ l : List (Fin n), (l.map L₁.block).count c =
              (l.filter (fun w => decide (L₁.block w = c))).length := by
            intro l; induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons, List.filter_cons, List.count_cons]
              by_cases h : L₁.block a = c
              · subst h; simp [ih]
              · simp [beq_iff_eq, h, ih]
          rw [hcf, show (List.finRange n).filter (fun w => decide (L₁.block w = c)) = L₁.blockList c from rfl,
            L₁.blockList_length c]
        rw [hcnt_bs]
        exact le_trans (L₁.blockSize_all_le_arity c) hL1_le
    have hst₀_tot : totalCubes st₀ = n := by
      rw [totalCubes_eq_flatten_length, cubeProjection_flatten, List.length_map,
        hW₀_flat_perm.length_eq, List.length_finRange]
    have hm_tot : 2 * m - 1 ≤ totalCubes st₀ := by rw [hst₀_tot]; dsimp [m]; omega
    rcases dkp23_lemma9_cubes_prep hm2 hst₀_vb hm_tot with
      ⟨picks₁, _, hsteps₁, hA₁, hB₁, htot₁⟩
    let W₁ := replayWires W₀ picks₁
    have hW₁_valid : WireValid L₀ W₁ := by
      have hrep : ∀ (p : List ℕ) (W : WireStacks n),
          (∀ (t : ℕ) (ht : t < p.length),
            CubeStepAt (p[t]'ht) (replayCubes (cubeProjection L₁ W) (p.take t))
              (replayCubes (cubeProjection L₁ W) (p.take (t + 1)))) →
          WireValid L₀ W → WireValid L₀ (replayWires W p) := by
        intro p
        induction p with
        | nil => intro W _ h; simpa [replayWires] using h
        | cons i rest ih =>
          intro W hst hW
          have hst0 := hst 0 (by simp)
          simp only [List.take_zero, List.getElem_cons_zero, replayCubes,
            List.take_succ_cons] at hst0
          have hi : i < W.length := by simpa [cubeProjection] using hst0.1
          have hW' := wireValid_popWireAt hW hi
          have hst_rest : ∀ (t : ℕ) (ht : t < rest.length),
              CubeStepAt (rest[t]'ht) (replayCubes (cubeProjection L₁ (popWireAt W i)) (rest.take t))
                (replayCubes (cubeProjection L₁ (popWireAt W i)) (rest.take (t + 1))) := by
            intro t ht
            rw [cubeProjection_popWireAt L₁ W hi (hW.1 _ (List.getElem_mem hi))]
            have ht' := hst (t + 1) (by simp; omega)
            simp only [replayCubes, List.take_succ_cons, List.getElem_cons_succ] at ht'
            exact ht'
          simpa [replayWires] using ih (popWireAt W i) hst_rest hW'
      exact hrep picks₁ W₀ hsteps₁ hW₀_valid
    have hst₁_eq : cubeProjection L₁ W₁ = replayCubes st₀ picks₁ :=
      cubeProjection_replayWires L₁ W₀ picks₁
    rw [← hst₁_eq] at hA₁ hB₁ htot₁
    rcases dkp23_lemma10_cubes_run hm2 hA₁ hB₁ (by omega) with
      ⟨picks₂, hlen₂, hsteps₂, hinv₂, htot₂⟩
    have hW₂_step : ∀ (t : ℕ), t ≤ picks₂.length →
        WireValid L₀ (replayWires W₁ (picks₂.take t)) := by
      intro t ht
      induction t with
      | zero => simpa [replayWires] using hW₁_valid
      | succ k ih =>
        have hk : k < picks₂.length := Nat.lt_of_succ_le ht
        have ihW := ih (Nat.le_of_lt hk)
        have hstep_k := hsteps₂ k hk
        rw [← cubeProjection_replayWires] at hstep_k
        have htake : picks₂.take (k + 1) = picks₂.take k ++ [picks₂[k]'hk] :=
          List.take_add_one.trans (by rw [List.getElem?_eq_getElem hk, Option.toList_some])
        have hrep_app : replayWires W₁ (picks₂.take (k + 1)) =
            popWireAt (replayWires W₁ (picks₂.take k)) (picks₂[k]'hk) := by
          simp only [replayWires, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hrep_app]
        have hidx_k : picks₂[k]'hk < (replayWires W₁ (picks₂.take k)).length := by
          simpa [cubeProjection] using hstep_k.1
        exact wireValid_popWireAt ihW hidx_k
    let ws : List (WireStacks n) :=
      (List.range (picks₂.length + 1)).map (fun t => replayWires W₁ (picks₂.take t))
    let xs : List (Fin n → Bool) := ws.map wireAssign
    have hxs_ne : xs ≠ [] := by simp [xs, ws]
    have hxs_len : m ≤ xs.length := by
      simp only [xs, ws, List.length_map, List.length_range, hlen₂]
      omega
    have hxs_branch : ∀ i (hi : i + 1 < xs.length),
        IsZeroToOneStep (xs[i]'(by omega)) (xs[i + 1]'hi) := by
      intro i hi
      have hi_lt : i < picks₂.length := by
        simp only [xs, ws, List.length_map, List.length_range] at hi; omega
      have hget0 : xs[i]'(by omega) = wireAssign (replayWires W₁ (picks₂.take i)) := by
        simp [xs, ws]
      have hget1 : xs[i + 1]'hi = wireAssign (replayWires W₁ (picks₂.take (i + 1))) := by
        simp [xs, ws]
      have htake : picks₂.take (i + 1) = picks₂.take i ++ [picks₂[i]'hi_lt] :=
        List.take_add_one.trans (by rw [List.getElem?_eq_getElem hi_lt, Option.toList_some])
      have hrep_app : replayWires W₁ (picks₂.take (i + 1)) =
          popWireAt (replayWires W₁ (picks₂.take i)) (picks₂[i]'hi_lt) := by
        simp only [replayWires, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hget0, hget1, hrep_app]
      have hWi := hW₂_step i (Nat.le_of_lt hi_lt)
      have hstep_i := hsteps₂ i hi_lt
      rw [← cubeProjection_replayWires] at hstep_i
      have hidx_i : picks₂[i]'hi_lt < (replayWires W₁ (picks₂.take i)).length := by
        simpa [cubeProjection] using hstep_i.1
      have hne_i : (replayWires W₁ (picks₂.take i))[picks₂[i]'hi_lt]'hidx_i ≠ [] :=
        hWi.1 _ (List.getElem_mem hidx_i)
      rcases wireAssign_popWireAt hWi.2.1 hidx_i hne_i with ⟨hj0, hupd⟩
      exact ⟨_, hj0, hupd⟩
    have hxs_acc : ∀ i (hi : i < xs.length),
        2 ≤ (accessCells ([L₀, L₁, L₂] : KCompNet n)
          (KCompNet.depth ([L₀, L₁, L₂] : KCompNet n) - 1) (xs[i]'hi)).card := by
      intro i hi
      have hi_le : i ≤ picks₂.length := by
        simp only [xs, ws, List.length_map, List.length_range] at hi; omega
      have hget : xs[i]'hi = wireAssign (replayWires W₁ (picks₂.take i)) := by
        simp [xs, ws]
      have hWi := hW₂_step i hi_le
      have hBi := (hinv₂ i hi_le).2
      rw [← cubeProjection_replayWires] at hBi
      rw [hget]
      have hdep2 : KCompNet.depth ([L₀, L₁, L₂] : KCompNet n) - 1 = 2 := by
        simp [KCompNet.depth]
      rw [hdep2]
      exact two_le_accessCells_of_condB L₀ L₁ L₂ hWi hBi
    rcases dkp23_lemma6_growing_branch hN hxs_ne hxs_branch hxs_acc with ⟨_, _, _, hxs_arity⟩
    omega

/-- **DKP '23 Theorem 8 (`dkp23_theorem8_depth3_exact`):**
exact optimal arity for depth-`3` `k`-sorting networks on `n` wires (`[DKP23-E2]`-corrected):
- for every `n ≥ 1`, there exists a depth-`≤ 3` sorting network with arity `≤ max ⌈n / 2⌉ (min n 2)`;
- for `n = 2`, arity `2` is exact (`arity 1` is impossible);
- for every `n ≥ 3`, `⌈n / 2⌉` is optimal (both achievable and required). -/
theorem dkp23_theorem8_depth3_exact :
    (∀ n : ℕ, 1 ≤ n → ∃ N : KCompNet n, IsKSortingNet N ∧ N.depth ≤ 3 ∧
      N.arity ≤ max ((n + 1) / 2) (min n 2)) ∧
    (¬ ∃ N : KCompNet 2, IsKSortingNet N ∧ N.arity ≤ 1) ∧
    (∀ n : ℕ, 3 ≤ n →
      (∃ N : KCompNet n, IsKSortingNet N ∧ N.depth ≤ 3 ∧ N.arity ≤ (n + 1) / 2) ∧
      (∀ N : KCompNet n, IsKSortingNet N → N.depth ≤ 3 → (n + 1) / 2 ≤ N.arity)) := by
  refine ⟨fun n _ => dkp23_depth3_upper_bound n,
    fun ⟨N, hN, har⟩ => absurd (dkp23_n2_arity1_impossible hN) (by omega),
    fun n hn => ⟨?_, ?_⟩⟩
  · rcases dkp23_depth3_upper_bound n with ⟨N, hN, hd, har⟩
    have hmax : max ((n + 1) / 2) (min n 2) = (n + 1) / 2 := by omega
    exact ⟨N, hN, hd, hmax ▸ har⟩
  · intro N hN hd
    exact dkp23_depth3_lower_bound hn hN hd

end WireStackReduction

end PNP.DKP23Depth3CubesAndExactArityCore

