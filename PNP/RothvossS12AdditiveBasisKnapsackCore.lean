/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RothvossS12ChvatalClosureCore

/-!
# Additive Bases, Padded Knapsack Weights, Ratio-Sort Lemma 5, and Appendix Bounds

This module builds Section 4, Section 6's positive even-parity knapsack weight construction, and
Appendices A-B of Thomas Rothvoss and Laura Sanita, *"0/1 Polytopes with Quadratic Chvatal Rank"*
(*IPCO 2013*, `doi:10.1007/978-3-642-36694-9_30`; *Operations Research* 2017,
`doi:10.1287/opre.2016.1549`; `arXiv:1204.4753v1`), entirely over `Rat`, `Int`, and `Nat` on top
of `PNP.RothvossS12ChvatalClosureCore` with zero extra Mathlib imports.

## Main Components

1. **Additive Bases and Binary-Powers Basis (`Section 1`):**
   - `IsAdditiveBasis`, `IsIndexBasis`, and `binaryBasis`, with `binaryBasis_sum` and
     `binaryBasis_isAdditiveBasis` showing `{1, 2, ..., 2^t}` generates `{0, ..., 2^(t+1) - 1}`.
2. **Padded Even-Parity Knapsack Construction (`Section 2`):**
   - Positive even-parity weight construction `paddedWeights n m kb a` placing `a`, three disjoint
     copies of `binaryBasis (kb + 1)`, and `1`/`2` parity padding, yielding
     `paddedWeights_even_l1`, `||c||_1 <= 3 * m * D`, `100 * ||c||_infty <= ||c||_1`, three
     disjoint additive bases for `{0, ..., ||c||_infty}`, and `halfOnesVec n in knapsackIntHull c`
     via `even_basis_exists_half_subset`.
3. **Perturbation-Free Lemma 5 (`Section 3`):**
   - Weighted tail-average inequality `weighted_tail_avg_le`, Claim 6 central-window weight bound
     (`lem5_central_window_bound`, `<= (9/100) ||w||_1`), Claim 7 signed sum bound
     (`lem5_signed_sum_bound`, `>= (1/8) ||w||_1`), full Lemma 5 (`lem5_knapsack_lower_bound`),
     and the Diophantine approximation corollary (`lem5_critical_diophantine_approx`).
4. **Appendices A and B (`Section 4`):**
   - `lem10_critical_upper_bound`: `L_c(eps) <= n / eps` for `Ne c 0` and `0 < eps < 1/2`.
   - `lem11_allOnes_lower_bound`: `n / 2 < ||ctilde||_1` for `c = 1` and `Ne ctilde 0`.
-/

set_option autoImplicit false

namespace PNP.RothvossS12

open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore

/-! ## Section 1: Additive Bases and Binary-Powers Basis -/

section AdditiveBasis

/-- A weight vector `b : Fin k -> Nat` is an additive basis for `{0, ..., D}` when every
`s <= D` is the sum of a `0/1` subset `S <= Fin k`. -/
def IsAdditiveBasis {k : Nat} (b : Fin k -> Nat) (D : Nat) : Prop :=
  forall s : Nat, s <= D -> exists S : Finset (Fin k), Finset.sum S b = s

/-- An index subset `B : Finset (Fin n)` is an additive basis for `{0, ..., D}` under weights
`c : Fin n -> Nat` when every `s <= D` is a subset sum over `J <= B`. -/
def IsIndexBasis {n : Nat} (c : Fin n -> Nat) (B : Finset (Fin n)) (D : Nat) : Prop :=
  forall s : Nat, s <= D -> exists J : Finset (Fin n), J <= B /\ Finset.sum J c = s

/-- Concrete binary-powers basis `[1, 2, ..., 2^t]` of length `t + 1`. -/
def binaryBasis (t : Nat) : Fin (t + 1) -> Nat :=
  fun i => 2 ^ i.val

/-- Every entry of `binaryBasis t` is positive. -/
theorem binaryBasis_pos (t : Nat) (i : Fin (t + 1)) : 0 < binaryBasis t i :=
  Nat.pow_pos (by decide)

/-- Every entry of `binaryBasis t` is at most `2 ^ t`. -/
theorem binaryBasis_le (t : Nat) (i : Fin (t + 1)) : binaryBasis t i <= 2 ^ t :=
  Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.isLt)

/-- Total `l1` sum of `binaryBasis t` is `2 ^ (t + 1) - 1`. -/
theorem binaryBasis_sum (t : Nat) : l1NormNat (binaryBasis t) = 2 ^ (t + 1) - 1 := by
  induction t with
  | zero =>
    unfold l1NormNat binaryBasis
    decide
  | succ t ih =>
    unfold l1NormNat at ih
    unfold l1NormNat
    rw [Fin.sum_univ_castSucc]
    have hprefix : Finset.sum Finset.univ (fun i : Fin (t + 1) => binaryBasis (t + 1) i.castSucc) =
        Finset.sum Finset.univ (binaryBasis t) :=
      Finset.sum_congr rfl fun _ _ => rfl
    have hlast : binaryBasis (t + 1) (Fin.last (t + 1)) = 2 ^ (t + 1) := by
      simp [binaryBasis]
    have hpow1 : 1 <= 2 ^ (t + 1) := Nat.one_le_pow (t + 1) 2 (by decide)
    have hpow2 : 2 ^ (t + 2) = 2 ^ (t + 1) + 2 ^ (t + 1) := by
      rw [Nat.pow_succ]; ring
    rw [hprefix, ih, hlast]
    omega

/-- `binaryBasis t` is an additive basis for `{0, ..., 2 ^ (t + 1) - 1}`. -/
theorem binaryBasis_isAdditiveBasis (t : Nat) :
    IsAdditiveBasis (binaryBasis t) (2 ^ (t + 1) - 1) := by
  induction t with
  | zero =>
    intro s hs
    have h01 : s = 0 \/ s = 1 := by omega
    rcases h01 with rfl | rfl
    . refine Exists.intro EmptyCollection.emptyCollection ?_
      rw [Finset.sum_empty]
    . refine Exists.intro {0} ?_
      simp [binaryBasis]
  | succ t ih =>
    intro s hs
    by_cases hle : s <= 2 ^ (t + 1) - 1
    . cases ih s hle with | intro S hS =>
      refine Exists.intro (S.map Fin.castSuccEmb) ?_
      rw [Finset.sum_map]
      change Finset.sum S (binaryBasis t) = s
      exact hS
    . have hpow1 : 1 <= 2 ^ (t + 1) := Nat.one_le_pow (t + 1) 2 (by decide)
      have hpow2 : 2 ^ (t + 2) = 2 ^ (t + 1) + 2 ^ (t + 1) := by
        rw [Nat.pow_succ]; ring
      let s' : Nat := s - 2 ^ (t + 1)
      have hs' : s' <= 2 ^ (t + 1) - 1 := by omega
      cases ih s' hs' with | intro S hS =>
      let Smap : Finset (Fin (t + 2)) := S.map Fin.castSuccEmb
      have hnotmem : Not (Membership.mem Smap (Fin.last (t + 1))) := by
        intro hmem
        cases Finset.mem_map.mp hmem with | intro j hj =>
        have hj' : j.castSucc = Fin.last (t + 1) := hj.2
        have hlt := Fin.castSucc_lt_last j
        rw [hj'] at hlt
        exact Nat.lt_irrefl _ hlt
      refine Exists.intro (insert (Fin.last (t + 1)) Smap) ?_
      rw [Finset.sum_insert hnotmem, Finset.sum_map]
      have hsum_map : Finset.sum S (fun x => binaryBasis (t + 1) (Fin.castSuccEmb x)) = s' := by
        change Finset.sum S (binaryBasis t) = s'
        exact hS
      have hlast : binaryBasis (t + 1) (Fin.last (t + 1)) = 2 ^ (t + 1) := by
        simp [binaryBasis]
      rw [hsum_map, hlast]
      omega

/-- Pulling back an additive basis along an injective index embedding preserves `IsIndexBasis`. -/
theorem isIndexBasis_of_embed {k n : Nat} {c : Fin n -> Nat} {b : Fin k -> Nat} {D : Nat}
    (f : Fin k -> Fin n) (hf_inj : Function.Injective f) (B : Finset (Fin n))
    (hf_mem : forall i, Membership.mem B (f i)) (hf_eq : forall i, c (f i) = b i)
    (hb : IsAdditiveBasis b D) : IsIndexBasis c B D := by
  intro s hs
  cases hb s hs with | intro S hS =>
  refine Exists.intro (S.image f) (And.intro ?_ ?_)
  . intro y hy
    cases Finset.mem_image.mp hy with | intro i hi =>
    rw [<- hi.2]
    exact hf_mem i
  . rw [Finset.sum_image (fun x _ y _ hxy => hf_inj hxy)]
    calc Finset.sum S (fun i => c (f i))
        = Finset.sum S b := Finset.sum_congr rfl fun i _ => hf_eq i
      _ = s := hS

/-- An index basis for `{0, ..., D2}` is also an index basis for `{0, ..., D1}` when `D1 <= D2`. -/
theorem isIndexBasis_mono {n : Nat} {c : Fin n -> Nat} {B : Finset (Fin n)} {D1 D2 : Nat}
    (hD : D1 <= D2) (hB : IsIndexBasis c B D2) : IsIndexBasis c B D1 :=
  fun s hs => hB s (le_trans hs hD)

end AdditiveBasis

/-! ## Section 2: Padded Even-Parity Knapsack Construction and Greedy Half-Fill -/

section PaddedConstruction

/-- Coordinatewise raw weight before parity adjustment: `a`, then three copies of
`binaryBasis (kb + 1)`, then `1` padding. -/
def rawPadEntry (m kb : Nat) (a : Fin m -> Nat) (idx : Nat) : Nat :=
  if h1 : idx < m then a (Fin.mk idx h1)
  else if _h2 : idx < m + (kb + 2) then 2 ^ (idx - m)
  else if _h3 : idx < m + 2 * (kb + 2) then 2 ^ (idx - (m + (kb + 2)))
  else if _h4 : idx < m + 3 * (kb + 2) then 2 ^ (idx - (m + 2 * (kb + 2)))
  else 1

private theorem rawPadEntry_A {m kb : Nat} (a : Fin m -> Nat) {idx : Nat} (h1 : idx < m) :
    rawPadEntry m kb a idx = a (Fin.mk idx h1) := by
  unfold rawPadEntry; simp [h1]

private theorem rawPadEntry_B1 {m kb : Nat} (a : Fin m -> Nat) {idx : Nat}
    (h1 : m <= idx) (h2 : idx < m + (kb + 2)) :
    rawPadEntry m kb a idx = 2 ^ (idx - m) := by
  have hn1 : Not (idx < m) := Nat.not_lt_of_ge h1
  unfold rawPadEntry; simp [hn1, h2]

private theorem rawPadEntry_B2 {m kb : Nat} (a : Fin m -> Nat) {idx : Nat}
    (h2 : m + (kb + 2) <= idx) (h3 : idx < m + 2 * (kb + 2)) :
    rawPadEntry m kb a idx = 2 ^ (idx - (m + (kb + 2))) := by
  have hn1 : Not (idx < m) := by omega
  have hn2 : Not (idx < m + (kb + 2)) := Nat.not_lt_of_ge h2
  unfold rawPadEntry; simp [hn1, hn2, h3]

private theorem rawPadEntry_B3 {m kb : Nat} (a : Fin m -> Nat) {idx : Nat}
    (h3 : m + 2 * (kb + 2) <= idx) (h4 : idx < m + 3 * (kb + 2)) :
    rawPadEntry m kb a idx = 2 ^ (idx - (m + 2 * (kb + 2))) := by
  have hn1 : Not (idx < m) := by omega
  have hn2 : Not (idx < m + (kb + 2)) := by omega
  have hn3 : Not (idx < m + 2 * (kb + 2)) := Nat.not_lt_of_ge h3
  unfold rawPadEntry; simp [hn1, hn2, hn3, h4]

private theorem rawPadEntry_tail {m kb : Nat} (a : Fin m -> Nat) {idx : Nat}
    (h4 : m + 3 * (kb + 2) <= idx) : rawPadEntry m kb a idx = 1 := by
  have hn1 : Not (idx < m) := by omega
  have hn2 : Not (idx < m + (kb + 2)) := by omega
  have hn3 : Not (idx < m + 2 * (kb + 2)) := by omega
  have hn4 : Not (idx < m + 3 * (kb + 2)) := Nat.not_lt_of_ge h4
  unfold rawPadEntry; simp [hn1, hn2, hn3, hn4]

/-- Raw weight vector `Fin n -> Nat` before parity adjustment on the final coordinate. -/
def rawPadVec (n m kb : Nat) (a : Fin m -> Nat) : Fin n -> Nat :=
  fun i => rawPadEntry m kb a i.val

/-- Padded even-parity positive weight vector `c = (a, b, b, b, 1, ..., 1[, 2])`. -/
def paddedWeights (n m kb : Nat) (a : Fin m -> Nat) : Fin n -> Nat :=
  fun i =>
    if i.val + 1 = n then rawPadEntry m kb a i.val + l1NormNat (rawPadVec n m kb a) % 2
    else rawPadEntry m kb a i.val

/-- Coordinate block holding the first `m` entries `a`. -/
def padSetA (n m : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val < m)

/-- First additive-basis block of length `kb + 2`. -/
def padSetB1 (n m kb : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i => m <= i.val /\ i.val < m + (kb + 2))

/-- Second additive-basis block of length `kb + 2`. -/
def padSetB2 (n m kb : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i => m + (kb + 2) <= i.val /\ i.val < m + 2 * (kb + 2))

/-- Third additive-basis block of length `kb + 2`. -/
def padSetB3 (n m kb : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i => m + 2 * (kb + 2) <= i.val /\ i.val < m + 3 * (kb + 2))

/-- Trailing padding block of length `n - (m + 3 * (kb + 2))`. -/
def padSetTail (n m kb : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i => m + 3 * (kb + 2) <= i.val)

/-- Every entry of `paddedWeights n m kb a` lies in `[1, 2 ^ (kb + 1)]` when
`m + 3 * (kb + 2) + 1 <= n` and `a` lies in `[1, 2 ^ (kb + 1)]`. -/
theorem paddedWeights_bounds {n m kb : Nat} (hfit : m + 3 * (kb + 2) + 1 <= n)
    (a : Fin m -> Nat) (ha : forall j, 1 <= a j /\ a j <= 2 ^ (kb + 1)) (i : Fin n) :
    1 <= paddedWeights n m kb a i /\ paddedWeights n m kb a i <= 2 ^ (kb + 1) := by
  have hraw : 1 <= rawPadEntry m kb a i.val /\ rawPadEntry m kb a i.val <= 2 ^ (kb + 1) := by
    by_cases h1 : i.val < m
    . rw [rawPadEntry_A a h1]; exact ha (Fin.mk i.val h1)
    . by_cases h2 : i.val < m + (kb + 2)
      . rw [rawPadEntry_B1 a (Nat.le_of_not_lt h1) h2]
        exact And.intro (Nat.pow_pos (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))
      . by_cases h3 : i.val < m + 2 * (kb + 2)
        . rw [rawPadEntry_B2 a (Nat.le_of_not_lt h2) h3]
          exact And.intro (Nat.pow_pos (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))
        . by_cases h4 : i.val < m + 3 * (kb + 2)
          . rw [rawPadEntry_B3 a (Nat.le_of_not_lt h3) h4]
            exact And.intro (Nat.pow_pos (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))
          . rw [rawPadEntry_tail a (Nat.le_of_not_lt h4)]
            have hpow : 1 <= 2 ^ (kb + 1) := Nat.one_le_pow (kb + 1) 2 (by decide)
            exact And.intro (le_refl 1) hpow
  unfold paddedWeights
  by_cases hlast : i.val + 1 = n
  . simp only [hlast, ite_true]
    have htail : m + 3 * (kb + 2) <= i.val := by omega
    rw [rawPadEntry_tail a htail]
    have hmod : l1NormNat (rawPadVec n m kb a) % 2 <= 1 := by omega
    have hpow2 : 2 <= 2 ^ (kb + 1) := by
      have h1 : 2 ^ 1 <= 2 ^ (kb + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using h1
    omega
  . simp only [hlast, ite_false]
    exact hraw

/-- `linfNormNat (paddedWeights n m kb a) <= 2 ^ (kb + 1)` under `m + 3 * (kb + 2) + 1 <= n`. -/
theorem paddedWeights_linf_le {n m kb : Nat} (hfit : m + 3 * (kb + 2) + 1 <= n)
    (a : Fin m -> Nat) (ha : forall j, 1 <= a j /\ a j <= 2 ^ (kb + 1)) :
    linfNormNat (paddedWeights n m kb a) <= 2 ^ (kb + 1) := by
  unfold linfNormNat
  exact Finset.sup_le fun i _ => (paddedWeights_bounds hfit a ha i).2

/-- `l1NormNat (paddedWeights n m kb a)` is even whenever `0 < n`. -/
theorem paddedWeights_even_l1 {n m kb : Nat} (hn : 0 < n) (a : Fin m -> Nat) :
    Even (l1NormNat (paddedWeights n m kb a)) := by
  let ilast : Fin n := Fin.mk (n - 1) (Nat.sub_lt hn (by decide))
  let Sraw : Nat := l1NormNat (rawPadVec n m kb a)
  have h1 : l1NormNat (paddedWeights n m kb a) = Sraw + Sraw % 2 := by
    have hsplit_pad : paddedWeights n m kb a ilast +
        Finset.sum (Finset.univ.erase ilast) (paddedWeights n m kb a) =
        l1NormNat (paddedWeights n m kb a) :=
      Finset.add_sum_erase Finset.univ (paddedWeights n m kb a) (Finset.mem_univ ilast)
    have hsplit_raw : rawPadVec n m kb a ilast +
        Finset.sum (Finset.univ.erase ilast) (rawPadVec n m kb a) = Sraw :=
      Finset.add_sum_erase Finset.univ (rawPadVec n m kb a) (Finset.mem_univ ilast)
    have hsum_eq : Finset.sum (Finset.univ.erase ilast) (paddedWeights n m kb a) =
        Finset.sum (Finset.univ.erase ilast) (rawPadVec n m kb a) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjne : Ne j ilast := (Finset.mem_erase.mp hj).1
      have hne_val : Ne (j.val + 1) n := by
        intro heq
        apply hjne; ext; simp [ilast]; omega
      unfold paddedWeights rawPadVec
      simp [hne_val]
    have hlast_eq : paddedWeights n m kb a ilast = rawPadVec n m kb a ilast + Sraw % 2 := by
      have hval : ilast.val + 1 = n := by simp [ilast]; omega
      unfold paddedWeights
      simp only [hval, ite_true]
      rfl
    omega
  rw [h1]
  have hpar : (Sraw + Sraw % 2) % 2 = 0 := by omega
  exact Nat.even_iff.mpr hpar

private theorem padSet_disjoint_and_cover (n m kb : Nat) :
    Disjoint (padSetA n m) (padSetB1 n m kb) /\
    Disjoint (padSetA n m) (padSetB2 n m kb) /\
    Disjoint (padSetA n m) (padSetB3 n m kb) /\
    Disjoint (padSetA n m) (padSetTail n m kb) /\
    Disjoint (padSetB1 n m kb) (padSetB2 n m kb) /\
    Disjoint (padSetB1 n m kb) (padSetB3 n m kb) /\
    Disjoint (padSetB1 n m kb) (padSetTail n m kb) /\
    Disjoint (padSetB2 n m kb) (padSetB3 n m kb) /\
    Disjoint (padSetB2 n m kb) (padSetTail n m kb) /\
    Disjoint (padSetB3 n m kb) (padSetTail n m kb) /\
    Union.union (Union.union (Union.union (Union.union (padSetA n m) (padSetB1 n m kb))
      (padSetB2 n m kb)) (padSetB3 n m kb)) (padSetTail n m kb) =
      (Finset.univ : Finset (Fin n)) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))
  . rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [padSetA, padSetB1, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  . rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [padSetA, padSetB2, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  . rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [padSetA, padSetB3, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  . rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [padSetA, padSetTail, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  . rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [padSetB1, padSetB2, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  . rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [padSetB1, padSetB3, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  . rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [padSetB1, padSetTail, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  . rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [padSetB2, padSetB3, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  . rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [padSetB2, padSetTail, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  . rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [padSetB3, padSetTail, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  . ext i
    simp only [Finset.mem_union, padSetA, padSetB1, padSetB2, padSetB3, padSetTail,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega

private theorem sum_padSetA {n m kb : Nat} (hm : m <= n) (a : Fin m -> Nat) :
    Finset.sum (padSetA n m) (rawPadVec n m kb a) = l1NormNat a := by
  unfold l1NormNat
  refine Finset.sum_bij (fun (i : Fin n) hi => Fin.mk i.val (Finset.mem_filter.mp hi).2)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  . intro i1 _ i2 _ h; exact Fin.ext (Fin.mk.inj h)
  . intro j _
    refine Exists.intro (Fin.mk j.val (lt_of_lt_of_le j.isLt hm))
      (Exists.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) j.isLt)) rfl)
  . intro i hi
    unfold rawPadVec
    exact rawPadEntry_A a (Finset.mem_filter.mp hi).2

private theorem sum_padSetB {n m kb : Nat} (offset : Nat)
    (hbound : offset + (kb + 2) <= n) (a : Fin m -> Nat)
    (S : Finset (Fin n))
    (hS : forall i : Fin n, Membership.mem S i <-> (offset <= i.val /\ i.val < offset + (kb + 2)))
    (hraw : forall i : Fin n, offset <= i.val -> i.val < offset + (kb + 2) ->
      rawPadVec n m kb a i = 2 ^ (i.val - offset)) :
    Finset.sum S (rawPadVec n m kb a) = 2 ^ (kb + 2) - 1 := by
  rw [<- binaryBasis_sum (kb + 1)]
  unfold l1NormNat
  refine Finset.sum_bij (fun (i : Fin n) hi => Fin.mk (i.val - offset) (by
      have h := (hS i).mp hi; omega))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  . intro i1 hi1 i2 hi2 h
    have h1 := (hS i1).mp hi1
    have h2 := (hS i2).mp hi2
    have hv : i1.val - offset = i2.val - offset := Fin.mk.inj h
    exact Fin.ext (by omega)
  . intro j _
    let i : Fin n := Fin.mk (offset + j.val) (by omega)
    have hi : Membership.mem S i :=
      (hS i).mpr (And.intro (by simp [i]) (by simp [i]))
    refine Exists.intro i (Exists.intro hi (Fin.ext ?_))
    simp [i]
  . intro i hi
    have h := (hS i).mp hi
    exact hraw i h.1 h.2

/-- Lower and upper bounds on `l1NormNat (paddedWeights n m kb a)`. -/
theorem paddedWeights_l1_bounds {n m kb : Nat} (hfit : m + 3 * (kb + 2) + 1 <= n)
    (a : Fin m -> Nat) :
    l1NormNat a <= l1NormNat (paddedWeights n m kb a) /\
    l1NormNat (paddedWeights n m kb a) <= l1NormNat a + 3 * (2 ^ (kb + 2) - 1) + n + 1 := by
  have hpart := padSet_disjoint_and_cover n m kb
  have hA_disj_B1 := hpart.1
  have hAB1_disj_B2 := Finset.disjoint_union_left.mpr (And.intro hpart.2.1 hpart.2.2.2.2.1)
  have hAB12_disj_B3 := Finset.disjoint_union_left.mpr
    (And.intro (Finset.disjoint_union_left.mpr (And.intro hpart.2.2.1 hpart.2.2.2.2.2.1))
      hpart.2.2.2.2.2.2.2.1)
  have hAB123_disj_T := Finset.disjoint_union_left.mpr
    (And.intro (Finset.disjoint_union_left.mpr
      (And.intro (Finset.disjoint_union_left.mpr (And.intro hpart.2.2.2.1 hpart.2.2.2.2.2.2.1))
        hpart.2.2.2.2.2.2.2.2.1)) hpart.2.2.2.2.2.2.2.2.2.1)
  have hsum_raw : l1NormNat (rawPadVec n m kb a) =
      Finset.sum (padSetA n m) (rawPadVec n m kb a) +
      Finset.sum (padSetB1 n m kb) (rawPadVec n m kb a) +
      Finset.sum (padSetB2 n m kb) (rawPadVec n m kb a) +
      Finset.sum (padSetB3 n m kb) (rawPadVec n m kb a) +
      Finset.sum (padSetTail n m kb) (rawPadVec n m kb a) := by
    unfold l1NormNat
    rw [<- hpart.2.2.2.2.2.2.2.2.2.2]
    rw [Finset.sum_union hAB123_disj_T, Finset.sum_union hAB12_disj_B3,
      Finset.sum_union hAB1_disj_B2, Finset.sum_union hA_disj_B1]
  have hsumA : Finset.sum (padSetA n m) (rawPadVec n m kb a) = l1NormNat a :=
    sum_padSetA (by omega) a
  have hsumB1 : Finset.sum (padSetB1 n m kb) (rawPadVec n m kb a) = 2 ^ (kb + 2) - 1 := by
    refine sum_padSetB m (by omega) a (padSetB1 n m kb)
      (fun i => by simp only [padSetB1, Finset.mem_filter, Finset.mem_univ, true_and])
      (fun i h1 h2 => by unfold rawPadVec; exact rawPadEntry_B1 a h1 h2)
  have hsumB2 : Finset.sum (padSetB2 n m kb) (rawPadVec n m kb a) = 2 ^ (kb + 2) - 1 := by
    refine sum_padSetB (m + (kb + 2)) (by omega) a (padSetB2 n m kb)
      (fun i => by simp only [padSetB2, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun i h1 h2 => by unfold rawPadVec; exact rawPadEntry_B2 a h1 (by omega))
  have hsumB3 : Finset.sum (padSetB3 n m kb) (rawPadVec n m kb a) = 2 ^ (kb + 2) - 1 := by
    refine sum_padSetB (m + 2 * (kb + 2)) (by omega) a (padSetB3 n m kb)
      (fun i => by simp only [padSetB3, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun i h1 h2 => by unfold rawPadVec; exact rawPadEntry_B3 a h1 (by omega))
  have hsumTail : Finset.sum (padSetTail n m kb) (rawPadVec n m kb a) <= n := by
    calc Finset.sum (padSetTail n m kb) (rawPadVec n m kb a)
        = Finset.sum (padSetTail n m kb) (fun _ => 1) :=
          Finset.sum_congr rfl fun i hi => by
            unfold rawPadVec; exact rawPadEntry_tail a (Finset.mem_filter.mp hi).2
      _ = (padSetTail n m kb).card := by simp
      _ <= (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Finset.card_fin n
  have hraw_le_pad : forall i : Fin n, rawPadVec n m kb a i <= paddedWeights n m kb a i := by
    intro i; unfold paddedWeights rawPadVec
    by_cases hlast : i.val + 1 = n <;> simp [hlast]
  have hpad_le_raw : forall i : Fin n,
      paddedWeights n m kb a i <= rawPadVec n m kb a i + (if i.val + 1 = n then 1 else 0) := by
    intro i; unfold paddedWeights rawPadVec
    by_cases hlast : i.val + 1 = n
    . simp [hlast]; omega
    . simp [hlast]
  have hl1_ge_raw : l1NormNat (rawPadVec n m kb a) <= l1NormNat (paddedWeights n m kb a) :=
    Finset.sum_le_sum fun i _ => hraw_le_pad i
  have hl1_le_raw : l1NormNat (paddedWeights n m kb a) <= l1NormNat (rawPadVec n m kb a) + 1 := by
    unfold l1NormNat
    calc Finset.sum Finset.univ (paddedWeights n m kb a)
        <= Finset.sum Finset.univ (fun i : Fin n =>
            rawPadVec n m kb a i + (if i.val + 1 = n then 1 else 0)) :=
          Finset.sum_le_sum fun i _ => hpad_le_raw i
      _ = Finset.sum Finset.univ (rawPadVec n m kb a) +
            Finset.sum Finset.univ (fun i : Fin n => if i.val + 1 = n then 1 else 0) :=
          Finset.sum_add_distrib
      _ <= Finset.sum Finset.univ (rawPadVec n m kb a) + 1 := by
          have hilast : Finset.sum Finset.univ (fun i : Fin n => if i.val + 1 = n then 1 else 0) = 1 := by
            let ilast : Fin n := Fin.mk (n - 1) (by omega)
            rw [Finset.sum_eq_single ilast]
            . have hval : ilast.val + 1 = n := by simp [ilast]; omega
              simp [hval]
            . intro j _ hj
              have hne : Ne (j.val + 1) n := fun h => hj (Fin.ext (by simp [ilast]; omega))
              simp [hne]
            . intro h; exact False.elim (h (Finset.mem_univ _))
          omega
  omega

/-- Each of `padSetB1`, `padSetB2`, `padSetB3` is an index basis for `{0, ..., 2^(kb+2) - 1}`
under `paddedWeights n m kb a`, is pairwise disjoint, and has weight `2^(kb+2) - 1`. -/
theorem paddedWeights_three_bases {n m kb : Nat} (hfit : m + 3 * (kb + 2) + 2 <= n)
    (a : Fin m -> Nat) :
    Disjoint (padSetB1 n m kb) (padSetB2 n m kb) /\
    Disjoint (padSetB1 n m kb) (padSetB3 n m kb) /\
    Disjoint (padSetB2 n m kb) (padSetB3 n m kb) /\
    (IsIndexBasis (paddedWeights n m kb a) (padSetB1 n m kb) (2 ^ (kb + 2) - 1) /\
      Finset.sum (padSetB1 n m kb) (paddedWeights n m kb a) = 2 ^ (kb + 2) - 1) /\
    (IsIndexBasis (paddedWeights n m kb a) (padSetB2 n m kb) (2 ^ (kb + 2) - 1) /\
      Finset.sum (padSetB2 n m kb) (paddedWeights n m kb a) = 2 ^ (kb + 2) - 1) /\
    (IsIndexBasis (paddedWeights n m kb a) (padSetB3 n m kb) (2 ^ (kb + 2) - 1) /\
      Finset.sum (padSetB3 n m kb) (paddedWeights n m kb a) = 2 ^ (kb + 2) - 1) := by
  have hpart := padSet_disjoint_and_cover n m kb
  have heq_notlast : forall offset : Nat, offset + (kb + 2) <= m + 3 * (kb + 2) ->
      forall i : Fin n, i.val < offset + (kb + 2) ->
        paddedWeights n m kb a i = rawPadVec n m kb a i := by
    intro offset hoff i hi
    have hne : Ne (i.val + 1) n := by omega
    unfold paddedWeights rawPadVec; simp [hne]
  refine And.intro hpart.2.2.2.2.1 (And.intro hpart.2.2.2.2.2.1
    (And.intro hpart.2.2.2.2.2.2.2.1 (And.intro (And.intro ?_ ?_) (And.intro (And.intro ?_ ?_)
      (And.intro ?_ ?_)))))
  . refine isIndexBasis_of_embed (fun j : Fin (kb + 2) => Fin.mk (m + j.val) (by omega))
      (fun j1 j2 h => Fin.ext (by have hv := Fin.mk.inj h; omega))
      (padSetB1 n m kb)
      (fun j => Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (And.intro (by simp) (by simp))))
      (fun j => by
        rw [heq_notlast m (by omega) _ (by simp)]
        unfold rawPadVec; rw [rawPadEntry_B1 a (by simp) (by simp)]
        simp [binaryBasis])
      (binaryBasis_isAdditiveBasis (kb + 1))
  . calc Finset.sum (padSetB1 n m kb) (paddedWeights n m kb a)
        = Finset.sum (padSetB1 n m kb) (rawPadVec n m kb a) :=
          Finset.sum_congr rfl fun i hi =>
            heq_notlast m (by omega) i (Finset.mem_filter.mp hi).2.2
      _ = 2 ^ (kb + 2) - 1 :=
          sum_padSetB m (by omega) a (padSetB1 n m kb)
            (fun i => by simp only [padSetB1, Finset.mem_filter, Finset.mem_univ, true_and])
            (fun i h1 h2 => by unfold rawPadVec; exact rawPadEntry_B1 a h1 h2)
  . refine isIndexBasis_of_embed
      (fun j : Fin (kb + 2) => Fin.mk (m + (kb + 2) + j.val) (by omega))
      (fun j1 j2 h => Fin.ext (by have hv := Fin.mk.inj h; omega))
      (padSetB2 n m kb)
      (fun j => Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (And.intro (by simp) (by simp; omega))))
      (fun j => by
        rw [heq_notlast (m + (kb + 2)) (by omega) _ (by simp)]
        unfold rawPadVec; rw [rawPadEntry_B2 a (by simp) (by simp; omega)]
        simp [binaryBasis])
      (binaryBasis_isAdditiveBasis (kb + 1))
  . calc Finset.sum (padSetB2 n m kb) (paddedWeights n m kb a)
        = Finset.sum (padSetB2 n m kb) (rawPadVec n m kb a) :=
          Finset.sum_congr rfl fun i hi =>
            heq_notlast (m + (kb + 2)) (by omega) i (by have := (Finset.mem_filter.mp hi).2.2; omega)
      _ = 2 ^ (kb + 2) - 1 :=
          sum_padSetB (m + (kb + 2)) (by omega) a (padSetB2 n m kb)
            (fun i => by simp only [padSetB2, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
            (fun i h1 h2 => by unfold rawPadVec; exact rawPadEntry_B2 a h1 (by omega))
  . refine isIndexBasis_of_embed
      (fun j : Fin (kb + 2) => Fin.mk (m + 2 * (kb + 2) + j.val) (by omega))
      (fun j1 j2 h => Fin.ext (by have hv := Fin.mk.inj h; omega))
      (padSetB3 n m kb)
      (fun j => Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (And.intro (by simp) (by simp; omega))))
      (fun j => by
        rw [heq_notlast (m + 2 * (kb + 2)) (by omega) _ (by simp)]
        unfold rawPadVec; rw [rawPadEntry_B3 a (by simp) (by simp; omega)]
        simp [binaryBasis])
      (binaryBasis_isAdditiveBasis (kb + 1))
  . calc Finset.sum (padSetB3 n m kb) (paddedWeights n m kb a)
        = Finset.sum (padSetB3 n m kb) (rawPadVec n m kb a) :=
          Finset.sum_congr rfl fun i hi =>
            heq_notlast (m + 2 * (kb + 2)) (by omega) i (by have := (Finset.mem_filter.mp hi).2.2; omega)
      _ = 2 ^ (kb + 2) - 1 :=
          sum_padSetB (m + 2 * (kb + 2)) (by omega) a (padSetB3 n m kb)
            (fun i => by simp only [padSetB3, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
            (fun i h1 h2 => by unfold rawPadVec; exact rawPadEntry_B3 a h1 (by omega))

private theorem exists_prefix_threshold_nat {n : Nat} (c : Fin n -> Nat) (B : Finset (Fin n))
    (hBc : 2 * Finset.sum B c <= l1NormNat c) :
    let prefNonB : Nat -> Finset (Fin n) :=
      fun k => (Finset.univ.filter (fun i : Fin n => i.val < k)) \ B
    exists k0 : Nat, k0 <= n /\
      2 * Finset.sum (prefNonB k0) c <= l1NormNat c /\
      l1NormNat c <= 2 * Finset.sum (prefNonB k0) c + 2 * linfNormNat c := by
  intro prefNonB
  have hstep : forall (d k : Nat), k + d = n ->
      2 * Finset.sum (prefNonB k) c <= l1NormNat c ->
      exists k0 : Nat, k0 <= n /\
        2 * Finset.sum (prefNonB k0) c <= l1NormNat c /\
        (k0 = n \/ l1NormNat c < 2 * Finset.sum (prefNonB (k0 + 1)) c) := by
    intro d; induction d with
    | zero =>
      intro k hk hle
      exact Exists.intro k (And.intro (by omega) (And.intro hle (Or.inl hk)))
    | succ d ih =>
      intro k hk hle
      by_cases hnext : 2 * Finset.sum (prefNonB (k + 1)) c <= l1NormNat c
      . exact ih (k + 1) (by omega) hnext
      . exact Exists.intro k (And.intro (by omega) (And.intro hle (Or.inr (Nat.lt_of_not_ge hnext))))
  have h0 : 2 * Finset.sum (prefNonB 0) c <= l1NormNat c := by
    have hempty : prefNonB 0 = EmptyCollection.emptyCollection := by
      ext i; simp only [prefNonB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false, not_and]; intro hlt; omega
    rw [hempty, Finset.sum_empty]
    omega
  cases hstep n 0 (Nat.zero_add n) h0 with | intro k0 hk0 =>
  refine Exists.intro k0 (And.intro hk0.1 (And.intro hk0.2.1 ?_))
  rcases hk0.2.2 with hk_eq | hgt
  . have hfull : prefNonB k0 = Finset.univ \ B := by
      ext i; simp [prefNonB, hk_eq]
    rw [hfull]
    have hsplit : Finset.sum (Finset.univ \ B) c + Finset.sum B c = l1NormNat c :=
      Finset.sum_sdiff (Finset.subset_univ B)
    omega
  . have hk0_lt : k0 < n := by
      by_cases hlt : k0 < n
      . exact hlt
      . exfalso
        have heq : k0 = n := by omega
        have h1 : prefNonB (k0 + 1) = prefNonB k0 := by
          ext i; simp only [prefNonB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
            true_and]; constructor <;> intro h <;> exact And.intro (by omega) h.2
        rw [h1] at hgt; omega
    let ik0 : Fin n := Fin.mk k0 hk0_lt
    have hsub : prefNonB (k0 + 1) <= insert ik0 (prefNonB k0) := by
      intro i hi
      simp only [prefNonB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi.1 with hlt | heq
      . exact Finset.mem_insert_of_mem
          (Finset.mem_sdiff.mpr (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hlt)) hi.2))
      . have : i = ik0 := Fin.ext heq
        rw [this]; exact Finset.mem_insert_self _ _
    have hsum_le : Finset.sum (prefNonB (k0 + 1)) c <= Finset.sum (prefNonB k0) c + c ik0 := by
      calc Finset.sum (prefNonB (k0 + 1)) c
          <= Finset.sum (insert ik0 (prefNonB k0)) c := Finset.sum_le_sum_of_subset hsub
        _ <= Finset.sum (prefNonB k0) c + c ik0 := by
            by_cases hm : Membership.mem (prefNonB k0) ik0
            . rw [Finset.insert_eq_of_mem hm]
              exact Nat.le_add_right _ _
            . rw [Finset.sum_insert hm]
              exact le_of_eq (Nat.add_comm _ _)
    have hci_le : c ik0 <= linfNormNat c := le_linfNormNat c ik0
    have hk0_le := hk0.2.1
    omega

/-- Greedy half-fill: if `||c||_1` is even and `B` is an index basis for `{0, ..., ||c||_infty}`
with `2 * c(B) <= ||c||_1`, then some subset `J` satisfies `2 * c(J) = ||c||_1`. -/
theorem even_basis_exists_half_subset {n : Nat} {c : Fin n -> Nat} {B : Finset (Fin n)}
    (heven : Even (l1NormNat c)) (hB : IsIndexBasis c B (linfNormNat c))
    (hBc : 2 * Finset.sum B c <= l1NormNat c) :
    exists J : Finset (Fin n), 2 * Finset.sum J c = l1NormNat c := by
  cases exists_prefix_threshold_nat c B hBc with | intro k0 hk0 =>
  let P0 : Finset (Fin n) := (Finset.univ.filter (fun i : Fin n => i.val < k0)) \ B
  cases even_iff_two_dvd.mp heven with | intro half hhalf =>
  have hP0_lo : 2 * Finset.sum P0 c <= l1NormNat c := hk0.2.1
  have hP0_hi : l1NormNat c <= 2 * Finset.sum P0 c + 2 * linfNormNat c := hk0.2.2
  have hlo : Finset.sum P0 c <= half := by omega
  have hhi : half <= Finset.sum P0 c + linfNormNat c := by omega
  let gap : Nat := half - Finset.sum P0 c
  have hgap : gap <= linfNormNat c := by omega
  cases hB gap hgap with | intro J' hJ' =>
  have hdisj : Disjoint P0 J' := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    exact (Finset.mem_sdiff.mp hi1).2 (hJ'.1 hi2)
  refine Exists.intro (Union.union P0 J') ?_
  rw [Finset.sum_union hdisj, hJ'.2]
  change 2 * (Finset.sum P0 c + gap) = l1NormNat c
  omega

/-- Any exact half-sum subset `2 * c(J) = ||c||_1` places `halfOnesVec n` in `knapsackIntHull c`. -/
theorem half_mem_knapsackIntHull_of_half_subset {n : Nat} {c : Fin n -> Nat}
    (hhalf : exists J : Finset (Fin n), 2 * Finset.sum J c = l1NormNat c) :
    Membership.mem (knapsackIntHull c) (halfOnesVec n) := by
  cases hhalf with | intro J hJ =>
  have hJc : 2 * Finset.sum (Finset.univ \ J) c = l1NormNat c := by
    have hsplit : Finset.sum J c + Finset.sum (Finset.univ \ J) c = l1NormNat c :=
      Finset.sum_add_sum_compl J c
    omega
  have hJ_mem : Membership.mem (knapsackIntSet c) (zeroOneVec J) := by
    refine And.intro (zeroOneVec_isZeroOne J) ?_
    rw [dotProduct_natVec_zeroOneVec]
    have hq : (2 : Rat) * ((Finset.sum J c : Nat) : Rat) <= (l1NormNat c : Rat) := by
      exact_mod_cast (le_of_eq hJ)
    linarith
  have hJc_mem : Membership.mem (knapsackIntSet c) (zeroOneVec (Finset.univ \ J)) := by
    refine And.intro (zeroOneVec_isZeroOne _) ?_
    rw [dotProduct_natVec_zeroOneVec]
    have hq : (2 : Rat) * ((Finset.sum (Finset.univ \ J) c : Nat) : Rat) <= (l1NormNat c : Rat) := by
      exact_mod_cast (le_of_eq hJc)
    linarith
  have hhalf_eq : halfOnesVec n =
      scaleVec ((1 : Rat) / 2) (zeroOneVec J) +
      scaleVec ((1 : Rat) / 2) (zeroOneVec (Finset.univ \ J)) := by
    ext k; simp only [halfOnesVec, zeroOneVec, scaleVec, Pi.add_apply]
    by_cases hk : Membership.mem J k
    . have hk2 : Not (Membership.mem (Finset.univ \ J) k) := fun h => (Finset.mem_sdiff.mp h).2 hk
      simp [hk, hk2]
    . have hk2 : Membership.mem (Finset.univ \ J) k :=
        Finset.mem_sdiff.mpr (And.intro (Finset.mem_univ _) hk)
      simp [hk, hk2]
  rw [hhalf_eq, scaleVec_eq_smul, scaleVec_eq_smul]
  exact convex_convexHull Rat _ (subset_convexHull Rat _ hJ_mem) (subset_convexHull Rat _ hJc_mem)
    (by norm_num) (by norm_num) (by norm_num)

end PaddedConstruction

/-! ## Section 3: Perturbation-Free Claim 6, Claim 7, and Repaired Lemma 5 -/

section Lemma5

/-- Weighted tail-average inequality (division-free): if every item `b in S_sub` has ratio
`val b / wt b` at most that of every item `a in S_all \ S_sub`, then
`val(S_sub) * wt(S_all) <= wt(S_sub) * val(S_all)`. -/
theorem weighted_tail_avg_le {alpha : Type*} [DecidableEq alpha]
    (S_all S_sub : Finset alpha) (hsub : S_sub <= S_all) (wt val : alpha -> Rat)
    (hord : forall b, Membership.mem S_sub b ->
      forall a, Membership.mem (S_all \ S_sub) a -> val b * wt a <= val a * wt b) :
    Finset.sum S_sub val * Finset.sum S_all wt <=
      Finset.sum S_sub wt * Finset.sum S_all val := by
  have hsplit_wt : Finset.sum S_all wt = Finset.sum S_sub wt + Finset.sum (S_all \ S_sub) wt := by
    rw [<- Finset.sum_sdiff hsub]; ring
  have hsplit_val : Finset.sum S_all val = Finset.sum S_sub val + Finset.sum (S_all \ S_sub) val := by
    rw [<- Finset.sum_sdiff hsub]; ring
  rw [hsplit_wt, hsplit_val]
  have hcross : Finset.sum S_sub val * Finset.sum (S_all \ S_sub) wt <=
      Finset.sum S_sub wt * Finset.sum (S_all \ S_sub) val := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have h := hord b hb a ha
    linarith
  linarith

private theorem sum_take_eq_sum_filter {n : Nat} {M : Type*} [AddCommMonoid M]
    (f : Fin n -> M) :
    forall (L : List (Fin n)) (k : Nat),
      ((L.take k).map f).sum =
        Finset.sum (Finset.univ.filter (fun idx : Fin L.length => idx.val < k))
          (fun idx => f (L[idx.val]'idx.isLt)) := by
  intro L; induction L with
  | nil => intro k; simp
  | cons x xs ih =>
    intro k
    cases k with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil]
      symm
      refine Finset.sum_eq_zero fun idx hidx => ?_
      have h := (Finset.mem_filter.mp hidx).2
      omega
    | succ k =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [ih k, Finset.sum_filter, Finset.sum_filter]
      change f x + Finset.sum Finset.univ (fun idx : Fin xs.length =>
          if idx.val < k then f (xs[idx.val]'idx.isLt) else 0) =
        Finset.sum Finset.univ (fun idx : Fin (xs.length + 1) =>
          if idx.val < k + 1 then f ((x :: xs)[idx.val]'idx.isLt) else 0)
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, List.getElem_cons_zero]
      congr 1
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp only [Fin.val_succ, Nat.succ_lt_succ_iff, List.getElem_cons_succ]

private theorem ratioSortList_item_bij {n : Nat} {c ctilde : Fin n -> Nat}
    (hc : forall i, 0 < c i) :
    let L := ratioSortList c ctilde hc
    let item : Fin L.length -> Fin n := fun idx => L[idx.val]'idx.isLt
    Function.Injective item /\ (forall i : Fin n, exists idx : Fin L.length, item idx = i) := by
  intro L item
  let _instT := ratioLe_trans hc ctilde
  let _instA := ratioLe_antisymm c ctilde
  let _instTot := ratioLe_total c ctilde
  have hnodup : L.Nodup := Finset.sort_nodup Finset.univ (ratioLe c ctilde)
  refine And.intro ?_ ?_
  . intro i1 i2 heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  . intro i
    have himem : Membership.mem L i := (Finset.mem_sort (ratioLe c ctilde)).mpr (Finset.mem_univ i)
    cases List.mem_iff_getElem.mp himem with | intro idx hidxEx =>
    cases hidxEx with | intro hidx heq =>
    exact Exists.intro (Fin.mk idx hidx) heq

private theorem ratioSortList_mono_cross {n : Nat} {c ctilde : Fin n -> Nat}
    (hc : forall i, 0 < c i) {idx1 idx2 : Fin (ratioSortList c ctilde hc).length}
    (hle : idx1.val <= idx2.val) :
    ctilde ((ratioSortList c ctilde hc)[idx2.val]'idx2.isLt) *
        c ((ratioSortList c ctilde hc)[idx1.val]'idx1.isLt) <=
      ctilde ((ratioSortList c ctilde hc)[idx1.val]'idx1.isLt) *
        c ((ratioSortList c ctilde hc)[idx2.val]'idx2.isLt) := by
  let _instT := ratioLe_trans hc ctilde
  let _instA := ratioLe_antisymm c ctilde
  let _instTot := ratioLe_total c ctilde
  have hpair : List.Pairwise (ratioLe c ctilde) (ratioSortList c ctilde hc) :=
    Finset.pairwise_sort Finset.univ (ratioLe c ctilde)
  rcases lt_or_eq_of_le hle with hlt | heq
  . have hrel := List.pairwise_iff_getElem.mp hpair idx1.val idx2.val idx1.isLt idx2.isLt hlt
    rcases hrel with hcross | hEq
    . exact le_of_lt hcross
    . exact le_of_eq hEq.1
  . have heq_fin : idx1 = idx2 := Fin.ext heq
    subst heq_fin
    exact le_refl _

/-- **Claim 6 (Central-Window Weight Bound, `[RS12-E5]`).** For `delta = 1/100`, the relative
profits `w_i = ctilde_i - mu * c_i` in the central window `(49/100)||c||_1 <= pref idx <= (51/100)||c||_1`
contribute total `|w|` at most `(9/100) * ||w||_1`. -/
theorem lem5_central_window_bound {n : Nat} {c ctilde : Fin n -> Nat}
    (hc : forall i, 0 < c i) (hlinf : 100 * linfNormNat c <= l1NormNat c)
    {q : Nat} (hq : q < (ratioSortList c ctilde hc).length)
    (hlo : 2 * listWeightSum c ((ratioSortList c ctilde hc).take q) < l1NormNat c)
    (hhi : l1NormNat c <= 2 * listWeightSum c ((ratioSortList c ctilde hc).take (q + 1))) :
    let L := ratioSortList c ctilde hc
    let mu : Rat := (ctilde (L[q]'hq) : Rat) / (c (L[q]'hq) : Rat)
    let w : Fin n -> Rat := fun i => (ctilde i : Rat) - mu * (c i : Rat)
    let item : Fin L.length -> Fin n := fun idx => L[idx.val]'idx.isLt
    let pref : Nat -> Nat := fun k =>
      Finset.sum (Finset.univ.filter (fun j : Fin L.length => j.val <= k)) (fun j => c (item j))
    let central : Finset (Fin L.length) := Finset.univ.filter (fun idx =>
      ((49 : Rat) / 100) * (l1NormNat c : Rat) <= (pref idx.val : Rat) /\
      (pref idx.val : Rat) <= ((51 : Rat) / 100) * (l1NormNat c : Rat))
    Finset.sum central (fun idx => |w (item idx)|) <= ((9 : Rat) / 100) * l1NormRat w := by
  intro L mu w item pref central
  have hbij := @ratioSortList_item_bij n c ctilde hc
  have hitem_inj : Function.Injective item := hbij.1
  have hitem_surj : forall i : Fin n, exists idx : Fin L.length, item idx = i := hbij.2
  have hsum_univ_eq : forall f : Fin n -> Rat,
      Finset.sum Finset.univ f = Finset.sum Finset.univ (fun idx : Fin L.length => f (item idx)) := by
    intro f; symm
    refine Finset.sum_bij (fun idx _ => item idx) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => hitem_inj h) (fun i _ => by
        cases hitem_surj i with | intro idx hidx =>
        exact Exists.intro idx (Exists.intro (Finset.mem_univ _) hidx))
      (fun _ _ => rfl)
  have hsum_univ_nat : forall f : Fin n -> Nat,
      Finset.sum Finset.univ f = Finset.sum Finset.univ (fun idx : Fin L.length => f (item idx)) := by
    intro f; symm
    refine Finset.sum_bij (fun idx _ => item idx) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => hitem_inj h) (fun i _ => by
        cases hitem_surj i with | intro idx hidx =>
        exact Exists.intro idx (Exists.intro (Finset.mem_univ _) hidx))
      (fun _ _ => rfl)
  have hw_nonneg : forall idx : Fin L.length, idx.val <= q -> 0 <= w (item idx) := by
    intro idx hle
    have hcross_q : (ctilde (L[q]'hq) : Rat) * (c (item idx) : Rat) <=
        (ctilde (item idx) : Rat) * (c (L[q]'hq) : Rat) := by
      exact_mod_cast @ratioSortList_mono_cross n c ctilde hc idx (Fin.mk q hq) hle
    have hcq : (0 : Rat) < (c (L[q]'hq) : Rat) := Nat.cast_pos.mpr (hc _)
    unfold w mu
    have hmu : mu * (c (item idx) : Rat) <= (ctilde (item idx) : Rat) := by
      have heq : mu * (c (item idx) : Rat) =
          ((ctilde (L[q]'hq) : Rat) * (c (item idx) : Rat)) / (c (L[q]'hq) : Rat) := by
        unfold mu; ring
      rw [heq]
      calc ((ctilde (L[q]'hq) : Rat) * (c (item idx) : Rat)) / (c (L[q]'hq) : Rat)
          <= ((ctilde (item idx) : Rat) * (c (L[q]'hq) : Rat)) / (c (L[q]'hq) : Rat) :=
            div_le_div_of_nonneg_right hcross_q (le_of_lt hcq)
        _ = (ctilde (item idx) : Rat) := by field_simp [ne_of_gt hcq]
    linarith
  have hw_nonpos : forall idx : Fin L.length, q < idx.val -> w (item idx) <= 0 := by
    intro idx hlt
    have hcross_q : (ctilde (item idx) : Rat) * (c (L[q]'hq) : Rat) <=
        (ctilde (L[q]'hq) : Rat) * (c (item idx) : Rat) := by
      exact_mod_cast @ratioSortList_mono_cross n c ctilde hc (Fin.mk q hq) idx (Nat.le_of_lt hlt)
    have hcq : (0 : Rat) < (c (L[q]'hq) : Rat) := Nat.cast_pos.mpr (hc _)
    unfold w mu
    have hmu : (ctilde (item idx) : Rat) <= mu * (c (item idx) : Rat) := by
      have heq : mu * (c (item idx) : Rat) =
          ((ctilde (L[q]'hq) : Rat) * (c (item idx) : Rat)) / (c (L[q]'hq) : Rat) := by
        unfold mu; ring
      rw [heq]
      calc (ctilde (item idx) : Rat)
          = ((ctilde (item idx) : Rat) * (c (L[q]'hq) : Rat)) / (c (L[q]'hq) : Rat) := by
            field_simp [ne_of_gt hcq]
        _ <= ((ctilde (L[q]'hq) : Rat) * (c (item idx) : Rat)) / (c (L[q]'hq) : Rat) :=
            div_le_div_of_nonneg_right hcross_q (le_of_lt hcq)
    linarith
  let I_plus : Finset (Fin L.length) := Finset.univ.filter (fun idx => idx.val <= q)
  let I_minus : Finset (Fin L.length) := Finset.univ.filter (fun idx => q < idx.val)
  have hdisj_pm : Disjoint I_plus I_minus := by
    rw [Finset.disjoint_left]; intro idx h1 h2
    simp only [I_plus, I_minus, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion_pm : Union.union I_plus I_minus = Finset.univ := by
    ext idx; simp only [I_plus, I_minus, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; omega
  let W_plus : Rat := Finset.sum I_plus (fun idx => w (item idx))
  let W_minus : Rat := Finset.sum I_minus (fun idx => -w (item idx))
  have hl1w_eq : l1NormRat w = W_plus + W_minus := by
    unfold l1NormRat
    rw [hsum_univ_eq (fun i => |w i|), <- hunion_pm, Finset.sum_union hdisj_pm]
    congr 1
    . refine Finset.sum_congr rfl fun idx hidx =>
        abs_of_nonneg (hw_nonneg idx (Finset.mem_filter.mp hidx).2)
    . refine Finset.sum_congr rfl fun idx hidx =>
        abs_of_nonpos (hw_nonpos idx (Finset.mem_filter.mp hidx).2)
  have hw_ord : forall idx1 idx2 : Fin L.length, idx1.val <= idx2.val ->
      w (item idx2) * (c (item idx1) : Rat) <= w (item idx1) * (c (item idx2) : Rat) := by
    intro idx1 idx2 hle
    have hcross : (ctilde (item idx2) : Rat) * (c (item idx1) : Rat) <=
        (ctilde (item idx1) : Rat) * (c (item idx2) : Rat) := by
      exact_mod_cast @ratioSortList_mono_cross n c ctilde hc idx1 idx2 hle
    unfold w; linarith
  have hpref_take : forall k : Nat, pref k = listWeightSum c (L.take (k + 1)) := by
    intro k; unfold pref listWeightSum; rw [sum_take_eq_sum_filter c L (k + 1)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hpref_mono : forall k1 k2 : Nat, k1 <= k2 -> pref k1 <= pref k2 := by
    intro k1 k2 hle; refine Finset.sum_le_sum_of_subset fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (le_trans hj hle))
  have hc_Iplus_lb : (l1NormNat c : Rat) / 3 <= Finset.sum I_plus (fun idx => (c (item idx) : Rat)) := by
    have hnat : l1NormNat c <= 2 * Finset.sum I_plus (fun idx => c (item idx)) := by
      have h1 : Finset.sum I_plus (fun idx => c (item idx)) = pref q := by unfold pref I_plus; rfl
      rw [h1, hpref_take q]; exact hhi
    have hq_nat : (l1NormNat c : Rat) <= 2 * Finset.sum I_plus (fun idx => (c (item idx) : Rat)) := by
      rw [<- Nat.cast_sum]; exact_mod_cast hnat
    linarith
  have hc_Iminus_lb : (l1NormNat c : Rat) / 3 <= Finset.sum I_minus (fun idx => (c (item idx) : Rat)) := by
    have hsplit : Finset.sum I_plus (fun idx => c (item idx)) +
        Finset.sum I_minus (fun idx => c (item idx)) = l1NormNat c := by
      unfold l1NormNat; rw [hsum_univ_nat c, <- hunion_pm, Finset.sum_union hdisj_pm]
    have hpref_q_ub : Finset.sum I_plus (fun idx => c (item idx)) <=
        listWeightSum c (L.take q) + linfNormNat c := by
      have h1 : Finset.sum I_plus (fun idx => c (item idx)) = pref q := by unfold pref I_plus; rfl
      rw [h1]
      have hsplit_q : Finset.sum (Finset.univ.filter (fun j : Fin L.length => j.val <= q))
          (fun j => c (item j)) =
          Finset.sum (Finset.univ.filter (fun j : Fin L.length => j.val < q))
            (fun j => c (item j)) + c (item (Fin.mk q hq)) := by
        have hdisj_q : Disjoint (Finset.univ.filter (fun j : Fin L.length => j.val < q))
            {Fin.mk q hq} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_filter]
          intro h; have h2 : q < q := h.2; exact Nat.lt_irrefl q h2
        have hun_q : Union.union (Finset.univ.filter (fun j : Fin L.length => j.val < q))
            {Fin.mk q hq} = Finset.univ.filter (fun j : Fin L.length => j.val <= q) := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
            Finset.mem_univ, true_and, Fin.ext_iff]; omega
        rw [<- hun_q, Finset.sum_union hdisj_q, Finset.sum_singleton]
      have hlt_take : Finset.sum (Finset.univ.filter (fun j : Fin L.length => j.val < q))
          (fun j => c (item j)) = listWeightSum c (L.take q) := by
        unfold listWeightSum; exact (sum_take_eq_sum_filter c L q).symm
      have hcq_le := le_linfNormNat c (item (Fin.mk q hq))
      dsimp only [pref]; rw [hsplit_q, hlt_take]; omega
    have hloL : 2 * listWeightSum c (L.take q) < l1NormNat c := hlo
    have hnat : l1NormNat c <= 3 * Finset.sum I_minus (fun idx => c (item idx)) := by omega
    have hq_nat : (l1NormNat c : Rat) <= 3 * Finset.sum I_minus (fun idx => (c (item idx) : Rat)) := by
      rw [<- Nat.cast_sum]; exact_mod_cast hnat
    linarith
  let I_plus_delta : Finset (Fin L.length) :=
    I_plus.filter (fun idx => ((49 : Rat) / 100) * (l1NormNat c : Rat) <= (pref idx.val : Rat))
  let I_minus_delta : Finset (Fin L.length) :=
    I_minus.filter (fun idx => (pref idx.val : Rat) <= ((51 : Rat) / 100) * (l1NormNat c : Rat))
  have hIplus_delta_w : Finset.sum I_plus_delta (fun idx => w (item idx)) <=
      ((9 : Rat) / 100) * W_plus := by
    have hc_delta_ub : Finset.sum I_plus_delta (fun idx => (c (item idx) : Rat)) <=
        ((3 : Rat) / 100) * (l1NormNat c : Rat) := by
      by_cases hne : I_plus_delta.Nonempty
      . let imin := I_plus_delta.min' hne
        let imax := I_plus_delta.max' hne
        have himin_mem := I_plus_delta.min'_mem hne
        have himax_mem := I_plus_delta.max'_mem hne
        have himin_ge : ((49 : Rat) / 100) * (l1NormNat c : Rat) <= (pref imin.val : Rat) :=
          (Finset.mem_filter.mp himin_mem).2
        have himax_le_q : imax.val <= q :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp himax_mem).1).2
        have hsub_rng : I_plus_delta <=
            Finset.univ.filter (fun j : Fin L.length => imin.val <= j.val /\ j.val <= imax.val) := by
          intro j hj
          exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
            (And.intro (I_plus_delta.min'_le j hj) (I_plus_delta.le_max' j hj)))
        have hrng_sum : Finset.sum (Finset.univ.filter (fun j : Fin L.length =>
              imin.val <= j.val /\ j.val <= imax.val)) (fun j => c (item j)) +
            pref imin.val = pref imax.val + c (item imin) := by
          have himin_le_imax : imin.val <= imax.val := I_plus_delta.min'_le imax himax_mem
          let S_lt := Finset.univ.filter (fun j : Fin L.length => j.val < imin.val)
          let S_mid := Finset.univ.filter (fun j : Fin L.length =>
            imin.val <= j.val /\ j.val <= imax.val)
          have hd1 : Disjoint S_lt S_mid := by
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [S_lt, S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
          have hu1 : Union.union S_lt S_mid =
              Finset.univ.filter (fun j : Fin L.length => j.val <= imax.val) := by
            ext j; simp only [S_lt, S_mid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and]; omega
          have hd2 : Disjoint S_lt {imin} := by
            rw [Finset.disjoint_singleton_right]; simp only [S_lt, Finset.mem_filter]; intro h; omega
          have hu2 : Union.union S_lt {imin} =
              Finset.univ.filter (fun j : Fin L.length => j.val <= imin.val) := by
            ext j; simp only [S_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
              Finset.mem_univ, true_and, Fin.ext_iff]; omega
          have hA : Finset.sum S_lt (fun j => c (item j)) +
              Finset.sum S_mid (fun j => c (item j)) = pref imax.val := by
            dsimp only [pref]; rw [<- hu1, Finset.sum_union hd1]
          have hB : Finset.sum S_lt (fun j => c (item j)) + c (item imin) = pref imin.val := by
            dsimp only [pref]; rw [<- hu2, Finset.sum_union hd2, Finset.sum_singleton]
          have hgoal : Finset.sum S_mid (fun j => c (item j)) + pref imin.val =
              pref imax.val + c (item imin) := by omega
          exact hgoal
        have hsum_le_nat : Finset.sum I_plus_delta (fun j => c (item j)) + pref imin.val <=
            pref q + linfNormNat c := by
          have h1 : Finset.sum I_plus_delta (fun j => c (item j)) <=
              Finset.sum (Finset.univ.filter (fun j : Fin L.length =>
                imin.val <= j.val /\ j.val <= imax.val)) (fun j => c (item j)) :=
            Finset.sum_le_sum_of_subset hsub_rng
          have h2 : pref imax.val <= pref q := hpref_mono imax.val q himax_le_q
          have h3 : c (item imin) <= linfNormNat c := le_linfNormNat c (item imin)
          omega
        have hprefq_nat : 2 * pref q <= l1NormNat c + 2 * linfNormNat c := by
          have hsplit_q : Finset.sum (Finset.univ.filter (fun j : Fin L.length => j.val <= q))
              (fun j => c (item j)) =
              Finset.sum (Finset.univ.filter (fun j : Fin L.length => j.val < q))
                (fun j => c (item j)) + c (item (Fin.mk q hq)) := by
            have hdisj_q : Disjoint (Finset.univ.filter (fun j : Fin L.length => j.val < q))
                {Fin.mk q hq} := by
              rw [Finset.disjoint_singleton_right, Finset.mem_filter]
              intro h; have h2 : q < q := h.2; exact Nat.lt_irrefl q h2
            have hun_q : Union.union (Finset.univ.filter (fun j : Fin L.length => j.val < q))
                {Fin.mk q hq} = Finset.univ.filter (fun j : Fin L.length => j.val <= q) := by
              ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
                Finset.mem_univ, true_and, Fin.ext_iff]; omega
            rw [<- hun_q, Finset.sum_union hdisj_q, Finset.sum_singleton]
          have hlt_take : Finset.sum (Finset.univ.filter (fun j : Fin L.length => j.val < q))
              (fun j => c (item j)) = listWeightSum c (L.take q) := by
            unfold listWeightSum; exact (sum_take_eq_sum_filter c L q).symm
          have hcq_le := le_linfNormNat c (item (Fin.mk q hq))
          have hqdef : pref q = listWeightSum c (L.take q) + c (item (Fin.mk q hq)) := by
            dsimp only [pref]; rw [hsplit_q, hlt_take]
          have hloL : 2 * listWeightSum c (L.take q) < l1NormNat c := hlo
          omega
        have hsum_q : Finset.sum I_plus_delta (fun j => (c (item j) : Rat)) +
            (pref imin.val : Rat) <= (pref q : Rat) + (linfNormNat c : Rat) := by
          rw [<- Nat.cast_sum]; exact_mod_cast hsum_le_nat
        have hprefq_q : 2 * (pref q : Rat) <= (l1NormNat c : Rat) + 2 * (linfNormNat c : Rat) := by
          exact_mod_cast hprefq_nat
        have hlinf_q : 100 * (linfNormNat c : Rat) <= (l1NormNat c : Rat) := by
          exact_mod_cast hlinf
        linarith
      . have hem : I_plus_delta = EmptyCollection.emptyCollection := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hem, Finset.sum_empty]
        exact mul_nonneg (by norm_num : (0 : Rat) <= (3 : Rat) / 100) (Nat.cast_nonneg _)
    have havg := weighted_tail_avg_le I_plus I_plus_delta (Finset.filter_subset _ _)
      (fun idx => (c (item idx) : Rat)) (fun idx => w (item idx)) (fun b hb a ha => by
        have hnot : Not (Membership.mem I_plus_delta a) := (Finset.mem_sdiff.mp ha).2
        have ha_in : Membership.mem I_plus a := (Finset.mem_sdiff.mp ha).1
        have hlt_pref : (pref a.val : Rat) < (pref b.val : Rat) := by
          have hb_ge := (Finset.mem_filter.mp hb).2
          have ha_lt : (pref a.val : Rat) < ((49 : Rat) / 100) * (l1NormNat c : Rat) := by
            by_cases hge : ((49 : Rat) / 100) * (l1NormNat c : Rat) <= (pref a.val : Rat)
            . exact False.elim (hnot (Finset.mem_filter.mpr (And.intro ha_in hge)))
            . exact lt_of_not_ge hge
          linarith
        have ha_lt_b : a.val < b.val := by
          by_cases hba : b.val <= a.val
          . have hpm_q : (pref b.val : Rat) <= (pref a.val : Rat) :=
              Nat.cast_le.mpr (hpref_mono b.val a.val hba)
            linarith
          . exact Nat.lt_of_not_ge hba
        exact hw_ord a b (Nat.le_of_lt ha_lt_b))
    have hc_pos : 0 < Finset.sum I_plus (fun idx => (c (item idx) : Rat)) := by
      have hl1_pos : (0 : Rat) < (l1NormNat c : Rat) := by
        have h0 : 0 < c (item (Fin.mk q hq)) := hc _
        have h1 : c (item (Fin.mk q hq)) <= l1NormNat c :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        exact Nat.cast_pos.mpr (lt_of_lt_of_le h0 h1)
      linarith
    have hW_nn : 0 <= W_plus :=
      Finset.sum_nonneg fun idx hidx => hw_nonneg idx (Finset.mem_filter.mp hidx).2
    have hstep1 : Finset.sum I_plus_delta (fun idx => w (item idx)) *
          Finset.sum I_plus (fun idx => (c (item idx) : Rat)) <=
        (((3 : Rat) / 100) * (l1NormNat c : Rat)) * W_plus :=
      le_trans havg (mul_le_mul_of_nonneg_right hc_delta_ub hW_nn)
    have hstep2 : (((3 : Rat) / 100) * (l1NormNat c : Rat)) * W_plus <=
        (((9 : Rat) / 100) * W_plus) * Finset.sum I_plus (fun idx => (c (item idx) : Rat)) := by
      have hmul := mul_le_mul_of_nonneg_left hc_Iplus_lb
        (mul_nonneg (by norm_num : (0 : Rat) <= (9 : Rat) / 100) hW_nn)
      linarith
    exact le_of_mul_le_mul_right (le_trans hstep1 hstep2) hc_pos
  have hIminus_delta_w : Finset.sum I_minus_delta (fun idx => -w (item idx)) <=
      ((9 : Rat) / 100) * W_minus := by
    have hc_delta_ub : Finset.sum I_minus_delta (fun idx => (c (item idx) : Rat)) <=
        ((3 : Rat) / 100) * (l1NormNat c : Rat) := by
      by_cases hne : I_minus_delta.Nonempty
      . let imax := I_minus_delta.max' hne
        have himax_mem := I_minus_delta.max'_mem hne
        have hq_imax : q < imax.val :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp himax_mem).1).2
        have himax_le : (pref imax.val : Rat) <= ((51 : Rat) / 100) * (l1NormNat c : Rat) :=
          (Finset.mem_filter.mp himax_mem).2
        have hsub_rng : I_minus_delta <=
            Finset.univ.filter (fun j : Fin L.length => q < j.val /\ j.val <= imax.val) := by
          intro j hj
          have hq_lt : q < j.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
            (And.intro hq_lt (I_minus_delta.le_max' j hj)))
        have hsplit_max : pref q + Finset.sum (Finset.univ.filter (fun j : Fin L.length =>
            q < j.val /\ j.val <= imax.val)) (fun j => c (item j)) = pref imax.val := by
          let S_q := Finset.univ.filter (fun j : Fin L.length => j.val <= q)
          let S_m := Finset.univ.filter (fun j : Fin L.length => q < j.val /\ j.val <= imax.val)
          have hd : Disjoint S_q S_m := by
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [S_q, S_m, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
          have hu : Union.union S_q S_m =
              Finset.univ.filter (fun j : Fin L.length => j.val <= imax.val) := by
            ext j; simp only [S_q, S_m, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and]; omega
          dsimp only [pref]; rw [<- hu, Finset.sum_union hd]
        have hsum_le_nat : pref q + Finset.sum I_minus_delta (fun j => c (item j)) <=
            pref imax.val := by
          have h1 : Finset.sum I_minus_delta (fun j => c (item j)) <=
              Finset.sum (Finset.univ.filter (fun j : Fin L.length =>
                q < j.val /\ j.val <= imax.val)) (fun j => c (item j)) :=
            Finset.sum_le_sum_of_subset hsub_rng
          omega
        have hhiL : l1NormNat c <= 2 * listWeightSum c (L.take (q + 1)) := hhi
        have hprefq_lb : l1NormNat c <= 2 * pref q := by rw [hpref_take q]; exact hhiL
        have hsum_q : (pref q : Rat) + Finset.sum I_minus_delta (fun j => (c (item j) : Rat)) <=
            (pref imax.val : Rat) := by
          rw [<- Nat.cast_sum]; exact_mod_cast hsum_le_nat
        have hprefq_q : (l1NormNat c : Rat) <= 2 * (pref q : Rat) := by exact_mod_cast hprefq_lb
        linarith
      . have hem : I_minus_delta = EmptyCollection.emptyCollection := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hem, Finset.sum_empty]
        exact mul_nonneg (by norm_num : (0 : Rat) <= (3 : Rat) / 100) (Nat.cast_nonneg _)
    have havg := weighted_tail_avg_le I_minus I_minus_delta (Finset.filter_subset _ _)
      (fun idx => (c (item idx) : Rat)) (fun idx => -w (item idx)) (fun b hb a ha => by
        have hnot : Not (Membership.mem I_minus_delta a) := (Finset.mem_sdiff.mp ha).2
        have ha_in : Membership.mem I_minus a := (Finset.mem_sdiff.mp ha).1
        have hlt_pref : (pref b.val : Rat) < (pref a.val : Rat) := by
          have hb_le := (Finset.mem_filter.mp hb).2
          have ha_gt : ((51 : Rat) / 100) * (l1NormNat c : Rat) < (pref a.val : Rat) := by
            by_cases hle : (pref a.val : Rat) <= ((51 : Rat) / 100) * (l1NormNat c : Rat)
            . exact False.elim (hnot (Finset.mem_filter.mpr (And.intro ha_in hle)))
            . exact lt_of_not_ge hle
          linarith
        have hb_lt_a : b.val < a.val := by
          by_cases hab : a.val <= b.val
          . have hpm_q : (pref a.val : Rat) <= (pref b.val : Rat) :=
              Nat.cast_le.mpr (hpref_mono a.val b.val hab)
            linarith
          . exact Nat.lt_of_not_ge hab
        have hwo := hw_ord b a (Nat.le_of_lt hb_lt_a)
        linarith)
    have hc_pos : 0 < Finset.sum I_minus (fun idx => (c (item idx) : Rat)) := by
      have hl1_pos : (0 : Rat) < (l1NormNat c : Rat) := by
        have h0 : 0 < c (item (Fin.mk q hq)) := hc _
        have h1 : c (item (Fin.mk q hq)) <= l1NormNat c :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        exact Nat.cast_pos.mpr (lt_of_lt_of_le h0 h1)
      linarith
    have hW_nn : 0 <= W_minus :=
      Finset.sum_nonneg fun idx hidx => by linarith [hw_nonpos idx (Finset.mem_filter.mp hidx).2]
    have hstep1 : Finset.sum I_minus_delta (fun idx => -w (item idx)) *
          Finset.sum I_minus (fun idx => (c (item idx) : Rat)) <=
        (((3 : Rat) / 100) * (l1NormNat c : Rat)) * W_minus :=
      le_trans havg (mul_le_mul_of_nonneg_right hc_delta_ub hW_nn)
    have hstep2 : (((3 : Rat) / 100) * (l1NormNat c : Rat)) * W_minus <=
        (((9 : Rat) / 100) * W_minus) * Finset.sum I_minus (fun idx => (c (item idx) : Rat)) := by
      have hmul := mul_le_mul_of_nonneg_left hc_Iminus_lb
        (mul_nonneg (by norm_num : (0 : Rat) <= (9 : Rat) / 100) hW_nn)
      linarith
    exact le_of_mul_le_mul_right (le_trans hstep1 hstep2) hc_pos
  have hsub_central : central <= Union.union I_plus_delta I_minus_delta := by
    intro idx hidx
    have hmem := (Finset.mem_filter.mp hidx).2
    by_cases hle : idx.val <= q
    . exact Finset.mem_union_left _ (Finset.mem_filter.mpr (And.intro
        (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hle)) hmem.1))
    . exact Finset.mem_union_right _ (Finset.mem_filter.mpr (And.intro
        (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (Nat.lt_of_not_ge hle))) hmem.2))
  have hdisj_delta : Disjoint I_plus_delta I_minus_delta := by
    rw [Finset.disjoint_left]; intro idx h1 h2
    have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    omega
  have hsum_plus : Finset.sum I_plus_delta (fun idx => |w (item idx)|) =
      Finset.sum I_plus_delta (fun idx => w (item idx)) :=
    Finset.sum_congr rfl fun idx hidx =>
      abs_of_nonneg (hw_nonneg idx (Finset.mem_filter.mp (Finset.mem_filter.mp hidx).1).2)
  have hsum_minus : Finset.sum I_minus_delta (fun idx => |w (item idx)|) =
      Finset.sum I_minus_delta (fun idx => -w (item idx)) :=
    Finset.sum_congr rfl fun idx hidx =>
      abs_of_nonpos (hw_nonpos idx (Finset.mem_filter.mp (Finset.mem_filter.mp hidx).1).2)
  calc Finset.sum central (fun idx => |w (item idx)|)
      <= Finset.sum (Union.union I_plus_delta I_minus_delta) (fun idx => |w (item idx)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_central (fun _ _ _ => abs_nonneg _)
    _ = Finset.sum I_plus_delta (fun idx => w (item idx)) +
          Finset.sum I_minus_delta (fun idx => -w (item idx)) := by
        rw [Finset.sum_union hdisj_delta, hsum_plus, hsum_minus]
    _ <= ((9 : Rat) / 100) * W_plus + ((9 : Rat) / 100) * W_minus :=
        add_le_add hIplus_delta_w hIminus_delta_w
    _ = ((9 : Rat) / 100) * l1NormRat w := by rw [hl1w_eq]; ring

/-- **Claim 7 (Signed Relative-Profit Bound).** Under three disjoint additive bases for
`{0, ..., ||c||_infty}` each of weight `<= ||c||_1 / 100`, even `||c||_1`, and `||c||_infty <= ||c||_1 / 100`,
greedy knapsack fill plus basis completion produces `J` with `2 * c(J) = ||c||_1` and
`sum_{J} w - sum_{Univ \ J} w >= (1/8) * ||w||_1`. -/
theorem lem5_signed_sum_bound {n : Nat} {c ctilde : Fin n -> Nat}
    (hc : forall i, 0 < c i) (hlinf : 100 * linfNormNat c <= l1NormNat c)
    (heven : Even (l1NormNat c))
    {B1 B2 B3 : Finset (Fin n)} (hdisj12 : Disjoint B1 B2) (hdisj13 : Disjoint B1 B3)
    (hdisj23 : Disjoint B2 B3)
    (hB1 : IsIndexBasis c B1 (linfNormNat c)) (hB2 : IsIndexBasis c B2 (linfNormNat c))
    (hB3 : IsIndexBasis c B3 (linfNormNat c))
    (hBc1 : 100 * Finset.sum B1 c <= l1NormNat c)
    (hBc2 : 100 * Finset.sum B2 c <= l1NormNat c)
    (hBc3 : 100 * Finset.sum B3 c <= l1NormNat c)
    {q : Nat} (hq : q < (ratioSortList c ctilde hc).length)
    (hlo : 2 * listWeightSum c ((ratioSortList c ctilde hc).take q) < l1NormNat c)
    (hhi : l1NormNat c <= 2 * listWeightSum c ((ratioSortList c ctilde hc).take (q + 1))) :
    let L := ratioSortList c ctilde hc
    let mu : Rat := (ctilde (L[q]'hq) : Rat) / (c (L[q]'hq) : Rat)
    let w : Fin n -> Rat := fun i => (ctilde i : Rat) - mu * (c i : Rat)
    exists J : Finset (Fin n),
      2 * Finset.sum J c = l1NormNat c /\
      ((1 : Rat) / 8) * l1NormRat w <=
        Finset.sum J w - Finset.sum (Finset.univ \ J) w := by
  intro L mu w
  let item : Fin L.length -> Fin n := fun idx => L[idx.val]'idx.isLt
  have hbij := @ratioSortList_item_bij n c ctilde hc
  have hitem_inj : Function.Injective item := hbij.1
  have hitem_surj : forall i : Fin n, exists idx : Fin L.length, item idx = i := hbij.2
  have hsum_univ_eq : forall f : Fin n -> Rat,
      Finset.sum Finset.univ f = Finset.sum Finset.univ (fun idx : Fin L.length => f (item idx)) := by
    intro f; symm
    refine Finset.sum_bij (fun idx _ => item idx) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => hitem_inj h) (fun i _ => by
        cases hitem_surj i with | intro idx hidx =>
        exact Exists.intro idx (Exists.intro (Finset.mem_univ _) hidx))
      (fun _ _ => rfl)
  let pref : Nat -> Nat := fun k =>
    Finset.sum (Finset.univ.filter (fun j : Fin L.length => j.val <= k)) (fun j => c (item j))
  let central : Finset (Fin L.length) := Finset.univ.filter (fun idx =>
    ((49 : Rat) / 100) * (l1NormNat c : Rat) <= (pref idx.val : Rat) /\
    (pref idx.val : Rat) <= ((51 : Rat) / 100) * (l1NormNat c : Rat))
  have hcentral := lem5_central_window_bound hc hlinf hq hlo hhi
  change Finset.sum central (fun idx => |w (item idx)|) <= ((9 : Rat) / 100) * l1NormRat w at hcentral
  have hB_pick : exists B : Finset (Fin n),
      IsIndexBasis c B (linfNormNat c) /\
      100 * Finset.sum B c <= l1NormNat c /\
      3 * Finset.sum B (fun i => |w i|) <= l1NormRat w := by
    have hsum3 : Finset.sum B1 (fun i => |w i|) + Finset.sum B2 (fun i => |w i|) +
        Finset.sum B3 (fun i => |w i|) <= l1NormRat w := by
      have hd12_3 : Disjoint (Union.union B1 B2) B3 :=
        Finset.disjoint_union_left.mpr (And.intro hdisj13 hdisj23)
      have hsum_union : Finset.sum (Union.union (Union.union B1 B2) B3) (fun i => |w i|) =
          Finset.sum B1 (fun i => |w i|) + Finset.sum B2 (fun i => |w i|) +
          Finset.sum B3 (fun i => |w i|) := by
        rw [Finset.sum_union hd12_3, Finset.sum_union hdisj12]
      rw [<- hsum_union]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
    by_cases h1 : 3 * Finset.sum B1 (fun i => |w i|) <= l1NormRat w
    . exact Exists.intro B1 (And.intro hB1 (And.intro hBc1 h1))
    . by_cases h2 : 3 * Finset.sum B2 (fun i => |w i|) <= l1NormRat w
      . exact Exists.intro B2 (And.intro hB2 (And.intro hBc2 h2))
      . exact Exists.intro B3 (And.intro hB3 (And.intro hBc3 (by linarith)))
  cases hB_pick with | intro B hB =>
  have hB_is := hB.1
  have hBc100 := hB.2.1
  have hBw_le := hB.2.2
  let prefNonB : Nat -> Finset (Fin n) :=
    fun k => (Finset.univ.filter (fun idx : Fin L.length => idx.val < k)).image item \ B
  have hstep_k : forall (d k : Nat), k + d = L.length ->
      2 * Finset.sum (prefNonB k) c <= l1NormNat c ->
      exists k0 : Nat, k0 <= L.length /\
        2 * Finset.sum (prefNonB k0) c <= l1NormNat c /\
        (k0 = L.length \/ l1NormNat c < 2 * Finset.sum (prefNonB (k0 + 1)) c) := by
    intro d; induction d with
    | zero =>
      intro k hk hle; exact Exists.intro k (And.intro (by omega) (And.intro hle (Or.inl hk)))
    | succ d ih =>
      intro k hk hle
      by_cases hnext : 2 * Finset.sum (prefNonB (k + 1)) c <= l1NormNat c
      . exact ih (k + 1) (by omega) hnext
      . exact Exists.intro k (And.intro (by omega) (And.intro hle (Or.inr (Nat.lt_of_not_ge hnext))))
  have h0_nonB : 2 * Finset.sum (prefNonB 0) c <= l1NormNat c := by
    have hem : prefNonB 0 = EmptyCollection.emptyCollection := by
      ext i; simp only [prefNonB, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]; intro h; omega
    rw [hem, Finset.sum_empty]; omega
  cases hstep_k L.length 0 (Nat.zero_add L.length) h0_nonB with | intro k0 hk0 =>
  have hk0_lt : k0 < L.length \/ (k0 = L.length /\ 2 * Finset.sum (prefNonB k0) c = l1NormNat c) := by
    rcases hk0.2.2 with hk_eq | hgt
    . right
      have hfull : prefNonB k0 = Finset.univ \ B := by
        ext i; simp only [prefNonB, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro _; cases hitem_surj i with | intro idx hidx =>
        exact Exists.intro idx (And.intro (by rw [hk_eq]; exact idx.isLt) hidx)
      rw [hfull]
      have hl1_pos : 0 < l1NormNat c :=
        lt_of_lt_of_le (hc (L[q]'hq)) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
      have h2lo : 2 * Finset.sum (Finset.univ \ B) c <= l1NormNat c := by rw [<- hfull]; exact hk0.2.1
      have hsplit := Finset.sum_sdiff (Finset.subset_univ B) (f := c)
      change Finset.sum (Finset.univ \ B) c + Finset.sum B c = l1NormNat c at hsplit
      exfalso; omega
    . left
      by_cases hlt : k0 < L.length
      . exact hlt
      . exfalso
        have heq : k0 = L.length := by omega
        have h1 : prefNonB (k0 + 1) = prefNonB k0 := by
          ext i; simp only [prefNonB, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          . intro h; cases h with | intro himg hnb =>
            cases himg with | intro idx hidxEx =>
            exact And.intro (Exists.intro idx (And.intro (by omega) hidxEx.2)) hnb
          . intro h; cases h with | intro himg hnb =>
            cases himg with | intro idx hidxEx =>
            exact And.intro (Exists.intro idx (And.intro (by omega) hidxEx.2)) hnb
        rw [h1] at hgt; omega
  have hk0_ub : l1NormNat c <= 2 * Finset.sum (prefNonB k0) c + 2 * linfNormNat c := by
    rcases hk0_lt with hlt | hfull_eq
    . let ik0 : Fin L.length := Fin.mk k0 hlt
      have hsub : prefNonB (k0 + 1) <= insert (item ik0) (prefNonB k0) := by
        intro i hi
        simp only [prefNonB, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hi
        cases hi with | intro himg hnb =>
        cases himg with | intro idx hidxEx =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidxEx.1 with h1 | h2
        . have hnb' : Not (Membership.mem B (item idx)) := by rw [hidxEx.2]; exact hnb
          rw [<- hidxEx.2]
          exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr (And.intro
            (Finset.mem_image.mpr (Exists.intro idx (And.intro
              (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) h1)) rfl))) hnb'))
        . have hidx_eq : idx = ik0 := Fin.ext h2
          rw [<- hidxEx.2, hidx_eq]; exact Finset.mem_insert_self _ _
      have hsum_le : Finset.sum (prefNonB (k0 + 1)) c <=
          Finset.sum (prefNonB k0) c + c (item ik0) := by
        calc Finset.sum (prefNonB (k0 + 1)) c
            <= Finset.sum (insert (item ik0) (prefNonB k0)) c := Finset.sum_le_sum_of_subset hsub
          _ <= Finset.sum (prefNonB k0) c + c (item ik0) := by
              by_cases hm : Membership.mem (prefNonB k0) (item ik0)
              . rw [Finset.insert_eq_of_mem hm]; exact Nat.le_add_right _ _
              . rw [Finset.sum_insert hm]; exact le_of_eq (Nat.add_comm _ _)
      have hgt : l1NormNat c < 2 * Finset.sum (prefNonB (k0 + 1)) c := by
        rcases hk0.2.2 with heq | hgt
        . omega
        . exact hgt
      have hci_le := le_linfNormNat c (item ik0)
      omega
    . have := hfull_eq.2; omega
  cases even_iff_two_dvd.mp heven with | intro half hhalf =>
  have hP0_lo : 2 * Finset.sum (prefNonB k0) c <= l1NormNat c := hk0.2.1
  let gap : Nat := half - Finset.sum (prefNonB k0) c
  have hgap : gap <= linfNormNat c := by omega
  cases hB_is gap hgap with | intro J' hJ' =>
  have hdisj_PJ : Disjoint (prefNonB k0) J' := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    exact (Finset.mem_sdiff.mp hi1).2 (hJ'.1 hi2)
  let J : Finset (Fin n) := Union.union (prefNonB k0) J'
  have hJ_half : 2 * Finset.sum J c = l1NormNat c := by
    have hgap_def : gap = half - Finset.sum (prefNonB k0) c := rfl
    have hJ'eq : Finset.sum J' c = gap := hJ'.2
    have hsumJ : Finset.sum J c = Finset.sum (prefNonB k0) c + Finset.sum J' c :=
      Finset.sum_union hdisj_PJ
    rw [hsumJ, hJ'eq, hgap_def]
    have hhalf_le : Finset.sum (prefNonB k0) c <= half := by omega
    rw [Nat.add_sub_of_le hhalf_le]
    exact hhalf.symm
  refine Exists.intro J (And.intro hJ_half ?_)
  have hpref_k0_lb : (l1NormNat c : Rat) / 2 - (linfNormNat c : Rat) <=
      ((Finset.sum (prefNonB k0) c : Nat) : Rat) := by
    have hq : (l1NormNat c : Rat) <= 2 * ((Finset.sum (prefNonB k0) c : Nat) : Rat) +
        2 * (linfNormNat c : Rat) := by exact_mod_cast hk0_ub
    linarith
  have hpref_k0_ub : 2 * ((Finset.sum (prefNonB k0) c : Nat) : Rat) <= (l1NormNat c : Rat) := by
    exact_mod_cast hk0.2.1
  have hlinf_q : 100 * (linfNormNat c : Rat) <= (l1NormNat c : Rat) := by exact_mod_cast hlinf
  have hBc_q : 100 * ((Finset.sum B c : Nat) : Rat) <= (l1NormNat c : Rat) := by exact_mod_cast hBc100
  have hidx_bad_plus : forall idx : Fin L.length, idx.val <= q ->
      Not (Membership.mem J (item idx)) ->
      Membership.mem B (item idx) \/ Membership.mem central idx := by
    intro idx hq_le hnotJ
    by_cases hBmem : Membership.mem B (item idx)
    . exact Or.inl hBmem
    . right
      have hk0_le_idx : k0 <= idx.val := by
        by_cases hlt : idx.val < k0
        . exfalso; apply hnotJ; apply Finset.mem_union_left
          exact Finset.mem_sdiff.mpr (And.intro (Finset.mem_image.mpr
            (Exists.intro idx (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hlt)) rfl)))
            hBmem)
        . exact Nat.le_of_not_lt hlt
      have hsub_k0 : prefNonB k0 <=
          (Finset.univ.filter (fun j : Fin L.length => j.val <= idx.val)).image item := by
        intro i hi
        cases Finset.mem_image.mp (Finset.mem_sdiff.mp hi).1 with | intro j hj =>
        have hj_lt := (Finset.mem_filter.mp hj.1).2
        rw [<- hj.2]
        exact Finset.mem_image.mpr (Exists.intro j (And.intro
          (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (by omega))) rfl))
      have hsum_img : Finset.sum ((Finset.univ.filter (fun j : Fin L.length => j.val <= idx.val)).image item) c =
          pref idx.val := by
        unfold pref; rw [Finset.sum_image (fun x _ y _ hxy => hitem_inj hxy)]
      have hpref_ge_q : ((Finset.sum (prefNonB k0) c : Nat) : Rat) <= (pref idx.val : Rat) := by
        apply Nat.cast_le.mpr; rw [<- hsum_img]; exact Finset.sum_le_sum_of_subset hsub_k0
      have hpref_ub_q : (pref idx.val : Rat) <= ((51 : Rat) / 100) * (l1NormNat c : Rat) := by
        have hpref_take : pref q = listWeightSum c (L.take (q + 1)) := by
          unfold pref listWeightSum; rw [sum_take_eq_sum_filter c L (q + 1)]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hpref_le_q : pref idx.val <= pref q := Finset.sum_le_sum_of_subset fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (le_trans hj hq_le))
        have hsplit_q : Finset.sum (Finset.univ.filter (fun j : Fin L.length => j.val <= q))
            (fun j => c (item j)) =
            Finset.sum (Finset.univ.filter (fun j : Fin L.length => j.val < q))
              (fun j => c (item j)) + c (item (Fin.mk q hq)) := by
          have hdisj_q : Disjoint (Finset.univ.filter (fun j : Fin L.length => j.val < q))
              {Fin.mk q hq} := by
            rw [Finset.disjoint_singleton_right, Finset.mem_filter]
            intro h; have h2 : q < q := h.2; exact Nat.lt_irrefl q h2
          have hun_q : Union.union (Finset.univ.filter (fun j : Fin L.length => j.val < q))
              {Fin.mk q hq} = Finset.univ.filter (fun j : Fin L.length => j.val <= q) := by
            ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
              Finset.mem_univ, true_and, Fin.ext_iff]; omega
          rw [<- hun_q, Finset.sum_union hdisj_q, Finset.sum_singleton]
        have hlt_take : Finset.sum (Finset.univ.filter (fun j : Fin L.length => j.val < q))
            (fun j => c (item j)) = listWeightSum c (L.take q) := by
          unfold listWeightSum; exact (sum_take_eq_sum_filter c L q).symm
        have hcq_le := le_linfNormNat c (item (Fin.mk q hq))
        have hq_nat : 2 * pref idx.val <= l1NormNat c + 2 * linfNormNat c := by
          have hqdef : pref q = listWeightSum c (L.take q) + c (item (Fin.mk q hq)) := by
            dsimp only [pref]; rw [hsplit_q, hlt_take]
          have hloL : 2 * listWeightSum c (L.take q) < l1NormNat c := hlo
          omega
        have hq_rat : 2 * (pref idx.val : Rat) <= (l1NormNat c : Rat) + 2 * (linfNormNat c : Rat) := by
          exact_mod_cast hq_nat
        linarith
      exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (And.intro (by linarith) hpref_ub_q))
  have hidx_bad_minus : forall idx : Fin L.length, q < idx.val ->
      Membership.mem J (item idx) ->
      Membership.mem B (item idx) \/ Membership.mem central idx := by
    intro idx hq_gt hJmem
    by_cases hBmem : Membership.mem B (item idx)
    . exact Or.inl hBmem
    . right
      have hP0_mem : Membership.mem (prefNonB k0) (item idx) := by
        rcases Finset.mem_union.mp hJmem with h1 | h2
        . exact h1
        . exact False.elim (hBmem (hJ'.1 h2))
      have hidx_lt_k0 : idx.val < k0 := by
        cases Finset.mem_image.mp (Finset.mem_sdiff.mp hP0_mem).1 with | intro j hj =>
        have heq := hitem_inj hj.2
        rw [<- heq]
        exact (Finset.mem_filter.mp hj.1).2
      have hsub_idx : (Finset.univ.filter (fun j : Fin L.length => j.val <= idx.val)).image item <=
          Union.union (prefNonB k0) B := by
        intro i hi
        cases Finset.mem_image.mp hi with | intro j hj =>
        rw [<- hj.2]
        by_cases hjb : Membership.mem B (item j)
        . exact Finset.mem_union_right _ hjb
        . apply Finset.mem_union_left
          have hj_le := (Finset.mem_filter.mp hj.1).2
          exact Finset.mem_sdiff.mpr (And.intro (Finset.mem_image.mpr (Exists.intro j
            (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (by omega))) rfl)))
            hjb)
      have hsum_img : Finset.sum ((Finset.univ.filter (fun j : Fin L.length => j.val <= idx.val)).image item) c =
          pref idx.val := by
        unfold pref; rw [Finset.sum_image (fun x _ y _ hxy => hitem_inj hxy)]
      have hpref_le_q : (pref idx.val : Rat) <=
          ((Finset.sum (prefNonB k0) c : Nat) : Rat) + ((Finset.sum B c : Nat) : Rat) := by
        have hnat : pref idx.val <= Finset.sum (prefNonB k0) c + Finset.sum B c := by
          rw [<- hsum_img]
          calc Finset.sum ((Finset.univ.filter (fun j : Fin L.length => j.val <= idx.val)).image item) c
              <= Finset.sum (Union.union (prefNonB k0) B) c := Finset.sum_le_sum_of_subset hsub_idx
            _ <= Finset.sum (prefNonB k0) c + Finset.sum B c := by
                rw [<- Finset.sum_union_inter]; exact Nat.le_add_right _ _
        exact_mod_cast hnat
      have hpref_lb_q : ((49 : Rat) / 100) * (l1NormNat c : Rat) <= (pref idx.val : Rat) := by
        have hpref_take : pref q = listWeightSum c (L.take (q + 1)) := by
          unfold pref listWeightSum; rw [sum_take_eq_sum_filter c L (q + 1)]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hle_q : pref q <= pref idx.val := Finset.sum_le_sum_of_subset fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (le_trans hj (Nat.le_of_lt hq_gt)))
        have hhiL : l1NormNat c <= 2 * listWeightSum c (L.take (q + 1)) := hhi
        have hq_nat : l1NormNat c <= 2 * pref idx.val := by rw [<- hpref_take] at hhiL; omega
        have hq_rat : (l1NormNat c : Rat) <= 2 * (pref idx.val : Rat) := by exact_mod_cast hq_nat
        linarith
      exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (And.intro hpref_lb_q (by linarith)))
  have hsplit_J : Finset.sum J w - Finset.sum (Finset.univ \ J) w =
      Finset.sum Finset.univ (fun idx : Fin L.length =>
        if Membership.mem J (item idx) then w (item idx) else -w (item idx)) := by
    rw [<- hsum_univ_eq (fun i => if Membership.mem J i then w i else -w i)]
    have hfilter_J : Finset.sum Finset.univ (fun i => if Membership.mem J i then w i else 0) =
        Finset.sum J w := by
      rw [<- Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp) (fun _ _ => rfl)
    have hfilter_notJ : Finset.sum Finset.univ (fun i => if Membership.mem J i then 0 else w i) =
        Finset.sum (Finset.univ \ J) w := by
      have hite : Finset.sum Finset.univ (fun i => if Membership.mem J i then 0 else w i) =
          Finset.sum Finset.univ (fun i => if Not (Membership.mem J i) then w i else 0) :=
        Finset.sum_congr rfl fun i _ => by by_cases hi : Membership.mem J i <;> simp [hi]
      rw [hite, <- Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp [Finset.mem_sdiff]) (fun _ _ => rfl)
    calc Finset.sum J w - Finset.sum (Finset.univ \ J) w
        = Finset.sum Finset.univ (fun i => if Membership.mem J i then w i else 0) -
            Finset.sum Finset.univ (fun i => if Membership.mem J i then 0 else w i) := by
          rw [hfilter_J, hfilter_notJ]
      _ = Finset.sum Finset.univ (fun i =>
            (if Membership.mem J i then w i else 0) - (if Membership.mem J i then 0 else w i)) := by
          rw [<- Finset.sum_sub_distrib]
      _ = Finset.sum Finset.univ (fun i => if Membership.mem J i then w i else -w i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : Membership.mem J i <;> simp [hi]
  let err : Fin L.length -> Rat := fun idx =>
    (if Membership.mem B (item idx) then |w (item idx)| else 0) +
    (if Membership.mem central idx then |w (item idx)| else 0)
  have herr_sum : Finset.sum Finset.univ err <=
      Finset.sum B (fun i => |w i|) + Finset.sum central (fun idx => |w (item idx)|) := by
    have h1 : Finset.sum Finset.univ (fun idx : Fin L.length =>
        if Membership.mem B (item idx) then |w (item idx)| else 0) =
        Finset.sum B (fun i => |w i|) := by
      rw [<- hsum_univ_eq (fun i => if Membership.mem B i then |w i| else 0), <- Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp) (fun _ _ => rfl)
    have h2 : Finset.sum Finset.univ (fun idx : Fin L.length =>
        if Membership.mem central idx then |w (item idx)| else 0) =
        Finset.sum central (fun idx => |w (item idx)|) := by
      rw [<- Finset.sum_filter]
      refine Finset.sum_congr (by ext idx; simp) (fun _ _ => rfl)
    unfold err
    rw [Finset.sum_add_distrib, h1, h2]
  have hw_nonneg : forall idx : Fin L.length, idx.val <= q -> 0 <= w (item idx) := by
    intro idx hle
    have hcross_q : (ctilde (L[q]'hq) : Rat) * (c (item idx) : Rat) <=
        (ctilde (item idx) : Rat) * (c (L[q]'hq) : Rat) := by
      exact_mod_cast @ratioSortList_mono_cross n c ctilde hc idx (Fin.mk q hq) hle
    have hcq : (0 : Rat) < (c (L[q]'hq) : Rat) := Nat.cast_pos.mpr (hc _)
    unfold w mu
    have hmu : mu * (c (item idx) : Rat) <= (ctilde (item idx) : Rat) := by
      have heq : mu * (c (item idx) : Rat) =
          ((ctilde (L[q]'hq) : Rat) * (c (item idx) : Rat)) / (c (L[q]'hq) : Rat) := by
        unfold mu; ring
      rw [heq]
      calc ((ctilde (L[q]'hq) : Rat) * (c (item idx) : Rat)) / (c (L[q]'hq) : Rat)
          <= ((ctilde (item idx) : Rat) * (c (L[q]'hq) : Rat)) / (c (L[q]'hq) : Rat) :=
            div_le_div_of_nonneg_right hcross_q (le_of_lt hcq)
        _ = (ctilde (item idx) : Rat) := by field_simp [ne_of_gt hcq]
    linarith
  have hw_nonpos : forall idx : Fin L.length, q < idx.val -> w (item idx) <= 0 := by
    intro idx hlt
    have hcross_q : (ctilde (item idx) : Rat) * (c (L[q]'hq) : Rat) <=
        (ctilde (L[q]'hq) : Rat) * (c (item idx) : Rat) := by
      exact_mod_cast @ratioSortList_mono_cross n c ctilde hc (Fin.mk q hq) idx (Nat.le_of_lt hlt)
    have hcq : (0 : Rat) < (c (L[q]'hq) : Rat) := Nat.cast_pos.mpr (hc _)
    unfold w mu
    have hmu : (ctilde (item idx) : Rat) <= mu * (c (item idx) : Rat) := by
      have heq : mu * (c (item idx) : Rat) =
          ((ctilde (L[q]'hq) : Rat) * (c (item idx) : Rat)) / (c (L[q]'hq) : Rat) := by
        unfold mu; ring
      rw [heq]
      calc (ctilde (item idx) : Rat)
          = ((ctilde (item idx) : Rat) * (c (L[q]'hq) : Rat)) / (c (L[q]'hq) : Rat) := by
            field_simp [ne_of_gt hcq]
        _ <= ((ctilde (L[q]'hq) : Rat) * (c (item idx) : Rat)) / (c (L[q]'hq) : Rat) :=
            div_le_div_of_nonneg_right hcross_q (le_of_lt hcq)
    linarith
  have hpointwise : forall idx : Fin L.length,
      |w (item idx)| - 2 * err idx <=
        (if Membership.mem J (item idx) then w (item idx) else -w (item idx)) := by
    intro idx
    have herr_nn : 0 <= err idx := by
      unfold err
      have ha : 0 <= if Membership.mem B (item idx) then |w (item idx)| else 0 := by
        by_cases h : Membership.mem B (item idx) <;> simp [h, abs_nonneg]
      have hb : 0 <= if Membership.mem central idx then |w (item idx)| else 0 := by
        by_cases h : Membership.mem central idx <;> simp [h, abs_nonneg]
      linarith
    by_cases hq_le : idx.val <= q
    . have habs : |w (item idx)| = w (item idx) := abs_of_nonneg (hw_nonneg idx hq_le)
      by_cases hJmem : Membership.mem J (item idx)
      . simp only [hJmem, ite_true]; linarith
      . simp only [hJmem, ite_false]
        have herr_ge : |w (item idx)| <= err idx := by
          rcases hidx_bad_plus idx hq_le hJmem with hBmem | hcmem
          . unfold err
            have hb_nn : 0 <= if Membership.mem central idx then |w (item idx)| else 0 := by
              by_cases h : Membership.mem central idx <;> simp [h, abs_nonneg]
            simp [hBmem]; exact hb_nn
          . unfold err
            have ha_nn : 0 <= if Membership.mem B (item idx) then |w (item idx)| else 0 := by
              by_cases h : Membership.mem B (item idx) <;> simp [h, abs_nonneg]
            simp [hcmem]; exact ha_nn
        linarith
    . have hq_gt : q < idx.val := Nat.lt_of_not_ge hq_le
      have habs : |w (item idx)| = -w (item idx) := abs_of_nonpos (hw_nonpos idx hq_gt)
      by_cases hJmem : Membership.mem J (item idx)
      . simp only [hJmem, ite_true]
        have herr_ge : |w (item idx)| <= err idx := by
          rcases hidx_bad_minus idx hq_gt hJmem with hBmem | hcmem
          . unfold err
            have hb_nn : 0 <= if Membership.mem central idx then |w (item idx)| else 0 := by
              by_cases h : Membership.mem central idx <;> simp [h, abs_nonneg]
            simp [hBmem]; exact hb_nn
          . unfold err
            have ha_nn : 0 <= if Membership.mem B (item idx) then |w (item idx)| else 0 := by
              by_cases h : Membership.mem B (item idx) <;> simp [h, abs_nonneg]
            simp [hcmem]; exact ha_nn
        linarith
      . simp only [hJmem, ite_false]; linarith
  have hsum_pw : l1NormRat w - 2 * Finset.sum Finset.univ err <=
      Finset.sum J w - Finset.sum (Finset.univ \ J) w := by
    rw [hsplit_J]
    have hnorm : l1NormRat w = Finset.sum Finset.univ (fun idx : Fin L.length => |w (item idx)|) := by
      unfold l1NormRat; exact hsum_univ_eq (fun i => |w i|)
    rw [hnorm]
    calc Finset.sum Finset.univ (fun idx : Fin L.length => |w (item idx)|) - 2 * Finset.sum Finset.univ err
        = Finset.sum Finset.univ (fun idx : Fin L.length => |w (item idx)| - 2 * err idx) := by
          rw [Finset.mul_sum, Finset.sum_sub_distrib]
      _ <= Finset.sum Finset.univ (fun idx : Fin L.length =>
            if Membership.mem J (item idx) then w (item idx) else -w (item idx)) :=
          Finset.sum_le_sum fun idx _ => hpointwise idx
  have hw_nn : 0 <= l1NormRat w := l1NormRat_nonneg w
  linarith

/-- **Full Lemma 5 (`lem5_knapsack_lower_bound`, `[RS12-E3, P2-3]`).** Under three disjoint
additive bases of weight `<= ||c||_1 / 100`, even `||c||_1`, `||c||_infty <= ||c||_1 / 100`,
and a nonnegative `x*(eps)`-critical vector `ctilde : Fin n -> Nat` (`0 <= eps < 1/2`), there
exists an exact rational `lam > 0` and knapsack point `zeroOneVec J in knapsackIntSet c` with
`(1/2) * ||ctilde||_1 + (1/16) * ||ctilde - c / lam||_1 <= ctilde . zeroOneVec J`. -/
theorem lem5_knapsack_lower_bound {n : Nat} {c ctilde : Fin n -> Nat}
    (hc : forall i, 0 < c i) (hlinf : 100 * linfNormNat c <= l1NormNat c)
    (heven : Even (l1NormNat c))
    {B1 B2 B3 : Finset (Fin n)} (hdisj12 : Disjoint B1 B2) (hdisj13 : Disjoint B1 B3)
    (hdisj23 : Disjoint B2 B3)
    (hB1 : IsIndexBasis c B1 (linfNormNat c)) (hB2 : IsIndexBasis c B2 (linfNormNat c))
    (hB3 : IsIndexBasis c B3 (linfNormNat c))
    (hBc1 : 100 * Finset.sum B1 c <= l1NormNat c)
    (hBc2 : 100 * Finset.sum B2 c <= l1NormNat c)
    (hBc3 : 100 * Finset.sum B3 c <= l1NormNat c)
    {eps : Rat} (heps0 : 0 <= eps) (heps_lt : eps < (1 : Rat) / 2)
    (hcrit : IsCritical c eps (fun i => (ctilde i : Int))) :
    exists lam : Rat, exists J : Finset (Fin n),
      0 < lam /\ 2 * Finset.sum J c = l1NormNat c /\
      Membership.mem (knapsackIntSet c) (zeroOneVec J) /\
      ((1 : Rat) / 2) * (l1NormNat ctilde : Rat) +
        ((1 : Rat) / 16) * l1NormRat (fun i => (ctilde i : Rat) - (c i : Rat) / lam) <=
        dotProduct (natVecToRat ctilde) (zeroOneVec J) := by
  have hthr := lem5_threshold_pos_entry hc heps0 heps_lt hcrit
  cases hthr with | intro q hthr1 =>
  cases hthr1 with | intro hq hthr2 =>
  have hlo := hthr2.1
  have hhi := hthr2.2.1
  have hctq := hthr2.2.2.1
  let L := ratioSortList c ctilde hc
  let mu : Rat := (ctilde (L[q]'hq) : Rat) / (c (L[q]'hq) : Rat)
  let lam : Rat := (c (L[q]'hq) : Rat) / (ctilde (L[q]'hq) : Rat)
  have hlam_pos : 0 < lam := div_pos (Nat.cast_pos.mpr (hc _)) (Nat.cast_pos.mpr hctq)
  have hmu_eq : 1 / lam = mu := by
    unfold lam mu
    field_simp [(Nat.cast_pos.mpr (hc _)).ne', (Nat.cast_pos.mpr hctq).ne']
  have hsigned := lem5_signed_sum_bound hc hlinf heven hdisj12 hdisj13 hdisj23 hB1 hB2 hB3
    hBc1 hBc2 hBc3 hq hlo hhi
  cases hsigned with | intro J hJ_ex =>
  have hJ_half := hJ_ex.1
  have hJ_bound := hJ_ex.2
  have hJ_mem : Membership.mem (knapsackIntSet c) (zeroOneVec J) := by
    refine And.intro (zeroOneVec_isZeroOne J) ?_
    rw [dotProduct_natVec_zeroOneVec]
    have hq_nat : (2 : Rat) * ((Finset.sum J c : Nat) : Rat) <= (l1NormNat c : Rat) := by
      exact_mod_cast (le_of_eq hJ_half)
    linarith
  have hJc_half : Finset.sum J c = Finset.sum (Finset.univ \ J) c := by
    have hsplit : Finset.sum J c + Finset.sum (Finset.univ \ J) c = l1NormNat c :=
      Finset.sum_add_sum_compl J c
    omega
  have hsum_w_eq : Finset.sum J (fun i => (ctilde i : Rat) - mu * (c i : Rat)) -
      Finset.sum (Finset.univ \ J) (fun i => (ctilde i : Rat) - mu * (c i : Rat)) =
      2 * dotProduct (natVecToRat ctilde) (zeroOneVec J) - (l1NormNat ctilde : Rat) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, <- Finset.mul_sum, <- Finset.mul_sum]
    have hcast_eq : Finset.sum J (fun i => (c i : Rat)) =
        Finset.sum (Finset.univ \ J) (fun i => (c i : Rat)) := by
      rw [<- Nat.cast_sum, <- Nat.cast_sum, hJc_half]
    rw [hcast_eq]
    have hdot_eq : dotProduct (natVecToRat ctilde) (zeroOneVec J) =
        Finset.sum J (fun i => (ctilde i : Rat)) := by
      rw [dotProduct_natVec_zeroOneVec, Nat.cast_sum]
    have hct_split : Finset.sum J (fun i => (ctilde i : Rat)) +
        Finset.sum (Finset.univ \ J) (fun i => (ctilde i : Rat)) = (l1NormNat ctilde : Rat) := by
      have hnat : Finset.sum J ctilde + Finset.sum (Finset.univ \ J) ctilde = l1NormNat ctilde :=
        Finset.sum_add_sum_compl J ctilde
      have hq_nat : ((Finset.sum J ctilde : Nat) : Rat) +
          ((Finset.sum (Finset.univ \ J) ctilde : Nat) : Rat) = (l1NormNat ctilde : Rat) := by
        exact_mod_cast hnat
      rw [Nat.cast_sum, Nat.cast_sum] at hq_nat
      exact hq_nat
    rw [hdot_eq]
    linarith
  have hw_eq : (fun i : Fin n => (ctilde i : Rat) - (c i : Rat) / lam) =
      (fun i : Fin n => (ctilde i : Rat) - mu * (c i : Rat)) := by
    ext i; rw [div_eq_mul_inv, <- one_div, hmu_eq]; ring
  refine Exists.intro lam (Exists.intro J (And.intro hlam_pos (And.intro hJ_half
    (And.intro hJ_mem ?_))))
  rw [hw_eq]
  change ((1 : Rat) / 8) * l1NormRat (fun i => (ctilde i : Rat) - mu * (c i : Rat)) <=
    Finset.sum J (fun i => (ctilde i : Rat) - mu * (c i : Rat)) -
    Finset.sum (Finset.univ \ J) (fun i => (ctilde i : Rat) - mu * (c i : Rat)) at hJ_bound
  rw [hsum_w_eq] at hJ_bound
  linarith

/-- **Critical Vector Simultaneous Diophantine Approximation Corollary.** If `0 <= eps <= 1/32`
and `ctilde : Fin n -> Nat` is `x*(eps)`-critical under Lemma 5's weight hypotheses, then there
exists `lam > 0` with `||lam * ctilde - c||_1 <= 32 * eps * ||c||_1`. -/
theorem lem5_critical_diophantine_approx {n : Nat} {c ctilde : Fin n -> Nat}
    (hc : forall i, 0 < c i) (hlinf : 100 * linfNormNat c <= l1NormNat c)
    (heven : Even (l1NormNat c))
    {B1 B2 B3 : Finset (Fin n)} (hdisj12 : Disjoint B1 B2) (hdisj13 : Disjoint B1 B3)
    (hdisj23 : Disjoint B2 B3)
    (hB1 : IsIndexBasis c B1 (linfNormNat c)) (hB2 : IsIndexBasis c B2 (linfNormNat c))
    (hB3 : IsIndexBasis c B3 (linfNormNat c))
    (hBc1 : 100 * Finset.sum B1 c <= l1NormNat c)
    (hBc2 : 100 * Finset.sum B2 c <= l1NormNat c)
    (hBc3 : 100 * Finset.sum B3 c <= l1NormNat c)
    {eps : Rat} (heps0 : 0 <= eps) (heps32 : eps <= (1 : Rat) / 32)
    (hcrit : IsCritical c eps (fun i => (ctilde i : Int))) :
    exists lam : Rat, 0 < lam /\
      l1NormRat (scaleVec lam (natVecToRat ctilde) - natVecToRat c) <=
        32 * eps * (l1NormNat c : Rat) := by
  have heps_lt : eps < (1 : Rat) / 2 := by linarith
  cases lem5_knapsack_lower_bound hc hlinf heven hdisj12 hdisj13 hdisj23 hB1 hB2 hB3
    hBc1 hBc2 hBc3 heps0 heps_lt hcrit with | intro lam hlam_ex =>
  cases hlam_ex with | intro J hJ_ex =>
  have hlam_pos := hJ_ex.1
  have hJ_mem := hJ_ex.2.2.1
  have hlb := hJ_ex.2.2.2
  have hcrit_J := hcrit.2 (zeroOneVec J) hJ_mem
  have hdot_eq : dotProduct (intVecToRat (fun i => (ctilde i : Int))) (zeroOneVec J) =
      dotProduct (natVecToRat ctilde) (zeroOneVec J) := rfl
  have hdot_star : dotProduct (intVecToRat (fun i => (ctilde i : Int))) (xStar eps) =
      ((1 : Rat) / 2 + eps) * (l1NormNat ctilde : Rat) := by
    change dotProduct (natVecToRat ctilde) (xStar eps) = _
    exact dotProduct_natVec_xStar ctilde eps
  rw [hdot_eq, hdot_star] at hcrit_J
  have hw_le : l1NormRat (fun i => (ctilde i : Rat) - (c i : Rat) / lam) <=
      16 * eps * (l1NormNat ctilde : Rat) := by linarith
  have hscale_eq : scaleVec lam (natVecToRat ctilde) - natVecToRat c =
      scaleVec lam (fun i => (ctilde i : Rat) - (c i : Rat) / lam) := by
    ext i; simp only [Pi.sub_apply, scaleVec, natVecToRat]
    field_simp [ne_of_gt hlam_pos]
  have hlam_norm : l1NormRat (scaleVec lam (natVecToRat ctilde) - natVecToRat c) =
      lam * l1NormRat (fun i => (ctilde i : Rat) - (c i : Rat) / lam) := by
    rw [hscale_eq, l1NormRat_smul_nonneg (le_of_lt hlam_pos)]
  have hlam_ctilde_norm : l1NormRat (scaleVec lam (natVecToRat ctilde)) =
      lam * (l1NormNat ctilde : Rat) := by
    rw [l1NormRat_smul_nonneg (le_of_lt hlam_pos), l1NormRat_natVec]
  have hmain_lam : l1NormRat (scaleVec lam (natVecToRat ctilde) - natVecToRat c) <=
      16 * eps * l1NormRat (scaleVec lam (natVecToRat ctilde)) := by
    rw [hlam_norm, hlam_ctilde_norm]
    have hmul := mul_le_mul_of_nonneg_left hw_le (le_of_lt hlam_pos)
    linarith
  have hrev := l1NormRat_sub_le (scaleVec lam (natVecToRat ctilde)) (natVecToRat c)
  rw [l1NormRat_natVec] at hrev
  have h_nn : 0 <= l1NormRat (scaleVec lam (natVecToRat ctilde)) := l1NormRat_nonneg _
  have h_16eps : 16 * eps * l1NormRat (scaleVec lam (natVecToRat ctilde)) <=
      ((1 : Rat) / 2) * l1NormRat (scaleVec lam (natVecToRat ctilde)) := by
    exact mul_le_mul_of_nonneg_right (by linarith) h_nn
  have hlam_ub : l1NormRat (scaleVec lam (natVecToRat ctilde)) <= 2 * (l1NormNat c : Rat) := by
    linarith
  have hmul32 : 16 * eps * l1NormRat (scaleVec lam (natVecToRat ctilde)) <=
      16 * eps * (2 * (l1NormNat c : Rat)) :=
    mul_le_mul_of_nonneg_left hlam_ub (by linarith)
  refine Exists.intro lam (And.intro hlam_pos ?_)
  linarith

end Lemma5

/-! ## Section 4: Appendices A and B (`Lemma 10` and `Lemma 11`) -/

section Appendices

/-- **Appendix A Lemma 10 (`[RS12-E3, E5]`).** For any nonzero weight vector `c : Fin n -> Nat`
and any `0 < eps < 1/2`, the shortest critical vector has length `L_c(eps) <= n / eps`. -/
theorem lem10_critical_upper_bound {n : Nat} {c : Fin n -> Nat} (hc : Ne c 0)
    {eps : Rat} (heps0 : 0 < eps) (heps2 : eps < (1 : Rat) / 2) :
    (minCriticalL1 c eps : Rat) <= (n : Rat) / eps := by
  have hex_pos : exists i0 : Fin n, 0 < c i0 := by
    by_cases hzero : forall i : Fin n, c i = 0
    . exact False.elim (hc (funext hzero))
    . cases Classical.not_forall.mp hzero with | intro i0 hi0 =>
      exact Exists.intro i0 (Nat.pos_of_ne_zero hi0)
  cases hex_pos with | intro i0 hi0 =>
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Exists.intro i0 (Finset.mem_univ i0)
  have hsum_pos : 0 < l1NormNat c :=
    lt_of_lt_of_le hi0 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0))
  have hc_pos_q : (0 : Rat) < (l1NormNat c : Rat) := Nat.cast_pos.mpr hsum_pos
  have hn_pos : (0 : Rat) < (n : Rat) :=
    Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) i0.isLt)
  have hex_max : exists imax : Fin n, l1NormNat c <= n * c imax := by
    cases Finset.exists_mem_eq_sup' hne c with | intro imax himaxEx =>
    have hle_max : forall i : Fin n, c i <= c imax := fun i => by
      rw [<- himaxEx.2]; exact Finset.le_sup' c (Finset.mem_univ i)
    refine Exists.intro imax ?_
    calc l1NormNat c = Finset.sum Finset.univ c := rfl
      _ <= Finset.sum Finset.univ (fun _ : Fin n => c imax) :=
          Finset.sum_le_sum fun i _ => hle_max i
      _ = n * c imax := by simp
  cases hex_max with | intro imax himax =>
  let delta : Rat := (n : Rat) / ((l1NormNat c : Rat) * eps)
  have hdelta_pos : 0 < delta := div_pos hn_pos (mul_pos hc_pos_q heps0)
  let ctilde : Fin n -> Int := fun i => Int.floor (delta * (c i : Rat))
  have hct_nn : forall i : Fin n, 0 <= ctilde i := fun i =>
    Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hdelta_pos) (Nat.cast_nonneg _))
  have hct_ne : Ne ctilde 0 := by
    intro h0
    have h0_max : ctilde imax = 0 := congrFun h0 imax
    have hlt1 : delta * (c imax : Rat) < 1 := by
      have h := Int.lt_floor_add_one (delta * (c imax : Rat))
      change delta * (c imax : Rat) < (ctilde imax : Rat) + 1 at h
      rw [h0_max] at h; simpa using h
    have hge1 : (1 : Rat) <= ((n * c imax : Nat) : Rat) / (l1NormNat c : Rat) := by
      have hle_q : (l1NormNat c : Rat) <= ((n * c imax : Nat) : Rat) := Nat.cast_le.mpr himax
      calc (1 : Rat) = (l1NormNat c : Rat) / (l1NormNat c : Rat) := by
            field_simp [ne_of_gt hc_pos_q]
        _ <= ((n * c imax : Nat) : Rat) / (l1NormNat c : Rat) :=
            div_le_div_of_nonneg_right hle_q (le_of_lt hc_pos_q)
    have hge2 : (2 : Rat) < delta * (c imax : Rat) := by
      have heq : delta * (c imax : Rat) =
          (((n * c imax : Nat) : Rat) / (l1NormNat c : Rat)) * (1 / eps) := by
        unfold delta; push_cast; ring
      have heps_inv : (2 : Rat) < 1 / eps := by
        calc (2 : Rat) = (2 * eps) / eps := by field_simp [ne_of_gt heps0]
          _ < 1 / eps := div_lt_div_of_pos_right (by linarith) heps0
      rw [heq]; nlinarith
    linarith
  have hcrit : IsCritical c eps ctilde := by
    refine And.intro hct_ne fun x hx => ?_
    have hdiff_c : eps * (l1NormNat c : Rat) <=
        dotProduct (natVecToRat c) (xStar eps) - dotProduct (natVecToRat c) x := by
      rw [dotProduct_natVec_xStar]
      have hx_le := hx.2
      linarith
    have hterm_err : forall i : Fin n,
        (xStar eps i - x i) * ((c i : Rat) - (ctilde i : Rat) / delta) <= 1 / delta := by
      intro i
      have herr0 : 0 <= (c i : Rat) - (ctilde i : Rat) / delta := by
        have hfl := Int.floor_le (delta * (c i : Rat))
        change (ctilde i : Rat) <= delta * (c i : Rat) at hfl
        have h1 : (ctilde i : Rat) / delta <= (delta * (c i : Rat)) / delta :=
          div_le_div_of_nonneg_right hfl (le_of_lt hdelta_pos)
        have h2 : (delta * (c i : Rat)) / delta = (c i : Rat) := by
          field_simp [ne_of_gt hdelta_pos]
        linarith
      have herr1 : (c i : Rat) - (ctilde i : Rat) / delta <= 1 / delta := by
        have hlt := Int.lt_floor_add_one (delta * (c i : Rat))
        change delta * (c i : Rat) < (ctilde i : Rat) + 1 at hlt
        have h1 : (delta * (c i : Rat)) / delta < ((ctilde i : Rat) + 1) / delta :=
          div_lt_div_of_pos_right hlt hdelta_pos
        have h2 : (delta * (c i : Rat)) / delta = (c i : Rat) := by
          field_simp [ne_of_gt hdelta_pos]
        rw [h2, add_div] at h1
        linarith
      have hdx : xStar eps i - x i <= 1 := by
        have hx0 := (hx.1 i).nonneg
        unfold xStar; linarith
      have h1 : (xStar eps i - x i) * ((c i : Rat) - (ctilde i : Rat) / delta) <=
          1 * ((c i : Rat) - (ctilde i : Rat) / delta) :=
        mul_le_mul_of_nonneg_right hdx herr0
      linarith
    have hsum_err : Finset.sum Finset.univ (fun i =>
        (xStar eps i - x i) * ((c i : Rat) - (ctilde i : Rat) / delta)) <= (n : Rat) / delta := by
      calc Finset.sum Finset.univ (fun i =>
            (xStar eps i - x i) * ((c i : Rat) - (ctilde i : Rat) / delta))
          <= Finset.sum Finset.univ (fun _ : Fin n => 1 / delta) :=
            Finset.sum_le_sum fun i _ => hterm_err i
        _ = (n : Rat) / delta := by simp; ring
    have hnd_eq : (n : Rat) / delta = eps * (l1NormNat c : Rat) := by
      unfold delta; field_simp [ne_of_gt hn_pos, ne_of_gt hc_pos_q, ne_of_gt heps0]
    have hsplit_sum : Finset.sum Finset.univ (fun i =>
          (xStar eps i - x i) * ((c i : Rat) - (ctilde i : Rat) / delta)) =
        (dotProduct (natVecToRat c) (xStar eps) - dotProduct (natVecToRat c) x) -
        (dotProduct (intVecToRat ctilde) (xStar eps) - dotProduct (intVecToRat ctilde) x) / delta := by
      have hdot1 : dotProduct (natVecToRat c) (xStar eps) - dotProduct (natVecToRat c) x =
          Finset.sum Finset.univ (fun i => (c i : Rat) * (xStar eps i - x i)) := by
        unfold dotProduct natVecToRat
        rw [<- Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hdot2 : dotProduct (intVecToRat ctilde) (xStar eps) - dotProduct (intVecToRat ctilde) x =
          Finset.sum Finset.univ (fun i => (ctilde i : Rat) * (xStar eps i - x i)) := by
        unfold dotProduct intVecToRat
        rw [<- Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hdot1, hdot2, div_eq_mul_inv, Finset.sum_mul, <- Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit_sum, hnd_eq] at hsum_err
    have hdiv_nn : 0 <= (dotProduct (intVecToRat ctilde) (xStar eps) -
        dotProduct (intVecToRat ctilde) x) / delta := by linarith
    have hmul_nn : 0 <= delta * ((dotProduct (intVecToRat ctilde) (xStar eps) -
        dotProduct (intVecToRat ctilde) x) / delta) :=
      mul_nonneg (le_of_lt hdelta_pos) hdiv_nn
    have hcancel : delta * ((dotProduct (intVecToRat ctilde) (xStar eps) -
        dotProduct (intVecToRat ctilde) x) / delta) =
        dotProduct (intVecToRat ctilde) (xStar eps) - dotProduct (intVecToRat ctilde) x := by
      field_simp [ne_of_gt hdelta_pos]
    linarith
  have hmem : Membership.mem (criticalSet c eps) (l1NormInt ctilde) :=
    Exists.intro ctilde (And.intro hct_nn (And.intro hcrit rfl))
  have hmin_le : (minCriticalL1 c eps : Rat) <= (l1NormInt ctilde : Rat) :=
    Nat.cast_le.mpr (Nat.sInf_le hmem)
  have hl1_eq : (l1NormInt ctilde : Rat) = Finset.sum Finset.univ (fun i => (ctilde i : Rat)) := by
    unfold l1NormInt
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hct_nn i
    have habs : ((ctilde i).natAbs : Int) = ctilde i := Int.natAbs_of_nonneg hi
    rw [<- Int.cast_natCast (ctilde i).natAbs, habs]
  have hl1_le : (l1NormInt ctilde : Rat) <= (n : Rat) / eps := by
    rw [hl1_eq]
    calc Finset.sum Finset.univ (fun i : Fin n => (ctilde i : Rat))
        <= Finset.sum Finset.univ (fun i : Fin n => delta * (c i : Rat)) :=
          Finset.sum_le_sum fun i _ => Int.floor_le _
      _ = delta * (l1NormNat c : Rat) := by
          unfold l1NormNat; rw [<- Finset.mul_sum, Nat.cast_sum]
      _ = (n : Rat) / eps := by
          unfold delta; field_simp [ne_of_gt hc_pos_q, ne_of_gt heps0]
  exact le_trans hmin_le hl1_le

/-- **Appendix B Lemma 11 (`[RS12-E3, E5]`).** For the all-ones vector `c = (1, ..., 1)` and
`0 <= eps < 1/2`, every `x*(eps)`-critical vector `ctilde` (`Ne ctilde 0`) satisfies
`n / 2 < ||ctilde||_1`. -/
theorem lem11_allOnes_lower_bound {n : Nat} {eps : Rat} (heps0 : 0 <= eps)
    (heps2 : eps < (1 : Rat) / 2) {ctilde : Fin n -> Int}
    (hcrit : IsCritical (fun _ : Fin n => 1) eps ctilde) :
    (n : Rat) / 2 < (l1NormInt ctilde : Rat) := by
  let c : Fin n -> Nat := fun _ => 1
  have hpos := lem2_posPart_critical (by linarith : 0 < (1 : Rat) / 2 + eps) hcrit
  let cp := posPartInt ctilde
  let S : Finset (Fin n) := Finset.univ.filter (fun i => 0 < cp i)
  have hScard_le : S.card <= l1NormInt cp := by
    unfold l1NormInt
    calc S.card = Finset.sum S (fun _ => 1) := by simp
      _ <= Finset.sum S (fun i => (cp i).natAbs) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hip : 0 < cp i := (Finset.mem_filter.mp hi).2
          omega
      _ <= Finset.sum Finset.univ (fun i => (cp i).natAbs) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hgt_half : n < 2 * S.card := by
    by_cases hle : 2 * S.card <= n
    . have hx_mem : Membership.mem (knapsackIntSet c) (zeroOneVec S) := by
        refine And.intro (zeroOneVec_isZeroOne S) ?_
        rw [dotProduct_natVec_zeroOneVec]
        have hl1_c : l1NormNat c = n := by unfold l1NormNat c; simp
        have hsum_c : Finset.sum S c = S.card := by unfold c; simp
        rw [hsum_c, hl1_c]
        have hq : (2 : Rat) * (S.card : Rat) <= (n : Rat) := by exact_mod_cast hle
        linarith
      have hdot := hpos.1.2 (zeroOneVec S) hx_mem
      have hS_eq : dotProduct (intVecToRat cp) (zeroOneVec S) = (l1NormInt cp : Rat) := by
        rw [dotProduct_intVec_zeroOneVec]
        unfold l1NormInt
        rw [Int.cast_sum, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnn : 0 <= cp i := Int.natCast_nonneg _
        by_cases hi : 0 < cp i
        . simp only [hi, ite_true]
          rw [<- Int.cast_natCast (cp i).natAbs, Int.natAbs_of_nonneg hnn]
        . have h0 : cp i = 0 := le_antisymm (le_of_not_gt hi) hnn
          simp only [h0, Int.natAbs_zero, Nat.cast_zero, lt_self_iff_false, ite_false]
      have hall_eq : dotProduct (intVecToRat cp) (allOnesVec n) = (l1NormInt cp : Rat) := by
        unfold dotProduct intVecToRat allOnesVec l1NormInt
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnn : 0 <= cp i := Int.natCast_nonneg _
        rw [mul_one, <- Int.cast_natCast (cp i).natAbs, Int.natAbs_of_nonneg hnn]
      rw [dotProduct_intVec_xStar, hS_eq, hall_eq] at hdot
      have hcp_pos : (0 : Rat) < (l1NormInt cp : Rat) := by
        by_cases h0 : l1NormInt cp = 0
        . exfalso; apply hpos.1.1; ext i
          have hzero : (cp i).natAbs = 0 := Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
          exact Int.natAbs_eq_zero.mp hzero
        . exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      nlinarith
    . exact Nat.lt_of_not_ge hle
  have hpos_le : l1NormInt cp <= l1NormInt ctilde := hpos.2
  have hnat : n < 2 * l1NormInt ctilde := by omega
  have hq : (n : Rat) < 2 * (l1NormInt ctilde : Rat) := by exact_mod_cast hnat
  linarith

end Appendices

end PNP.RothvossS12
