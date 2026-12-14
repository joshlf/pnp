/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.GHS19DeBruijnFactorEulerCore
import PNP.GHS19UniformLangStateCompCore

/-!
# Maximal State Complexity of Conjugacy Classes and Generalized de Bruijn Words

This module formalizes Theorem 7 of D. Gabric, Š. Holub, and J. Shallit, *Maximal state complexity
and generalized de Bruijn words*, Information and Computation 284 (2022), article 104689,
`doi:10.1016/j.ic.2021.104689` (author version `doi:10.48550/arXiv.1903.05442`): for a word `w` of
length `N ≥ 1` over an alphabet with `k ≥ 2` letters, the state complexity of the language `C(w)`
of its conjugates satisfies `sc(C(w)) ≤ 2v + N (N - 2r - 1) + 1`, where `r = ⌊log_k N⌋` and
`v = 1 + k + ⋯ + k^r`, with equality if and only if `w` is a generalized de Bruijn word.

## Main Definitions and Theorems

1. **Conjugate languages (`dropCount_conj`, `conjFinset_map`, `stateComplexity_image_map`,
   `isGenDeBruijn_map`):** for `L = C(w)` the prefix and suffix counts both equal the circular
   factor complexity, `π_i(L) = σ_i(L) = γ_i(w)`, and state complexity and the generalized de
   Bruijn property are invariant under renaming the letters.
2. **The bound as a function of the number of words (`ghsBound`, `ghsBound_succ_sub`,
   `ghsBound_lt_of_lt`):** the value `B(k, N, m) = 2v + m (N - 2r - 1) + 1` with `r = ⌊log_k m⌋`
   satisfies `B(k, N, m + 1) - B(k, N, m) = N - 2⌊log_k m⌋ - 1` for every `m ≥ 1`, also across the
   thresholds `m + 1 = k^{r+1}`, hence is strictly increasing on `1 ≤ m ≤ N` when
   `N > 2⌊log_k N⌋ + 1`. This handles periodic words, whose conjugacy class has fewer than `N`
   elements.
3. **Small cases (`small_case_classification`, `checkBelow`, `small_case_of_check`):** the
   inequality `N ≤ 3⌊log_k N⌋ + 1` holds exactly for `N = 1` and the twelve pairs
   `(k, N) ∈ {(2, 2), …, (2, 10), (3, 3), (3, 4), (4, 4)}`. In these twelve cases the theorem is
   verified by kernel evaluation over the codes of all words whose first letter is `0`, which
   suffices by invariance under renaming the letters.
4. **Theorem 7 (`ghs19_conjugate_state_complexity_max_iff_gen_debruijn`,
   `ghs19_max_conjugate_state_complexity`):** the bound, the characterization of equality, and
   the resulting exact maximum of `sc(C(w))` over all words of each length.
5. **Enumeration (`ghs19_table1_binary_counts`, `ghs19_small_case_necklace_census`):** the first
   twelve rows of Table 1, counting binary generalized de Bruijn words, and the census of the
   `2408` words of the twelve small cases into `152` classes under cyclic shift and exchange of
   letters.
-/

namespace PNP.GHS19ConjugateDeBruijnMaxSCTheorem

open PNP.GHS19DeBruijnFactorEulerCore PNP.GHS19UniformLangStateCompCore

/-! ## Section 1: Conjugate Languages -/

section Conjugates

variable {α : Type} [DecidableEq α]

/-- For the language of conjugates, the number of suffixes of length `i` equals the number of
prefixes of length `i`, namely the circular factor complexity: `σ_i(C(w)) = π_i(C(w)) = γ_i(w)`.
A suffix `s` of a conjugate `x s` is a prefix of the conjugate `s x`. -/
theorem dropCount_conj (w : List α) {i : ℕ} (hi : i ≤ w.length) :
    dropCount (conjFinset w) (w.length - i) = circFactorCount w i := by
  unfold dropCount circFactorCount takeCount
  congr 1
  ext s
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hclen := conjFinset_uniform w c hc
    refine ⟨List.drop (w.length - i) c ++ List.take (w.length - i) c, ?_, ?_⟩
    · rw [mem_conjFinset] at hc ⊢
      refine List.IsRotated.trans ?_ hc
      have h := List.isRotated_append (l := List.drop (w.length - i) c)
        (l' := List.take (w.length - i) c)
      rwa [List.take_append_drop] at h
    · exact List.take_left' (by
        rw [List.length_drop, hclen]
        omega)
  · rintro ⟨c, hc, rfl⟩
    have hclen := conjFinset_uniform w c hc
    refine ⟨List.drop i c ++ List.take i c, ?_, ?_⟩
    · rw [mem_conjFinset] at hc ⊢
      refine List.IsRotated.trans ?_ hc
      have h := List.isRotated_append (l := List.drop i c) (l' := List.take i c)
      rwa [List.take_append_drop] at h
    · exact List.drop_left' (by rw [List.length_drop, hclen])

/-- The conjugacy class of a word is nonempty. -/
theorem conjFinset_nonempty (w : List α) : (conjFinset w).Nonempty :=
  ⟨w, self_mem_conjFinset w⟩

/-- A language with at least one word has exactly one prefix of length zero. -/
theorem takeCount_zero {L : Finset (List α)} (hne : L.Nonempty) : takeCount L 0 = 1 := by
  unfold takeCount
  obtain ⟨w, hw⟩ := hne
  refine Finset.card_eq_one.mpr ⟨[], Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_image.mpr ⟨w, hw, rfl⟩, fun s hs => ?_⟩⟩
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs
  rfl

/-- Deleting no letters does not identify any words. -/
theorem dropCount_zero (L : Finset (List α)) : dropCount L 0 = L.card := by
  unfold dropCount
  have himg : L.image (List.drop 0) = L.image id := Finset.image_congr fun w _ => rfl
  rw [himg, Finset.image_id]

end Conjugates

/-! ## Section 2: Invariance under Renaming the Letters -/

section Relabel

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Renaming the letters commutes with forming the conjugacy class. -/
theorem conjFinset_map (e : α → β) (w : List α) :
    conjFinset (w.map e) = (conjFinset w).image (List.map e) := by
  ext v
  rw [mem_conjFinset, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.symm
    refine ⟨w.rotate n, mem_conjFinset.mpr (List.IsRotated.symm ⟨n, rfl⟩), ?_⟩
    rw [List.map_rotate, hn]
  · rintro ⟨c, hc, rfl⟩
    exact (mem_conjFinset.mp hc).map e

/-- An injective renaming of the letters preserves the prefix counts. -/
theorem takeCount_image_map {e : α → β} (he : Function.Injective e) (L : Finset (List α))
    (i : ℕ) : takeCount (L.image (List.map e)) i = takeCount L i := by
  unfold takeCount
  have hcomm : (L.image (List.map e)).image (List.take i) =
      (L.image (List.take i)).image (List.map e) := by
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun w _ => ?_
    simp [List.map_take]
  rw [hcomm, Finset.card_image_of_injective _ (List.map_injective_iff.mpr he)]

/-- An injective renaming of the letters commutes with left quotients. -/
theorem quotF_image_map {e : α → β} (he : Function.Injective e) (L : Finset (List α))
    (p : List α) : quotF (L.image (List.map e)) (p.map e) = (quotF L p).image (List.map e) := by
  ext s
  rw [mem_quotF, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, hwe⟩
    obtain ⟨l₁, l₂, rfl, h1, h2⟩ := List.map_eq_append_iff.mp hwe
    have hl₁ : l₁ = p := List.map_injective_iff.mpr he h1
    subst hl₁
    exact ⟨l₂, mem_quotF.mpr hw, h2⟩
  · rintro ⟨s', hs', rfl⟩
    exact ⟨p ++ s', mem_quotF.mp hs', by simp⟩

/-- An injective renaming of the letters preserves the number of states at every depth. -/
theorem qcount_image_map {e : α → β} (he : Function.Injective e) (L : Finset (List α))
    (j : ℕ) : qcount (L.image (List.map e)) j = qcount L j := by
  have hlev : levelSet (L.image (List.map e)) j =
      (levelSet L j).image (Finset.image (List.map e)) := by
    unfold levelSet
    simp only [Finset.image_image]
    refine Finset.image_congr fun w _ => ?_
    simp only [Function.comp_apply]
    rw [← List.map_take, quotF_image_map he]
  unfold qcount
  rw [hlev, Finset.card_image_of_injective _
    (Finset.image_injective (List.map_injective_iff.mpr he))]

/-- State complexity of a uniform language is invariant under an injective renaming of the
letters. -/
theorem stateComplexity_image_map [Nonempty α] [Nonempty β] {e : α → β}
    (he : Function.Injective e) {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N) :
    stateComplexity (langOf (L.image (List.map e))) = stateComplexity (langOf L) := by
  have hL' : IsUniform (L.image (List.map e)) N := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rw [List.length_map]
    exact hL w hw
  rw [stateComplexity_uniform hL, stateComplexity_uniform hL']
  congr 1
  exact Finset.sum_congr rfl fun j _ => qcount_image_map he L j

/-- Being a generalized de Bruijn word is invariant under a bijective renaming of the letters. -/
theorem isGenDeBruijn_map [Fintype α] [Fintype β] (e : α ≃ β) (w : List α) :
    IsGenDeBruijn (w.map e) ↔ IsGenDeBruijn w := by
  unfold IsGenDeBruijn circFactorCount
  rw [List.length_map, conjFinset_map, Fintype.card_congr e]
  simp only [takeCount_image_map e.injective]

end Relabel

/-! ## Section 3: The Bound as a Function of the Number of Words -/

section Bound

/-- The value `B(k, N, m) = 2v + m (N - 2r - 1) + 1` of the bound of Theorem 6 for `m` words of
length `N` over `k` letters, with `r = ⌊log_k m⌋` and `v = 1 + k + ⋯ + k^r`, as an integer: the
factor `N - 2r - 1` is negative for `(k, N) = (2, 2)` and `(2, 4)`. -/
def ghsBound (k N m : ℕ) : ℤ :=
  2 * (geomV k (Nat.log k m) : ℤ) + (m : ℤ) * ((N : ℤ) - 2 * (Nat.log k m : ℤ) - 1) + 1

/-- When `N ≥ 2r + 1` the integer bound is the natural-number bound of Theorem 6. -/
theorem ghsBound_eq_uniformBound {k N m : ℕ} (h : 2 * Nat.log k m + 1 ≤ N) :
    ghsBound k N m = (uniformBound k N m : ℤ) := by
  obtain ⟨e, rfl⟩ : ∃ e, N = 2 * Nat.log k m + 1 + e := ⟨_, (Nat.add_sub_cancel' h).symm⟩
  have he : 2 * Nat.log k m + 1 + e - 2 * Nat.log k m - 1 = e := by omega
  unfold ghsBound uniformBound
  rw [he]
  push_cast
  ring

/-- Unfolding the bound at a known value of the logarithm. -/
theorem ghsBound_eq {k N m r : ℕ} (hr : Nat.log k m = r) :
    ghsBound k N m = 2 * (geomV k r : ℤ) + (m : ℤ) * ((N : ℤ) - 2 * (r : ℤ) - 1) + 1 := by
  rw [← hr]
  rfl

/-- **Exact increments of the bound.** For every `m ≥ 1`,
`B(k, N, m + 1) - B(k, N, m) = N - 2⌊log_k m⌋ - 1`. This holds both when `m` and `m + 1` have the
same logarithm and when `m + 1 = k^{r+1}` is a power of `k`, where `v` grows by `k^{r+1}`. -/
theorem ghsBound_succ_sub {k : ℕ} (hk : 2 ≤ k) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ghsBound k N (m + 1) - ghsBound k N m = (N : ℤ) - 2 * (Nat.log k m : ℤ) - 1 := by
  have h1 : k ^ Nat.log k m ≤ m := Nat.pow_log_le_self k (by omega)
  have h2 : m < k ^ (Nat.log k m + 1) := Nat.lt_pow_succ_log_self (by omega) m
  rcases Nat.lt_or_ge (m + 1) (k ^ (Nat.log k m + 1)) with hlt | hge
  · have hlog : Nat.log k (m + 1) = Nat.log k m :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) hlt
    unfold ghsBound
    rw [hlog]
    push_cast
    ring
  · have heq : m + 1 = k ^ (Nat.log k m + 1) := by omega
    have hlog : Nat.log k (m + 1) = Nat.log k m + 1 := by
      rw [heq]
      exact Nat.log_pow (by omega) _
    have hK : (k : ℤ) ^ (Nat.log k m + 1) = (m : ℤ) + 1 := by
      exact_mod_cast heq.symm
    have hv : geomV k (Nat.log k m + 1) = geomV k (Nat.log k m) + k ^ (Nat.log k m + 1) :=
      Finset.sum_range_succ _ _
    unfold ghsBound
    rw [hlog, hv]
    push_cast
    rw [hK]
    ring

/-- **Strict monotonicity of the bound.** If `N > 2⌊log_k N⌋ + 1`, then
`B(k, N, m) < B(k, N, m')` for all `1 ≤ m < m' ≤ N`. In particular a periodic word of length `N`,
which has `m < N` conjugates, cannot reach `B(k, N, N)`. -/
theorem ghsBound_lt_of_lt {k : ℕ} (hk : 2 ≤ k) {N : ℕ} (hN : 2 * Nat.log k N + 1 < N)
    {m m' : ℕ} (hm : 1 ≤ m) (hmm' : m < m') (hm' : m' ≤ N) :
    ghsBound k N m < ghsBound k N m' := by
  have hNZ : (2 * (Nat.log k N : ℤ) + 1 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hstep : ∀ n, 1 ≤ n → n < N → ghsBound k N n < ghsBound k N (n + 1) := by
    intro n hn hnN
    have h1 := ghsBound_succ_sub hk N hn
    have hlog : (Nat.log k n : ℤ) ≤ (Nat.log k N : ℤ) := by
      exact_mod_cast Nat.log_mono_right hnN.le
    linarith
  have hall : ∀ n, m + 1 ≤ n → n ≤ N → ghsBound k N m < ghsBound k N n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun h => hstep m hm (by omega)
    | succ n hn ih => exact fun h => (ih (by omega)).trans (hstep n (by omega) (by omega))
  exact hall m' hmm' hm'

end Bound

/-! ## Section 4: The Small Cases `N ≤ 3⌊log_k N⌋ + 1` -/

section SmallCases

/-- `3r + 1 < 2^r` for all `r ≥ 4`. -/
theorem three_mul_add_one_lt_two_pow {r : ℕ} (hr : 4 ≤ r) : 3 * r + 1 < 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- **Classification of the small cases.** For `k ≥ 2` and `N ≥ 1`, the inequality
`N ≤ 3⌊log_k N⌋ + 1`, which is the range not covered by Theorem 6, holds exactly when `N = 1`,
or `k = 2` and `2 ≤ N ≤ 10`, or `k = 3` and `N ∈ {3, 4}`, or `k = N = 4`. -/
theorem small_case_classification {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    N ≤ 3 * Nat.log k N + 1 ↔
      N = 1 ∨ (k = 2 ∧ 2 ≤ N ∧ N ≤ 10) ∨ (k = 3 ∧ (N = 3 ∨ N = 4)) ∨ (k = 4 ∧ N = 4) := by
  constructor
  · intro h
    have h1 : k ^ Nat.log k N ≤ N := Nat.pow_log_le_self k (by omega)
    have h2 : N < k ^ (Nat.log k N + 1) := Nat.lt_pow_succ_log_self (by omega) N
    generalize Nat.log k N = r at h h1 h2
    have hr : r ≤ 3 := by
      by_contra hr
      have h3 := three_mul_add_one_lt_two_pow (r := r) (by omega)
      have h4 : 2 ^ r ≤ k ^ r := Nat.pow_le_pow_left hk r
      omega
    interval_cases r
    · left
      omega
    · rw [pow_one] at h1
      have hk4 : k ≤ 4 := by omega
      interval_cases k <;> norm_num at h2 <;> omega
    · have hk2 : k = 2 := by
        by_contra hne
        have h3 : 3 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      subst hk2
      norm_num at h1 h2
      omega
    · have hk2 : k = 2 := by
        by_contra hne
        have h3 : 3 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      subst hk2
      norm_num at h1 h2
      omega
  · rintro (rfl | ⟨rfl, h2, h10⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · interval_cases N <;> decide
    · decide
    · decide
    · decide

/-- Rotation by one letter, on big-endian base-`k` codes of words of length `N`. -/
noncomputable def rotCode (k N c : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.mod c (Nat.pow k (Nat.sub N 1))) k) (Nat.div c (Nat.pow k (Nat.sub N 1)))

/-- `rotCode` computes the code of the rotated word. -/
theorem wordCode_rotate_one {k N : ℕ} {w : List (Fin k)} (hw : w.length = N) (hN : 1 ≤ N) :
    wordCode k (w.rotate 1) = rotCode k N (wordCode k w) := by
  cases w with
  | nil =>
    simp at hw
    omega
  | cons a t =>
    have ht : t.length = N - 1 := by
      simp at hw
      omega
    have hlt := wordCode_lt k t
    rw [ht] at hlt
    have hK : 0 < k ^ (N - 1) := by omega
    have hrot : (a :: t).rotate 1 = t ++ [a] := by simp [List.rotate_cons_succ]
    have hdef : rotCode k N (wordCode k (a :: t)) =
        wordCode k (a :: t) % k ^ (N - 1) * k + wordCode k (a :: t) / k ^ (N - 1) := rfl
    have hcode : wordCode k (a :: t) = k ^ (N - 1) * a.val + wordCode k t := by
      simp only [wordCode, ht]
      ring
    have hone : wordCode k [a] = a.val := by simp [wordCode]
    rw [hrot, hdef, wordCode_append, hone, hcode, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt,
      Nat.mul_add_div hK, Nat.div_eq_of_lt hlt]
    simp

/-- The codes of the first `n` rotations of the word with code `c`. -/
noncomputable def rotCodes (k N : ℕ) (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih c => c :: ih (rotCode k N c)) n

/-- `rotCodes` lists the codes of the rotations `w, w.rotate 1, …, w.rotate (n - 1)`. -/
theorem rotCodes_eq {k N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    ∀ {w : List (Fin k)}, w.length = N →
      rotCodes k N n (wordCode k w) =
        ((List.range n).map fun i => w.rotate i).map (wordCode k) := by
  induction n with
  | zero =>
    intro w _
    rfl
  | succ n ih =>
    intro w hw
    have hsucc : rotCodes k N (n + 1) (wordCode k w) =
        wordCode k w :: rotCodes k N n (rotCode k N (wordCode k w)) := rfl
    rw [hsucc, ← wordCode_rotate_one hw hN, ih (by rw [List.length_rotate, hw]),
      List.range_succ_eq_map]
    simp [List.rotate_rotate, Nat.add_comm]

/-- The list of all rotations of a nonempty word enumerates its conjugacy class. -/
theorem toFinset_rotations {α : Type} [DecidableEq α] {w : List α} (hw : w ≠ []) :
    ((List.range w.length).map fun i => w.rotate i).toFinset = conjFinset w := by
  have hpos : 0 < w.length := List.length_pos_iff.mpr hw
  ext v
  rw [List.mem_toFinset, List.mem_map, mem_conjFinset]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact List.IsRotated.symm ⟨i, rfl⟩
  · intro h
    obtain ⟨n, hn⟩ := h.symm
    exact ⟨n % w.length, List.mem_range.mpr (Nat.mod_lt _ hpos), by rw [List.rotate_mod, hn]⟩

/-- The two-level test of Proposition 1 on the codes of the conjugates: `γ_r = k^r` and
`γ_{r+1} = N`. -/
noncomputable def gdbCode (k N r : ℕ) (rots : List ℕ) : Bool :=
  and (Nat.beq (distinctCount (divAll (Nat.pow k (N - r)) rots)) (Nat.pow k r))
    (Nat.beq (distinctCount (divAll (Nat.pow k (N - (r + 1))) rots)) N)

/-- The check for the word with code `c`: with `s = sc(C(w))` computed from the codes of the
conjugates, it returns `false` if `s > B`, the result of the generalized de Bruijn test if
`s = B`, and its negation if `s < B`. -/
noncomputable def checkCode (k N r B c : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false
    (fun d _ => Nat.rec (motive := fun _ => Bool) (gdbCode k N r (rotCodes k N N c))
      (fun _ _ => not (gdbCode k N r (rotCodes k N N c))) d)
    (B + 1 - scOfCodes k N (rotCodes k N N c))

/-- The check for all codes below `n`. -/
noncomputable def checkBelow (k N r B : ℕ) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun c ih => and (checkCode k N r B c) ih) n

/-- A successful check for the code `c` says that the computed state complexity is at most `B`,
with equality exactly when the generalized de Bruijn test succeeds. -/
theorem checkCode_eq_true_iff (k N r B c : ℕ) :
    checkCode k N r B c = true ↔
      scOfCodes k N (rotCodes k N N c) ≤ B ∧
        (scOfCodes k N (rotCodes k N N c) = B ↔ gdbCode k N r (rotCodes k N N c) = true) := by
  have hdef : checkCode k N r B c = Nat.rec (motive := fun _ => Bool) false
      (fun d _ => Nat.rec (motive := fun _ => Bool) (gdbCode k N r (rotCodes k N N c))
        (fun _ _ => not (gdbCode k N r (rotCodes k N N c))) d)
      (B + 1 - scOfCodes k N (rotCodes k N N c)) := rfl
  rw [hdef]
  generalize scOfCodes k N (rotCodes k N N c) = s
  generalize gdbCode k N r (rotCodes k N N c) = g
  rcases hd : B + 1 - s with _ | _ | d
  · show false = true ↔ _
    constructor
    · intro h
      cases h
    · rintro ⟨h, -⟩
      omega
  · show g = true ↔ _
    have hs : s = B := by omega
    constructor
    · intro h
      exact ⟨hs.le, fun _ => h, fun _ => hs⟩
    · rintro ⟨-, h⟩
      exact h.mp hs
  · show (!g) = true ↔ _
    have hs : s < B := by omega
    constructor
    · intro h
      refine ⟨hs.le, fun h' => absurd h' hs.ne, fun h' => ?_⟩
      rw [h'] at h
      cases h
    · rintro ⟨-, h⟩
      cases g with
      | false => rfl
      | true => exact absurd (h.mpr rfl) hs.ne

/-- A successful `checkBelow` gives a successful check for every code in the range. -/
theorem checkCode_of_checkBelow {k N r B : ℕ} :
    ∀ {n : ℕ}, checkBelow k N r B n = true → ∀ c, c < n → checkCode k N r B c = true := by
  intro n
  induction n with
  | zero =>
    intro _ c hc
    omega
  | succ n ih =>
    intro h c hc
    have hsucc : checkBelow k N r B (n + 1) = (checkCode k N r B n && checkBelow k N r B n) := rfl
    rw [hsucc, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
    · exact ih h.2 c hlt
    · exact h.1

/-- The codes of the conjugates of `w`, as computed by `rotCodes`, are the codes of the list of
all rotations of `w`, a list that enumerates the conjugacy class. -/
theorem rotCodes_conj {k N : ℕ} (hN : 1 ≤ N) {w : List (Fin k)} (hw : w.length = N) :
    rotCodes k N N (wordCode k w) = ((List.range N).map fun i => w.rotate i).map (wordCode k) ∧
      (∀ v ∈ (List.range N).map fun i => w.rotate i, v.length = N) ∧
      ((List.range N).map fun i => w.rotate i).toFinset = conjFinset w := by
  have hwne : w ≠ [] := by
    intro h
    rw [h] at hw
    simp at hw
    omega
  refine ⟨rotCodes_eq hN N hw, fun v hv => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
    rw [List.length_rotate, hw]
  · rw [← hw]
    exact toFinset_rotations hwne

/-- The state complexity of the conjugacy class of `w`, computed from the code of `w`. -/
theorem scOfCodes_rotCodes {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) {w : List (Fin k)}
    (hw : w.length = N) :
    scOfCodes k N (rotCodes k N N (wordCode k w)) = stateComplexity (langOf (conjFinset w)) := by
  obtain ⟨hrots, hws, hfin⟩ := rotCodes_conj hN hw
  rw [hrots, scOfCodes_eq (by omega) hws, hfin]

/-- On the code of `w`, the two-level test decides whether `w` is a generalized de Bruijn word. -/
theorem gdbCode_eq_true_iff {k N r : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) (hr : Nat.log k N = r)
    {w : List (Fin k)} (hw : w.length = N) :
    gdbCode k N r (rotCodes k N N (wordCode k w)) = true ↔ IsGenDeBruijn w := by
  have hwne : w ≠ [] := by
    intro h
    rw [h] at hw
    simp at hw
    omega
  obtain ⟨hrots, hws, hfin⟩ := rotCodes_conj hN hw
  have hcardk : Fintype.card (Fin k) = k := Fintype.card_fin k
  have hdef : gdbCode k N r (rotCodes k N N (wordCode k w)) =
      (Nat.beq (distinctCount (divAll (k ^ (N - r)) (rotCodes k N N (wordCode k w)))) (k ^ r) &&
        Nat.beq (distinctCount (divAll (k ^ (N - (r + 1))) (rotCodes k N N (wordCode k w))))
          N) := rfl
  have hbeq : ∀ a b : ℕ, Nat.beq a b = true ↔ a = b := fun a b =>
    ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩
  rw [hdef, Bool.and_eq_true, hbeq, hbeq, hrots, distinctCount_divAll_eq_takeCount hws,
    distinctCount_divAll_eq_takeCount hws, hfin,
    ghs19_gen_debruijn_iff_two_levels hwne (by rw [hcardk]; exact hk), hcardk, hw, hr]
  rfl

/-- **Soundness of the kernel check for a single code.** If `checkBelow` succeeds on all codes
below `n` and the code of the word `w` of length `N` is below `n`, then `sc(C(w)) ≤ B`, with
equality iff `w` is a generalized de Bruijn word. -/
theorem small_case_of_check_aux {k N r B : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N)
    (hr : Nat.log k N = r) {n : ℕ} (hcheck : checkBelow k N r B n = true)
    {w : List (Fin k)} (hw : w.length = N) (hcode : wordCode k w < n) :
    stateComplexity (langOf (conjFinset w)) ≤ B ∧
      (stateComplexity (langOf (conjFinset w)) = B ↔ IsGenDeBruijn w) := by
  have h := (checkCode_eq_true_iff k N r B (wordCode k w)).mp
    (checkCode_of_checkBelow hcheck _ hcode)
  rw [scOfCodes_rotCodes hk hN hw, gdbCode_eq_true_iff hk hN hr hw] at h
  exact h

/-- **Soundness of the kernel check.** If `checkBelow` succeeds on all codes below `k^{N-1}`, the
codes of the words of length `N` with first letter `0`, then every word `w` of length `N` over
`{0, …, k-1}` satisfies `sc(C(w)) ≤ B`, with equality iff `w` is a generalized de Bruijn word.
A word with another first letter `a` is first renamed by the transposition of `a` and `0`. -/
theorem small_case_of_check {k N r B : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) (hr : Nat.log k N = r)
    (hcheck : checkBelow k N r B (k ^ (N - 1)) = true) {w : List (Fin k)} (hw : w.length = N) :
    stateComplexity (langOf (conjFinset w)) ≤ B ∧
      (stateComplexity (langOf (conjFinset w)) = B ↔ IsGenDeBruijn w) := by
  cases w with
  | nil =>
    simp at hw
    omega
  | cons a t =>
    have ht : t.length = N - 1 := by
      simp at hw
      omega
    have hne : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    let e : Equiv.Perm (Fin k) := Equiv.swap a ⟨0, by omega⟩
    have hmap : (a :: t).map e = ⟨0, by omega⟩ :: t.map e := by
      simp [e]
    have hcode : wordCode k ((a :: t).map e) < k ^ (N - 1) := by
      rw [hmap]
      have hlt := wordCode_lt k (t.map e)
      rw [List.length_map, ht] at hlt
      simpa [wordCode] using hlt
    have h := small_case_of_check_aux hk hN hr hcheck (w := (a :: t).map e)
      (by rw [List.length_map, hw]) hcode
    rw [conjFinset_map, stateComplexity_image_map e.injective (conjFinset_uniform (a :: t)),
      isGenDeBruijn_map] at h
    exact h

end SmallCases

/-! ## Section 5: Kernel Verification of the Twelve Small Cases -/

section KernelChecks

/-- The pair `(k, N)` has been verified: with `r = ⌊log_k N⌋` and `B = B(k, N, N)`, the kernel
check succeeds on the codes of all words of length `N` over `{0, …, k-1}` with first letter `0`. -/
def SmallCaseVerified (k N : ℕ) : Prop :=
  ∃ r B : ℕ, Nat.log k N = r ∧ ghsBound k N N = (B : ℤ) ∧
    checkBelow k N r B (k ^ (N - 1)) = true

/-- Kernel verification of `(k, N) = (2, 2)`: the maximum is `5`. -/
theorem smallCase_2_2 : SmallCaseVerified 2 2 :=
  ⟨1, 5, by decide, by rw [ghsBound_eq (r := 1) (by decide)]; norm_num [geomV,
    Finset.sum_range_succ], by decide +kernel⟩

/-- Kernel verification of `(k, N) = (2, 3)`: the maximum is `7`. -/
theorem smallCase_2_3 : SmallCaseVerified 2 3 :=
  ⟨1, 7, by decide, by rw [ghsBound_eq (r := 1) (by decide)]; norm_num [geomV,
    Finset.sum_range_succ], by decide +kernel⟩

/-- Kernel verification of `(k, N) = (2, 4)`: the maximum is `11`. -/
theorem smallCase_2_4 : SmallCaseVerified 2 4 :=
  ⟨2, 11, by decide, by rw [ghsBound_eq (r := 2) (by decide)]; norm_num [geomV,
    Finset.sum_range_succ], by decide +kernel⟩

/-- Kernel verification of `(k, N) = (2, 5)`: the maximum is `15`. -/
theorem smallCase_2_5 : SmallCaseVerified 2 5 :=
  ⟨2, 15, by decide, by rw [ghsBound_eq (r := 2) (by decide)]; norm_num [geomV,
    Finset.sum_range_succ], by decide +kernel⟩

/-- Kernel verification of `(k, N) = (2, 6)`: the maximum is `21`. -/
theorem smallCase_2_6 : SmallCaseVerified 2 6 :=
  ⟨2, 21, by decide, by rw [ghsBound_eq (r := 2) (by decide)]; norm_num [geomV,
    Finset.sum_range_succ], by decide +kernel⟩

/-- Kernel verification of `(k, N) = (2, 7)`: the maximum is `29`. -/
theorem smallCase_2_7 : SmallCaseVerified 2 7 :=
  ⟨2, 29, by decide, by rw [ghsBound_eq (r := 2) (by decide)]; norm_num [geomV,
    Finset.sum_range_succ], by decide +kernel⟩

/-- Kernel verification of `(k, N) = (2, 8)`: the maximum is `39`. -/
theorem smallCase_2_8 : SmallCaseVerified 2 8 :=
  ⟨3, 39, by decide, by rw [ghsBound_eq (r := 3) (by decide)]; norm_num [geomV,
    Finset.sum_range_succ], by decide +kernel⟩

/-- Kernel verification of `(k, N) = (2, 9)`: the maximum is `49`. -/
theorem smallCase_2_9 : SmallCaseVerified 2 9 :=
  ⟨3, 49, by decide, by rw [ghsBound_eq (r := 3) (by decide)]; norm_num [geomV,
    Finset.sum_range_succ], by decide +kernel⟩

/-- Kernel verification of `(k, N) = (2, 10)`: the maximum is `61`. -/
theorem smallCase_2_10 : SmallCaseVerified 2 10 :=
  ⟨3, 61, by decide, by rw [ghsBound_eq (r := 3) (by decide)]; norm_num [geomV,
    Finset.sum_range_succ], by decide +kernel⟩

/-- Kernel verification of `(k, N) = (3, 3)`: the maximum is `9`. -/
theorem smallCase_3_3 : SmallCaseVerified 3 3 :=
  ⟨1, 9, by decide, by rw [ghsBound_eq (r := 1) (by decide)]; norm_num [geomV,
    Finset.sum_range_succ], by decide +kernel⟩

/-- Kernel verification of `(k, N) = (3, 4)`: the maximum is `13`. -/
theorem smallCase_3_4 : SmallCaseVerified 3 4 :=
  ⟨1, 13, by decide, by rw [ghsBound_eq (r := 1) (by decide)]; norm_num [geomV,
    Finset.sum_range_succ], by decide +kernel⟩

/-- Kernel verification of `(k, N) = (4, 4)`: the maximum is `15`. -/
theorem smallCase_4_4 : SmallCaseVerified 4 4 :=
  ⟨1, 15, by decide, by rw [ghsBound_eq (r := 1) (by decide)]; norm_num [geomV,
    Finset.sum_range_succ], by decide +kernel⟩

/-- All twelve small cases with `N ≥ 2` are verified. -/
theorem smallCaseVerified_of_classified {k N : ℕ}
    (h : (k = 2 ∧ 2 ≤ N ∧ N ≤ 10) ∨ (k = 3 ∧ (N = 3 ∨ N = 4)) ∨ (k = 4 ∧ N = 4)) :
    SmallCaseVerified k N := by
  rcases h with ⟨rfl, h2, h10⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · interval_cases N
    exacts [smallCase_2_2, smallCase_2_3, smallCase_2_4, smallCase_2_5, smallCase_2_6,
      smallCase_2_7, smallCase_2_8, smallCase_2_9, smallCase_2_10]
  · exact smallCase_3_3
  · exact smallCase_3_4
  · exact smallCase_4_4

end KernelChecks

/-! ## Section 6: Theorem 7 -/

section Theorem7

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A generalized de Bruijn word of length `N` has `N` distinct conjugates. -/
theorem card_conjFinset_of_genDeBruijn (hk : 2 ≤ Fintype.card α) {w : List α} (hw : w ≠ [])
    (h : IsGenDeBruijn w) : (conjFinset w).card = w.length := by
  have h2 := ((ghs19_gen_debruijn_iff_two_levels hw hk).mp h).2
  refine le_antisymm (card_conjFinset_le hw) ?_
  calc w.length = circFactorCount w (Nat.log (Fintype.card α) w.length + 1) := h2.symm
    _ ≤ (conjFinset w).card := takeCount_le_card _ _

/-- **Generalized de Bruijn words attain the bound.** If `w` is a generalized de Bruijn word of
length `N ≥ 2⌊log_k N⌋ + 1`, then `sc(C(w)) = 2v + N (N - 2r - 1) + 1`. -/
theorem stateComplexity_conj_of_genDeBruijn (hk : 2 ≤ Fintype.card α) {w : List α}
    (hw : w ≠ []) (hN : 2 * Nat.log (Fintype.card α) w.length + 1 ≤ w.length)
    (h : IsGenDeBruijn w) :
    (stateComplexity (langOf (conjFinset w)) : ℤ) =
      ghsBound (Fintype.card α) w.length w.length := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨h1, h2⟩ := (ghs19_gen_debruijn_iff_two_levels hw hk).mp h
  have hcard := card_conjFinset_of_genDeBruijn hk hw h
  have hrN : Nat.log (Fintype.card α) w.length < w.length := by omega
  have hsc := stateComplexity_eq_of_saturated (conjFinset_uniform w) (conjFinset_nonempty w) hN
    (by rw [dropCount_conj w hrN.le]; exact h1) h1
    (by rw [dropCount_conj w hrN, hcard]; exact h2) (by rw [hcard]; exact h2)
  rw [hsc, hcard, ghsBound_eq_uniformBound hN]
  rfl

/-- Theorem 7 in the range `N > 3⌊log_k N⌋ + 1` covered by Theorem 6. If `w` has `N` distinct
conjugates the claim is Theorem 6 for `L = C(w)` together with Proposition 1. If `w` is periodic,
with `m < N` conjugates, Theorem 6 gives `sc(C(w)) ≤ B(k, N, m) < B(k, N, N)` by strict
monotonicity of the bound, and `w` is not a generalized de Bruijn word. -/
theorem conj_large_case (hk : 2 ≤ Fintype.card α) {w : List α} (hw : w ≠ [])
    (hbig : 3 * Nat.log (Fintype.card α) w.length + 1 < w.length) :
    (stateComplexity (langOf (conjFinset w)) : ℤ) ≤
        ghsBound (Fintype.card α) w.length w.length ∧
      ((stateComplexity (langOf (conjFinset w)) : ℤ) =
        ghsBound (Fintype.card α) w.length w.length ↔ IsGenDeBruijn w) := by
  have hm1 : 1 ≤ (conjFinset w).card := Finset.card_pos.mpr (conjFinset_nonempty w)
  have hmN : (conjFinset w).card ≤ w.length := card_conjFinset_le hw
  have hlogm : Nat.log (Fintype.card α) (conjFinset w).card ≤
      Nat.log (Fintype.card α) w.length := Nat.log_mono_right hmN
  have hbound := ghs19_uniform_lang_state_complexity_bound hk (conjFinset_uniform w)
    (by omega)
  have hbZ : (stateComplexity (langOf (conjFinset w)) : ℤ) ≤
      ghsBound (Fintype.card α) w.length (conjFinset w).card := by
    rw [ghsBound_eq_uniformBound (by omega)]
    exact_mod_cast hbound
  rcases Nat.lt_or_ge (conjFinset w).card w.length with hlt | hge
  · have hstrict := ghsBound_lt_of_lt hk (N := w.length) (by omega) hm1 hlt le_rfl
    refine ⟨by linarith, fun heq => ?_, fun hg => ?_⟩
    · exact absurd heq (by linarith : (stateComplexity (langOf (conjFinset w)) : ℤ) <
        ghsBound (Fintype.card α) w.length w.length).ne
    · exact absurd (card_conjFinset_of_genDeBruijn hk hw hg) hlt.ne
  · have hcard : (conjFinset w).card = w.length := le_antisymm hmN hge
    rw [hcard] at hbZ
    refine ⟨hbZ, ?_⟩
    have hrN : Nat.log (Fintype.card α) w.length < w.length := by omega
    have hiff := ghs19_uniform_lang_max_iff hk (conjFinset_uniform w) (conjFinset_nonempty w)
      (by rw [hcard]; exact hbig)
    rw [hcard, dropCount_conj w hrN.le, dropCount_conj w hrN] at hiff
    rw [ghsBound_eq_uniformBound (by omega), Nat.cast_inj, hiff,
      ghs19_gen_debruijn_iff_two_levels hw hk]
    constructor
    · rintro ⟨⟨-, h1⟩, -, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h1⟩, h2, h2⟩

/-- Theorem 7 for words of length one: the minimal automaton of `{a}` has the three states `{a}`,
`{ε}`, and `∅`, and every word of length one is a generalized de Bruijn word. -/
theorem conj_length_one (hk : 2 ≤ Fintype.card α) {w : List α} (hlen : w.length = 1) :
    (stateComplexity (langOf (conjFinset w)) : ℤ) ≤
        ghsBound (Fintype.card α) w.length w.length ∧
      ((stateComplexity (langOf (conjFinset w)) : ℤ) =
        ghsBound (Fintype.card α) w.length w.length ↔ IsGenDeBruijn w) := by
  have hw : w ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
  have hg : IsGenDeBruijn w := by
    rw [ghs19_gen_debruijn_iff_two_levels hw hk, hlen, Nat.log_one_right]
    have hm1 : 1 ≤ (conjFinset w).card := Finset.card_pos.mpr (conjFinset_nonempty w)
    have hmN := card_conjFinset_le hw
    have hself := takeCount_self (conjFinset_uniform w)
    rw [hlen] at hmN hself
    refine ⟨?_, ?_⟩
    · rw [pow_zero]
      exact takeCount_zero (conjFinset_nonempty w)
    · show takeCount (conjFinset w) (0 + 1) = 1
      rw [Nat.zero_add, hself]
      omega
  have heq := stateComplexity_conj_of_genDeBruijn hk hw
    (by rw [hlen, Nat.log_one_right]) hg
  exact ⟨heq.le, fun _ => hg, fun _ => heq⟩

/-- Theorem 7 for a verified small case, transported from the alphabet `{0, …, k-1}` to an
arbitrary alphabet with `k` letters. -/
theorem conj_small_transport {k N : ℕ} (hk : 2 ≤ k) (hcard : Fintype.card α = k) (hN : 1 ≤ N)
    (hv : SmallCaseVerified k N) {w : List α} (hlen : w.length = N) :
    (stateComplexity (langOf (conjFinset w)) : ℤ) ≤ ghsBound k N N ∧
      ((stateComplexity (langOf (conjFinset w)) : ℤ) = ghsBound k N N ↔ IsGenDeBruijn w) := by
  obtain ⟨r, B, hr, hB, hcheck⟩ := hv
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hne' : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have h := small_case_of_check hk hN hr hcheck
    (w := w.map (Fintype.equivFinOfCardEq hcard)) (by rw [List.length_map, hlen])
  rw [conjFinset_map,
    stateComplexity_image_map (Fintype.equivFinOfCardEq hcard).injective (conjFinset_uniform w),
    isGenDeBruijn_map] at h
  rw [hB]
  exact ⟨by exact_mod_cast h.1, by rw [Nat.cast_inj]; exact h.2⟩

/-- **Theorem 7.** If `w` is a word of length `N ≥ 1` over a `k`-letter alphabet with `k ≥ 2`, then
`sc(C(w)) ≤ 2v + N (N - 2r - 1) + 1`, where `r = ⌊log_k N⌋` and `v = 1 + k + ⋯ + k^r`. Moreover,
equality holds if and only if `w` is a generalized de Bruijn word.

For `N > 3r + 1` this follows from Theorem 6 and the strict monotonicity of the bound in the
number of conjugates. The remaining cases are `N = 1` and the twelve pairs `(k, N)` with `k = 2`,
`2 ≤ N ≤ 10`, or `k = 3`, `N ∈ {3, 4}`, or `k = N = 4`, which are verified by kernel evaluation. -/
theorem ghs19_conjugate_state_complexity_max_iff_gen_debruijn (hk : 2 ≤ Fintype.card α)
    {w : List α} (hw : w ≠ []) :
    (stateComplexity (langOf (conjFinset w)) : ℤ) ≤
        ghsBound (Fintype.card α) w.length w.length ∧
      ((stateComplexity (langOf (conjFinset w)) : ℤ) =
        ghsBound (Fintype.card α) w.length w.length ↔ IsGenDeBruijn w) := by
  have hNpos : 1 ≤ w.length := List.length_pos_iff.mpr hw
  rcases Nat.lt_or_ge (3 * Nat.log (Fintype.card α) w.length + 1) w.length with hbig | hsmall
  · exact conj_large_case hk hw hbig
  · rcases (small_case_classification hk hNpos).mp hsmall with h1 | hcls
    · exact conj_length_one hk h1
    · exact conj_small_transport hk rfl hNpos (smallCaseVerified_of_classified hcls) rfl

/-- **Exact maximum state complexity of conjugacy classes.** For every `k ≥ 2` and `N ≥ 1`, the
largest value of `sc(C(w))` over the words `w` of length `N` on `k` letters is
`2v + N (N - 2r - 1) + 1`: it is an upper bound by Theorem 7 and it is attained by the generalized
de Bruijn words, which exist by Corollary 1. -/
theorem ghs19_max_conjugate_state_complexity (hk : 2 ≤ Fintype.card α) {N : ℕ} (hN : 1 ≤ N) :
    IsGreatest
      { s : ℤ | ∃ w : List α, w.length = N ∧
        (stateComplexity (langOf (conjFinset w)) : ℤ) = s }
      (ghsBound (Fintype.card α) N N) := by
  constructor
  · obtain ⟨w, hlen, hg⟩ := ghs19_exists_gen_debruijn_word hk N hN
    have hw : w ≠ [] := by
      intro h
      rw [h] at hlen
      simp at hlen
      omega
    refine ⟨w, hlen, ?_⟩
    have h := (ghs19_conjugate_state_complexity_max_iff_gen_debruijn hk hw).2.mpr hg
    rwa [hlen] at h
  · rintro s ⟨w, hlen, rfl⟩
    have hw : w ≠ [] := by
      intro h
      rw [h] at hlen
      simp at hlen
      omega
    have h := (ghs19_conjugate_state_complexity_max_iff_gen_debruijn hk hw).1
    rwa [hlen] at h

end Theorem7

/-! ## Section 7: Counting Generalized de Bruijn Words (Table 1) and the Necklace Census -/

section Census

/-- The number of codes below `n` that pass the two-level generalized de Bruijn test. -/
noncomputable def gdbCountBelow (k N r : ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun c ih => cond (gdbCode k N r (rotCodes k N N c)) (Nat.succ ih) ih) n

/-- `gdbCountBelow` counts the codes passing the test. -/
theorem gdbCountBelow_eq (k N r n : ℕ) :
    gdbCountBelow k N r n =
      ((Finset.range n).filter fun c => gdbCode k N r (rotCodes k N N c) = true).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsucc : gdbCountBelow k N r (n + 1) =
        cond (gdbCode k N r (rotCodes k N N n)) (Nat.succ (gdbCountBelow k N r n))
          (gdbCountBelow k N r n) := rfl
    rw [hsucc, ih, Finset.range_add_one, Finset.filter_insert]
    cases h : gdbCode k N r (rotCodes k N N n)
    · simp
    · simp

/-- The codes of the words of length `N` over `{0, …, k-1}` are exactly the numbers below
`k^N`. -/
theorem image_wordCode_wordsOfLen (k N : ℕ) :
    (wordsOfLen (Fin k) N).image (wordCode k) = Finset.range (k ^ N) := by
  refine Finset.eq_of_subset_of_card_le (fun c hc => ?_) ?_
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_range, ← mem_wordsOfLen.mp hw]
    exact wordCode_lt k w
  · rw [Finset.card_range, Finset.card_image_of_injOn, card_wordsOfLen, Fintype.card_fin]
    intro u hu v hv huv
    exact wordCode_inj k ((mem_wordsOfLen.mp hu).trans (mem_wordsOfLen.mp hv).symm) huv

/-- The number of generalized de Bruijn words of length `N` over `{0, …, k-1}` is computed by
`gdbCountBelow` on the codes below `k^N`. -/
theorem card_genDeBruijn_words {k N r : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) (hr : Nat.log k N = r) :
    ((wordsOfLen (Fin k) N).filter fun w => IsGenDeBruijn w).card =
      gdbCountBelow k N r (k ^ N) := by
  rw [gdbCountBelow_eq, ← image_wordCode_wordsOfLen, Finset.filter_image,
    Finset.card_image_of_injOn]
  · congr 1
    refine Finset.filter_congr fun w hw => ?_
    exact (gdbCode_eq_true_iff hk hN hr (mem_wordsOfLen.mp hw)).symm
  · intro u hu v hv huv
    have hu' := mem_wordsOfLen.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
    have hv' := mem_wordsOfLen.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
    exact wordCode_inj k (hu'.trans hv'.symm) huv

/-- **Table 1 (first twelve rows).** For `1 ≤ N ≤ 12` the number of binary generalized de Bruijn
words of length `N` is `N` times the corresponding entry `2, 1, 2, 1, 2, 3, 4, 2, 4, 3, 6, 13` of
Table 1 (OEIS `A317586`), which counts these words up to cyclic shift: a generalized de Bruijn
word of length `N` has `N` distinct conjugates, all of them generalized de Bruijn words. -/
theorem ghs19_table1_binary_counts (N : ℕ) (hN1 : 1 ≤ N) (hN12 : N ≤ 12) :
    ((wordsOfLen (Fin 2) N).filter fun w => IsGenDeBruijn w).card =
      N * ([2, 1, 2, 1, 2, 3, 4, 2, 4, 3, 6, 13] : List ℕ).getD (N - 1) 0 := by
  interval_cases N <;>
    (rw [card_genDeBruijn_words (by norm_num) (by norm_num) rfl]; decide +kernel)

/-- Renaming the letters of the word of length `n` with code `c` according to the table `tbl`,
which lists the new name of each letter, on big-endian base-`k` codes. -/
def relabelCode (k : ℕ) (tbl : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, c => relabelCode k tbl n (c / k) * k + tbl.getD (c % k) 0

/-- All ways of inserting `x` into a list. -/
def insertEverywhere (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | y :: t => (x :: y :: t) :: (insertEverywhere x t).map fun l => y :: l

/-- All `k!` renaming tables of the letters `0, …, k-1`. -/
def allTables : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (allTables k).flatMap (insertEverywhere k)

/-- A code is canonical when it is the least code among all rotations and all renamings of the
letters of its word: the canonical codes are representatives of the classes of words of length `N`
over `k` letters under cyclic shift and exchange of letters. -/
noncomputable def isCanonCode (k N c : ℕ) : Bool :=
  (rotCodes k N N c).all fun y => (allTables k).all fun tbl => Nat.ble c (relabelCode k tbl N y)

/-- The number of canonical codes of words of length `N` over `k` letters. -/
noncomputable def canonCount (k N : ℕ) : ℕ :=
  ((List.range (k ^ N)).filter (isCanonCode k N)).length

/-- **Census of the small cases.** The twelve cases `(2, 2), …, (2, 10), (3, 3), (3, 4), (4, 4)`
comprise `2408` words, which fall into `152` classes under cyclic shift and exchange of letters
(the necklaces with canonical codes). This census is a computation on codes; the proof of Theorem 7
checks the larger family of all words with first letter `0` and does not depend on it. -/
theorem ghs19_small_case_necklace_census :
    2 ^ 2 + 2 ^ 3 + 2 ^ 4 + 2 ^ 5 + 2 ^ 6 + 2 ^ 7 + 2 ^ 8 + 2 ^ 9 + 2 ^ 10 + 3 ^ 3 + 3 ^ 4 + 4 ^ 4 =
        2408 ∧
      canonCount 2 2 + canonCount 2 3 + canonCount 2 4 + canonCount 2 5 + canonCount 2 6 +
        canonCount 2 7 + canonCount 2 8 + canonCount 2 9 + canonCount 2 10 + canonCount 3 3 +
        canonCount 3 4 + canonCount 4 4 = 152 := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

end Census

end PNP.GHS19ConjugateDeBruijnMaxSCTheorem
