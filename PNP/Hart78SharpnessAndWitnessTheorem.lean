/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hart78LogSpaceTransducerAndPadCore
import PNP.Hart78LogSpaceIsomorphismTheoremCore

/-!
# Hartmanis (1978): Sharpness Contrasts, Density Obstructions, and Executable Witnesses

This module establishes the structural sharpness contrasts and executable `decide`-checked
witnesses accompanying Hartmanis (1978), *"On log-tape isomorphisms of complete sets"*,
*Theoretical Computer Science* 7(3):273–286 (`doi:10.1016/0304-3975(78)90018-x`).

## Main Results

1. **Sharpness Contrast 1 — Sparse Sets Cannot Be Log-Space Isomorphic to `SAT`
   (`hart78_dense_not_logspace_iso_sparse`, `hart78_sparse_not_logspace_iso_sat`):**
   Every `FL` bijection has polynomial output length (`|h(x)| ≤ C * (|x| + 2)^K`) and maps
   distinct YES-instances injectively. Since `cnfSatLang` (and `graphReachLang`, `cvpLang`,
   `tqbfLang`) contains `2^k` distinct YES-words of length `2 * k + 3` via `padWord [false] y`,
   no sparse language `S` can be log-space isomorphic to `cnfSatLang`.
2. **Sharpness Contrast 2 — Pointer-Window `O(log n)` Tracking vs Linear-Space Materialization
   (`hart78_naive_chain_materialization_uses_linear_space`):**
   Any injective state encoding of `{0, 1}^n` requires at least `n` workspace bits, whereas
   Hartmanis's `(l, r, parity)` pointer-window representation uses at most `2 * log2(n + 2) + 3`
   bits regardless of chain depth, strictly below `n` for large `n`.
3. **Sharpness Contrast 3 — Many-to-One Collisions Break Bijectivity Without Padding
   (`hart78_many_to_one_breaks_bijection`):**
   An explicit `O(1)`-space colliding reduction `collapseEmptySat : cnfSatLang ≤_m^{log} cnfSatLang`
   cannot be inverted or upgraded to a bijection without padding injection, whereas its
   `padWord`-padded version admits a `WindowInverter` and is injective.
4. **Executable `decide` Witnesses:**
   Four kernel-checked computational witnesses exercising:
   - a 4-step nested `(l, r, parity)` pointer-window Cantor–Bernstein trace and roundtrip,
   - concrete bit-by-bit streaming composition via a 3-mode `LogSpaceMachine`,
   - concrete `CNF-SAT` tautological-clause `padWord` + `extractTrailerFn` roundtrip, and
   - finite slice density obstructions (`|S ∩ {0,1}^4| = 2 < 5 ≤ |SAT_4|` and
     `|S ∩ {0,1}^5| = 2 < 8 ≤ |SAT_5|`).
-/

namespace PNP.Hart78SharpnessAndWitnessTheorem

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.Hart78LogSpaceIsomorphismTheoremCore

/-! ## Section 1: Binary Word Enumeration, Density Counting, and Sparsity -/

/-- Canonical list of all `2^n` binary words of exact length `n`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- `wordsOfLen n` contains exactly `2^n` words. -/
theorem wordsOfLen_length (n : Nat) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega

/-- Membership in `wordsOfLen n` characterizes exact length `n`. -/
theorem mem_wordsOfLen_iff {n : Nat} {w : Word} : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
      simp only [wordsOfLen, List.mem_singleton, List.length_eq_zero_iff]
  | succ n ih =>
      simp only [wordsOfLen, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [ih.mp hu]
      · intro hlen
        cases w with
        | nil => simp at hlen
        | cons b tl =>
            have htl : tl.length = n := by simp at hlen; exact hlen
            cases b with
            | false => exact Or.inl ⟨tl, ih.mpr htl, rfl⟩
            | true => exact Or.inr ⟨tl, ih.mpr htl, rfl⟩

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, hnd => by
      have ⟨hnot, htl⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj hinj htl⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hx, heq⟩
      exact hnot (hinj x a heq ▸ hx)

private theorem nodup_append_of_disjoint {α : Type} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ x ∈ xs, x ∉ ys) → (xs ++ ys).Nodup
  | [], _, _, hys, _ => hys
  | a :: as, ys, hxs, hys, hdisj => by
      have ⟨hnot, htl⟩ := List.nodup_cons.mp hxs
      refine List.nodup_cons.mpr ⟨?_, nodup_append_of_disjoint htl hys
        (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩
      intro hmem
      rcases List.mem_append.mp hmem with ha | ha
      · exact hnot ha
      · exact hdisj a (List.mem_cons_self ..) ha

/-- `wordsOfLen n` has no duplicate words. -/
theorem wordsOfLen_nodup (n : Nat) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => exact List.pairwise_singleton _ []
  | succ n ih =>
      unfold wordsOfLen
      refine nodup_append_of_disjoint
        (nodup_map_of_inj (fun _ _ h => by injection h) ih)
        (nodup_map_of_inj (fun _ _ h => by injection h) ih) ?_
      intro x hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨v, _, heq⟩
      cases heq

/-- Canonical list of all binary words of length at most `n`. -/
def wordsUpTo : Nat → List Word
  | 0 => wordsOfLen 0
  | n + 1 => wordsUpTo n ++ wordsOfLen (n + 1)

/-- Membership in `wordsUpTo n` characterizes length `≤ n`. -/
theorem mem_wordsUpTo_iff {n : Nat} {w : Word} : w ∈ wordsUpTo n ↔ w.length ≤ n := by
  induction n with
  | zero =>
      simp only [wordsUpTo, mem_wordsOfLen_iff]
      omega
  | succ n ih =>
      simp only [wordsUpTo, List.mem_append, ih, mem_wordsOfLen_iff]
      omega

/-- `wordsUpTo n` has no duplicate words. -/
theorem wordsUpTo_nodup (n : Nat) : (wordsUpTo n).Nodup := by
  induction n with
  | zero => exact wordsOfLen_nodup 0
  | succ n ih =>
      refine nodup_append_of_disjoint ih (wordsOfLen_nodup (n + 1)) ?_
      intro x hx1 hx2
      have h1 : x.length ≤ n := mem_wordsUpTo_iff.mp hx1
      have h2 : x.length = n + 1 := mem_wordsOfLen_iff.mp hx2
      omega

/-- Any duplicate-free list contained in another list has length bounded by the superset's length. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, ys, hnd, hsub => by
      have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
      have ⟨hnot, htl⟩ := List.nodup_cons.mp hnd
      have hsub' : ∀ x ∈ as, x ∈ ys.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun h => by subst h; exact hnot hx)).mpr
          (hsub x (List.mem_cons_of_mem _ hx))
      have ih := nodup_length_le_of_subset htl hsub'
      have her : (ys.erase a).length + 1 = ys.length := by
        rw [List.length_erase_of_mem ha]
        have hpos : 0 < ys.length := List.length_pos_of_mem ha
        omega
      simp only [List.length_cons]
      omega

/-- A binary language `S` is sparse (`IsSparse S`) if the cumulative count of YES-words up to
    length `n` grows at most polynomially in `n`. -/
def IsSparse (S : Word → Bool) : Prop :=
  ∃ c k : Nat, ∀ n : Nat, ((wordsUpTo n).filter S).length ≤ c * (n + 1) ^ k

/-- For every `r ≥ 3`, `2 * r ≤ 2^r`. -/
theorem two_mul_le_two_pow {r : Nat} (hr : 3 ≤ r) : 2 * r ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ m ih =>
      by_cases hm : m < 3
      · have h3 : m = 2 := by omega
        subst h3; decide
      · have hih := ih (by omega)
        have hpos : 2 ≤ 2 ^ m := by
          have : 6 ≤ 2 ^ m := by omega
          omega
        rw [Nat.pow_succ]
        omega

/-- Constructive exponential domination over any polynomial `M * (k + 1)^p`:
    there exists `k` such that `M * (k + 1)^p < 2^k`. -/
theorem poly_lt_two_pow (M p : Nat) : ∃ k : Nat, M * (k + 1) ^ p < 2 ^ k := by
  let r := M + p + 3
  have hr3 : 3 ≤ r := by omega
  have h2r : 2 * r ≤ 2 ^ r := two_mul_le_two_pow hr3
  let k := (p + 1) * 2 ^ r
  refine ⟨k, ?_⟩
  have hMlt : M < 2 ^ r := by omega
  have hk1 : k + 1 ≤ 2 ^ (2 * r) := by
    have hp2 : p + 2 ≤ 2 ^ r := by omega
    have hmul : (p + 2) * 2 ^ r ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul_right _ hp2
    have h2pow : 2 ^ r * 2 ^ r = 2 ^ (2 * r) := by
      rw [← Nat.pow_add, show r + r = 2 * r by omega]
    have hpos : 1 ≤ 2 ^ r := Nat.two_pow_pos r
    have hexp : (p + 2) * 2 ^ r = (p + 1) * 2 ^ r + 2 ^ r := Nat.succ_mul _ _
    dsimp [k]; omega
  have hpow : (k + 1) ^ p ≤ 2 ^ (2 * r * p) := by
    calc (k + 1) ^ p ≤ (2 ^ (2 * r)) ^ p := Nat.pow_le_pow_left hk1 p
      _ = 2 ^ (2 * r * p) := (Nat.pow_mul 2 (2 * r) p).symm
  have hpowPos : 0 < (k + 1) ^ p := Nat.pow_pos (Nat.succ_pos k)
  have hstrict : M * (k + 1) ^ p < 2 ^ (r + 2 * r * p) := by
    calc M * (k + 1) ^ p < 2 ^ r * (k + 1) ^ p := Nat.mul_lt_mul_of_pos_right hMlt hpowPos
      _ ≤ 2 ^ r * 2 ^ (2 * r * p) := Nat.mul_le_mul_left _ hpow
      _ = 2 ^ (r + 2 * r * p) := (Nat.pow_add 2 r (2 * r * p)).symm
  have hexpLe : r + 2 * r * p ≤ k := by
    have h1 : r + 2 * r * p ≤ (p + 1) * (2 * r) := by
      have hsucc : (p + 1) * (2 * r) = p * (2 * r) + 2 * r := Nat.succ_mul p (2 * r)
      have hcomm : p * (2 * r) = 2 * r * p := Nat.mul_comm p (2 * r)
      omega
    have h2 : (p + 1) * (2 * r) ≤ (p + 1) * 2 ^ r := Nat.mul_le_mul_left _ h2r
    exact Nat.le_trans h1 h2
  exact Nat.lt_of_lt_of_le hstrict (Nat.pow_le_pow_right (by omega) hexpLe)

/-! ## Section 2: Sharpness Contrast 1 — Sparse Sets Are Not Log-Space Isomorphic to `SAT` -/

/-- **General Density Obstruction (`hart78_dense_not_logspace_iso_sparse`):**
    Any language `L` containing an injective family `gen : Word → Word` of YES-instances with
    linear length growth `(gen y).length ≤ a * |y| + b` cannot be log-space isomorphic to any
    sparse language `S`. -/
theorem hart78_dense_not_logspace_iso_sparse {L S : Word → Bool}
    (gen : Word → Word) (a b : Nat)
    (hgen_inj : ∀ y₁ y₂, gen y₁ = gen y₂ → y₁ = y₂)
    (hgen_yes : ∀ y, L (gen y) = true)
    (hgen_len : ∀ y, (gen y).length ≤ a * y.length + b)
    (hSparse : IsSparse S) :
    ¬ IsLogSpaceIsomorphic L S := by
  rintro ⟨h, hInv, hh_fl, _, hLeft, _, hPres⟩
  rcases logSpaceFn_poly_length hh_fl with ⟨C, K, hC⟩
  rcases hSparse with ⟨c, d, hS⟩
  have hCount : ∀ k : Nat, 2 ^ k ≤ c * (C * (a * k + b + 2) ^ K + 1) ^ d := by
    intro k
    let img := (wordsOfLen k).map (fun y => h (gen y))
    have hinj : ∀ y₁ y₂, h (gen y₁) = h (gen y₂) → y₁ = y₂ := fun y₁ y₂ heq => by
      have hg : gen y₁ = gen y₂ := by
        have := congrArg hInv heq
        rwa [hLeft, hLeft] at this
      exact hgen_inj y₁ y₂ hg
    have hnd : img.Nodup := nodup_map_of_inj hinj (wordsOfLen_nodup k)
    let N := C * (a * k + b + 2) ^ K
    have hsub : ∀ z ∈ img, z ∈ (wordsUpTo N).filter S := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
      have hylen : y.length = k := mem_wordsOfLen_iff.mp hy
      have hSz : S (h (gen y)) = true := by rw [← hPres (gen y)]; exact hgen_yes y
      have hlen : (h (gen y)).length ≤ N := by
        have h1 := hC (gen y)
        have h2 : (gen y).length + 2 ≤ a * k + b + 2 := by
          have hg := hgen_len y; rw [hylen] at hg; omega
        exact Nat.le_trans h1 (Nat.mul_le_mul_left C (Nat.pow_le_pow_left h2 K))
      exact List.mem_filter.mpr ⟨mem_wordsUpTo_iff.mpr hlen, hSz⟩
    have hlenLe := nodup_length_le_of_subset hnd hsub
    have himgLen : img.length = 2 ^ k := by simp [img, wordsOfLen_length]
    rw [himgLen] at hlenLe
    exact Nat.le_trans hlenLe (hS N)
  let B := a + b + 2
  have hPolyBound : ∀ k : Nat,
      c * (C * (a * k + b + 2) ^ K + 1) ^ d ≤ c * ((C + 1) * B ^ K) ^ d * (k + 1) ^ (K * d) := by
    intro k
    have hlin : a * k + b + 2 ≤ B * (k + 1) := by
      have : B * (k + 1) = (a + b + 2) * k + (a + b + 2) := Nat.mul_succ _ _
      have ha : a * k ≤ (a + b + 2) * k := Nat.mul_le_mul_right k (by omega)
      omega
    have hinner : C * (a * k + b + 2) ^ K + 1 ≤ ((C + 1) * B ^ K) * (k + 1) ^ K := by
      have h1 : (a * k + b + 2) ^ K ≤ B ^ K * (k + 1) ^ K := by
        calc (a * k + b + 2) ^ K ≤ (B * (k + 1)) ^ K := Nat.pow_le_pow_left hlin K
          _ = B ^ K * (k + 1) ^ K := Nat.mul_pow B (k + 1) K
      have h2 : C * (a * k + b + 2) ^ K ≤ C * B ^ K * (k + 1) ^ K := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C h1
      have hpos : 1 ≤ B ^ K * (k + 1) ^ K :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.succ_pos k))
      have hexp : ((C + 1) * B ^ K) * (k + 1) ^ K =
          C * B ^ K * (k + 1) ^ K + B ^ K * (k + 1) ^ K := by
        rw [Nat.succ_mul, Nat.add_mul]
      omega
    have hpowd : (C * (a * k + b + 2) ^ K + 1) ^ d ≤
        ((C + 1) * B ^ K) ^ d * (k + 1) ^ (K * d) := by
      calc (C * (a * k + b + 2) ^ K + 1) ^ d
          ≤ (((C + 1) * B ^ K) * (k + 1) ^ K) ^ d := Nat.pow_le_pow_left hinner d
        _ = ((C + 1) * B ^ K) ^ d * ((k + 1) ^ K) ^ d := Nat.mul_pow _ _ d
        _ = ((C + 1) * B ^ K) ^ d * (k + 1) ^ (K * d) := by rw [← Nat.pow_mul]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left c hpowd
  rcases poly_lt_two_pow (c * ((C + 1) * B ^ K) ^ d) (K * d) with ⟨k, hk⟩
  have hge := Nat.le_trans (hCount k) (hPolyBound k)
  omega

/-- **Sharpness Contrast 1 (`hart78_sparse_not_logspace_iso_sat`):**
    Unconditionally, no sparse language `S` can be log-space isomorphic to `CNF-SAT`
    (`cnfSatLang`). -/
theorem hart78_sparse_not_logspace_iso_sat (S : Word → Bool) (hSparse : IsSparse S) :
    ¬ IsLogSpaceIsomorphic cnfSatLang S :=
  hart78_dense_not_logspace_iso_sparse (fun y => padWord [false] y) 2 3
    (fun y₁ y₂ h => by
      have := congrArg decodeTrailer h
      simpa [decodeTrailer_padWord] using this)
    (fun y => by rw [cnfSatLang_padWord]; exact cnfSatLang_yes_witness)
    (fun y => by rw [padWord_length]; simp; omega)
    hSparse

/-- Unconditionally, no sparse language `S` is log-space isomorphic to `graphReachLang`,
    `cvpLang`, or `tqbfLang`. -/
theorem hart78_sparse_not_logspace_iso_complete_sets (S : Word → Bool) (hSparse : IsSparse S) :
    ¬ IsLogSpaceIsomorphic graphReachLang S ∧
    ¬ IsLogSpaceIsomorphic cvpLang S ∧
    ¬ IsLogSpaceIsomorphic tqbfLang S :=
  ⟨hart78_dense_not_logspace_iso_sparse (fun y => padWord [false] y) 2 3
      (fun y₁ y₂ h => by have := congrArg decodeTrailer h; simpa [decodeTrailer_padWord] using this)
      (fun y => by rw [graphReachLang_padWord]; exact graphReachLang_yes_witness)
      (fun y => by rw [padWord_length]; simp; omega) hSparse,
   hart78_dense_not_logspace_iso_sparse (fun y => padWord [false] y) 2 3
      (fun y₁ y₂ h => by have := congrArg decodeTrailer h; simpa [decodeTrailer_padWord] using this)
      (fun y => by rw [cvpLang_padWord]; exact cvpLang_yes_witness)
      (fun y => by rw [padWord_length]; simp; omega) hSparse,
   hart78_dense_not_logspace_iso_sparse (fun y => padWord [false] y) 2 3
      (fun y₁ y₂ h => by have := congrArg decodeTrailer h; simpa [decodeTrailer_padWord] using this)
      (fun y => by rw [tqbfLang_padWord]; exact tqbfLang_yes_witness)
      (fun y => by rw [padWord_length]; simp; omega) hSparse⟩

/-! ## Section 3: Sharpness Contrast 2 — Pointer-Window `O(log n)` vs Linear Materialization -/

/-- No state space of `< 2^n` states (`m < n` workspace bits) can injectively materialize all
    intermediate binary strings of length `n`. -/
theorem no_injective_state_encoding_below_linear {n m : Nat} (hmn : m < n) :
    ¬ ∃ enc : Word → Nat,
      (∀ w : Word, w.length = n → enc w < 2 ^ m) ∧
      (∀ w₁ w₂ : Word, w₁.length = n → w₂.length = n → enc w₁ = enc w₂ → w₁ = w₂) := by
  rintro ⟨enc, hbound, hinj⟩
  let codes := (wordsOfLen n).map enc
  have hnd : codes.Nodup := by
    have hrec : ∀ {xs : List Word}, xs.Nodup → (∀ w ∈ xs, w.length = n) → (xs.map enc).Nodup := by
      intro xs; induction xs with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons a as ih =>
          intro hnodup hall
          have ⟨hnot, htl⟩ := List.nodup_cons.mp hnodup
          refine List.nodup_cons.mpr ⟨?_, ih htl (fun w hw => hall w (List.mem_cons_of_mem _ hw))⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨x, hx, heq⟩
          have hxa : x = a := hinj x a
            (hall x (List.mem_cons_of_mem _ hx)) (hall a (List.mem_cons_self ..)) heq
          exact hnot (hxa ▸ hx)
    exact hrec (wordsOfLen_nodup n) (fun w hw => mem_wordsOfLen_iff.mp hw)
  have hsub : ∀ v ∈ codes, v ∈ List.range (2 ^ m) := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
    exact List.mem_range.mpr (hbound w (mem_wordsOfLen_iff.mp hw))
  have hle := nodup_length_le_of_subset hnd hsub
  simp only [codes, List.length_map, wordsOfLen_length, List.length_range] at hle
  have hlt : 2 ^ m < 2 ^ n := Nat.pow_lt_pow_right (by omega) hmn
  omega

/-- Any logarithmic workspace bound `c * log2(n + 2) + d` is strictly beaten by linear space `n`
    for sufficiently large `n`. -/
theorem log_space_lt_linear (c d : Nat) : ∃ n : Nat, c * Nat.log2 (n + 2) + d < n := by
  let r := c + d + 4
  have hr3 : 3 ≤ r := by omega
  have h2r : 2 * r ≤ 2 ^ r := two_mul_le_two_pow hr3
  let n := 2 ^ (2 * r)
  refine ⟨n, ?_⟩
  have hlog : Nat.log2 (n + 2) ≤ 2 * r + 1 := by
    apply log2_le_of_lt_two_pow
    have hpow : 8 ≤ 2 ^ (2 * r) :=
      Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.pow_succ]
    dsimp [n]; omega
  have hmul : c * Nat.log2 (n + 2) ≤ c * (2 * r + 1) := Nat.mul_le_mul_left c hlog
  have h2r1 : c * (2 * r + 1) + d < (2 * r) * (2 * r) := by
    have h1 : c * (2 * r + 1) + d = c * (2 * r) + (c + d) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have h2 : c + d < 2 * r := by omega
    have h3 : (c + 1) * (2 * r) ≤ (2 * r) * (2 * r) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at h3
    omega
  have hsq : (2 * r) * (2 * r) ≤ n := by
    calc (2 * r) * (2 * r) ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul h2r h2r
      _ = 2 ^ (2 * r) := by rw [← Nat.pow_add, show r + r = 2 * r by omega]
  calc c * Nat.log2 (n + 2) + d ≤ c * (2 * r + 1) + d := Nat.add_le_add_right hmul d
    _ < (2 * r) * (2 * r) := h2r1
    _ ≤ n := hsq

/-- **Sharpness Contrast 2 (`hart78_naive_chain_materialization_uses_linear_space`):**
    (1) Materializing arbitrary length-`n` intermediate words requires `≥ n` workspace bits;
    (2) Hartmanis's `(l, r, parity)` pointer window uses `≤ 2 * log2(n + 2) + 3` bits for every
        subwindow `l ≤ r ≤ n`; and
    (3) `O(log n)` workspace is strictly asymptotically smaller than linear space `n`. -/
theorem hart78_naive_chain_materialization_uses_linear_space :
    (∀ n m : Nat, m < n →
      ¬ ∃ enc : Word → Nat,
        (∀ w : Word, w.length = n → enc w < 2 ^ m) ∧
        (∀ w₁ w₂ : Word, w₁.length = n → w₂.length = n → enc w₁ = enc w₂ → w₁ = w₂)) ∧
    (∀ n l r : Nat, l ≤ r → r ≤ n → pointerWindowBits l r ≤ 2 * Nat.log2 (n + 2) + 3) ∧
    (∀ c d : Nat, ∃ n : Nat, c * Nat.log2 (n + 2) + d < n) :=
  ⟨fun _ _ hmn => no_injective_state_encoding_below_linear hmn,
   fun _ _ _ hlr hr => pointerWindowBits_le_log hlr hr,
   log_space_lt_linear⟩

/-! ## Section 4: Sharpness Contrast 3 — Colliding Many-to-One Reductions Break Bijectivity -/

/-- Any function with a collision `x₁ ≠ x₂ ∧ f x₁ = f x₂` admits no left inverse. -/
theorem colliding_fn_not_left_invertible {f : Word → Word} {x₁ x₂ : Word}
    (hne : x₁ ≠ x₂) (hcol : f x₁ = f x₂) :
    ¬ ∃ g : Word → Word, ∀ x : Word, g (f x) = x := by
  rintro ⟨g, hg⟩
  have h1 := congrArg g hcol
  rw [hg x₁, hg x₂] at h1
  exact hne h1

/-- Concrete colliding function `collapseEmptySat`: maps `[]` to `[true]` and leaves every
    non-empty word unchanged. Both `[]` and `[true]` are NO-instances of `cnfSatLang`. -/
def collapseEmptySat (w : Word) : Word :=
  match w with
  | [] => [true]
  | _ :: _ => w

/-- Concrete `O(1)`-space transducer computing `collapseEmptySat`. -/
def collapseEmptySatMachine : LogSpaceMachine where
  startState := 0
  step := fun s sym =>
    if s = 0 then
      ⟨1, .right, none, false⟩
    else if s = 1 then
      match sym with
      | .rightEnd => ⟨2, .stay, some true, true⟩
      | .bit b => ⟨2, .right, some b, false⟩
      | .leftEnd => ⟨2, .stay, none, true⟩
    else
      match sym with
      | .bit b => ⟨2, .right, some b, false⟩
      | _ => ⟨2, .stay, none, true⟩

private theorem collapseEmptySatMachine_scan (x : Word) (k : Nat) (hk : k ≤ x.length) :
    (runSteps collapseEmptySatMachine x (x.length - k + 1) ⟨2, k + 1, false⟩).1.halted = true ∧
    (runSteps collapseEmptySatMachine x (x.length - k + 1) ⟨2, k + 1, false⟩).2 = x.drop k ∧
    ∀ t ≤ x.length - k + 1,
      (runSteps collapseEmptySatMachine x t ⟨2, k + 1, false⟩).1.state < 4 := by
  induction hrem : x.length - k generalizing k with
  | zero =>
      have hkeq : k = x.length := by omega
      subst hkeq
      have hst : stepCfg collapseEmptySatMachine x ⟨2, x.length + 1, false⟩ =
          (⟨2, x.length + 1, true⟩, none) := by
        simp [stepCfg, collapseEmptySatMachine, readInput, applyMove]
      exact ⟨by simp [runSteps, hst], by simp [runSteps, hst],
        runSteps_one_sp hst (by dsimp; omega) (by dsimp; omega)⟩
  | succ m ih =>
      have hlt : k < x.length := by omega
      have hread : readInput x (k + 1) = .bit x[k] := by
        simp [readInput, List.getElem?_eq_getElem hlt]
      have hmv : applyMove x.length (k + 1) .right = k + 2 := by simp [applyMove]; omega
      have hst : stepCfg collapseEmptySatMachine x ⟨2, k + 1, false⟩ =
          (⟨2, k + 2, false⟩, some x[k]) := by
        simp [stepCfg, collapseEmptySatMachine, hread, hmv]
      have hrec := ih (k + 1) (by omega) (by omega)
      exact ⟨by rw [runSteps, hst]; exact hrec.1,
        by rw [runSteps, hst]; dsimp only; rw [hrec.2.1]; exact List.getElem_cons_drop hlt,
        runSteps_succ_sp hst (by dsimp; omega) hrec.2.2⟩

/-- `collapseEmptySat` is computed in `O(1)` workspace (`c = 0, d = 2`). -/
theorem logSpaceFn_collapseEmptySat : LogSpaceFn collapseEmptySat := by
  refine ⟨collapseEmptySatMachine, 0, 2, fun x => ?_⟩
  have hlim : workSpaceLimit 0 2 x.length = 2 := by simp [workSpaceLimit]
  have hst0 : stepCfg collapseEmptySatMachine x (initCfg collapseEmptySatMachine) =
      (⟨1, 1, false⟩, none) := by
    simp [stepCfg, initCfg, collapseEmptySatMachine, applyMove]
  cases x with
  | nil =>
      have hst1 : stepCfg collapseEmptySatMachine [] ⟨1, 1, false⟩ =
          (⟨2, 1, true⟩, some true) := by
        simp [stepCfg, collapseEmptySatMachine, readInput, applyMove]
      have hh : (runSteps collapseEmptySatMachine [] 2 (initCfg collapseEmptySatMachine)).1.halted =
          true := by simp [runSteps, hst0, hst1]
      have hsp : ∀ t ≤ 2,
          (runSteps collapseEmptySatMachine [] t (initCfg collapseEmptySatMachine)).1.state < 4 :=
        runSteps_succ_sp hst0 (by decide) (runSteps_one_sp hst1 (by decide) (by decide))
      exact ⟨fun t => by rw [hlim]; exact runSteps_all_sp_of_halted hh hsp t,
        2, hh, by simp [runSteps, hst0, hst1, collapseEmptySat]⟩
  | cons b tl =>
      have hst1 : stepCfg collapseEmptySatMachine (b :: tl) ⟨1, 1, false⟩ =
          (⟨2, 2, false⟩, some b) := by
        simp [stepCfg, collapseEmptySatMachine, readInput, applyMove]
      have hsc := collapseEmptySatMachine_scan (b :: tl) 1 (by simp)
      have hlenEq : tl.length + 3 = ((b :: tl).length - 1 + 1) + 2 := by simp
      have hh : (runSteps collapseEmptySatMachine (b :: tl) (tl.length + 3)
          (initCfg collapseEmptySatMachine)).1.halted = true := by
        rw [hlenEq, runSteps, hst0]; dsimp only; rw [runSteps, hst1]; exact hsc.1
      have hsp : ∀ t ≤ tl.length + 3,
          (runSteps collapseEmptySatMachine (b :: tl) t
            (initCfg collapseEmptySatMachine)).1.state < 4 := by
        rw [hlenEq]
        exact runSteps_succ_sp hst0 (by decide) (runSteps_succ_sp hst1 (by decide) hsc.2.2)
      refine ⟨fun t => by rw [hlim]; exact runSteps_all_sp_of_halted hh hsp t, tl.length + 3, hh, ?_⟩
      rw [hlenEq, runSteps, hst0]; dsimp only; rw [runSteps, hst1]; dsimp only
      rw [hsc.2.1]; rfl

/-- **Sharpness Contrast 3 (`hart78_many_to_one_breaks_bijection`):**
    `collapseEmptySat` is a genuine `≤_m^{log}` reduction `cnfSatLang ≤_m^{log} cnfSatLang`
    that collides on `[] ≠ [true]` and therefore admits no left inverse, whereas its
    `padWord`-padded version `x ↦ padWord (collapseEmptySat x) x` is a `≤_m^{log}` reduction
    that is injective (and pointer-window log-space invertible). -/
theorem hart78_many_to_one_breaks_bijection :
    LogSpaceFn collapseEmptySat ∧
    (∀ x, cnfSatLang x = cnfSatLang (collapseEmptySat x)) ∧
    ([] ≠ ([true] : Word) ∧ collapseEmptySat [] = collapseEmptySat [true]) ∧
    (¬ ∃ g : Word → Word, ∀ x, g (collapseEmptySat x) = x) ∧
    (LogSpaceFn (fun x => padWord (collapseEmptySat x) x) ∧
     (∀ x, cnfSatLang x = cnfSatLang (padWord (collapseEmptySat x) x)) ∧
     (∀ x₁ x₂, padWord (collapseEmptySat x₁) x₁ = padWord (collapseEmptySat x₂) x₂ → x₁ = x₂)) := by
  have hred : ∀ x, cnfSatLang x = cnfSatLang (collapseEmptySat x) := fun x => by
    cases x with
    | nil => decide
    | cons _ _ => rfl
  refine ⟨logSpaceFn_collapseEmptySat, hred, ⟨by decide, rfl⟩,
    colliding_fn_not_left_invertible (by decide : ([] : Word) ≠ [true]) rfl,
    logSpaceFn_padWord_with_FL logSpaceFn_collapseEmptySat,
    fun x => by rw [cnfSatLang_padWord]; exact hred x,
    fun x₁ x₂ h => by
      have := congrArg decodeTrailer h
      simpa [decodeTrailer_padWord] using this⟩

/-! ## Section 5: Executable `decide` Witnesses -/

/-- Toy wrapper `toyF` framing a word with `true` on both ends. -/
def toyF (w : Word) : Word := [true] ++ w ++ [true]

/-- Toy wrapper `toyG` framing a word with `false` on both ends. -/
def toyG (w : Word) : Word := [false] ++ w ++ [false]

/-- Windowed inverter step for `toyF`: strips outer `true ... true` from `[l, r)`. -/
def toyInvF (w : Word) (l r : Nat) : Option (Nat × Nat) :=
  if l + 2 ≤ r then
    match w[l]?, w[r - 1]? with
    | some true, some true => some (l + 1, r - 1)
    | _, _ => none
  else none

/-- Windowed inverter step for `toyG`: strips outer `false ... false` from `[l, r)`. -/
def toyInvG (w : Word) (l r : Nat) : Option (Nat × Nat) :=
  if l + 2 ≤ r then
    match w[l]?, w[r - 1]? with
    | some false, some false => some (l + 1, r - 1)
    | _, _ => none
  else none

/-- Structurally recursive (kernel-reducible under `decide`) pointer-window chain tracer. -/
def traceWindowChainFuel (inv1 inv2 : Word → Nat → Nat → Option (Nat × Nat))
    (w : Word) : Nat → Nat → Nat → Bool → Bool
  | 0, _, _, parity => parity
  | fuel + 1, l, r, parity =>
      let stepRes := if parity then inv2 w l r else inv1 w l r
      match stepRes with
      | none => parity
      | some (l', r') =>
          if r' - l' < r - l then
            traceWindowChainFuel inv1 inv2 w fuel l' r' (!parity)
          else parity

/-- Structurally recursive (kernel-reducible under `decide`) `(l, r, parity)` history tracer. -/
def traceWindowHistoryFuel (inv1 inv2 : Word → Nat → Nat → Option (Nat × Nat))
    (w : Word) : Nat → Nat → Nat → Bool → List (Nat × Nat × Bool)
  | 0, l, r, parity => [(l, r, parity)]
  | fuel + 1, l, r, parity =>
      let stepRes := if parity then inv2 w l r else inv1 w l r
      (l, r, parity) ::
        match stepRes with
        | none => []
        | some (l', r') =>
            if r' - l' < r - l then
              traceWindowHistoryFuel inv1 inv2 w fuel l' r' (!parity)
            else []

/-- Exact equivalence between `traceWindowChainFuel` (with fuel `≥ r - l`) and `traceWindowChain`. -/
theorem traceWindowChainFuel_eq (inv1 inv2 : Word → Nat → Nat → Option (Nat × Nat))
    (w : Word) :
    ∀ (fuel l r : Nat) (parity : Bool), r - l ≤ fuel →
      traceWindowChainFuel inv1 inv2 w fuel l r parity =
        traceWindowChain inv1 inv2 w l r parity := by
  intro fuel; induction fuel with
  | zero =>
      intro l r parity hle
      have hzero : r - l = 0 := by omega
      unfold traceWindowChainFuel traceWindowChain
      cases hres : (if parity then inv2 w l r else inv1 w l r) with
      | none => rfl
      | some p =>
          rcases p with ⟨l', r'⟩
          have hnot : ¬ r' - l' < r - l := by omega
          simp [hnot]
  | succ fuel ih =>
      intro l r parity hle
      conv => rhs; unfold traceWindowChain
      unfold traceWindowChainFuel
      cases hres : (if parity then inv2 w l r else inv1 w l r) with
      | none => rfl
      | some p =>
          rcases p with ⟨l', r'⟩
          by_cases hlt : r' - l' < r - l
          · simp only [hlt, ↓reduceIte, ↓reduceDIte]
            exact ih l' r' (!parity) (by omega)
          · simp [hlt]

/-- Structurally recursive (kernel-reducible under `decide`) Cantor–Bernstein forward map. -/
def cbForwardFuel (f : Word → Word) (invG invF : Word → Nat → Nat → Option (Nat × Nat))
    (x : Word) : Word :=
  if traceWindowChainFuel invG invF x x.length 0 x.length false = false then
    f x
  else
    match invG x 0 x.length with
    | some (l', r') => slice x l' r'
    | none => f x

/-- `cbForwardFuel` agrees pointwise with `cbForward`. -/
theorem cbForwardFuel_eq (f : Word → Word) (invG invF : Word → Nat → Nat → Option (Nat × Nat))
    (x : Word) :
    cbForwardFuel f invG invF x = cbForward f invG invF x := by
  unfold cbForwardFuel cbForward
  rw [traceWindowChainFuel_eq invG invF x x.length 0 x.length false (by omega)]
  rfl

/-- **Executable Witness 1 (`hart78_witness_pointer_window_4step_chain`):**
    Kernel-checked (`decide`) 4-step alternating nested subword chain verifying:
    - exact shrinking `(l, r, parity)` history across all 4 inversions,
    - terminal even parity (`false`) on the 4-step chain and odd parity (`true`) on a 3-step chain,
    - exact `cbForwardFuel` (and hence `cbForward`) roundtrip on both even and odd inputs, and
    - pointer-window bit budget `pointerWindowBits 0 8 ≤ 2 * log2(10) + 3`. -/
theorem hart78_witness_pointer_window_4step_chain :
    let w4 : Word := [false, true, false, true, true, false, true, false]
    let w3 : Word := [false, true, false, false, true, false]
    traceWindowHistoryFuel toyInvG toyInvF w4 8 0 8 false =
      [(0, 8, false), (1, 7, true), (2, 6, false), (3, 5, true), (4, 4, false)] ∧
    traceWindowChainFuel toyInvG toyInvF w4 8 0 8 false = false ∧
    traceWindowChainFuel toyInvG toyInvF w3 6 0 6 false = true ∧
    cbForwardFuel toyG toyInvF toyInvG (cbForwardFuel toyF toyInvG toyInvF w4) = w4 ∧
    cbForwardFuel toyG toyInvF toyInvG (cbForwardFuel toyF toyInvG toyInvF w3) = w3 ∧
    pointerWindowBits 0 8 ≤ 2 * Nat.log2 (8 + 2) + 3 := by
  decide

/-- Concrete `O(1)`-space transducer flipping every input bit. -/
def flipBitsMachine : LogSpaceMachine where
  startState := 0
  step := fun _ sym =>
    match sym with
    | .leftEnd => ⟨0, .right, none, false⟩
    | .bit b => ⟨0, .right, some (!b), false⟩
    | .rightEnd => ⟨0, .stay, none, true⟩

/-- Base-`B` kernel-reducible 3-mode streaming composition transducer: executes the exact same
    bit-by-bit input re-evaluation algorithm as `composeMachine` without storing `f(x)`, using
    plain base-`B` integer packing so concrete runs reduce directly under `decide`. -/
def streamCompMachine (B : Nat) (Mf Mg : LogSpaceMachine) : LogSpaceMachine where
  startState := 4 * Mg.startState
  step := fun s sym =>
    let mode := s % 4
    let r0 := s / 4
    let gState := r0 % B
    let r1 := r0 / B
    let gHead := r1 % B
    let r2 := r1 / B
    let fState := r2 % B
    let emitted := r2 / B
    let enc := fun m gs gh fs em => m + 4 * (gs + B * (gh + B * (fs + B * em)))
    if mode = 0 then
      let gRes := Mg.step gState .leftEnd
      let gHead' := advanceVirtualHead 0 .leftEnd gRes.move
      let nextMode := if gHead' = 0 then 0 else 2
      ⟨enc nextMode gRes.nextState gHead' 0 0, .stay, gRes.emit, gRes.halt⟩
    else if mode = 1 then
      let fRes := Mf.step fState sym
      match fRes.emit with
      | some b =>
          if emitted + 1 = gHead then
            let gRes := Mg.step gState (.bit b)
            let gHead' := advanceVirtualHead gHead (.bit b) gRes.move
            let nextMode := if gHead' = 0 then 0 else 2
            ⟨enc nextMode gRes.nextState gHead' 0 0, .stay, gRes.emit, gRes.halt⟩
          else if fRes.halt then
            let gRes := Mg.step gState .rightEnd
            let gHead' := advanceVirtualHead gHead .rightEnd gRes.move
            let nextMode := if gHead' = 0 then 0 else 2
            ⟨enc nextMode gRes.nextState gHead' 0 0, .stay, gRes.emit, gRes.halt⟩
          else
            ⟨enc 1 gState gHead fRes.nextState (emitted + 1), fRes.move, none, false⟩
      | none =>
          if fRes.halt then
            let gRes := Mg.step gState .rightEnd
            let gHead' := advanceVirtualHead gHead .rightEnd gRes.move
            let nextMode := if gHead' = 0 then 0 else 2
            ⟨enc nextMode gRes.nextState gHead' 0 0, .stay, gRes.emit, gRes.halt⟩
          else
            ⟨enc 1 gState gHead fRes.nextState emitted, fRes.move, none, false⟩
    else
      if sym = .leftEnd then
        ⟨enc 1 gState gHead Mf.startState 0, .stay, none, false⟩
      else
        ⟨enc 2 gState gHead 0 0, .left, none, false⟩

/-- **Executable Witness 2 (`hart78_witness_streaming_composition`):**
    Kernel-checked (`decide`) concrete execution of 3-mode streaming composition computing
    `g(f(x))` bit-by-bit via input re-evaluation without materializing `f(x)`:
    - `streamCompMachine 16 flipBitsMachine idMachine` on `[true, false, true]` halts emitting
      `[false, true, false]`,
    - `streamCompMachine 16 flipBitsMachine flipBitsMachine` on `[true, false, true]` halts
      emitting `[true, false, true]`. -/
theorem hart78_witness_streaming_composition :
    let x : Word := [true, false, true]
    (runSteps (streamCompMachine 16 flipBitsMachine idMachine) x 40
      (initCfg (streamCompMachine 16 flipBitsMachine idMachine))).1.halted = true ∧
    (runSteps (streamCompMachine 16 flipBitsMachine idMachine) x 40
      (initCfg (streamCompMachine 16 flipBitsMachine idMachine))).2 = [false, true, false] ∧
    (runSteps (streamCompMachine 16 flipBitsMachine flipBitsMachine) x 40
      (initCfg (streamCompMachine 16 flipBitsMachine flipBitsMachine))).1.halted = true ∧
    (runSteps (streamCompMachine 16 flipBitsMachine flipBitsMachine) x 40
      (initCfg (streamCompMachine 16 flipBitsMachine flipBitsMachine))).2 = [true, false, true] := by
  decide

/-- **Executable Witness 3 (`hart78_witness_cnf_sat_pad_roundtrip`):**
    Kernel-checked (`decide`) `CNF-SAT` tautological-clause padding + subword extraction
    roundtrip: `padWord [false] [true, false]` preserves satisfiability, appends explicit
    tautological clauses under `decodeCNF`, and `extractTrailerFn` locates the exact subwindow
    `(2, 4)` recovering `[true, false]` verbatim. -/
theorem hart78_witness_cnf_sat_pad_roundtrip :
    let w := padWord [false] [true, false]
    w.length = 7 ∧
    cnfSatLang w = true ∧
    decodeCNF w = some (tautPadClauses 0 [true, false]) ∧
    extractTrailerFn w 0 w.length = some (2, 4) ∧
    slice w 2 4 = [true, false] ∧
    decodeTrailer w = [true, false] := by
  decide

/-- **Executable Witness 4 (`hart78_witness_density_obstruction`):**
    Kernel-checked (`decide`) finite slice density witness showing that a sparse 2-element
    slice of `{0, 1}^4` and `{0, 1}^5` has strictly fewer YES-words than `cnfSatLang`
    (`|S ∩ {0,1}^4| = 2 < 5 ≤ |SAT_4|` and `|S ∩ {0,1}^5| = 2 < 8 ≤ |SAT_5|`). -/
theorem hart78_witness_density_obstruction :
    let S4 : Word → Bool := fun w =>
      decide (w = [false, false, false, false] ∨ w = [true, true, true, true])
    let S5 : Word → Bool := fun w =>
      decide (w = [false, false, false, false, false] ∨ w = [true, true, true, true, true])
    ((wordsOfLen 4).filter S4).length = 2 ∧
    5 ≤ ((wordsOfLen 4).filter cnfSatLang).length ∧
    ((wordsOfLen 5).filter S5).length = 2 ∧
    8 ≤ ((wordsOfLen 5).filter cnfSatLang).length := by
  decide

end PNP.Hart78SharpnessAndWitnessTheorem
