/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BilleFG24LZ77AndSamplingCore

/-!
# Tight Bounds for Compressing Substring Samples: Main Theorems

Proves all main theorems of Philip Bille, Christian Mikkelsen Fuglsang, and Inge Li Gortz,
*"Tight Bounds for Compressing Substring Samples"* (CPM 2024, LIPIcs Vol. 296, Art. 9, pp. 9:1-9:14,
`doi:10.4230/LIPIcs.CPM.2024.9`):
1. **Upper Bound (Section 1):** Lemma 4, Case 1 (including the fresh-letter boundary case), Case 2,
   Lemma 6 (all three subcases including self-overlap inside sample `j`), Case 3, and **Theorem 1**
   (`theorem1_upper_bound`, `theorem1_upper_bound_unfloored`) via aligned-prefix reduction.
2. **Tight Lower Bound for `d >= 3` (Section 2):** `thm2Word`, exact sizes `2 * k + 2` and `4 * k`,
   and **Theorem 2** (`theorem2_tight_lower_bound`) for all `d >= 3`, `m >= 2 * d`, `n >= m`.
3. **Improved Compressibility (Section 3):** `thm3Word` (Figure 11), exact sizes `6/7` and `5/6`,
   exact sampled-string identity (Figure 17), and **Theorem 3** (`theorem3_improved_compressibility`)
   for all `d >= 2`, `m >= 2 * d`, `d | m`.
-/

set_option autoImplicit false

namespace PNP.BilleFG24UpperAndTightBoundsTheorem

open PNP.BilleFG24LZ77AndSamplingCore

/-! ## Section 0: Elementary Arithmetic Helpers -/
/-- `(j + 1) * c = j * c + c`. -/
private theorem succ_mul_eq (j c : Nat) : (j + 1) * c = j * c + c := by rw [Nat.add_mul, Nat.one_mul]
/-- `(j - 1) * c + c = j * c` for `1 <= j`. -/
private theorem mul_sub_one_add (j c : Nat) (hj : 1 <= j) : (j - 1) * c + c = j * c := by
  have h1 : (j - 1 + 1) * c = j * c := congrArg (fun z => z * c) (Nat.sub_add_cancel hj)
  rw [succ_mul_eq] at h1; exact h1
/-- `1 <= numSamples n m d` always holds. -/
private theorem numSamples_ge_one (n m d : Nat) : 1 <= numSamples n m d :=
  Nat.le_add_right 1 ((n - m) / d)
/-- `numSamples n m d - 1 = (n - m) / d`. -/
private theorem numSamples_sub_one (n m d : Nat) : numSamples n m d - 1 = (n - m) / d := by
  unfold numSamples; exact Nat.add_sub_cancel_left 1 ((n - m) / d)
/-- `m + (numSamples n m d - 1) * d <= n` whenever `m <= n`. -/
private theorem numSamples_span_le (n m d : Nat) (hm : m <= n) :
    m + (numSamples n m d - 1) * d <= n := by
  rw [numSamples_sub_one]; have := Nat.div_mul_le_self (n - m) d; omega
/-- `m <= (scs S m d).length` whenever `0 < d` and `m <= S.length`. -/
private theorem scs_length_ge_m {alpha : Type} (S : List alpha) (m d : Nat)
    (hd : 0 < d) (hm : m <= S.length) : m <= (scs S m d).length := by
  rw [scs_length S m d hd hm]
  have h1 : 1 * m <= numSamples S.length m d * m :=
    Nat.mul_le_mul_right m (numSamples_ge_one S.length m d)
  simpa using h1

/-! ## Section 1: Lemma 4, Cases 1-3, Lemma 6, and Theorem 1 -/

/-- Lemma 4 (Bille et al., CPM 2024): if the substring `T[a .. b)` has a previous occurrence
starting strictly before `a`, then `lz77Parse T` has at most one phrase start in `[a, b)`. -/
theorem lemma4_at_most_one_start {alpha : Type} [DecidableEq alpha]
    (T : List alpha) (a b : Nat) (hab : a < b) (_hb : b <= T.length)
    (hocc : HasPrevOcc T a (b - a)) :
    startsIn T a b <= 1 := by
  unfold startsIn startsInList
  have hfilt : ((lz77Parse T).filter (fun f => decide (a <= f.start /\ f.start < b))).Pairwise
      (fun f1 f2 => f1.start + f1.len <= f2.start) :=
    List.Pairwise.filter _ (isLZ77ParseFrom_pairwise (lz77Parse_spec T))
  match hfl : (lz77Parse T).filter (fun f => decide (a <= f.start /\ f.start < b)) with
  | [] => rw [hfl]; exact Nat.zero_le 1
  | [_] => rw [hfl]; exact Nat.le_refl 1
  | f1 :: f2 :: rest =>
    rw [hfl] at hfilt
    have hgap : f1.start + f1.len <= f2.start := (List.pairwise_cons.mp hfilt).1 f2 (List.mem_cons_self ..)
    have hm1 : Membership.mem ((lz77Parse T).filter (fun f => decide (a <= f.start /\ f.start < b))) f1 := by
      rw [hfl]; exact List.mem_cons_self ..
    have hm2 : Membership.mem ((lz77Parse T).filter (fun f => decide (a <= f.start /\ f.start < b))) f2 := by
      rw [hfl]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have hf1_rng := of_decide_eq_true (List.mem_filter.mp hm1).2
    have hf2_rng := of_decide_eq_true (List.mem_filter.mp hm2).2
    have hg1 := (isLZ77ParseFrom_mem (lz77Parse_spec T) f1 (List.mem_filter.mp hm1).1).2.2
    have hprev := hasPrevOcc_sub hocc (u := f1.start - a) (subLen := b - f1.start) (by omega)
    have hadd : a + (f1.start - a) = f1.start := by omega
    rw [hadd] at hprev
    exact False.elim (hg1.2.2.2 (b - f1.start) (by omega) hprev)

/-- Case 1 (Bille et al., CPM 2024): the first sample `[0, m)` contains exactly the same
number of phrase starts in `scs S m d` as in `S`. -/
theorem case1_first_sample_starts {alpha : Type} [DecidableEq alpha]
    (S : List alpha) (m d : Nat) (hd : 0 < d) (hm : m <= S.length) :
    startsIn (scs S m d) 0 m = startsIn S 0 m :=
  startsIn_prefix_eq S (scs S m d) m hm (scs_length_ge_m S m d hd hm)
    (scs_take_first_sample S m d hd hm).symm

/-- Case 1 boundary phrase bound: the unique phrase `f` in `lz77Parse S` overlapping position
`m - 1` incurs at most one phrase start in `[f.start, m)` inside `scs S m d`, handling both
a fresh-letter phrase (`f.len = 1`) and a repeated phrase. -/
theorem case1_last_phrase_bound {alpha : Type} [DecidableEq alpha]
    (S : List alpha) (m d : Nat) (hd : 0 < d) (hm : m <= S.length)
    (f : Phrase) (hf : Membership.mem (lz77Parse S) f)
    (hstart : f.start < m) (hend : m <= f.start + f.len) :
    startsIn (scs S m d) f.start m <= 1 := by
  have hg := (isLZ77ParseFrom_mem (lz77Parse_spec S) f hf).2.2
  match hg.2.2.1 with
  | Or.inl h1 => exact startsIn_len_le_one (scs S m d) f.start m (by omega)
  | Or.inr hprev =>
    have hscs_len := scs_length_ge_m S m d hd hm
    have hpref : HasPrevOcc S f.start (m - f.start) := hasPrevOcc_prefix hprev (by omega)
    have hprev' := (hasPrevOcc_prefix_iff hm hscs_len (scs_take_first_sample S m d hd hm).symm (by omega)).mp hpref
    exact lemma4_at_most_one_start (scs S m d) f.start m hstart hscs_len hprev'

/-- Case 2 (Bille et al., CPM 2024): for every sample `j >= 1`, the first `m - d` positions
of sample `j` repeat the last `m - d` positions of sample `j - 1` and therefore contain at
most one phrase start in `scs S m d`. -/
theorem case2_sample_prefix_starts {alpha : Type} [DecidableEq alpha]
    (S : List alpha) (m d j : Nat)
    (hd : 0 < d) (hmd : 2 * d <= m) (hm : m <= S.length)
    (hj1 : 1 <= j) (hjk : j < numSamples S.length m d) :
    startsIn (scs S m d) (j * m) (j * m + (m - d)) <= 1 := by
  have hlen := scs_length S m d hd hm
  have hjm_bound : (j + 1) * m <= (scs S m d).length := by rw [hlen]; exact Nat.mul_le_mul_right m (by omega)
  have hjm_exp := succ_mul_eq j m; have hprev_eq := mul_sub_one_add j m hj1; have hd_eq := mul_sub_one_add j d hj1
  have hocc : HasPrevOcc (scs S m d) (j * m) (m - d) := by
    refine Exists.intro ((j - 1) * m + d) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))
    have h1 := scs_slice_eq S m d (j - 1) d (m - d) hd hm (by omega) (by omega)
    have h2 := scs_slice_eq S m d j 0 (m - d) hd hm hjk (by omega)
    simp only [Nat.add_zero] at h2; rw [h1, h2, hd_eq]
  have hsub : j * m + (m - d) - j * m = m - d := by omega
  apply lemma4_at_most_one_start (scs S m d) (j * m) (j * m + (m - d)) (by omega) (by omega)
  rw [hsub]; exact hocc

/-- Lemma 6 (Bille et al., CPM 2024): every phrase part obtained by intersecting a phrase `f`
of `lz77Parse S` with the length-`d` suffix `[m + (j - 1) * d, m + j * d)` of sample `j`
incurs at most one phrase start in `scs S m d`. -/
theorem lemma6_phrase_part_at_most_one_start {alpha : Type} [DecidableEq alpha]
    (S : List alpha) (m d j : Nat)
    (hd : 0 < d) (hmd : 2 * d <= m) (hm : m <= S.length)
    (hj1 : 1 <= j) (hjk : j < numSamples S.length m d)
    (f : Phrase) (hf : Membership.mem (lz77Parse S) f)
    (hnonempty : max f.start (m + (j - 1) * d) < min (f.start + f.len) (m + j * d)) :
    startsIn (scs S m d)
      (j * m + (max f.start (m + (j - 1) * d) - j * d))
      (j * m + (min (f.start + f.len) (m + j * d) - j * d)) <= 1 := by
  let L := m + (j - 1) * d; let R := m + j * d
  let lo := max f.start L; let hi := min (f.start + f.len) R; let len := hi - lo
  let a' := j * m + (lo - j * d); let b' := j * m + (hi - j * d)
  change startsIn (scs S m d) a' b' <= 1
  have hjd_eq := mul_sub_one_add j d hj1
  have hlo_ge_L : L <= lo := Nat.le_max_right ..; have hlo_ge_f : f.start <= lo := Nat.le_max_left ..
  have hhi_le_R : hi <= R := Nat.min_le_right ..; have hhi_le_f : hi <= f.start + f.len := Nat.min_le_left ..
  have hscs_len := scs_length S m d hd hm
  have hjm_bound : (j + 1) * m <= (scs S m d).length := by rw [hscs_len]; exact Nat.mul_le_mul_right m (by omega)
  have hjm_exp := succ_mul_eq j m
  have hg := (isLZ77ParseFrom_mem (lz77Parse_spec S) f hf).2.2
  match hg.2.2.1 with
  | Or.inl hf1 => exact startsIn_len_le_one (scs S m d) a' b' (by omega)
  | Or.inr hfprev =>
    have hsub_occ := lemma5_phrase_sub_prev_occ S f hf hfprev (lo - f.start) len (by omega)
    have hf_add : f.start + (lo - f.start) = lo := by omega
    rw [hf_add] at hsub_occ
    match hsub_occ with
    | Exists.intro q (And.intro hqlt hqeq) =>
      have hslice_target : slice (scs S m d) a' len = slice S lo len := by
        have h1 := scs_slice_eq S m d j (lo - j * d) len hd hm hjk (by omega)
        have h2 : j * d + (lo - j * d) = lo := by omega
        rw [h2] at h1; exact h1
      have hba' : b' - a' = len := by omega
      apply lemma4_at_most_one_start (scs S m d) a' b' (by omega) (by omega)
      rw [hba']
      by_cases hca : q + len <= m
      . -- Subcase (a): `[q, q + len)` lies inside sample 0 (`[0, m)`).
        have hm_le_jm : m <= j * m := by have h1 : 1 * m <= j * m := Nat.mul_le_mul_right m hj1; simpa using h1
        have h0lt : 0 < numSamples S.length m d :=
          Nat.lt_of_lt_of_le Nat.zero_lt_one (numSamples_ge_one S.length m d)
        refine Exists.intro q (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))
        have h1 := scs_slice_eq S m d 0 q len hd hm h0lt hca
        simp only [Nat.zero_mul, Nat.zero_add] at h1; rw [h1, hslice_target, hqeq.2.2]
      . by_cases hcc : L <= q
        . -- Subcase (c): `[q, q + len)` lies inside sample `j`.
          let q' := j * m + (q - j * d)
          refine Exists.intro q' (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))
          have h1 := scs_slice_eq S m d j (q - j * d) len hd hm hjk (by omega)
          have h2 : j * d + (q - j * d) = q := by omega
          rw [h2] at h1; rw [h1, hslice_target, hqeq.2.2]
        . -- Subcase (b): `m - d < q < L`, covered by sample `t = (q - (m - d)) / d + 1 <= j`.
          let j' := (q - (m - d)) / d
          have hj'_mul_le : j' * d <= q - (m - d) := Nat.div_mul_le_self (q - (m - d)) d
          have hj'_lt_j : j' < j := by
            by_cases hge : j <= j'
            . have : j * d <= j' * d := Nat.mul_le_mul_right d hge; omega
            . omega
          have hdiv_mod : d * j' + (q - (m - d)) % d = q - (m - d) := Nat.div_add_mod (q - (m - d)) d
          have hmod_lt : (q - (m - d)) % d < d := Nat.mod_lt (q - (m - d)) hd
          have htd_exp : (j' + 1) * d = j' * d + d := succ_mul_eq j' d
          have hcomm : d * j' = j' * d := Nat.mul_comm d j'
          have htd_le_q : (j' + 1) * d <= q := by omega
          have hq_len_le : q + len <= (j' + 1) * d + m := by omega
          let q' := (j' + 1) * m + (q - (j' + 1) * d)
          have hq'_lt_a' : q' < a' := by
            by_cases htlj : j' + 1 < j
            . have htm : (j' + 1 + 1) * m <= j * m := Nat.mul_le_mul_right m (by omega)
              have htm_exp := succ_mul_eq (j' + 1) m; omega
            . have hteq : j' + 1 = j := by omega
              dsimp only [q', a']; rw [hteq]; omega
          refine Exists.intro q' (And.intro hq'_lt_a' (And.intro (by omega) (And.intro (by omega) ?_)))
          have h1 := scs_slice_eq S m d (j' + 1) (q - (j' + 1) * d) len hd hm (by omega) (by omega)
          have h2 : (j' + 1) * d + (q - (j' + 1) * d) = q := by omega
          rw [h2] at h1; rw [h1, hslice_target, hqeq.2.2]
/-- Helper: if every element of `l` has weight at most 1, then `(l.map w).sum <= l.length`. -/
private theorem list_sum_map_le_length {alpha : Type} (l : List alpha) (w : alpha -> Nat)
    (hle : forall x, Membership.mem l x -> w x <= 1) : (l.map w).sum <= l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have := hle a (List.mem_cons_self ..); have := ih (fun x hx => hle x (List.mem_cons_of_mem a hx)); omega
/-- Helper: filter length is bounded by the sum of two covering filter predicates. -/
private theorem list_filter_length_le_add {alpha : Type} (l : List alpha) (p q1 q2 : alpha -> Bool)
    (himp : forall x, Membership.mem l x -> p x = true -> q1 x = true \/ q2 x = true) :
    (l.filter p).length <= (l.filter q1).length + (l.filter q2).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    have htl := ih (fun x hx => himp x (List.mem_cons_of_mem a hx))
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    cases hp : p a
    . simp only [Bool.false_eq_true, ite_false]; cases q1 a <;> cases q2 a <;> simp <;> omega
    . simp only [ite_true, List.length_cons]
      cases himp a (List.mem_cons_self ..) hp with
      | inl h1 => rw [h1]; cases q2 a <;> simp <;> omega
      | inr h2 => rw [h2]; cases q1 a <;> simp <;> omega

/-- Case 3 (Bille et al., CPM 2024): for every sample `j >= 1`, the last `d` positions of
sample `j` contain at most `1 + startsIn S (m + (j - 1) * d) (m + j * d)` phrase starts
in `scs S m d`. -/
theorem case3_sample_suffix_starts {alpha : Type} [DecidableEq alpha]
    (S : List alpha) (m d j : Nat)
    (hd : 0 < d) (hmd : 2 * d <= m) (hm : m <= S.length)
    (hj1 : 1 <= j) (hjk : j < numSamples S.length m d) :
    startsIn (scs S m d) (j * m + (m - d)) ((j + 1) * m) <=
      1 + startsIn S (m + (j - 1) * d) (m + j * d) := by
  let L := m + (j - 1) * d; let R := m + j * d
  have hjd_eq := mul_sub_one_add j d hj1
  have hR_bound : R <= S.length := by have := sample_bound S m d j hd hm hjk; omega
  have hjm_exp := succ_mul_eq j m
  let ov := (lz77Parse S).filter (fun f => decide (max f.start L < min (f.start + f.len) R))
  let toIv : Phrase -> Prod Nat Nat := fun f =>
    (j * m + (max f.start L - j * d), j * m + (min (f.start + f.len) R - j * d))
  let ivs := ov.map toIv
  have hcov : startsIn (scs S m d) (j * m + (m - d)) ((j + 1) * m) <=
      (ivs.map (fun iv => startsIn (scs S m d) iv.1 iv.2)).sum := by
    unfold startsIn
    apply startsInList_cover_le (lz77Parse (scs S m d)) (j * m + (m - d)) ((j + 1) * m) ivs
    intro g _hg hga hgb
    let x := L + (g.start - (j * m + (m - d)))
    match isLZ77ParseFrom_covers (lz77Parse_spec S) x (Nat.zero_le x) (by omega) with
    | Exists.intro f (And.intro hf_mem hfx) =>
      have h1 : max f.start L <= x := Nat.max_le.mpr (And.intro hfx.1 (by omega))
      have h2 : x < min (f.start + f.len) R := Nat.lt_min.mpr (And.intro hfx.2 (by omega))
      have h3 : L <= max f.start L := Nat.le_max_right ..
      have hov_mem : Membership.mem ov f := List.mem_filter.mpr (And.intro hf_mem (decide_eq_true (by omega)))
      refine Exists.intro (toIv f) (And.intro (List.mem_map.mpr (Exists.intro f (And.intro hov_mem rfl))) ?_)
      dsimp only [toIv]; omega
  have hsum_le : (ivs.map (fun iv => startsIn (scs S m d) iv.1 iv.2)).sum <= ivs.length := by
    apply list_sum_map_le_length
    intro iv hiv
    match List.mem_map.mp hiv with
    | Exists.intro f (And.intro hf_ov heq) =>
      rw [<- heq]
      exact lemma6_phrase_part_at_most_one_start S m d j hd hmd hm hj1 hjk f
        (List.mem_filter.mp hf_ov).1 (of_decide_eq_true (List.mem_filter.mp hf_ov).2)
  have hivs_len : ivs.length = ov.length := List.length_map _
  let cross := (lz77Parse S).filter (fun f => decide (f.start < L /\ L < f.start + f.len))
  have hov_split : ov.length <= cross.length + startsIn S L R := by
    unfold startsIn startsInList
    apply list_filter_length_le_add
    intro f _hf hcond
    have hlt := of_decide_eq_true hcond
    have hm1 : f.start <= max f.start L := Nat.le_max_left ..; have hm2 : L <= max f.start L := Nat.le_max_right ..
    have hm3 : min (f.start + f.len) R <= f.start + f.len := Nat.min_le_left ..
    have hm4 : min (f.start + f.len) R <= R := Nat.min_le_right ..
    by_cases hfl : f.start < L
    . exact Or.inl (decide_eq_true (And.intro hfl (by omega)))
    . exact Or.inr (decide_eq_true (And.intro (by omega) (by omega)))
  have hcross_le : cross.length <= 1 := by
    have hpw := List.Pairwise.filter (fun f => decide (f.start < L /\ L < f.start + f.len))
      (isLZ77ParseFrom_starts_pairwise_lt (lz77Parse_spec S))
    match hcl : cross with
    | [] => exact Nat.zero_le 1
    | [_] => exact Nat.le_refl 1
    | f1 :: f2 :: rest =>
      have hpw' : (f1 :: f2 :: rest).Pairwise (fun a b => a.start < b.start) := by rw [<- hcl]; exact hpw
      have hlt : f1.start < f2.start := (List.pairwise_cons.mp hpw').1 f2 (List.mem_cons_self ..)
      have hm1 : Membership.mem cross f1 := by rw [hcl]; exact List.mem_cons_self ..
      have hm2 : Membership.mem cross f2 := by rw [hcl]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hc1 := of_decide_eq_true (List.mem_filter.mp hm1).2
      have hc2 := of_decide_eq_true (List.mem_filter.mp hm2).2
      have heq := isLZ77ParseFrom_disjoint (lz77Parse_spec S)
        (List.mem_filter.mp hm1).1 (List.mem_filter.mp hm2).1
        (And.intro (by omega) hc1.2) (And.intro (by omega) hc2.2)
      rw [heq] at hlt; omega
  dsimp only [L, R] at hov_split
  exact Nat.le_trans hcov (Nat.le_trans hsum_le (by rw [hivs_len]; omega))
/-- Inductive prefix accumulation combining Cases 1, 2, and 3 over the first `t` samples. -/
private theorem theorem1_prefix_ind {alpha : Type} [DecidableEq alpha]
    (S : List alpha) (m d : Nat) (hd : 0 < d) (hmd : 2 * d <= m) (hm : m <= S.length) :
    forall t, 1 <= t -> t <= numSamples S.length m d ->
      startsIn (scs S m d) 0 (t * m) <= startsIn S 0 (m + (t - 1) * d) + 2 * (t - 1) := by
  intro t; induction t with
  | zero => intro h; omega
  | succ t' ih =>
    intro _ht1 htle
    by_cases ht0 : t' = 0
    . subst ht0; simp only [Nat.zero_add, Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.mul_zero]
      rw [case1_first_sample_starts S m d hd hm]; exact Nat.le_refl _
    . have hih := ih (by omega) (by omega)
      have hc2 := case2_sample_prefix_starts S m d t' hd hmd hm (by omega) (by omega)
      have hc3 := case3_sample_suffix_starts S m d t' hd hmd hm (by omega) (by omega)
      have htm_exp := succ_mul_eq t' m
      have hsplit1 := startsIn_add (scs S m d) 0 (t' * m) ((t' + 1) * m) (Nat.zero_le _) (by omega)
      have hsplit2 := startsIn_add (scs S m d) (t' * m) (t' * m + (m - d)) ((t' + 1) * m) (by omega) (by omega)
      have hle_d : (t' - 1) * d <= t' * d := Nat.mul_le_mul_right d (by omega)
      have hsplitS := startsIn_add S 0 (m + (t' - 1) * d) (m + t' * d) (Nat.zero_le _) (by omega)
      have hsub : t' + 1 - 1 = t' := (by omega); rw [hsub]; omega
/-- Theorem 1 for aligned strings whose length satisfies `S.length = m + ((S.length - m) / d) * d`. -/
theorem theorem1_upper_bound_aligned {alpha : Type} [DecidableEq alpha]
    (S : List alpha) (m d : Nat) (hd : 0 < d) (hmd : 2 * d <= m) (hm : m <= S.length)
    (haligned : S.length = m + ((S.length - m) / d) * d) :
    lz77Size (scs S m d) <= lz77Size S + 2 * ((S.length - m) / d) := by
  have hmain := theorem1_prefix_ind S m d hd hmd hm (numSamples S.length m d)
    (numSamples_ge_one S.length m d) (Nat.le_refl _)
  rw [<- scs_length S m d hd hm, startsIn_full, numSamples_sub_one, <- haligned, startsIn_full] at hmain
  exact hmain

/-- Theorem 1 (Bille et al., CPM 2024): for every string `S` of length `n >= m >= 2 * d > 0`,
`|LZ77(SCS(S, m, d))| <= |LZ77(S)| + 2 * ((n - m) / d)`. Reduces arbitrary unaligned `n`
to the aligned prefix via `scs_take_aligned` and `lz77Size_take_le`. -/
theorem theorem1_upper_bound {alpha : Type} [DecidableEq alpha]
    (S : List alpha) (m d : Nat) (hd : 0 < d) (hmd : 2 * d <= m) (hm : m <= S.length) :
    lz77Size (scs S m d) <= lz77Size S + 2 * ((S.length - m) / d) := by
  let q := (S.length - m) / d; let N := m + q * d
  have hNle : N <= S.length := by have hdiv : q * d <= S.length - m := Nat.div_mul_le_self (S.length - m) d; omega
  have hlenT : (S.take N).length = N := by rw [List.length_take]; omega
  have hqT : ((S.take N).length - m) / d = q := by
    rw [hlenT]; have hsub : N - m = q * d := (by omega); rw [hsub, Nat.mul_div_cancel q hd]
  have hal : (S.take N).length = m + (((S.take N).length - m) / d) * d := by rw [hqT, hlenT]
  have hboundT := theorem1_upper_bound_aligned (S.take N) m d hd hmd (by omega) hal
  rw [hqT, scs_take_aligned S m d hd hm] at hboundT
  have hmono := lz77Size_take_le S N; omega

/-- Unfloored integer form of Theorem 1:
`d * |LZ77(SCS(S, m, d))| <= d * |LZ77(S)| + 2 * (S.length - m)`. -/
theorem theorem1_upper_bound_unfloored {alpha : Type} [DecidableEq alpha]
    (S : List alpha) (m d : Nat) (hd : 0 < d) (hmd : 2 * d <= m) (hm : m <= S.length) :
    d * lz77Size (scs S m d) <= d * lz77Size S + 2 * (S.length - m) := by
  have h2 := Nat.mul_le_mul_left d (theorem1_upper_bound S m d hd hmd hm)
  have hdiv := Nat.mul_div_le (S.length - m) d
  rw [Nat.mul_add] at h2
  have hcomm : d * (2 * ((S.length - m) / d)) = 2 * (d * ((S.length - m) / d)) := by
    rw [<- Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
  rw [hcomm] at h2; omega

/-! ## Section 2: Tight Lower Bound for `d >= 3` (Theorem 2) -/

/-- Generic two-phrase LZ77 parse step for a maximal fresh-letter run `S[s .. e)` of length `>= 2`
whose letter `c` does not occur before `s` and whose successor (if any) does not occur before `e`. -/
theorem isLZ77ParseFrom_fresh_run {alpha : Type} [DecidableEq alpha]
    (S : List alpha) (c : alpha) (s e : Nat) (rest : List Phrase)
    (hlen : s + 2 <= e) (he : e <= S.length)
    (hfresh : forall y (hy : y < s), S[y]'(by omega) != c)
    (hconst : forall y (_hy1 : s <= y) (hy2 : y < e), S[y]'(by omega) = c)
    (hend : forall (hlt : e < S.length) y (hy : y < e), S[y]'(by omega) != S[e]'hlt)
    (hrest : IsLZ77ParseFrom S e rest) :
    IsLZ77ParseFrom S s ({ start := s, len := 1 } :: { start := s + 1, len := e - s - 1 } :: rest) := by
  have hg1 : IsGreedyPhrase S s 1 := by
    apply isGreedyPhrase_of_succ_not (Nat.le_refl 1) (by omega) (Or.inl rfl)
    intro hocc
    match hasPrevOcc_prefix hocc (Nat.le_succ 1) with
    | Exists.intro prev (And.intro hlt hsub) =>
      have heq := (slice_eq_iff S S prev s 1 hsub.1 hsub.2.1).mp hsub.2.2 0 (by omega)
      simp only [Nat.add_zero] at heq; rw [hconst s (Nat.le_refl s) (by omega)] at heq
      have hne := hfresh prev hlt; simp [heq] at hne
  have hg2 : IsGreedyPhrase S (s + 1) (e - s - 1) := by
    apply isGreedyPhrase_of_succ_not (by omega) (by omega)
    . apply Or.inr
      refine Exists.intro s (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))
      rw [slice_eq_iff S S s (s + 1) (e - s - 1) (by omega) (by omega)]
      intro u hu; rw [hconst (s + u) (by omega) (by omega), hconst (s + 1 + u) (by omega) (by omega)]
    . intro hocc
      have hlen_occ := hasPrevOcc_le_length hocc
      match hocc with
      | Exists.intro prev (And.intro hlt hsub) =>
        have heq := (slice_eq_iff S S prev (s + 1) (e - s - 1 + 1) hsub.1 hsub.2.1).mp
          hsub.2.2 (e - s - 1) (by omega)
        have hidx : s + 1 + (e - s - 1) = e := by omega
        simp only [hidx] at heq
        have hne := hend (by omega) (prev + (e - s - 1)) (by omega); simp [heq] at hne
  apply IsLZ77ParseFrom.step s 1 _ (by omega) hg1
  apply IsLZ77ParseFrom.step (s + 1) (e - s - 1) rest (by omega) hg2
  have he_eq : s + 1 + (e - s - 1) = e := by omega
  rw [he_eq]; exact hrest

/-- Character function of the Theorem 2 witness string of length `n` with `k = numSamples n m d`
samples: `0^(m - d + 1) 1^d ... (k - 1)^d k^(d - 1 + (n - m) % d)`. -/
def thm2Char (d m k x : Nat) : Nat :=
  if x <= m - d then 0 else min (1 + (x - (m - d + 1)) / d) k
/-- Theorem 2 witness string `S` of length `n` over `Nat`. -/
def thm2Word (d m n : Nat) : List Nat := (List.range n).map (thm2Char d m (numSamples n m d))
/-- Length of `thm2Word d m n` is `n`. -/
theorem thm2Word_length (d m n : Nat) : (thm2Word d m n).length = n := by simp [thm2Word]
/-- Element access into `thm2Word d m n`. -/
theorem thm2Word_getElem (d m n x : Nat) (hx : x < (thm2Word d m n).length) :
    (thm2Word d m n)[x]'hx = thm2Char d m (numSamples n m d) x := by simp [thm2Word]
/-- Character values of `thm2Char` on the initial zero run `x <= m - d`. -/
theorem thm2Char_zero (d m k x : Nat) (hx : x <= m - d) : thm2Char d m k x = 0 := by
  unfold thm2Char; simp [hx]
/-- Character values of `thm2Char` on interior run `c` (`1 <= c < k`). -/
theorem thm2Char_run (d m k c x : Nat) (hd : 0 < d) (hc1 : 1 <= c) (hck : c < k)
    (hlo : m - d + 1 + (c - 1) * d <= x) (hhi : x < m - d + 1 + c * d) : thm2Char d m k x = c := by
  unfold thm2Char; have hgt : Not (x <= m - d) := (by omega); simp only [hgt, ite_false]
  have hcd_eq := mul_sub_one_add c d hc1
  have hdiff : x - (m - d + 1) = (x - (m - d + 1 + (c - 1) * d)) + (c - 1) * d := by omega
  rw [hdiff, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), Nat.zero_add]; omega
/-- Character values of `thm2Char` on the final run `k` (`x >= m - d + 1 + (k - 1) * d`). -/
theorem thm2Char_last (d m k x : Nat) (hd : 0 < d) (hk : 1 <= k)
    (hlo : m - d + 1 + (k - 1) * d <= x) : thm2Char d m k x = k := by
  unfold thm2Char; have hgt : Not (x <= m - d) := (by omega); simp only [hgt, ite_false]
  have h1 := Nat.div_le_div_right (c := d) (by omega : (k - 1) * d <= x - (m - d + 1))
  rw [Nat.mul_div_cancel (k - 1) hd] at h1; omega
/-- Unified character value for `thm2Char` on run `c` (`1 <= c <= k`) when `x < m - d + 1 + c * d`. -/
private theorem thm2Char_run_or_last (d m k c x : Nat) (hd : 0 < d) (hc1 : 1 <= c) (hck : c <= k)
    (hlo : m - d + 1 + (c - 1) * d <= x) (hhi : x < m - d + 1 + c * d) : thm2Char d m k x = c := by
  by_cases hlt : c < k
  . exact thm2Char_run d m k c x hd hc1 hlt hlo hhi
  . have heq : c = k := by omega
    rw [heq] at hlo |-; exact thm2Char_last d m k x hd (by omega) hlo
/-- Strict upper bound on `thm2Char` before run `c` (`1 <= c <= k`). -/
theorem thm2Char_lt_before (d m k c x : Nat) (_hd : 0 < d) (hc1 : 1 <= c)
    (hx : x < m - d + 1 + (c - 1) * d) : thm2Char d m k x < c := by
  unfold thm2Char
  by_cases hle : x <= m - d
  . simp only [hle, ite_true]; omega
  . simp only [hle, ite_false]
    have hdiv_lt : (x - (m - d + 1)) / d < c - 1 := by
      by_cases hge : c - 1 <= (x - (m - d + 1)) / d
      . have := Nat.mul_le_mul_right d hge; have := Nat.div_mul_le_self (x - (m - d + 1)) d; omega
      . omega
    omega
/-- Explicit LZ77 phrase list for runs `k + 1 - r .. k` of `thm2Word d m n`. -/
private def thm2TailPhrases (d m n k : Nat) : Nat -> List Phrase
  | 0 => []
  | r + 1 =>
    let c := k + 1 - (r + 1); let s := m - d + 1 + (c - 1) * d
    let e := if r = 0 then n else m - d + 1 + c * d
    { start := s, len := 1 } :: { start := s + 1, len := e - s - 1 } :: thm2TailPhrases d m n k r
/-- Length of `thm2TailPhrases` is `2 * r`. -/
private theorem thm2TailPhrases_length (d m n k r : Nat) :
    (thm2TailPhrases d m n k r).length = 2 * r := by
  induction r with
  | zero => rfl
  | succ r' ih => unfold thm2TailPhrases; dsimp only; rw [List.length_cons, List.length_cons, ih]; omega
/-- `thm2TailPhrases` is a valid greedy LZ77 parse of runs `k + 1 - r .. k` of `thm2Word d m n`. -/
private theorem thm2TailPhrases_parse (d m n : Nat) (hd : 3 <= d) (hmd : 2 * d <= m) (hmn : m <= n) :
    forall r, 1 <= r -> r <= numSamples n m d ->
      IsLZ77ParseFrom (thm2Word d m n) (m - d + 1 + (numSamples n m d - r) * d)
        (thm2TailPhrases d m n (numSamples n m d) r) := by
  have hk1 := numSamples_ge_one n m d; have hkm_le := numSamples_span_le n m d hmn
  intro r
  induction r with
  | zero => intro h; omega
  | succ r' ih =>
    intro _hr1 hrk
    unfold thm2TailPhrases; dsimp only
    let c := numSamples n m d + 1 - (r' + 1)
    have hc1 : 1 <= c := by omega
    have hsub_eq : c - 1 = numSamples n m d - (r' + 1) := by omega
    rw [<- hsub_eq]
    by_cases hr0 : r' = 0
    . subst hr0; simp only [ite_true]
      have hceqk : c = numSamples n m d := by omega
      have hlen_w := thm2Word_length d m n
      apply isLZ77ParseFrom_fresh_run (thm2Word d m n) (numSamples n m d)
        (m - d + 1 + (c - 1) * d) n [] (by rw [hceqk]; omega) (by rw [hlen_w]; exact Nat.le_refl n)
      . intro y hy; rw [thm2Word_getElem]
        have := thm2Char_lt_before d m (numSamples n m d) (numSamples n m d) y (by omega) hk1
          (by rw [<- hceqk]; exact hy)
        simp; omega
      . intro y hy1 _hy2; rw [thm2Word_getElem]
        exact thm2Char_last d m (numSamples n m d) y (by omega) hk1 (by rw [<- hceqk]; exact hy1)
      . intro hlt; rw [hlen_w] at hlt; omega
      . have hdone : IsLZ77ParseFrom (thm2Word d m n) (thm2Word d m n).length [] := IsLZ77ParseFrom.done
        rw [hlen_w] at hdone; exact hdone
    . simp only [hr0, ite_false]
      have hcd_eq := mul_sub_one_add c d hc1
      have hcm : m - d + 1 + c * d <= n := by
        have : c * d <= (numSamples n m d - 1) * d := Nat.mul_le_mul_right d (by omega); omega
      have hceqr : numSamples n m d - r' = c := by omega
      have hnext := ih (by omega) (by omega); rw [hceqr] at hnext
      apply isLZ77ParseFrom_fresh_run (thm2Word d m n) c
        (m - d + 1 + (c - 1) * d) (m - d + 1 + c * d)
        (thm2TailPhrases d m n (numSamples n m d) r') (by omega) (by rw [thm2Word_length]; exact hcm)
      . intro y hy; rw [thm2Word_getElem]
        have := thm2Char_lt_before d m (numSamples n m d) c y (by omega) hc1 hy; simp; omega
      . intro y hy1 hy2; rw [thm2Word_getElem]
        exact thm2Char_run d m (numSamples n m d) c y (by omega) hc1 (by omega) hy1 hy2
      . intro hlt y hy
        rw [thm2Word_getElem, thm2Word_getElem]
        have := thm2Char_lt_before d m (numSamples n m d) (c + 1) y (by omega) (by omega) (by simpa using hy)
        have hval := thm2Char_run_or_last d m (numSamples n m d) (c + 1) (m - d + 1 + c * d)
          (by omega) (by omega) (by omega) (by simp) (by have := succ_mul_eq c d; omega)
        rw [hval]; simp; omega
      . exact hnext
/-- Exact LZ77 parse size of `thm2Word d m n`: `lz77Size (thm2Word d m n) = 2 * numSamples n m d + 2`. -/
theorem thm2Word_lz77Size (d m n : Nat) (hd : 3 <= d) (hmd : 2 * d <= m) (hmn : m <= n) :
    lz77Size (thm2Word d m n) = 2 * numSamples n m d + 2 := by
  have hk1 := numSamples_ge_one n m d
  have htail := thm2TailPhrases_parse d m n hd hmd hmn (numSamples n m d) hk1 (Nat.le_refl _)
  simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at htail
  have hfull : IsLZ77Parse (thm2Word d m n)
      ({ start := 0, len := 1 } :: { start := 1, len := m - d } ::
        thm2TailPhrases d m n (numSamples n m d) (numSamples n m d)) := by
    have hrun := isLZ77ParseFrom_fresh_run (thm2Word d m n) 0 0 (m - d + 1)
      (thm2TailPhrases d m n (numSamples n m d) (numSamples n m d)) (by omega)
      (by rw [thm2Word_length]; omega)
      (by intro y hy; omega)
      (by intro y _ hy2; rw [thm2Word_getElem]; exact thm2Char_zero d m _ y (by omega))
      (by
        intro hlt y hy; rw [thm2Word_getElem, thm2Word_getElem, thm2Char_zero d m _ y (by omega)]
        have hval := thm2Char_run_or_last d m (numSamples n m d) 1 (m - d + 1)
          (by omega) (Nat.le_refl 1) hk1 (by simp) (by omega)
        rw [hval]; decide)
      htail
    have hsub : m - d + 1 - 0 - 1 = m - d := by omega
    rw [hsub] at hrun; exact hrun
  rw [isLZ77Parse_size hfull, List.length_cons, List.length_cons, thm2TailPhrases_length]
/-- Helper: element value in `scs (thm2Word d m n) m d` at sample `j`, offset `r`. -/
private theorem thm2Scs_getElem (d m n j r : Nat)
    (hd : 0 < d) (hm : m <= n) (hj : j < numSamples n m d) (hr : r < m)
    (hidx : j * m + r < (scs (thm2Word d m n) m d).length) :
    (scs (thm2Word d m n) m d)[j * m + r]'hidx = thm2Char d m (numSamples n m d) (j * d + r) := by
  have hlen := thm2Word_length d m n
  rw [scs_getElem (thm2Word d m n) m d j r hd (by rw [hlen]; exact hm) (by rw [hlen]; exact hj) hr hidx,
    thm2Word_getElem]
/-- Helper: every position `t < j * m + (m - d + 1)` in `scs (thm2Word d m n) m d` has letter `<= j`. -/
private theorem thm2Scs_lt_before (d m n j t : Nat)
    (hd : 0 < d) (hmd : 2 * d <= m) (hm : m <= n)
    (hj : j < numSamples n m d) (ht : t < j * m + (m - d + 1))
    (hidx : t < (scs (thm2Word d m n) m d).length) :
    (scs (thm2Word d m n) m d)[t]'hidx < j + 1 := by
  let q := t / m; let r := t % m
  have hr : r < m := Nat.mod_lt t (by omega)
  have hteq : q * m + r = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t m
  have hqle : q <= j := by
    by_cases hgt : j + 1 <= q
    . have := Nat.mul_le_mul_right m hgt; have := succ_mul_eq j m; omega
    . omega
  have hget := thm2Scs_getElem d m n q r hd hm (by omega) hr (by rw [hteq]; exact hidx)
  have hget' : (scs (thm2Word d m n) m d)[t]'hidx = thm2Char d m (numSamples n m d) (q * d + r) := by
    simpa [hteq] using hget
  rw [hget']
  apply thm2Char_lt_before d m (numSamples n m d) (j + 1) (q * d + r) hd (by omega)
  have hsub : j + 1 - 1 = j := by omega
  rw [hsub]
  by_cases hqj : q < j
  . have hj1 : 1 <= j := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le q) hqj)
    have hmul : q * d <= (j - 1) * d := Nat.mul_le_mul_right d (by omega)
    have hjd := mul_sub_one_add j d hj1; omega
  . have hqeq : q = j := (by omega); rw [hqeq] at hteq |-; omega
/-- Helper: for every sample `j >= 1`, the first letter of sample `j` is strictly less than `j`. -/
private theorem thm2Scs_sample_head_lt (d m n j : Nat)
    (hd : 0 < d) (hmd : 2 * d <= m) (hm : m <= n)
    (hj1 : 1 <= j) (hj : j < numSamples n m d)
    (hidx : j * m < (scs (thm2Word d m n) m d).length) :
    (scs (thm2Word d m n) m d)[j * m]'hidx < j := by
  have hget := thm2Scs_getElem d m n j 0 hd hm hj (by omega) (by simpa using hidx)
  have hget' : (scs (thm2Word d m n) m d)[j * m]'hidx = thm2Char d m (numSamples n m d) (j * d) := by
    simpa using hget
  rw [hget']; apply thm2Char_lt_before d m (numSamples n m d) j (j * d) hd hj1
  have := mul_sub_one_add j d hj1; omega
/-- Helper: for `1 <= j < k`, any position `t < j * m + (m - 2 * d + 1)` with letter `j` must
lie in `[(j - 1) * m + (m - d + 1), j * m)`. -/
private theorem thm2Scs_eq_j_before_run (d m n j t : Nat)
    (hd : 0 < d) (hmd : 2 * d <= m) (hm : m <= n)
    (hj1 : 1 <= j) (hj : j < numSamples n m d) (ht : t < j * m + (m - 2 * d + 1))
    (hidx : t < (scs (thm2Word d m n) m d).length)
    (heq : (scs (thm2Word d m n) m d)[t]'hidx = j) :
    (j - 1) * m + (m - d + 1) <= t /\ t < j * m := by
  let q := t / m; let r := t % m
  have hr : r < m := Nat.mod_lt t (by omega)
  have hteq : q * m + r = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t m
  have hqle : q <= j := by
    by_cases hgt : j + 1 <= q
    . have := Nat.mul_le_mul_right m hgt; have := succ_mul_eq j m; omega
    . omega
  have hget := thm2Scs_getElem d m n q r hd hm (by omega) hr (by rw [hteq]; exact hidx)
  have hval : thm2Char d m (numSamples n m d) (q * d + r) = j := by
    have h1 : (scs (thm2Word d m n) m d)[t]'hidx = thm2Char d m (numSamples n m d) (q * d + r) := by
      simpa [hteq] using hget
    rw [<- h1, heq]
  have hge_pos : m - d + 1 + (j - 1) * d <= q * d + r := by
    by_cases hlt : q * d + r < m - d + 1 + (j - 1) * d
    . have := thm2Char_lt_before d m (numSamples n m d) j (q * d + r) hd hj1 hlt; omega
    . omega
  have hjd := mul_sub_one_add j d hj1
  by_cases hqj : q = j
  . rw [hqj] at hteq hge_pos; omega
  . by_cases hqjm1 : q = j - 1
    . rw [hqjm1] at hteq hge_pos; have := mul_sub_one_add j m hj1; omega
    . have : (q + 1) * d <= (j - 1) * d := Nat.mul_le_mul_right d (by omega)
      have := succ_mul_eq q d; omega
/-- Explicit 4-phrase-per-sample LZ77 phrase list for the last `r` samples of `scs (thm2Word d m n) m d`. -/
private def thm2ScsPhrases (d m k : Nat) : Nat -> List Phrase
  | 0 => []
  | r + 1 =>
    let j := k - (r + 1)
    if j = 0 then
      { start := 0, len := 1 } :: { start := 1, len := m - d } ::
      { start := m - d + 1, len := 1 } :: { start := m - d + 2, len := d - 2 } ::
      thm2ScsPhrases d m k r
    else
      { start := j * m, len := m - d } :: { start := j * m + (m - d), len := 1 } ::
      { start := j * m + (m - d + 1), len := 1 } :: { start := j * m + (m - d + 2), len := d - 2 } ::
      thm2ScsPhrases d m k r
/-- Length of `thm2ScsPhrases` is `4 * r`. -/
private theorem thm2ScsPhrases_length (d m k r : Nat) :
    (thm2ScsPhrases d m k r).length = 4 * r := by
  induction r with
  | zero => rfl
  | succ r' ih => unfold thm2ScsPhrases; dsimp only; split <;> simp only [List.length_cons] <;> omega
/-- Helper: phrases 3 and 4 of sample `j` (`(j * m + m - d + 1, 1)` and `(j * m + m - d + 2, d - 2)`). -/
private theorem thm2Scs_tail_two_phrases (d m n j : Nat) (rest : List Phrase)
    (hd : 3 <= d) (hmd : 2 * d <= m) (hm : m <= n) (hj : j < numSamples n m d)
    (hrest : IsLZ77ParseFrom (scs (thm2Word d m n) m d) ((j + 1) * m) rest) :
    IsLZ77ParseFrom (scs (thm2Word d m n) m d) (j * m + (m - d + 1))
      ({ start := j * m + (m - d + 1), len := 1 } ::
       { start := j * m + (m - d + 2), len := d - 2 } :: rest) := by
  have hlenS := thm2Word_length d m n
  have hlenS' : (scs (thm2Word d m n) m d).length = numSamples n m d * m := by
    rw [scs_length (thm2Word d m n) m d (by omega) (by rw [hlenS]; exact hm), hlenS]
  have hjm_exp := succ_mul_eq j m
  have hjm_bound : (j + 1) * m <= (scs (thm2Word d m n) m d).length := by
    rw [hlenS']; exact Nat.mul_le_mul_right m (by omega)
  have hval_j1 : forall r (_hr1 : m - d + 1 <= r) (hr2 : r < m),
      (scs (thm2Word d m n) m d)[j * m + r]'(by omega) = j + 1 := by
    intro r hr1 hr2
    rw [thm2Scs_getElem d m n j r (by omega) hm hj hr2 (by omega)]
    exact thm2Char_run_or_last d m (numSamples n m d) (j + 1) (j * d + r)
      (by omega) (by omega) (by omega) (by simp; omega) (by have := succ_mul_eq j d; omega)
  have hg3 : IsGreedyPhrase (scs (thm2Word d m n) m d) (j * m + (m - d + 1)) 1 := by
    apply isGreedyPhrase_of_succ_not (Nat.le_refl 1) (by omega) (Or.inl rfl)
    intro hocc
    match hasPrevOcc_prefix hocc (Nat.le_succ 1) with
    | Exists.intro prev (And.intro hlt hsub) =>
      have heq := (slice_eq_iff _ _ prev (j * m + (m - d + 1)) 1 hsub.1 hsub.2.1).mp hsub.2.2 0 (by omega)
      simp only [Nat.add_zero] at heq; rw [hval_j1 (m - d + 1) (Nat.le_refl _) (by omega)] at heq
      have := thm2Scs_lt_before d m n j prev (by omega) hmd hm hj hlt (by omega); omega
  have hg4 : IsGreedyPhrase (scs (thm2Word d m n) m d) (j * m + (m - d + 2)) (d - 2) := by
    apply isGreedyPhrase_of_succ_not (by omega) (by omega)
    . apply Or.inr
      refine Exists.intro (j * m + (m - d + 1)) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))
      rw [slice_eq_iff _ _ (j * m + (m - d + 1)) (j * m + (m - d + 2)) (d - 2) (by omega) (by omega)]
      intro u hu
      have h1 : j * m + (m - d + 1) + u = j * m + (m - d + 1 + u) := by omega
      have h2 : j * m + (m - d + 2) + u = j * m + (m - d + 2 + u) := by omega
      simp only [h1, h2]
      rw [hval_j1 (m - d + 1 + u) (by omega) (by omega), hval_j1 (m - d + 2 + u) (by omega) (by omega)]
    . intro hocc
      have hlen_occ := hasPrevOcc_le_length hocc
      have hj1_lt_k : j + 1 < numSamples n m d := by
        by_cases hge : numSamples n m d <= j + 1
        . have := Nat.mul_le_mul_right m hge; omega
        . omega
      match hocc with
      | Exists.intro prev (And.intro hlt hsub) =>
        have heq0 := (slice_eq_iff _ _ prev (j * m + (m - d + 2)) (d - 2 + 1) hsub.1 hsub.2.1).mp hsub.2.2 0 (by omega)
        simp only [Nat.add_zero] at heq0; rw [hval_j1 (m - d + 2) (by omega) (by omega)] at heq0
        have hprev_ge : j * m + (m - d + 1) <= prev := by
          by_cases hplt : prev < j * m + (m - d + 1)
          . have := thm2Scs_lt_before d m n j prev (by omega) hmd hm hj hplt (by omega); omega
          . omega
        have heq1 := (slice_eq_iff _ _ prev (j * m + (m - d + 2)) (d - 2 + 1) hsub.1 hsub.2.1).mp
          hsub.2.2 (d - 2) (by omega)
        have hidx1 : prev + (d - 2) = j * m + (m - 1) := by omega
        have hidx2 : j * m + (m - d + 2) + (d - 2) = (j + 1) * m := by omega
        simp only [hidx1, hidx2] at heq1; rw [hval_j1 (m - 1) (by omega) (by omega)] at heq1
        have := thm2Scs_sample_head_lt d m n (j + 1) (by omega) hmd hm (by omega) hj1_lt_k (by omega); omega
  apply IsLZ77ParseFrom.step (j * m + (m - d + 1)) 1 _ (by omega) hg3
  have ha1 : j * m + (m - d + 1) + 1 = j * m + (m - d + 2) := by omega
  rw [ha1]; apply IsLZ77ParseFrom.step (j * m + (m - d + 2)) (d - 2) rest (by omega) hg4
  have ha2 : j * m + (m - d + 2) + (d - 2) = (j + 1) * m := by omega
  rw [ha2]; exact hrest
/-- Inductive proof that `thm2ScsPhrases` is the exact greedy LZ77 parse of `scs (thm2Word d m n) m d`. -/
private theorem thm2ScsPhrases_parse (d m n : Nat) (hd : 3 <= d) (hmd : 2 * d <= m) (hm : m <= n) :
    forall r, r <= numSamples n m d ->
      IsLZ77ParseFrom (scs (thm2Word d m n) m d) ((numSamples n m d - r) * m)
        (thm2ScsPhrases d m (numSamples n m d) r) := by
  have hlenS := thm2Word_length d m n
  have hlenS' : (scs (thm2Word d m n) m d).length = numSamples n m d * m := by
    rw [scs_length (thm2Word d m n) m d (by omega) (by rw [hlenS]; exact hm), hlenS]
  intro r
  induction r with
  | zero => intro _; simp only [Nat.sub_zero, thm2ScsPhrases]; rw [<- hlenS']; exact IsLZ77ParseFrom.done
  | succ r' ih =>
    intro hrk
    let j := numSamples n m d - (r' + 1)
    have hj_lt : j < numSamples n m d := by omega
    have hj1_eq : j + 1 = numSamples n m d - r' := by omega
    have hrest : IsLZ77ParseFrom (scs (thm2Word d m n) m d) ((j + 1) * m)
        (thm2ScsPhrases d m (numSamples n m d) r') := by rw [hj1_eq]; exact ih (by omega)
    have htail2 := thm2Scs_tail_two_phrases d m n j (thm2ScsPhrases d m (numSamples n m d) r') hd hmd hm hj_lt hrest
    have hjm_exp := succ_mul_eq j m
    have hjm_bound : (j + 1) * m <= (scs (thm2Word d m n) m d).length := by
      rw [hlenS']; exact Nat.mul_le_mul_right m (by omega)
    unfold thm2ScsPhrases; dsimp only
    change IsLZ77ParseFrom (scs (thm2Word d m n) m d) (j * m)
      (if j = 0 then
        { start := 0, len := 1 } :: { start := 1, len := m - d } ::
        { start := m - d + 1, len := 1 } :: { start := m - d + 2, len := d - 2 } ::
        thm2ScsPhrases d m (numSamples n m d) r'
      else
        { start := j * m, len := m - d } :: { start := j * m + (m - d), len := 1 } ::
        { start := j * m + (m - d + 1), len := 1 } :: { start := j * m + (m - d + 2), len := d - 2 } ::
        thm2ScsPhrases d m (numSamples n m d) r')
    by_cases hj0 : j = 0
    . simp only [hj0, ite_true, Nat.zero_mul]
      rw [hj0] at htail2 hjm_bound hjm_exp
      simp only [Nat.zero_mul, Nat.zero_add] at htail2 hjm_bound hjm_exp
      have h0_zero : forall r (hr : r <= m - d), (scs (thm2Word d m n) m d)[r]'(by omega) = 0 := by
        intro r hr
        have hget := thm2Scs_getElem d m n 0 r (by omega) hm (by omega) (by omega) (by omega)
        simp only [Nat.zero_mul, Nat.zero_add] at hget; rw [hget]; exact thm2Char_zero d m _ r hr
      have h0_one : (scs (thm2Word d m n) m d)[m - d + 1]'(by omega) = 1 := by
        have hget := thm2Scs_getElem d m n 0 (m - d + 1) (by omega) hm (by omega) (by omega) (by omega)
        simp only [Nat.zero_mul, Nat.zero_add] at hget; rw [hget]
        exact thm2Char_run_or_last d m (numSamples n m d) 1 (m - d + 1)
          (by omega) (Nat.le_refl 1) (numSamples_ge_one n m d) (by simp) (by omega)
      have hg1 : IsGreedyPhrase (scs (thm2Word d m n) m d) 0 1 := by
        apply isGreedyPhrase_of_succ_not (Nat.le_refl 1) (by omega) (Or.inl rfl)
        intro hocc; match hocc with | Exists.intro prev (And.intro hlt _) => omega
      have hg2 : IsGreedyPhrase (scs (thm2Word d m n) m d) 1 (m - d) := by
        apply isGreedyPhrase_of_succ_not (by omega) (by omega)
        . apply Or.inr
          refine Exists.intro 0 (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))
          rw [slice_eq_iff _ _ 0 1 (m - d) (by omega) (by omega)]
          intro u hu; simp only [Nat.zero_add]; rw [h0_zero u (by omega), h0_zero (1 + u) (by omega)]
        . intro hocc
          match hocc with
          | Exists.intro prev (And.intro hlt hsub) =>
            have hpeq : prev = 0 := by omega
            have heq := (slice_eq_iff _ _ prev 1 (m - d + 1) hsub.1 hsub.2.1).mp hsub.2.2 (m - d) (by omega)
            simp only [hpeq, Nat.zero_add] at heq
            have hidx : 1 + (m - d) = m - d + 1 := by omega
            simp only [hidx] at heq; rw [h0_zero (m - d) (Nat.le_refl _), h0_one] at heq; omega
      apply IsLZ77ParseFrom.step 0 1 _ (by omega) hg1
      rw [Nat.zero_add]; apply IsLZ77ParseFrom.step 1 (m - d) _ (by omega) hg2
      have hadd : 1 + (m - d) = m - d + 1 := by omega
      rw [hadd]; exact htail2
    . simp only [hj0, ite_false]
      have hj1 : 1 <= j := by omega
      have hprev_eq := mul_sub_one_add j m hj1; have hjd_eq := mul_sub_one_add j d hj1
      have hrun_j : forall r (_hr1 : m - 2 * d + 1 <= r) (_hr2 : r <= m - d),
          (scs (thm2Word d m n) m d)[j * m + r]'(by omega) = j := by
        intro r hr1 hr2
        rw [thm2Scs_getElem d m n j r (by omega) hm hj_lt (by omega) (by omega)]
        exact thm2Char_run d m (numSamples n m d) j (j * d + r) (by omega) hj1 hj_lt (by omega) (by omega)
      have hval_j1 : (scs (thm2Word d m n) m d)[j * m + (m - d + 1)]'(by omega) = j + 1 := by
        rw [thm2Scs_getElem d m n j (m - d + 1) (by omega) hm hj_lt (by omega) (by omega)]
        exact thm2Char_run_or_last d m (numSamples n m d) (j + 1) (j * d + (m - d + 1))
          (by omega) (by omega) (by omega) (by simp; omega) (by have := succ_mul_eq j d; omega)
      have hg1 : IsGreedyPhrase (scs (thm2Word d m n) m d) (j * m) (m - d) := by
        apply isGreedyPhrase_of_succ_not (by omega) (by omega)
        . apply Or.inr
          refine Exists.intro ((j - 1) * m + d) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))
          have h1 := scs_slice_eq (thm2Word d m n) m d (j - 1) d (m - d)
            (by omega) (by rw [hlenS]; exact hm) (by rw [hlenS]; omega) (by omega)
          have h2 := scs_slice_eq (thm2Word d m n) m d j 0 (m - d)
            (by omega) (by rw [hlenS]; exact hm) (by rw [hlenS]; exact hj_lt) (by omega)
          simp only [Nat.add_zero] at h2; rw [h1, h2, hjd_eq]
        . intro hocc
          match hocc with
          | Exists.intro prev (And.intro hlt hsub) =>
            let p0 := prev + (m - 2 * d + 1)
            have heq0 := (slice_eq_iff _ _ prev (j * m) (m - d + 1) hsub.1 hsub.2.1).mp
              hsub.2.2 (m - 2 * d + 1) (by omega)
            rw [hrun_j (m - 2 * d + 1) (Nat.le_refl _) (by omega)] at heq0
            have hp0_rng := thm2Scs_eq_j_before_run d m n j p0 (by omega) hmd hm hj1 hj_lt
              (by omega) (by omega) heq0
            let off := j * m - p0
            have heq1 := (slice_eq_iff _ _ prev (j * m) (m - d + 1) hsub.1 hsub.2.1).mp
              hsub.2.2 (m - 2 * d + 1 + off) (by omega)
            have hidx1 : prev + (m - 2 * d + 1 + off) = j * m := by omega
            simp only [hidx1] at heq1; rw [hrun_j (m - 2 * d + 1 + off) (by omega) (by omega)] at heq1
            have := thm2Scs_sample_head_lt d m n j (by omega) hmd hm hj1 hj_lt (by omega); omega
      have hg2 : IsGreedyPhrase (scs (thm2Word d m n) m d) (j * m + (m - d)) 1 := by
        apply isGreedyPhrase_of_succ_not (Nat.le_refl 1) (by omega) (Or.inl rfl)
        intro hocc
        match hocc with
        | Exists.intro prev (And.intro hlt hsub) =>
          have heq := (slice_eq_iff _ _ prev (j * m + (m - d)) 2 hsub.1 hsub.2.1).mp hsub.2.2 1 (by omega)
          have hidx : j * m + (m - d) + 1 = j * m + (m - d + 1) := by omega
          simp only [hidx] at heq; rw [hval_j1] at heq
          have := thm2Scs_lt_before d m n j (prev + 1) (by omega) hmd hm hj_lt (by omega) (by omega); omega
      apply IsLZ77ParseFrom.step (j * m) (m - d) _ (by omega) hg1
      apply IsLZ77ParseFrom.step (j * m + (m - d)) 1 _ (by omega) hg2
      have hadd : j * m + (m - d) + 1 = j * m + (m - d + 1) := by omega
      rw [hadd]; exact htail2
/-- Exact LZ77 parse size of `scs (thm2Word d m n) m d`: `4 * numSamples n m d`. -/
theorem thm2Word_scs_lz77Size (d m n : Nat) (hd : 3 <= d) (hmd : 2 * d <= m) (hm : m <= n) :
    lz77Size (scs (thm2Word d m n) m d) = 4 * numSamples n m d := by
  have hparse := thm2ScsPhrases_parse d m n hd hmd hm (numSamples n m d) (Nat.le_refl _)
  simp only [Nat.sub_self, Nat.zero_mul] at hparse
  rw [isLZ77Parse_size hparse, thm2ScsPhrases_length]
/-- Exact tightness identity on `thm2Word d m n`. -/
theorem thm2Word_tight (d m n : Nat) (hd : 3 <= d) (hmd : 2 * d <= m) (hm : m <= n) :
    lz77Size (scs (thm2Word d m n) m d) = lz77Size (thm2Word d m n) + 2 * ((n - m) / d) := by
  rw [thm2Word_scs_lz77Size d m n hd hmd hm, thm2Word_lz77Size d m n hd hmd hm]
  have := numSamples_ge_one n m d; have := numSamples_sub_one n m d; omega

/-- Theorem 2 (Bille et al., CPM 2024): for all `d >= 3`, `m >= 2 * d`, and `n >= m`,
there exists a string `S` of length `n` achieving equality in Theorem 1. -/
theorem theorem2_tight_lower_bound (d m n : Nat) (hd : 3 <= d) (hmd : 2 * d <= m) (hmn : m <= n) :
    exists S : List Nat, S.length = n /\ lz77Size (scs S m d) = lz77Size S + 2 * ((n - m) / d) :=
  Exists.intro (thm2Word d m n) (And.intro (thm2Word_length d m n) (thm2Word_tight d m n hd hmd hmn))

/-! ## Section 3: Improved Compressibility by One Phrase (Theorem 3) -/

/-- Character function of the Theorem 3 binary witness string (`0` for `a`, `1` for `b`)
of length `3 * m - d`: `a^(d+1) b^(m-d-1) a b^(m-2) a b^(m-d-1) a`. -/
def thm3Char (d m x : Nat) : Nat :=
  if x <= d \/ x = m \/ x = 2 * m - 1 \/ x = 3 * m - d - 1 then 0 else 1
/-- Theorem 3 binary witness string `S` of length `3 * m - d`. -/
def thm3Word (d m : Nat) : List Nat := (List.range (3 * m - d)).map (thm3Char d m)
/-- Length of `thm3Word d m` is `3 * m - d`. -/
theorem thm3Word_length (d m : Nat) : (thm3Word d m).length = 3 * m - d := by simp [thm3Word]
/-- Element access into `thm3Word d m`. -/
theorem thm3Word_getElem (d m x : Nat) (hx : x < (thm3Word d m).length) :
    (thm3Word d m)[x]'hx = thm3Char d m x := by simp [thm3Word]
/-- Helper: `thm3Char d m x = 0` iff `x` is one of the designated `a`-positions. -/
private theorem thm3Char_eq_zero_iff (d m x : Nat) :
    thm3Char d m x = 0 <-> (x <= d \/ x = m \/ x = 2 * m - 1 \/ x = 3 * m - d - 1) := by
  unfold thm3Char
  by_cases h : x <= d \/ x = m \/ x = 2 * m - 1 \/ x = 3 * m - d - 1 <;> simp [h]
/-- Helper: `thm3Char d m x = 1` iff `x` is not a designated `a`-position. -/
private theorem thm3Char_eq_one_iff (d m x : Nat) :
    thm3Char d m x = 1 <-> Not (x <= d \/ x = m \/ x = 2 * m - 1 \/ x = 3 * m - d - 1) := by
  unfold thm3Char
  by_cases h : x <= d \/ x = m \/ x = 2 * m - 1 \/ x = 3 * m - d - 1 <;> simp [h]
/-- Explicit block decomposition of `thm3Word d m` matching Figure 11 of Bille et al. (CPM 2024). -/
theorem thm3Word_eq_fig11 (d m : Nat) (hd : 2 <= d) (hmd : 2 * d <= m) :
    thm3Word d m =
      List.replicate (d + 1) 0 ++ List.replicate (m - d - 1) 1 ++ [0] ++
      List.replicate (m - 2) 1 ++ [0] ++ List.replicate (m - d - 1) 1 ++ [0] := by
  apply List.ext_getElem
  . simp [thm3Word]; omega
  . intro i hi1 _hi2
    rw [thm3Word_getElem]; rw [thm3Word_length] at hi1; simp only [List.append_assoc]
    by_cases h1 : i < d + 1
    . rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      exact (thm3Char_eq_zero_iff d m i).mpr (Or.inl (by omega))
    . rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
      by_cases h2 : i < m
      . rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        exact (thm3Char_eq_one_iff d m i).mpr (by omega)
      . rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
        by_cases h3 : i = m
        . rw [List.getElem_append_left (by simp; omega)]
          have hz : i - (d + 1) - (m - d - 1) = 0 := (by omega); simp only [hz, List.getElem_cons_zero]
          exact (thm3Char_eq_zero_iff d m i).mpr (Or.inr (Or.inl h3))
        . rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_cons, List.length_nil]
          by_cases h4 : i < 2 * m - 1
          . rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
            exact (thm3Char_eq_one_iff d m i).mpr (by omega)
          . rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
            by_cases h5 : i = 2 * m - 1
            . rw [List.getElem_append_left (by simp; omega)]
              have hz : i - (d + 1) - (m - d - 1) - 1 - (m - 2) = 0 := (by omega)
              simp only [hz, List.getElem_cons_zero]
              exact (thm3Char_eq_zero_iff d m i).mpr (Or.inr (Or.inr (Or.inl h5)))
            . rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_cons, List.length_nil]
              by_cases h6 : i < 3 * m - d - 1
              . rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
                exact (thm3Char_eq_one_iff d m i).mpr (by omega)
              . rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
                have hz : i - (d + 1) - (m - d - 1) - 1 - (m - 2) - 1 - (m - d - 1) = 0 := (by omega)
                simp only [hz, List.getElem_cons_zero]
                exact (thm3Char_eq_zero_iff d m i).mpr (Or.inr (Or.inr (Or.inr (by omega))))
/-- Helper: phrases `f1 .. f4` on any string agreeing with `thm3Word d m` on `[0, m + 1)`. -/
private theorem thm3_prefix_parse (T : List Nat) (d m : Nat) (rest : List Phrase)
    (hd : 2 <= d) (hmd : 2 * d <= m) (hTlen : m < T.length)
    (hpref : forall x (hx : x <= m), T[x]'(by omega) = if x <= d \/ x = m then 0 else 1)
    (hrest : IsLZ77ParseFrom T m rest) :
    IsLZ77Parse T
      ({ start := 0, len := 1 } :: { start := 1, len := d } :: { start := d + 1, len := 1 } ::
       (if m = d + 2 then rest else { start := d + 2, len := m - d - 2 } :: rest)) := by
  have hT0 : forall x (hx : x <= d \/ x = m), T[x]'(by omega) = 0 := by intro x hx; rw [hpref x (by omega)]; simp [hx]
  have hT1 : forall x (_hx1 : d < x) (_hx2 : x < m), T[x]'(by omega) = 1 := by
    intro x hx1 hx2; rw [hpref x (by omega)]; have hc : Not (x <= d \/ x = m) := (by omega); simp [hc]
  have hg1 : IsGreedyPhrase T 0 1 := by
    apply isGreedyPhrase_of_succ_not (Nat.le_refl 1) (by omega) (Or.inl rfl)
    intro hocc; match hocc with | Exists.intro prev (And.intro hlt _) => omega
  have hg2 : IsGreedyPhrase T 1 d := by
    apply isGreedyPhrase_of_succ_not (by omega) (by omega)
    . apply Or.inr; refine Exists.intro 0 (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))
      rw [slice_eq_iff T T 0 1 d (by omega) (by omega)]
      intro u hu; simp only [Nat.zero_add]; rw [hT0 u (Or.inl (by omega)), hT0 (1 + u) (Or.inl (by omega))]
    . intro hocc; match hocc with
      | Exists.intro prev (And.intro hlt hsub) =>
        have hp0 : prev = 0 := by omega
        have heq := (slice_eq_iff T T prev 1 (d + 1) hsub.1 hsub.2.1).mp hsub.2.2 d (by omega)
        simp only [hp0, Nat.zero_add] at heq
        rw [hT0 d (Or.inl (Nat.le_refl d)), hT1 (1 + d) (by omega) (by omega)] at heq; omega
  have hg3 : IsGreedyPhrase T (d + 1) 1 := by
    apply isGreedyPhrase_of_succ_not (Nat.le_refl 1) (by omega) (Or.inl rfl)
    intro hocc; match hasPrevOcc_prefix hocc (Nat.le_succ 1) with
    | Exists.intro prev (And.intro hlt hsub) =>
      have heq := (slice_eq_iff T T prev (d + 1) 1 hsub.1 hsub.2.1).mp hsub.2.2 0 (by omega)
      simp only [Nat.add_zero] at heq
      rw [hT0 prev (Or.inl (by omega)), hT1 (d + 1) (by omega) (by omega)] at heq; omega
  unfold IsLZ77Parse
  apply IsLZ77ParseFrom.step 0 1 _ (by omega) hg1
  rw [Nat.zero_add]; apply IsLZ77ParseFrom.step 1 d _ (by omega) hg2
  have h1d : 1 + d = d + 1 := (by omega); rw [h1d]
  apply IsLZ77ParseFrom.step (d + 1) 1 _ (by omega) hg3
  have hd2 : d + 1 + 1 = d + 2 := (by omega); rw [hd2]
  by_cases hmd2 : m = d + 2
  . simp only [hmd2, ite_true]; rw [<- hmd2]; exact hrest
  . simp only [hmd2, ite_false]
    have hg4 : IsGreedyPhrase T (d + 2) (m - d - 2) := by
      apply isGreedyPhrase_of_succ_not (by omega) (by omega)
      . apply Or.inr
        refine Exists.intro (d + 1) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))
        rw [slice_eq_iff T T (d + 1) (d + 2) (m - d - 2) (by omega) (by omega)]
        intro u hu; rw [hT1 (d + 1 + u) (by omega) (by omega), hT1 (d + 2 + u) (by omega) (by omega)]
      . intro hocc
        match hocc with
        | Exists.intro prev (And.intro hlt hsub) =>
          have heq0 := (slice_eq_iff T T prev (d + 2) (m - d - 2 + 1) hsub.1 hsub.2.1).mp hsub.2.2 0 (by omega)
          simp only [Nat.add_zero] at heq0; rw [hT1 (d + 2) (by omega) (by omega)] at heq0
          have hp_eq : prev = d + 1 := by
            by_cases hple : prev <= d
            . rw [hT0 prev (Or.inl hple)] at heq0; omega
            . omega
          have heq1 := (slice_eq_iff T T prev (d + 2) (m - d - 2 + 1) hsub.1 hsub.2.1).mp
            hsub.2.2 (m - d - 2) (by omega)
          have hi1 : prev + (m - d - 2) = m - 1 := by omega
          have hi2 : d + 2 + (m - d - 2) = m := by omega
          simp only [hi1, hi2] at heq1; rw [hT1 (m - 1) (by omega) (by omega), hT0 m (Or.inr rfl)] at heq1; omega
    apply IsLZ77ParseFrom.step (d + 2) (m - d - 2) rest (by omega) hg4
    have hadd : d + 2 + (m - d - 2) = m := by omega
    rw [hadd]; exact hrest

/-- Exact LZ77 parse size of `thm3Word d m` (Figure 12 of Bille et al., CPM 2024):
`6` when `d = 2` and `m = 4`, and `7` otherwise. -/
theorem thm3Word_lz77Size (d m : Nat) (hd : 2 <= d) (hmd : 2 * d <= m) :
    lz77Size (thm3Word d m) = if d = 2 /\ m = 4 then 6 else 7 := by
  have hlen := thm3Word_length d m
  have hg5 : IsGreedyPhrase (thm3Word d m) m (m - d) := by
    apply isGreedyPhrase_of_succ_not (by omega) (by omega)
    . apply Or.inr
      refine Exists.intro d (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))
      rw [slice_eq_iff _ _ d m (m - d) (by omega) (by omega)]
      intro u hu; rw [thm3Word_getElem, thm3Word_getElem]
      by_cases hu0 : u = 0
      . rw [(thm3Char_eq_zero_iff d m (d + u)).mpr (Or.inl (by omega)),
            (thm3Char_eq_zero_iff d m (m + u)).mpr (Or.inr (Or.inl (by omega)))]
      . rw [(thm3Char_eq_one_iff d m (d + u)).mpr (by omega), (thm3Char_eq_one_iff d m (m + u)).mpr (by omega)]
    . intro hocc
      match hocc with
      | Exists.intro prev (And.intro hlt hsub) =>
        have heq0 := (slice_eq_iff _ _ prev m (m - d + 1) hsub.1 hsub.2.1).mp hsub.2.2 0 (by omega)
        simp only [Nat.add_zero] at heq0
        rw [thm3Word_getElem, thm3Word_getElem, (thm3Char_eq_zero_iff d m m).mpr (Or.inr (Or.inl rfl))] at heq0
        have hple : prev <= d := by have := (thm3Char_eq_zero_iff d m prev).mp heq0; omega
        have heq1 := (slice_eq_iff _ _ prev m (m - d + 1) hsub.1 hsub.2.1).mp hsub.2.2 1 (by omega)
        rw [thm3Word_getElem, thm3Word_getElem, (thm3Char_eq_one_iff d m (m + 1)).mpr (by omega)] at heq1
        have hpeq : prev = d := by have := (thm3Char_eq_one_iff d m (prev + 1)).mp heq1; omega
        have heq2 := (slice_eq_iff _ _ prev m (m - d + 1) hsub.1 hsub.2.1).mp hsub.2.2 (m - d) (by omega)
        rw [thm3Word_getElem, thm3Word_getElem,
          (thm3Char_eq_zero_iff d m (prev + (m - d))).mpr (Or.inr (Or.inl (by omega))),
          (thm3Char_eq_one_iff d m (m + (m - d))).mpr (by omega)] at heq2; omega
  have hg6 : IsGreedyPhrase (thm3Word d m) (2 * m - d) (m - 1) := by
    apply isGreedyPhrase_of_succ_not (by omega) (by omega)
    . apply Or.inr
      refine Exists.intro (m - d + 1) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))
      rw [slice_eq_iff _ _ (m - d + 1) (2 * m - d) (m - 1) (by omega) (by omega)]
      intro u hu; rw [thm3Word_getElem, thm3Word_getElem]
      by_cases hud : u = d - 1
      . rw [(thm3Char_eq_zero_iff d m (m - d + 1 + u)).mpr (Or.inr (Or.inl (by omega))),
            (thm3Char_eq_zero_iff d m (2 * m - d + u)).mpr (Or.inr (Or.inr (Or.inl (by omega))))]
      . rw [(thm3Char_eq_one_iff d m (m - d + 1 + u)).mpr (by omega),
            (thm3Char_eq_one_iff d m (2 * m - d + u)).mpr (by omega)]
    . intro hocc
      match hocc with
      | Exists.intro prev (And.intro hlt hsub) =>
        have heq_end := (slice_eq_iff _ _ prev (2 * m - d) (m - 1 + 1) hsub.1 hsub.2.1).mp
          hsub.2.2 (m - 1) (by omega)
        rw [thm3Word_getElem, thm3Word_getElem,
          (thm3Char_eq_zero_iff d m (2 * m - d + (m - 1))).mpr (Or.inr (Or.inr (Or.inr (by omega))))] at heq_end
        have hz := (thm3Char_eq_zero_iff d m (prev + (m - 1))).mp heq_end
        by_cases hp1 : prev + (m - 1) = m
        . have heq0 := (slice_eq_iff _ _ prev (2 * m - d) (m - 1 + 1) hsub.1 hsub.2.1).mp hsub.2.2 0 (by omega)
          simp only [Nat.add_zero] at heq0
          rw [thm3Word_getElem, thm3Word_getElem,
            (thm3Char_eq_zero_iff d m prev).mpr (Or.inl (by omega)),
            (thm3Char_eq_one_iff d m (2 * m - d)).mpr (by omega)] at heq0; omega
        . have heq_mid := (slice_eq_iff _ _ prev (2 * m - d) (m - 1 + 1) hsub.1 hsub.2.1).mp
            hsub.2.2 (d - 1) (by omega)
          rw [thm3Word_getElem, thm3Word_getElem,
            (thm3Char_eq_one_iff d m (prev + (d - 1))).mpr (by omega),
            (thm3Char_eq_zero_iff d m (2 * m - d + (d - 1))).mpr (Or.inr (Or.inr (Or.inl (by omega))))] at heq_mid
          omega
  have hg7 : IsGreedyPhrase (thm3Word d m) (3 * m - d - 1) 1 := by
    apply isGreedyPhrase_of_succ_not (Nat.le_refl 1) (by omega) (Or.inl rfl)
    intro hocc; have := hasPrevOcc_le_length hocc; omega
  have htail : IsLZ77ParseFrom (thm3Word d m) m
      [{ start := m, len := m - d }, { start := 2 * m - d, len := m - 1 },
       { start := 3 * m - d - 1, len := 1 }] := by
    apply IsLZ77ParseFrom.step m (m - d) _ (by omega) hg5
    have h1 : m + (m - d) = 2 * m - d := (by omega); rw [h1]
    apply IsLZ77ParseFrom.step (2 * m - d) (m - 1) _ (by omega) hg6
    have h2 : 2 * m - d + (m - 1) = 3 * m - d - 1 := (by omega); rw [h2]
    apply IsLZ77ParseFrom.step (3 * m - d - 1) 1 [] (by omega) hg7
    have h3 : 3 * m - d - 1 + 1 = (thm3Word d m).length := (by omega); rw [h3]; exact IsLZ77ParseFrom.done
  have hfull := thm3_prefix_parse (thm3Word d m) d m _ hd hmd (by omega)
    (by
      intro x hx; rw [thm3Word_getElem]
      by_cases hxm : x <= d \/ x = m
      . simp only [hxm, ite_true]
        exact (thm3Char_eq_zero_iff d m x).mpr
          (by cases hxm with | inl h => exact Or.inl h | inr h => exact Or.inr (Or.inl h))
      . simp only [hxm, ite_false]; exact (thm3Char_eq_one_iff d m x).mpr (by omega))
    htail
  rw [isLZ77Parse_size hfull]
  by_cases h24 : d = 2 /\ m = 4
  . simp [h24]
  . have hmd2 : Not (m = d + 2) := (by omega); simp [h24, hmd2]

/-- Character function of Figure 17 (`a^d (a b^(m-d-1))^(q+2) b^(d-1) (a b^(m-d-1))^q a`,
where `q = m / d`). -/
def thm3Fig17Char (d m x : Nat) : Nat :=
  let q := m / d; let L := m - d; let split1 := d + (q + 2) * L; let split2 := split1 + (d - 1)
  if x < d then 0
  else if x < split1 then if (x - d) % L = 0 then 0 else 1
  else if x < split2 then 1
  else if x < split2 + q * L then if (x - split2) % L = 0 then 0 else 1
  else 0
/-- Direct length-`(2 * (m / d) * m)` string representation of Figure 17. -/
def thm3Fig17Word (d m : Nat) : List Nat := (List.range (2 * (m / d) * m)).map (thm3Fig17Char d m)
/-- `r`-fold concatenation of a pattern `pat`. -/
def repeatBlock {alpha : Type} (r : Nat) (pat : List alpha) : List alpha :=
  (List.replicate r pat).flatten
/-- Length of `repeatBlock r pat` is `r * pat.length`. -/
theorem repeatBlock_length {alpha : Type} (r : Nat) (pat : List alpha) :
    (repeatBlock r pat).length = r * pat.length := by
  induction r with
  | zero => simp [repeatBlock]
  | succ r' ih =>
    unfold repeatBlock at ih |-
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, succ_mul_eq, Nat.add_comm]
/-- Element access into `repeatBlock r pat` when `0 < pat.length`. -/
theorem repeatBlock_getElem {alpha : Type} (r : Nat) (pat : List alpha) (hpos : 0 < pat.length)
    (i : Nat) (hi : i < (repeatBlock r pat).length) :
    (repeatBlock r pat)[i]'hi = pat[i % pat.length]'(Nat.mod_lt i hpos) := by
  induction r generalizing i with
  | zero => simp [repeatBlock] at hi
  | succ r' ih =>
    have hstep : repeatBlock (r' + 1) pat = pat ++ repeatBlock r' pat := by simp [repeatBlock, List.replicate_succ]
    have hi' : i < (pat ++ repeatBlock r' pat).length := by rw [<- hstep]; exact hi
    have hget : (repeatBlock (r' + 1) pat)[i]'hi = (pat ++ repeatBlock r' pat)[i]'hi' := by congr 1
    rw [hget]
    by_cases hlt : i < pat.length
    . rw [List.getElem_append_left hlt]; simp [Nat.mod_eq_of_lt hlt]
    . rw [List.getElem_append_right (by omega), ih (i - pat.length) (by rw [List.length_append] at hi'; omega)]
      have hmod : (i - pat.length) % pat.length = i % pat.length := by
        have h2 := Nat.add_mod_right (i - pat.length) pat.length
        have h1 : i - pat.length + pat.length = i := by omega
        rw [h1] at h2; exact h2.symm
      simp [hmod]
/-- Shared arithmetic facts for Theorem 3 parameters parameterized by `q = m / d` and `L = m - d`. -/
private theorem thm3_param_arith (d m q L : Nat)
    (hd : 2 <= d) (hmd : 2 * d <= m) (hdiv : m % d = 0) (hq : q = m / d) (hL : L = m - d) :
    q * d = m /\ 2 <= q /\ q * L = q * m - m /\ m <= q * m /\ 2 * q * m = q * m + q * m /\
    (q + 2) * L = q * L + 2 * L /\ (q + 1) * L = q * L + L /\
    d + (q + 2) * L = q * m + L /\ d + (q + 2) * L + (d - 1) = (q + 1) * m - 1 /\
    d + (q + 2) * L + (d - 1) + q * L = 2 * q * m - 1 := by
  have hqd : q * d = m := by
    have h1 := Nat.div_add_mod m d; rw [hdiv, Nat.add_zero, Nat.mul_comm, <- hq] at h1; exact h1
  have hq2 : 2 <= q := by
    by_cases hlt : q < 2
    . have : q * d <= 1 * d := Nat.mul_le_mul_right d (by omega); omega
    . omega
  have hqL : q * L = q * m - m := by
    have h1 := Nat.mul_add q L d; have h2 : L + d = m := (by omega); rw [h2, hqd] at h1; omega
  have hqm_ge : m <= q * m := by have h1 : 1 * m <= q * m := Nat.mul_le_mul_right m (by omega); simpa using h1
  have h2qm : 2 * q * m = q * m + q * m := by rw [Nat.two_mul, Nat.add_mul]
  have hq2L : (q + 2) * L = q * L + 2 * L := Nat.add_mul q 2 L
  have hq1L : (q + 1) * L = q * L + L := succ_mul_eq q L; have hqp1m := succ_mul_eq q m
  exact And.intro hqd (And.intro hq2 (And.intro hqL (And.intro hqm_ge (And.intro h2qm
    (And.intro hq2L (And.intro hq1L (And.intro (by omega) (And.intro (by omega) (by omega)))))))))

/-- Exact Figure 17 block formula for `thm3Fig17Word d m`:
`a^d (a b^(m-d-1))^(m/d + 2) b^(d-1) (a b^(m-d-1))^(m/d) a`. -/
theorem thm3Fig17Word_eq_fig17 (d m : Nat) (hd : 2 <= d) (hmd : 2 * d <= m) (hdiv : m % d = 0) :
    thm3Fig17Word d m =
      List.replicate d 0 ++ repeatBlock (m / d + 2) (0 :: List.replicate (m - d - 1) 1) ++
      List.replicate (d - 1) 1 ++ repeatBlock (m / d) (0 :: List.replicate (m - d - 1) 1) ++ [0] := by
  have ha := thm3_param_arith d m (m / d) (m - d) hd hmd hdiv rfl rfl
  have hqd := ha.1; have hq2 := ha.2.1; have hqL := ha.2.2.1; have hqm_ge := ha.2.2.2.1
  have h2qm := ha.2.2.2.2.1; have hq2L := ha.2.2.2.2.2.1; have hq1L := ha.2.2.2.2.2.2.1
  have hs1 := ha.2.2.2.2.2.2.2.1; have hs2 := ha.2.2.2.2.2.2.2.2.1; have hs2e := ha.2.2.2.2.2.2.2.2.2
  have hpat_len : (0 :: List.replicate (m - d - 1) 1).length = m - d := by simp; omega
  have hpat_get : forall k (hk : k < m - d),
      (0 :: List.replicate (m - d - 1) 1)[k]'(by rw [hpat_len]; exact hk) = if k = 0 then 0 else 1 := by
    intro k hk; cases k with | zero => rfl | succ k' => simp
  apply List.ext_getElem
  . simp only [thm3Fig17Word, List.length_map, List.length_range, List.length_append,
      List.length_replicate, repeatBlock_length, hpat_len, List.length_cons, List.length_nil]; omega
  . intro i hi1 _hi2
    simp only [thm3Fig17Word, List.getElem_map, List.getElem_range]
    simp only [thm3Fig17Word, List.length_map, List.length_range] at hi1
    simp only [List.append_assoc]; unfold thm3Fig17Char; dsimp only
    by_cases h1 : i < d
    . rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]; simp [h1]
    . rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate, h1, ite_false]
      by_cases h2 : i < d + (m / d + 2) * (m - d)
      . rw [List.getElem_append_left (by rw [repeatBlock_length, hpat_len]; omega),
            repeatBlock_getElem (m / d + 2) _ (by rw [hpat_len]; omega)]
        simp only [hpat_len, h2, ite_true]; exact (hpat_get ((i - d) % (m - d)) (Nat.mod_lt _ (by omega))).symm
      . rw [List.getElem_append_right (by rw [repeatBlock_length, hpat_len]; omega)]
        simp only [repeatBlock_length, hpat_len, h2, ite_false]
        by_cases h3 : i < d + (m / d + 2) * (m - d) + (d - 1)
        . rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]; simp [h3]
        . rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate, h3, ite_false]
          by_cases h4 : i < d + (m / d + 2) * (m - d) + (d - 1) + (m / d) * (m - d)
          . rw [List.getElem_append_left (by rw [repeatBlock_length, hpat_len]; omega),
                repeatBlock_getElem (m / d) _ (by rw [hpat_len]; omega)]
            have hidx : i - d - (m / d + 2) * (m - d) - (d - 1) =
                i - (d + (m / d + 2) * (m - d) + (d - 1)) := by omega
            simp only [hpat_len, hidx, h4, ite_true]; exact (hpat_get _ (Nat.mod_lt _ (by omega))).symm
          . rw [List.getElem_append_right (by rw [repeatBlock_length, hpat_len]; omega)]
            simp only [repeatBlock_length, hpat_len, h4, ite_false]
            have hz : i - d - (m / d + 2) * (m - d) - (d - 1) - (m / d) * (m - d) = 0 := by omega
            simp only [hz, List.getElem_cons_zero]
/-- Helper: exact `mod L` zero check on `[0, 2 * L)`. -/
private theorem mod_eq_zero_iff_of_lt_two_mul (z L : Nat) (_hL : 0 < L) (hlt : z < 2 * L) :
    z % L = 0 <-> z = 0 \/ z = L := by
  constructor
  . intro h0
    by_cases h1 : z < L
    . rw [Nat.mod_eq_of_lt h1] at h0; exact Or.inl h0
    . have hsub : (z - L) + L = z := by omega
      have hmod : ((z - L) + L) % L = (z - L) % L := Nat.add_mod_right (z - L) L
      rw [hsub] at hmod; rw [hmod, Nat.mod_eq_of_lt (by omega)] at h0; exact Or.inr (by omega)
  . intro h; cases h with | inl h0 => rw [h0]; simp | inr hLeq => rw [hLeq]; exact Nat.mod_self L
/-- Parameterized Figure 17 character function using explicit `q` and `L`. -/
private def thm3Fig17CharAux (d q L x : Nat) : Nat :=
  if x < d then 0
  else if x < d + (q + 2) * L then if (x - d) % L = 0 then 0 else 1
  else if x < d + (q + 2) * L + (d - 1) then 1
  else if x < d + (q + 2) * L + (d - 1) + q * L then
    if (x - (d + (q + 2) * L + (d - 1))) % L = 0 then 0 else 1
  else 0
/-- Helper: sampled-character agreement on middle samples `1 <= j < q`. -/
private theorem thm3_scs_char_eq_mid (d m q L j r x : Nat)
    (hd : 2 <= d) (hmd : 2 * d <= m) (hL : L = m - d) (hqd : q * d = m)
    (hs1 : d + (q + 2) * L = q * m + L) (hj1 : 1 <= j) (hjq : j < q) (hr : r < m) (hxeq : j * m + r = x) :
    thm3Char d m (j * d + r) = thm3Fig17CharAux d q L x := by
  unfold thm3Fig17CharAux
  have hjm_ge : m <= j * m := by have h1 : 1 * m <= j * m := Nat.mul_le_mul_right m hj1; simpa using h1
  have hjm_le : (j + 1) * m <= q * m := Nat.mul_le_mul_right m (by omega); have hjm_exp := succ_mul_eq j m
  have hjd_ge : d <= j * d := by have h1 : 1 * d <= j * d := Nat.mul_le_mul_right d hj1; simpa using h1
  have hjd_le : (j + 1) * d <= q * d := Nat.mul_le_mul_right d (by omega); have hjd_exp := succ_mul_eq j d
  have hjm_dec : j * m = j * L + j * d := by
    have h1 := Nat.mul_add j L d; have h2 : L + d = m := (by omega); rw [h2] at h1; exact h1
  have hx_ge : Not (x < d) := (by omega); have hx_s1 : x < d + (q + 2) * L := (by omega)
  simp only [hx_ge, hx_s1, ite_false, ite_true]
  have hxd : x - d = (j * d + r - d) + j * L := (by omega); rw [hxd, Nat.add_mul_mod_self_right]
  have hdm : d <= m := by omega
  have hiff := mod_eq_zero_iff_of_lt_two_mul (j * d + r - d) L (by omega) (by omega)
  by_cases hz : j * d + r - d = 0 \/ j * d + r - d = L
  . simp only [hiff.mpr hz, ite_true]
    cases hz with
    | inl hz0 => exact (thm3Char_eq_zero_iff d m (j * d + r)).mpr (Or.inl (Nat.sub_eq_zero_iff_le.mp hz0))
    | inr hzL =>
      have h1 := Nat.sub_add_cancel (Nat.le_trans hjd_ge (Nat.le_add_right _ r))
      rw [hzL, hL, Nat.sub_add_cancel hdm] at h1
      exact (thm3Char_eq_zero_iff d m (j * d + r)).mpr (Or.inr (Or.inl h1.symm))
  . have hne : Not ((j * d + r - d) % L = 0) := by intro h0; exact hz (hiff.mp h0)
    clear hiff; simp only [hne, ite_false]; exact (thm3Char_eq_one_iff d m (j * d + r)).mpr (by omega)
/-- Helper: sampled-character agreement on upper samples `q < j < 2 * q`. -/
private theorem thm3_scs_char_eq_hi (d m q L j r x : Nat)
    (hd : 2 <= d) (hmd : 2 * d <= m) (hL : L = m - d) (hqd : q * d = m) (hq2 : 2 <= q)
    (h2qm : 2 * q * m = q * m + q * m) (hs1 : d + (q + 2) * L = q * m + L)
    (hs2 : d + (q + 2) * L + (d - 1) = (q + 1) * m - 1)
    (hs2e : d + (q + 2) * L + (d - 1) + q * L = 2 * q * m - 1)
    (hjq : q + 1 <= j) (hj_lt : j < 2 * q) (hr : r < m) (hxeq : j * m + r = x) :
    thm3Char d m (j * d + r) = thm3Fig17CharAux d q L x := by
  unfold thm3Fig17CharAux
  have hqp1m := succ_mul_eq q m
  have hx_lt : x < 2 * q * m := by
    have hmul : (j + 1) * m <= (2 * q) * m := Nat.mul_le_mul_right m (by omega); have := succ_mul_eq j m; omega
  have hqp1_m : (q + 1) * m <= j * m := Nat.mul_le_mul_right m hjq
  have hx_ge_d : Not (x < d) := (by omega); have hx_ge_s1 : Not (x < d + (q + 2) * L) := (by omega)
  have hx_ge_s2 : Not (x < d + (q + 2) * L + (d - 1)) := (by omega)
  simp only [hx_ge_d, hx_ge_s1, hx_ge_s2, ite_false]
  by_cases hx_last : x = 2 * q * m - 1
  . have hge_end : Not (x < d + (q + 2) * L + (d - 1) + q * L) := (by omega); simp only [hge_end, ite_false]
    have h2qm_sub := mul_sub_one_add (2 * q) m (by omega)
    have hj_eq : j = 2 * q - 1 := by
      by_cases hlt : j < 2 * q - 1
      . have hmul := Nat.mul_le_mul_right m (by omega : j + 1 <= 2 * q - 1); have hexp := succ_mul_eq j m; omega
      . omega
    have hjd_eq : j * d = 2 * m - d := by
      have h1 := mul_sub_one_add (2 * q) d (by omega); rw [Nat.mul_assoc, hqd] at h1; rw [hj_eq]; omega
    rw [hj_eq] at hxeq; exact (thm3Char_eq_zero_iff d m (j * d + r)).mpr (Or.inr (Or.inr (Or.inr (by omega))))
  . have hx_lt_end : x < d + (q + 2) * L + (d - 1) + q * L := (by omega); simp only [hx_lt_end, ite_true]
    let j1 := j - (q + 1); have hj_dec : j = q + 1 + j1 := by omega
    have hjm1 : j * m = (q + 1) * m + j1 * m := by rw [hj_dec, Nat.add_mul]
    have hjd1 : j * d = m + d + j1 * d := by rw [hj_dec, Nat.add_mul, Nat.add_mul, Nat.one_mul, hqd]
    have hj1m : j1 * m = j1 * L + j1 * d := by
      have h1 := Nat.mul_add j1 L d; have h2 : L + d = m := (by omega); rw [h2] at h1; exact h1
    have hxs2 : x - (d + (q + 2) * L + (d - 1)) = (j1 * d + r + 1) + j1 * L := (by omega)
    rw [hxs2, Nat.add_mul_mod_self_right]
    have hj1d_lt : j1 * d + r + 1 < 2 * L := by
      have hq2d : (q - 2) * d + 2 * d = m := by
        have h1 : (q - 2 + 2) * d = q * d := congrArg (fun z => z * d) (by omega)
        rw [Nat.add_mul, hqd] at h1; exact h1
      by_cases hj1_strict : j1 < q - 2
      . have hmul := Nat.mul_le_mul_right d (by omega : j1 + 1 <= q - 2); have hexp := succ_mul_eq j1 d; omega
      . have hj_eq : j = 2 * q - 1 := (by omega); have h2qm_sub := mul_sub_one_add (2 * q) m (by omega)
        have hj1_eq : j1 = q - 2 := (by omega); rw [hj_eq] at hxeq; rw [hj1_eq]; omega
    have hiff := mod_eq_zero_iff_of_lt_two_mul (j1 * d + r + 1) L (by omega) hj1d_lt
    by_cases hz : j1 * d + r + 1 = L
    . simp only [hiff.mpr (Or.inr hz), ite_true]; clear hiff
      exact (thm3Char_eq_zero_iff d m (j * d + r)).mpr (Or.inr (Or.inr (Or.inl (by omega))))
    . have hne : Not ((j1 * d + r + 1) % L = 0) := by intro h0; have := hiff.mp h0; omega
      clear hiff; simp only [hne, ite_false]; exact (thm3Char_eq_one_iff d m (j * d + r)).mpr (by omega)
/-- Helper: character agreement between `thm3Char` at sampled index and `thm3Fig17CharAux`. -/
private theorem thm3_scs_char_eq (d m q L j r x : Nat)
    (hd : 2 <= d) (hmd : 2 * d <= m) (hdiv : m % d = 0) (hq : q = m / d) (hL : L = m - d)
    (hj_lt : j < 2 * q) (hr : r < m) (hxeq : j * m + r = x) :
    thm3Char d m (j * d + r) = thm3Fig17CharAux d q L x := by
  have ha := thm3_param_arith d m q L hd hmd hdiv hq hL
  have hqd := ha.1; have hq2 := ha.2.1; have hqL := ha.2.2.1; have hqm_ge := ha.2.2.2.1
  have h2qm := ha.2.2.2.2.1; have hq2L := ha.2.2.2.2.2.1; have hq1L := ha.2.2.2.2.2.2.1
  have hs1 := ha.2.2.2.2.2.2.2.1; have hs2 := ha.2.2.2.2.2.2.2.2.1; have hs2e := ha.2.2.2.2.2.2.2.2.2
  have hqp1m := succ_mul_eq q m; clear ha hdiv hq
  by_cases hj0 : j = 0
  . unfold thm3Fig17CharAux
    have hxr : x = r := by rw [<- hxeq, hj0, Nat.zero_mul, Nat.zero_add]
    rw [hj0, Nat.zero_mul, Nat.zero_add]
    by_cases hrd : r < d
    . have hxd : x < d := by omega
      simp only [hxd, ite_true]; exact (thm3Char_eq_zero_iff d m r).mpr (Or.inl (by omega))
    . have hge : Not (x < d) := (by omega); have hxs1 : x < d + (q + 2) * L := (by omega)
      simp only [hge, hxs1, ite_false, ite_true]
      by_cases hreq : r = d
      . have h0 : (x - d) % L = 0 := by rw [hxr, hreq]; simp
        simp only [h0, ite_true]; exact (thm3Char_eq_zero_iff d m r).mpr (Or.inl (by omega))
      . have hne : Not ((x - d) % L = 0) := by rw [hxr, Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hne, ite_false]; exact (thm3Char_eq_one_iff d m r).mpr (by omega)
  . by_cases hjq : j < q
    . exact thm3_scs_char_eq_mid d m q L j r x hd hmd hL hqd hs1 (by omega) hjq hr hxeq
    . by_cases hj_eq_q : j = q
      . unfold thm3Fig17CharAux
        rw [hj_eq_q] at hxeq |-; rw [hqd]; have hx_ge : Not (x < d) := (by omega); simp only [hx_ge, ite_false]
        by_cases hr0 : r = 0
        . have hxs1 : x < d + (q + 2) * L := (by omega); have hxd : x - d = (q + 1) * L := (by omega)
          have hmod : (x - d) % L = 0 := by rw [hxd, Nat.mul_mod_left]
          simp only [hxs1, hmod, ite_true]; exact (thm3Char_eq_zero_iff d m (m + r)).mpr (Or.inr (Or.inl (by omega)))
        . by_cases hrL : r < L
          . have hxs1 : x < d + (q + 2) * L := (by omega); have hxd : x - d = r + (q + 1) * L := (by omega)
            have hmod : (x - d) % L = r := by rw [hxd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrL]
            have hne : Not ((x - d) % L = 0) := by rw [hmod]; omega
            simp only [hxs1, hne, ite_false]; exact (thm3Char_eq_one_iff d m (m + r)).mpr (by omega)
          . have hge_s1 : Not (x < d + (q + 2) * L) := (by omega); simp only [hge_s1, ite_false]
            by_cases hrm1 : r < m - 1
            . have hxs2 : x < d + (q + 2) * L + (d - 1) := (by omega)
              simp only [hxs2, ite_true]; exact (thm3Char_eq_one_iff d m (m + r)).mpr (by omega)
            . have hxs2 : x = d + (q + 2) * L + (d - 1) := (by omega)
              have hge_s2 : Not (x < d + (q + 2) * L + (d - 1)) := (by omega)
              have hqL_pos : 0 < q * L := Nat.mul_pos (by omega) (by omega)
              have hlt_end : x < d + (q + 2) * L + (d - 1) + q * L := (by omega)
              simp only [hge_s2, hlt_end, ite_false, ite_true]
              simp only [hxs2, Nat.sub_self, Nat.zero_mod, ite_true]
              exact (thm3Char_eq_zero_iff d m (m + r)).mpr (Or.inr (Or.inr (Or.inl (by omega))))
      . exact thm3_scs_char_eq_hi d m q L j r x hd hmd hL hqd hq2 h2qm hs1 hs2 hs2e (by omega) hj_lt hr hxeq
/-- Exact Figure 17 identity: `scs (thm3Word d m) m d = thm3Fig17Word d m`. -/
theorem thm3Word_scs_eq_fig17Word (d m : Nat) (hd : 2 <= d) (hmd : 2 * d <= m) (hdiv : m % d = 0) :
    scs (thm3Word d m) m d = thm3Fig17Word d m := by
  have ha := thm3_param_arith d m (m / d) (m - d) hd hmd hdiv rfl rfl
  have hqd := ha.1; have hq2 := ha.2.1
  have hnum : numSamples (thm3Word d m).length m d = 2 * (m / d) := by
    rw [thm3Word_length]; unfold numSamples
    have hsub : 3 * m - d - m = (2 * (m / d) - 1) * d := by
      have h1 := mul_sub_one_add (2 * (m / d)) d (by omega)
      rw [Nat.mul_assoc, hqd] at h1; omega
    rw [hsub, Nat.mul_div_cancel (2 * (m / d) - 1) (by omega)]; omega
  have hlenS' : (scs (thm3Word d m) m d).length = 2 * (m / d) * m := by
    rw [scs_length (thm3Word d m) m d (by omega) (by rw [thm3Word_length]; omega), hnum]
  apply List.ext_getElem
  . rw [hlenS']; simp [thm3Fig17Word]
  . intro x hx1 _hx2
    simp only [thm3Fig17Word, List.getElem_map, List.getElem_range]
    have hx_lt : x < 2 * (m / d) * m := by rw [hlenS'] at hx1; exact hx1
    let j := x / m; let r := x % m
    have hr : r < m := Nat.mod_lt x (by omega)
    have hxeq : j * m + r = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod x m
    have hj_lt : j < 2 * (m / d) := by
      by_cases hge : 2 * (m / d) <= j
      . have := Nat.mul_le_mul_right m hge; omega
      . omega
    have hget := scs_getElem (thm3Word d m) m d j r (by omega)
      (by rw [thm3Word_length]; omega) (by rw [hnum]; exact hj_lt) hr (by rw [hxeq]; exact hx1)
    have hlhs : (scs (thm3Word d m) m d)[x]'hx1 = thm3Char d m (j * d + r) := by
      have h1 : (scs (thm3Word d m) m d)[x]'hx1 = (thm3Word d m)[j * d + r]'(by
          have := sample_bound (thm3Word d m) m d j (by omega) (by rw [thm3Word_length]; omega)
            (by rw [hnum]; exact hj_lt); omega) := by simpa [hxeq] using hget
      rw [h1, thm3Word_getElem]
    rw [hlhs]; exact thm3_scs_char_eq d m (m / d) (m - d) j r x hd hmd hdiv rfl rfl hj_lt hr hxeq
/-- Helper: every length-`(m - d)` window `[y, y + (m - d))` inside `[0, split1)` contains a `0`. -/
private theorem thm3Fig17_window_has_zero (d m y : Nat)
    (hd : 2 <= d) (hmd : 2 * d <= m)
    (hy : y + (m - d) <= d + (m / d + 2) * (m - d)) :
    exists i, i < m - d /\ thm3Fig17Char d m (y + i) = 0 := by
  by_cases hyd : y < d
  . refine Exists.intro 0 (And.intro (by omega) ?_); unfold thm3Fig17Char; simp [hyd]
  . let rem := (y - d) % (m - d)
    let i := if rem = 0 then 0 else (m - d) - rem
    have hrem_lt : rem < m - d := Nat.mod_lt (y - d) (by omega)
    have hi_lt : i < m - d := by dsimp only [i]; split <;> omega
    refine Exists.intro i (And.intro hi_lt ?_)
    unfold thm3Fig17Char; dsimp only
    have hge : Not (y + i < d) := (by omega); have hlt : y + i < d + (m / d + 2) * (m - d) := (by omega)
    simp only [hge, hlt, ite_false, ite_true]
    have hmod0 : (y + i - d) % (m - d) = 0 := by
      have hsub : y + i - d = (y - d) + i := (by omega); rw [hsub]
      by_cases hr0 : rem = 0
      . have hi0 : i = 0 := by dsimp only [i]; simp [hr0]
        rw [hi0, Nat.add_zero]; exact hr0
      . have hi_eq : i = (m - d) - rem := by dsimp only [i]; simp [hr0]
        rw [hi_eq]
        have hdm : (m - d) * ((y - d) / (m - d)) + rem = y - d := Nat.div_add_mod (y - d) (m - d)
        have hsum : (y - d) + ((m - d) - rem) = ((y - d) / (m - d) + 1) * (m - d) := by
          rw [succ_mul_eq, Nat.mul_comm]; omega
        rw [hsum, Nat.mul_mod_left]
    simp [hmod0]

/-- Helper: greedy phrase `f'5` of Figure 18 starting at `m` with length `(m / d + 1) * (m - d)`. -/
private theorem thm3Fig17_hg5 (d m : Nat) (hd : 2 <= d) (hmd : 2 * d <= m) (hdiv : m % d = 0) :
    IsGreedyPhrase (thm3Fig17Word d m) m ((m / d + 1) * (m - d)) := by
  have ha := thm3_param_arith d m (m / d) (m - d) hd hmd hdiv rfl rfl
  have hq2 := ha.2.1; have hqL := ha.2.2.1; have hqm_ge := ha.2.2.2.1; have h2qm := ha.2.2.2.2.1
  have hq2L := ha.2.2.2.2.2.1; have hq1L := ha.2.2.2.2.2.2.1; have hs1 := ha.2.2.2.2.2.2.2.1
  have hs2 := ha.2.2.2.2.2.2.2.2.1; have hs2e := ha.2.2.2.2.2.2.2.2.2; have hqp1m := succ_mul_eq (m / d) m
  clear ha hdiv
  have hTlen : (thm3Fig17Word d m).length = 2 * (m / d) * m := by simp [thm3Fig17Word]
  have hTget : forall x (hx : x < (thm3Fig17Word d m).length),
      (thm3Fig17Word d m)[x]'hx = thm3Fig17Char d m x := by intro x hx; simp [thm3Fig17Word]
  apply isGreedyPhrase_of_succ_not (by omega) (by omega)
  . apply Or.inr; refine Exists.intro d (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))
    rw [slice_eq_iff _ _ d m ((m / d + 1) * (m - d)) (by omega) (by omega)]
    intro u hu; rw [hTget, hTget]; unfold thm3Fig17Char; dsimp only
    have h1a : Not (d + u < d) := (by omega); have h1b : d + u < d + (m / d + 2) * (m - d) := (by omega)
    have h2a : Not (m + u < d) := (by omega); have h2b : m + u < d + (m / d + 2) * (m - d) := (by omega)
    simp only [h1a, h1b, h2a, h2b, ite_false, ite_true]
    have hs1' : d + u - d = u := (by omega); have hs2' : m + u - d = u + (m - d) := (by omega)
    rw [hs1', hs2', Nat.add_mod_right]
  . intro hocc; match hocc with
    | Exists.intro prev (And.intro hlt hsub) =>
      let y := prev + (m / d) * (m - d) + 1
      match thm3Fig17_window_has_zero d m y hd hmd (by omega) with
      | Exists.intro i (And.intro hi_lt hzero) =>
        have heq := (slice_eq_iff _ _ prev m ((m / d + 1) * (m - d) + 1) hsub.1 hsub.2.1).mp
          hsub.2.2 ((m / d) * (m - d) + 1 + i) (by omega)
        rw [hTget, hTget] at heq
        have hyi : prev + ((m / d) * (m - d) + 1 + i) = y + i := (by omega); rw [hyi, hzero] at heq
        have htarget : thm3Fig17Char d m (m + ((m / d) * (m - d) + 1 + i)) = 1 := by
          unfold thm3Fig17Char; dsimp only
          have hge : Not (m + ((m / d) * (m - d) + 1 + i) < d) := (by omega); simp only [hge, ite_false]
          by_cases hlt_s1 : m + ((m / d) * (m - d) + 1 + i) < d + (m / d + 2) * (m - d)
          . simp only [hlt_s1, ite_true]
            have hsub' : m + ((m / d) * (m - d) + 1 + i) - d = (i + 1) + (m / d + 1) * (m - d) := (by omega)
            rw [hsub', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; simp
          . have hlt_s2 : m + ((m / d) * (m - d) + 1 + i) < d + (m / d + 2) * (m - d) + (d - 1) := (by omega)
            simp [hlt_s1, hlt_s2]
        rw [htarget] at heq; omega
/-- Helper: greedy phrase `f'6` of Figure 18 covering the suffix to the end of `thm3Fig17Word d m`. -/
private theorem thm3Fig17_hg6 (d m : Nat) (hd : 2 <= d) (hmd : 2 * d <= m) (hdiv : m % d = 0) :
    IsGreedyPhrase (thm3Fig17Word d m) (d + (m / d + 2) * (m - d)) (d + (m / d) * (m - d)) := by
  have ha := thm3_param_arith d m (m / d) (m - d) hd hmd hdiv rfl rfl
  have hq2 := ha.2.1; have hqL := ha.2.2.1; have hqm_ge := ha.2.2.2.1; have h2qm := ha.2.2.2.2.1
  have hq2L := ha.2.2.2.2.2.1; have hq1L := ha.2.2.2.2.2.2.1; have hs1 := ha.2.2.2.2.2.2.2.1
  have hs2 := ha.2.2.2.2.2.2.2.2.1; have hs2e := ha.2.2.2.2.2.2.2.2.2; have hqp1m := succ_mul_eq (m / d) m
  clear ha hdiv
  have hTlen : (thm3Fig17Word d m).length = 2 * (m / d) * m := by simp [thm3Fig17Word]
  have hTget : forall x (hx : x < (thm3Fig17Word d m).length),
      (thm3Fig17Word d m)[x]'hx = thm3Fig17Char d m x := by intro x hx; simp [thm3Fig17Word]
  apply isGreedyPhrase_of_succ_not (by omega) (by omega)
  . apply Or.inr
    refine Exists.intro (m - d + 1) (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) ?_)))
    rw [slice_eq_iff _ _ (m - d + 1) (d + (m / d + 2) * (m - d)) (d + (m / d) * (m - d)) (by omega) (by omega)]
    intro u hu; rw [hTget, hTget]; unfold thm3Fig17Char; dsimp only
    have hl1 : Not (m - d + 1 + u < d) := (by omega)
    have hl2 : m - d + 1 + u < d + (m / d + 2) * (m - d) := (by omega)
    have hr1 : Not (d + (m / d + 2) * (m - d) + u < d) := (by omega)
    have hr2 : Not (d + (m / d + 2) * (m - d) + u < d + (m / d + 2) * (m - d)) := (by omega)
    simp only [hl1, hl2, hr1, hr2, ite_false, ite_true]
    by_cases hu1 : u < d - 1
    . have hr3 : d + (m / d + 2) * (m - d) + u < d + (m / d + 2) * (m - d) + (d - 1) := (by omega)
      simp only [hr3, ite_true]
      have hne : Not ((m - d + 1 + u - d) % (m - d) = 0) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [hne]
    . have hr3 : Not (d + (m / d + 2) * (m - d) + u < d + (m / d + 2) * (m - d) + (d - 1)) := (by omega)
      simp only [hr3, ite_false]
      by_cases hu2 : u < d - 1 + (m / d) * (m - d)
      . have hr4 : d + (m / d + 2) * (m - d) + u <
            d + (m / d + 2) * (m - d) + (d - 1) + (m / d) * (m - d) := (by omega)
        simp only [hr4, ite_true]
        have hsub1 : m - d + 1 + u - d = (u - (d - 1)) + (m - d) := (by omega)
        have hsub2 : d + (m / d + 2) * (m - d) + u - (d + (m / d + 2) * (m - d) + (d - 1)) = u - (d - 1) := (by omega)
        rw [hsub1, hsub2, Nat.add_mod_right]
      . have hr4 : Not (d + (m / d + 2) * (m - d) + u <
            d + (m / d + 2) * (m - d) + (d - 1) + (m / d) * (m - d)) := (by omega)
        simp only [hr4, ite_false]
        have hsub' : m - d + 1 + u - d = (m / d + 1) * (m - d) := (by omega); rw [hsub', Nat.mul_mod_left]; simp
  . intro hocc; have := hasPrevOcc_le_length hocc; omega

/-- Exact LZ77 parse size of `scs (thm3Word d m) m d` (Figure 18 of Bille et al., CPM 2024):
`5` when `d = 2` and `m = 4`, and `6` otherwise. -/
theorem thm3Word_scs_lz77Size (d m : Nat) (hd : 2 <= d) (hmd : 2 * d <= m) (hdiv : m % d = 0) :
    lz77Size (scs (thm3Word d m) m d) = if d = 2 /\ m = 4 then 5 else 6 := by
  rw [thm3Word_scs_eq_fig17Word d m hd hmd hdiv]
  have ha := thm3_param_arith d m (m / d) (m - d) hd hmd hdiv rfl rfl
  have hq2 := ha.2.1; have hqL := ha.2.2.1; have hqm_ge := ha.2.2.2.1; have h2qm := ha.2.2.2.2.1
  have hq2L := ha.2.2.2.2.2.1; have hq1L := ha.2.2.2.2.2.2.1; have hs1 := ha.2.2.2.2.2.2.2.1
  have hs2 := ha.2.2.2.2.2.2.2.2.1; have hs2e := ha.2.2.2.2.2.2.2.2.2; have hqp1m := succ_mul_eq (m / d) m
  have hTlen : (thm3Fig17Word d m).length = 2 * (m / d) * m := by simp [thm3Fig17Word]
  have hTget : forall x (hx : x < (thm3Fig17Word d m).length),
      (thm3Fig17Word d m)[x]'hx = thm3Fig17Char d m x := by intro x hx; simp [thm3Fig17Word]
  have htail : IsLZ77ParseFrom (thm3Fig17Word d m) m
      [{ start := m, len := (m / d + 1) * (m - d) },
       { start := d + (m / d + 2) * (m - d), len := d + (m / d) * (m - d) }] := by
    apply IsLZ77ParseFrom.step m ((m / d + 1) * (m - d)) _ (by omega) (thm3Fig17_hg5 d m hd hmd hdiv)
    have hs1' : m + (m / d + 1) * (m - d) = d + (m / d + 2) * (m - d) := (by omega)
    rw [hs1']; apply IsLZ77ParseFrom.step _ (d + (m / d) * (m - d)) [] (by omega) (thm3Fig17_hg6 d m hd hmd hdiv)
    have hs2' : d + (m / d + 2) * (m - d) + (d + (m / d) * (m - d)) = (thm3Fig17Word d m).length := (by omega)
    rw [hs2']; exact IsLZ77ParseFrom.done
  clear ha hdiv
  have hfull := thm3_prefix_parse (thm3Fig17Word d m) d m _ hd hmd (by omega)
    (by
      intro x hx; rw [hTget]; unfold thm3Fig17Char; dsimp only
      by_cases hxd : x < d
      . have hc : x <= d \/ x = m := Or.inl (by omega); simp [hxd, hc]
      . have hxs1 : x < d + (m / d + 2) * (m - d) := (by omega); simp only [hxd, hxs1, ite_false, ite_true]
        by_cases hxeq : x = d
        . simp [hxeq]
        . by_cases hxm : x = m
          . simp [hxm]
          . have hc : Not (x <= d \/ x = m) := (by omega)
            have hne : Not ((x - d) % (m - d) = 0) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp [hc, hne])
    htail
  rw [isLZ77Parse_size hfull]
  by_cases h24 : d = 2 /\ m = 4
  . simp [h24]
  . have hmd2 : Not (m = d + 2) := (by omega); simp [h24, hmd2]

/-- Theorem 3 (Bille et al., CPM 2024): for all `d >= 2`, `m >= 2 * d`, and `m % d = 0`,
there exists a binary string `S` of length `3 * m - d >= m` with `S.length % d = m % d`
such that `|LZ77(SCS(S, m, d))| = |LZ77(S)| - 1`. -/
theorem theorem3_improved_compressibility (d m : Nat) (hd : 2 <= d) (hmd : 2 * d <= m) (hdiv : m % d = 0) :
    exists S : List Nat,
      S.length = 3 * m - d /\ m <= S.length /\ S.length % d = m % d /\
      lz77Size (scs S m d) = lz77Size S - 1 := by
  have ha := thm3_param_arith d m (m / d) (m - d) hd hmd hdiv rfl rfl
  have hqd := ha.1; have hq2 := ha.2.1
  refine Exists.intro (thm3Word d m)
    (And.intro (thm3Word_length d m) (And.intro (by rw [thm3Word_length]; omega) (And.intro ?_ ?_)))
  . rw [thm3Word_length, hdiv]
    have hmul : 3 * m - d = (3 * (m / d) - 1) * d := by
      have h1 := mul_sub_one_add (3 * (m / d)) d (by omega)
      rw [Nat.mul_assoc, hqd] at h1; omega
    rw [hmul, Nat.mul_mod_left]
  . rw [thm3Word_scs_lz77Size d m hd hmd hdiv, thm3Word_lz77Size d m hd hmd]
    by_cases h24 : d = 2 /\ m = 4 <;> simp [h24]

end PNP.BilleFG24UpperAndTightBoundsTheorem
