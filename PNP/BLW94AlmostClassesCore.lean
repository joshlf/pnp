/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.BLW94ProbabilityVsRandomnessCore

/-!
# Book–Lutz–Wagner (1994) `ALMOST` Complexity Classes & Random-Oracle `P = NP` Characterizations

Continuation core module for Ronald V. Book, Jack H. Lutz, and Klaus W. Wagner (1994),
*"An observation on probability versus randomness with applications to complexity classes"*,
*Mathematical Systems Theory* **27**(3):201–209, May 1994 (`doi:10.1007/bf01578842`).

## Contents

1. **Exact Relative-Measure Splitting & `ALMOST(P) = BPP` (Flagship Theorem 2a/2b):**
   Proves `almostP_subset_inBPP` via countable union, `finite_prefix_density`, and
   `lazySim_accepts_count_exact`, establishing both the unconditional equivalence
   `blw94_almost_p_eq_bpp_unconditional` and the computable single-random-oracle equivalence
   `blw94_almost_p_eq_bpp_via_random_oracle` (`BPP = REC ∩ P^R` for every random `R`).
2. **`ALMOST(NP)`, `AM`, `ALMOST(PH)`, & `ALMOST(PSPACE)` Random-Oracle Lifting:**
   Generic effective `Π⁰_1` / `Σ⁰_2` machinery for bounded-locality oracle evaluators, proving
   random-oracle probability-1 equivalences for `NP`, `Σ_k^p`, `PH`, and `PSPACE`, plus
   `blw94_almost_np_oblivious_subset_am` (`ALMOST(NP_oblivious) ⊆ AM`).
3. **Flagship Theorem 3 (`P = NP` / `NP ⊆ BPP` Random-Oracle Collapse Characterizations):**
   Proves random-oracle uselessness (`blw94_fixed_lang_random_uselessness`), the unconditional
   4-way `NP ⊆ BPP ↔ ∃ R random, NP ⊆ P^R` equivalence (`blw94_np_subset_bpp_iff_random_p_hard_for_np`),
   the `P = NP` characterization (`blw94_p_eq_np_iff_random_p_hard_for_np`,
   `blw94_p_eq_np_iff_bpp_and_random_p_hard`), and the `PH` lifting collapse.
-/

namespace PNP.BLW94

open scoped BigOperators

/-! ## Section 1: Relative-Measure Splitting & `ALMOST(P) = BPP` -/

/-- Iterated relative-measure splitting: `relMeasure V p N` equals the average of
`relMeasure V (p ++ t) N` over all `2 ^ d` suffixes `t` of length `d`. -/
theorem relMeasure_split_iter (V : PrefixTest) (p : Prefix) (d N : Nat) :
    relMeasure V p N =
      ((1 : ℚ) / (2 ^ d : ℚ)) *
        ((allWordsOfLen d).map (fun t => relMeasure V (p ++ t) N)).sum := by
  induction d generalizing p with
  | zero =>
    simp [allWordsOfLen]
  | succ d ih =>
    have hsp := relMeasure_split V p N
    rw [ih (p ++ [false]), ih (p ++ [true])] at hsp
    have hmap : ((allWordsOfLen (d + 1)).map (fun t => relMeasure V (p ++ t) N)).sum =
        ((allWordsOfLen d).map (fun t => relMeasure V ((p ++ [false]) ++ t) N)).sum +
        ((allWordsOfLen d).map (fun t => relMeasure V ((p ++ [true]) ++ t) N)).sum := by
      simp only [allWordsOfLen, List.map_append, List.sum_append, List.map_map, Function.comp_def,
        List.append_assoc, List.singleton_append]
    rw [hmap]
    have hpow : (1 : ℚ) / (2 ^ (d + 1) : ℚ) = (1 / 2) * ((1 : ℚ) / (2 ^ d : ℚ)) := by
      rw [pow_succ]; ring
    rw [hpow]
    linarith

/-- Every `relMeasure V w N` is nonnegative. -/
theorem relMeasure_nonneg (V : PrefixTest) (w : Prefix) (N : Nat) :
    0 ≤ relMeasure V w N := by
  unfold relMeasure
  refine Finset.sum_nonneg fun i _ => ?_
  cases hVi : V i with
  | none => simp [optCylRelMeasure]
  | some u => exact cylRelMeasure_nonneg u w

/-- If `V` is pairwise disjoint and every sequence in `Cyl u` is covered by `V` at some index
`< N`, then `relMeasure V u N = 1`. -/
theorem relMeasure_eq_one_of_prefix_covered (V : PrefixTest) (hpd : PairwiseDisjoint V) (N : Nat)
    (u : Prefix)
    (hcov : ∀ A ∈ Cyl u, ∃ i < N, ∃ v, V i = some v ∧ A ∈ Cyl v) :
    relMeasure V u N = 1 := by
  let prev := (List.range N).filterMap V
  let Mlen := prev.foldl (fun acc v => max acc v.length) 0
  let d := Mlen - u.length
  rw [relMeasure_split_iter V u d N]
  have hterm : ∀ t ∈ allWordsOfLen d, relMeasure V (u ++ t) N = 1 := by
    intro t ht
    have htL : t.length = d := (mem_allWordsOfLen_iff d t).mp ht
    have hutLen : Mlen ≤ (u ++ t).length := by simp [htL, d]; omega
    have hLu : ∀ i < N, ∀ v, V i = some v → v.length ≤ (u ++ t).length := fun i hi v hVi =>
      le_trans (foldl_max_ge_mem prev 0 (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, hVi⟩))
        hutLen
    have hAu : ofPrefix (u ++ t) ∈ Cyl u :=
      cyl_subset_of_prefix (List.prefix_append u t) (ofPrefix_mem_cyl (u ++ t))
    obtain ⟨i₀, hi₀, v₀, hVi₀, hAv₀⟩ := hcov (ofPrefix (u ++ t)) hAu
    have hv₀_pre : v₀ <+: u ++ t := by
      have hle := hLu i₀ hi₀ v₀ hVi₀
      rcases (cyl_inter_nonempty_iff v₀ (u ++ t)).mp ⟨ofPrefix (u ++ t), hAv₀, ofPrefix_mem_cyl _⟩ with
        h1 | h2
      · exact h1
      · obtain ⟨s, hs⟩ := h2
        have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length hs
          simp only [List.length_append] at this hle; omega)
        subst hs0; simp at hs; rw [hs]
    unfold relMeasure
    rw [Finset.sum_eq_single i₀]
    · simp [optCylRelMeasure, hVi₀, cylRelMeasure, hv₀_pre]
    · intro j hj hne
      cases hVj : V j with
      | none => rfl
      | some v =>
        have hvL := hLu j (Finset.mem_range.mp hj) v hVj
        have hnot1 : ¬ (v <+: u ++ t) := fun hvu => by
          rcases List.prefix_or_prefix_of_prefix hv₀_pre hvu with h1 | h2
          · exact hpd i₀ j v₀ v hVi₀ hVj hne.symm h1
          · exact hpd j i₀ v v₀ hVj hVi₀ hne h2
        have hnot2 : ¬ (u ++ t <+: v) := fun huv => by
          obtain ⟨s, hs⟩ := huv
          have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by
            have := congrArg List.length hs
            simp only [List.length_append] at this hvL; omega)
          subst hs0; simp at hs; subst hs
          exact hnot1 (List.prefix_refl _)
        simp [optCylRelMeasure, cylRelMeasure, hnot1, hnot2]
    · intro h; exact absurd (Finset.mem_range.mpr hi₀) h
  have hsum : ((allWordsOfLen d).map (fun t => relMeasure V (u ++ t) N)).sum = (2 ^ d : ℚ) := by
    have hmap : (allWordsOfLen d).map (fun t => relMeasure V (u ++ t) N) =
        (allWordsOfLen d).map (fun _ => (1 : ℚ)) := List.map_congr_left hterm
    rw [hmap]
    have hconst : ∀ l : List Prefix, (l.map (fun _ => (1 : ℚ))).sum = (l.length : ℚ) := by
      intro l; induction l with
      | nil => simp
      | cons _ tl ih =>
        rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]; ring
    rw [hconst, allWordsOfLen_length]
    push_cast; rfl
  rw [hsum]
  have hne : (2 : ℚ) ^ d ≠ 0 := by positivity
  field_simp [hne]

/-- If `U` emits `u` at index `i₀`, then `makePrefixFree U` covers all of `Cyl u` within a finite
prefix of indices `< N`. -/
theorem exists_bound_makePrefixFree_covers_cyl (U : PrefixTest) {i₀ : Nat} {u : Prefix}
    (hU : U i₀ = some u) :
    ∃ N : Nat, ∀ A ∈ Cyl u, ∃ n < N, ∃ v, makePrefixFree U n = some v ∧ A ∈ Cyl v := by
  let maxJ := (List.range (i₀ + 1)).foldl (fun acc k =>
    match U k with
    | none => acc
    | some w => max acc (disjointExtensions ((List.range k).filterMap U) w).length) 0
  let N := ((List.range (i₀ + 1)).flatMap fun k =>
    (List.range (maxJ + 1)).map fun j => Nat.pair k j).foldl max 0 + 1
  refine ⟨N, fun A hAu => ?_⟩
  classical
  have hex : ∃ i, ∃ w, U i = some w ∧ A ∈ Cyl w := ⟨i₀, u, hU, hAu⟩
  let k₀ := Nat.find hex
  have hk₀_le : k₀ ≤ i₀ := Nat.find_min' hex ⟨u, hU, hAu⟩
  obtain ⟨w, hUw, hAw⟩ := Nat.find_spec hex
  have hmin : ∀ k < k₀, ∀ v, U k = some v → A ∉ Cyl v := fun k hk v hUv hAv =>
    Nat.find_min hex hk ⟨v, hUv, hAv⟩
  let prev := (List.range k₀).filterMap U
  let M := prev.foldl (fun acc v => max acc v.length) w.length
  let v := takeSeq A M
  have hAv : A ∈ Cyl v := mem_cyl_takeSeq A M
  have hwu : w <+: v := by
    have hMw : w.length ≤ M := foldl_max_ge_init prev w.length
    rcases (cyl_inter_nonempty_iff w v).mp ⟨A, hAw, hAv⟩ with h1 | h2
    · exact h1
    · obtain ⟨s, hs⟩ := h2
      have hvL : v.length = M := takeSeq_length A M
      have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length hs; simp [hvL] at this; omega)
      subst hs0; simp at hs; rw [hs]
  have hnotPrev : ∀ z ∈ prev, ¬ (z <+: v) := by
    intro z hz hzv
    obtain ⟨k, hk, hUk⟩ := List.mem_filterMap.mp hz
    exact hmin k (List.mem_range.mp hk) z hUk (cyl_subset_of_prefix hzv hAv)
  have hvMem : v ∈ disjointExtensions prev w :=
    (mem_disjointExtensions_iff prev w v).mpr ⟨hwu, takeSeq_length A M, hnotPrev⟩
  obtain ⟨j, hj, hvEq⟩ := List.getElem_of_mem hvMem
  have hj_le : j < maxJ + 1 := by
    have hfold_ge : ∀ (l : List Nat) (a : Nat) (k : Nat), k ∈ l →
        (match U k with
          | none => 0
          | some w' => (disjointExtensions ((List.range k).filterMap U) w').length) ≤
        l.foldl (fun acc k => match U k with
          | none => acc
          | some w' => max acc (disjointExtensions ((List.range k).filterMap U) w').length) a := by
      intro l; induction l with
      | nil => intro a k hk; cases hk
      | cons hd tl ih =>
        intro a k hk
        have hstep_ge : ∀ (l' : List Nat) (b : Nat), b ≤ l'.foldl (fun acc k => match U k with
            | none => acc
            | some w' => max acc (disjointExtensions ((List.range k).filterMap U) w').length) b := by
          intro l'; induction l' with
          | nil => intro b; exact le_refl b
          | cons hd' tl' ih' =>
            intro b
            simp only [List.foldl_cons]
            cases U hd' with
            | none => exact ih' b
            | some w' => exact le_trans (le_max_left b _) (ih' _)
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hk with rfl | htl
        · cases U k with
          | none => exact Nat.zero_le _
          | some w' => exact le_trans (le_max_right a _) (hstep_ge tl _)
        · exact ih _ k htl
    have hle := hfold_ge (List.range (i₀ + 1)) 0 k₀ (List.mem_range.mpr (Nat.lt_succ_of_le hk₀_le))
    rw [hUw] at hle
    change (disjointExtensions prev w).length ≤ maxJ at hle
    omega
  have hpair_lt : Nat.pair k₀ j < N := by
    have hmem : Nat.pair k₀ j ∈ (List.range (i₀ + 1)).flatMap fun k =>
        (List.range (maxJ + 1)).map fun j' => Nat.pair k j' :=
      List.mem_flatMap.mpr ⟨k₀, List.mem_range.mpr (Nat.lt_succ_of_le hk₀_le),
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj_le, rfl⟩⟩
    have hle : ∀ (l : List Nat) (a : Nat) (x : Nat), x ∈ l → x ≤ l.foldl max a := by
      intro l; induction l with
      | nil => intro a x hx; cases hx
      | cons hd tl ih =>
        intro a x hx
        have hbase : ∀ (l' : List Nat) (b : Nat), b ≤ l'.foldl max b := by
          intro l'; induction l' with
          | nil => intro b; exact le_refl b
          | cons h' t' ih' =>
            intro b; exact le_trans (le_max_left b h') (ih' _)
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | htl
        · exact le_trans (le_max_right a x) (hbase tl _)
        · exact ih _ x htl
    have := hle _ 0 _ hmem
    omega
  refine ⟨Nat.pair k₀ j, hpair_lt, v, ?_, hAv⟩
  have hUw' : U k₀ = some w := hUw
  dsimp only [makePrefixFree]
  rw [Nat.unpair_pair, hUw']
  change (disjointExtensions prev w)[j]? = some v
  rw [List.getElem?_eq_getElem hj, hvEq]

/-- Helper: counting extensions of `p` of length `Lx` matching `specP = (p[·]?)` and a predicate `P`
equals counting `d`-bit suffixes `t` with `P (p ++ t)` where `p.length + d = Lx`. -/
theorem count_matchesSpec_prefix_eq_suffix (p : Prefix) (Lx d : Nat) (hLx : p.length + d = Lx)
    (P : Prefix → Bool) :
    ((allWordsOfLen Lx).filter (fun w => matchesSpec (fun i => p[i]?) w && P w)).length =
      ((allWordsOfLen d).filter (fun t => P (p ++ t))).length := by
  let specP : Nat → Option Bool := fun i => p[i]?
  have hmatch_iff : ∀ w ∈ allWordsOfLen Lx, matchesSpec specP w = true ↔ p <+: w := by
    intro w hw
    have hwL : w.length = Lx := (mem_allWordsOfLen_iff Lx w).mp hw
    rw [matchesSpec_iff]
    constructor
    · intro h
      refine ⟨w.drop p.length, ?_⟩
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
      by_cases hip : i < p.length
      · have h1 := h i (by omega) p[i] (List.getElem?_eq_getElem hip)
        simp only [List.getD, List.getElem?_eq_getElem (by omega : i < w.length),
          Option.getD_some] at h1
        rw [List.getElem_append_left hip]; exact h1.symm
      · have hge : p.length ≤ i := Nat.le_of_not_lt hip
        rw [List.getElem_append_right hge, List.getElem_drop]
        congr 1; omega
    · rintro ⟨t, rfl⟩ i hi b hsi
      dsimp only [specP] at hsi
      have hip : i < p.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsi; cases hsi
      rw [List.getElem?_eq_getElem hip] at hsi; injection hsi with hsi
      simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some,
        List.getElem_append_left hip, hsi]
  have hsplitLx : allWordsOfLen Lx =
      (allWordsOfLen p.length).flatMap (fun u => (allWordsOfLen d).map (fun t => u ++ t)) := by
    rw [← hLx, allWordsOfLen_add_eq_flatMap]
  have hfilt_flat : ∀ (us : List Prefix), us.Nodup → p ∈ us →
      (∀ u ∈ us, u.length = p.length) →
      ((us.flatMap (fun u => (allWordsOfLen d).map (fun t => u ++ t))).filter
        (fun w => matchesSpec specP w && P w)).length =
      ((allWordsOfLen d).filter (fun t => P (p ++ t))).length := by
    intro us hnd hpIn hulen
    induction us with
    | nil => cases hpIn
    | cons u rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append]
      have hnd' := List.nodup_cons.mp hnd
      have huLen : u.length = p.length := hulen u List.mem_cons_self
      have hrestLen : ∀ u' ∈ rest, u'.length = p.length :=
        fun u' hu' => hulen u' (List.mem_cons_of_mem _ hu')
      rcases List.mem_cons.mp hpIn with rfl | hprest
      · have hrest0 : ((rest.flatMap (fun u' => (allWordsOfLen d).map (fun t => u' ++ t))).filter
            (fun w => matchesSpec specP w && P w)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro w hw hpred
          obtain ⟨u', hu', hw'⟩ := List.mem_flatMap.mp hw
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw'
          have hwMem : u' ++ t ∈ allWordsOfLen Lx :=
            (mem_allWordsOfLen_iff Lx _).mpr (by
              simp [hrestLen u' hu', (mem_allWordsOfLen_iff d t).mp ht, hLx])
          have hpre : p <+: u' ++ t :=
            (hmatch_iff (u' ++ t) hwMem).mp ((Bool.and_eq_true _ _).mp hpred).1
          have hu'p : u' = p := by
            obtain ⟨s, hs⟩ := hpre
            have htake := congrArg (List.take p.length) hs
            rw [List.take_left' (hrestLen u' hu'), List.take_left] at htake
            exact htake.symm
          exact hnd'.1 (hu'p ▸ hu')
        rw [hrest0, Nat.add_zero, List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr fun t ht => ?_
        have hwMem : p ++ t ∈ allWordsOfLen Lx :=
          (mem_allWordsOfLen_iff Lx _).mpr (by
            simp [(mem_allWordsOfLen_iff d t).mp ht, hLx])
        have hmT : matchesSpec specP (p ++ t) = true :=
          (hmatch_iff (p ++ t) hwMem).mpr (List.prefix_append p t)
        simp [hmT]
      · have hu0 : (((allWordsOfLen d).map (fun t => u ++ t)).filter
            (fun w => matchesSpec specP w && P w)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro w hw hpred
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
          have hwMem : u ++ t ∈ allWordsOfLen Lx :=
            (mem_allWordsOfLen_iff Lx _).mpr (by
              simp [huLen, (mem_allWordsOfLen_iff d t).mp ht, hLx])
          have hpre : p <+: u ++ t :=
            (hmatch_iff (u ++ t) hwMem).mp ((Bool.and_eq_true _ _).mp hpred).1
          have hup : u = p := by
            obtain ⟨s, hs⟩ := hpre
            have htake := congrArg (List.take p.length) hs
            rw [List.take_left' huLen, List.take_left] at htake
            exact htake.symm
          exact hnd'.1 (hup ▸ hprest)
        rw [hu0, Nat.zero_add]
        exact ih hnd'.2 hprest hrestLen
  rw [hsplitLx]
  exact hfilt_flat (allWordsOfLen p.length) (allWordsOfLen_nodup p.length)
    ((mem_allWordsOfLen_iff p.length p).mpr rfl)
    (fun u hu => (mem_allWordsOfLen_iff p.length u).mp hu)

/-- Helper: if a countable family of sets indexed by an encodable type `α` covers a full-measure
set `𝒞`, then some member `P a` does not have measure zero. -/
theorem exists_not_hasMeasureZero_of_enc {α : Type} (enc : α → Nat)
    (hInj : Function.Injective enc) (P : α → Set Seq) {𝒞 : Set Seq}
    (hFull : HasFullMeasure 𝒞) (hsub : 𝒞 ⊆ {O : Seq | ∃ a : α, O ∈ P a}) :
    ∃ a : α, ¬ HasMeasureZero (P a) := by
  by_contra hall
  push Not at hall
  classical
  let S : Nat → Set Seq := fun e =>
    if h : ∃ a : α, enc a = e then P (Classical.choose h) else ∅
  have hS0 : ∀ e, HasMeasureZero (S e) := by
    intro e
    by_cases h : ∃ a : α, enc a = e
    · have hEq : S e = P (Classical.choose h) := by simp [S, h]
      rw [hEq]; exact hall (Classical.choose h)
    · have hEq : S e = ∅ := by simp [S, h]
      rw [hEq]
      intro k
      exact ⟨fun _ => none, fun _ => by simp [partialMeasure, optCylMeasure],
        fun _ hA => False.elim hA⟩
  have hU0 : HasMeasureZero (⋃ e, S e) := hasMeasureZero_iUnion hS0
  have hcov : 𝒞 ⊆ ⋃ e, S e := by
    intro O hO
    obtain ⟨a, ha⟩ := hsub hO
    refine Set.mem_iUnion.mpr ⟨enc a, ?_⟩
    have hex : ∃ a' : α, enc a' = enc a := ⟨a, rfl⟩
    have hEq : S (enc a) = P (Classical.choose hex) := by simp [S, hex]
    rw [hEq, hInj (Classical.choose_spec hex)]
    exact ha
  have hAll0 : HasMeasureZero 𝒞 := hasMeasureZero_mono hcov hU0
  obtain ⟨O, hOin, hOnot⟩ := exists_mem_inter_of_hasFullMeasure hFull hAll0
  exact hOnot hOin

/-- Helper: given a bounded-locality evaluator `evalO` whose agreement set `{O | ∀ x, evalO O x = L x}`
is non-null, there exists a finite prefix `p` such that for every input `x`, at least `2/3` of
length-`Lx` extensions `p ++ t` (`Lx = max p.length (lenBound x)`) satisfy
`evalO (ofPrefix (p ++ t)) x = L x`. -/
theorem exists_good_prefix_two_thirds
    (evalO : Seq → Word → Bool) (lenBound : Word → Nat)
    (hloc : ∀ O₁ O₂ x, (∀ i < lenBound x, O₁ i = O₂ i) → evalO O₁ x = evalO O₂ x)
    {L : Lang} (hpos : ¬ HasMeasureZero {O : Seq | ∀ x : Word, evalO O x = L x}) :
    ∃ p : Prefix, ∀ x : Word,
      let Lx := max p.length (lenBound x)
      let d := Lx - p.length
      2 * 2 ^ d ≤
        3 * ((allWordsOfLen d).filter (fun t => decide (evalO (ofPrefix (p ++ t)) x = L x))).length := by
  let badFor (x : Word) : List Prefix :=
    (allWordsOfLen (lenBound x)).filter (fun w => evalO (ofPrefix w) x != L x)
  let U : PrefixTest := fun n =>
    let pr := Nat.unpair n
    (badFor (natToWord pr.1))[pr.2]?
  have hUiff : ∀ O : Seq, (∀ x, evalO O x = L x) ↔ ¬ InOpen U O := by
    intro O
    constructor
    · intro hgood ⟨n, w, hUn, hOw⟩
      let x := natToWord (Nat.unpair n).1
      have hwMem : w ∈ badFor x := List.mem_of_getElem? hUn
      have hwF := List.mem_filter.mp hwMem
      have hwLen : w.length = lenBound x := (mem_allWordsOfLen_iff _ w).mp hwF.1
      have hne : evalO (ofPrefix w) x ≠ L x := by simpa [bne_iff_ne] using hwF.2
      have hEq : evalO (ofPrefix w) x = evalO O x :=
        hloc (ofPrefix w) O x fun i hi => by
          have hi' : i < w.length := by omega
          have hmem := hOw i hi'
          simp only [ofPrefix, List.getD, List.getElem?_eq_getElem hi', Option.getD_some]
          exact hmem.symm
      exact hne (hEq.trans (hgood x))
    · intro hnot x
      by_contra hne
      let w := takeSeq O (lenBound x)
      have hEq : evalO (ofPrefix w) x = evalO O x :=
        hloc (ofPrefix w) O x fun i hi => by
          have hi' : i < w.length := by rw [takeSeq_length]; exact hi
          have hmem := mem_cyl_takeSeq O (lenBound x) i hi'
          simp only [ofPrefix, List.getD, List.getElem?_eq_getElem hi', Option.getD_some]
          exact hmem.symm
      have hwMem : w ∈ badFor x := by
        refine List.mem_filter.mpr ⟨(mem_allWordsOfLen_iff (lenBound x) w).mpr (takeSeq_length O _), ?_⟩
        simp [hEq, hne]
      obtain ⟨j, hj, hEqw⟩ := List.getElem_of_mem hwMem
      apply hnot
      refine ⟨Nat.pair (wordToNat x) j, w, ?_, mem_cyl_takeSeq O (lenBound x)⟩
      simp [U, natToWord_wordToNat, List.getElem?_eq_getElem hj, hEqw]
  let V := makePrefixFree U
  have hVpos : ¬ HasMeasureZero {O : Seq | ¬ InOpen V O} := by
    intro h0; apply hpos
    refine hasMeasureZero_mono (fun O hO => ?_) h0
    change ¬ InOpen V O
    rw [inOpen_makePrefixFree_iff]
    exact (hUiff O).mp hO
  obtain ⟨p, hp⟩ := finite_prefix_density V (makePrefixFree_pairwiseDisjoint U) hVpos
    ((1 : ℚ) / 3) (by norm_num)
  refine ⟨p, fun x => ?_⟩
  let qL := lenBound x
  let Lx := max p.length qL
  let d := Lx - p.length
  have hexN_bad : ∀ t ∈ allWordsOfLen d, evalO (ofPrefix (p ++ t)) x ≠ L x →
      ∃ N : Nat, ∀ A ∈ Cyl (p ++ t), ∃ n < N, ∃ v, V n = some v ∧ A ∈ Cyl v := by
    intro t ht hbad
    have htL : t.length = d := (mem_allWordsOfLen_iff d t).mp ht
    have hptL : (p ++ t).length = Lx := by simp [htL]; omega
    let u := (p ++ t).take qL
    have huL : u.length = qL := by rw [List.length_take]; omega
    have hu_acc : evalO (ofPrefix u) x = evalO (ofPrefix (p ++ t)) x :=
      hloc (ofPrefix u) (ofPrefix (p ++ t)) x fun i hi => by
        have hi1 : i < u.length := by omega
        have hi2 : i < (p ++ t).length := by omega
        simp only [ofPrefix, List.getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
          Option.getD_some, u, List.getElem_take]
    have huMem : u ∈ badFor x := by
      refine List.mem_filter.mpr ⟨(mem_allWordsOfLen_iff qL u).mpr huL, ?_⟩
      simp [hu_acc, hbad]
    obtain ⟨j, hj, hEqu⟩ := List.getElem_of_mem huMem
    have hUi : U (Nat.pair (wordToNat x) j) = some u := by
      simp [U, natToWord_wordToNat, List.getElem?_eq_getElem hj, hEqu]
    obtain ⟨N, hN⟩ := exists_bound_makePrefixFree_covers_cyl U hUi
    refine ⟨N, fun A hA => hN A (cyl_subset_of_prefix (List.take_prefix qL (p ++ t)) hA)⟩
  let badT := (allWordsOfLen d).filter (fun t => decide (evalO (ofPrefix (p ++ t)) x ≠ L x))
  have hexN_all : ∃ N : Nat, ∀ t ∈ badT,
      ∀ A ∈ Cyl (p ++ t), ∃ n < N, ∃ v, V n = some v ∧ A ∈ Cyl v := by
    have haux : ∀ l : List Prefix, (∀ t ∈ l, t ∈ allWordsOfLen d ∧
        evalO (ofPrefix (p ++ t)) x ≠ L x) →
        ∃ N : Nat, ∀ t ∈ l, ∀ A ∈ Cyl (p ++ t), ∃ n < N, ∃ v, V n = some v ∧ A ∈ Cyl v := by
      intro l; induction l with
      | nil => intro _; exact ⟨0, fun _ h => by cases h⟩
      | cons t tl ih =>
        intro hall
        have ht := hall t List.mem_cons_self
        obtain ⟨N1, hN1⟩ := hexN_bad t ht.1 ht.2
        obtain ⟨N2, hN2⟩ := ih (fun t' ht' => hall t' (List.mem_cons_of_mem _ ht'))
        refine ⟨max N1 N2, fun t' ht' A hA => ?_⟩
        rcases List.mem_cons.mp ht' with rfl | htl
        · obtain ⟨n, hn, v, hVn, hAv⟩ := hN1 A hA
          exact ⟨n, lt_of_lt_of_le hn (le_max_left _ _), v, hVn, hAv⟩
        · obtain ⟨n, hn, v, hVn, hAv⟩ := hN2 t' htl A hA
          exact ⟨n, lt_of_lt_of_le hn (le_max_right _ _), v, hVn, hAv⟩
    exact haux badT fun t ht =>
      ⟨(List.mem_filter.mp ht).1, of_decide_eq_true (List.mem_filter.mp ht).2⟩
  obtain ⟨Nall, hNall⟩ := hexN_all
  have hsum_ge : (badT.length : ℚ) ≤
      ((allWordsOfLen d).map (fun t => relMeasure V (p ++ t) Nall)).sum := by
    have hle : ∀ l : List Prefix,
        (∀ t ∈ l, evalO (ofPrefix (p ++ t)) x ≠ L x → relMeasure V (p ++ t) Nall = 1) →
        ((l.filter (fun t => decide (evalO (ofPrefix (p ++ t)) x ≠ L x))).length : ℚ) ≤
        (l.map (fun t => relMeasure V (p ++ t) Nall)).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons t tl ih =>
        intro h1
        have htl := ih (fun t' ht' hb => h1 t' (List.mem_cons_of_mem _ ht') hb)
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hb : evalO (ofPrefix (p ++ t)) x ≠ L x
        · have hrel1 := h1 t List.mem_cons_self hb
          simp only [decide_eq_true hb, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one,
            hrel1]
          linarith
        · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte]
          have hnn := relMeasure_nonneg V (p ++ t) Nall
          linarith
    exact hle (allWordsOfLen d) fun t ht hb =>
      relMeasure_eq_one_of_prefix_covered V (makePrefixFree_pairwiseDisjoint U) Nall (p ++ t)
        (hNall t (List.mem_filter.mpr ⟨ht, decide_eq_true hb⟩))
  have hrel_le : relMeasure V p Nall ≤ (1 : ℚ) / 3 := hp Nall
  rw [relMeasure_split_iter V p d Nall] at hrel_le
  have hbad_le : 3 * badT.length ≤ 2 ^ d := by
    have hq : (badT.length : ℚ) * 3 ≤ (2 ^ d : ℚ) := by
      have hposD : (0 : ℚ) < (2 ^ d : ℚ) := by positivity
      have h1 : ((1 : ℚ) / (2 ^ d : ℚ)) * (badT.length : ℚ) ≤ (1 : ℚ) / 3 :=
        le_trans (mul_le_mul_of_nonneg_left hsum_ge (by positivity)) hrel_le
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hposD)
      have hne : (2 : ℚ) ^ d ≠ 0 := by positivity
      field_simp [hne] at h2
      linarith
    have hq' : ((3 * badT.length : Nat) : ℚ) ≤ ((2 ^ d : Nat) : ℚ) := by push_cast; linarith
    exact Nat.cast_le.mp hq'
  let goodT := (allWordsOfLen d).filter (fun t => decide (evalO (ofPrefix (p ++ t)) x = L x))
  have hpart : goodT.length + badT.length = 2 ^ d := by
    have hsp := length_filter_split_bool (allWordsOfLen d) (fun _ => true)
      (fun t => decide (evalO (ofPrefix (p ++ t)) x = L x))
    have hAll : ((allWordsOfLen d).filter (fun _ => true)).length = 2 ^ d := by
      have : (allWordsOfLen d).filter (fun _ => true) = allWordsOfLen d := by
        induction allWordsOfLen d <;> simp [*]
      rw [this, allWordsOfLen_length]
    have hF : ((allWordsOfLen d).filter
        (fun t => true && !decide (evalO (ofPrefix (p ++ t)) x = L x))).length =
        badT.length := by
      congr 1; refine List.filter_congr fun t _ => ?_; simp
    have hT : ((allWordsOfLen d).filter
        (fun t => true && decide (evalO (ofPrefix (p ++ t)) x = L x))).length =
        goodT.length := by
      simp only [Bool.true_and, goodT]
    rw [hAll, hF, hT] at hsp; omega
  change 2 * 2 ^ d ≤ 3 * goodT.length
  omega

/-- **Inclusion `ALMOST(P) ⊆ BPP` (`almostP_subset_inBPP`):**
Every language `L` decided in `P^O` for measure-`1` many oracles `O` lies in `BPP`. -/
theorem almostP_subset_inBPP {L : Lang} (hFull : HasFullMeasure {O : Seq | OracleInP O L}) :
    InBPP L := by
  obtain ⟨M, hMpos⟩ := exists_not_hasMeasureZero_of_enc encodeOracleWordProg
    encodeOracleWordProg_injective (fun M => {O : Seq | ∀ x, M.accepts O x = L x}) hFull
    (fun _ h => h)
  obtain ⟨p, hp⟩ := exists_good_prefix_two_thirds M.accepts
    (fun x => 2 ^ (M.queryLen.eval x.length + 1))
    (fun O₁ O₂ x h => by
      unfold OracleWordProg.accepts; congr 1; exact M.eval_congr_prefix O₁ O₂ x h)
    hMpos
  let B : WordProg :=
    .lazySim M.queryBound M.queryLen M.initState M.makeQuery M.stepState M.finishOut p
  refine ⟨B, M.queryBound, fun x => ?_⟩
  let qL := 2 ^ (M.queryLen.eval x.length + 1)
  let Lx := max p.length qL
  let d := Lx - p.length
  have hLx_eq : p.length + d = Lx := by omega
  have hgood_ge := hp x
  dsimp only at hgood_ge
  have hgood_eq := count_matchesSpec_prefix_eq_suffix p Lx d hLx_eq
    (fun w => decide (M.accepts (ofPrefix w) x = L x))
  have hcount := lazySim_accepts_count_exact M p x (L x) Lx (le_max_left _ _) (le_max_right _ _)
  dsimp only at hcount
  rw [hgood_eq] at hcount
  have hpowLx : 2 ^ Lx = 2 ^ p.length * 2 ^ d := by rw [← Nat.pow_add, hLx_eq]
  have hscaled : 2 * 2 ^ (M.queryBound.eval x.length) * 2 ^ Lx ≤
      3 * countTrueWords (M.queryBound.eval x.length)
        (fun coins => decide (B.accepts (pairWord x coins) = L x)) * 2 ^ Lx := by
    calc 2 * 2 ^ (M.queryBound.eval x.length) * 2 ^ Lx
        = (2 * 2 ^ d) * 2 ^ (M.queryBound.eval x.length + p.length) := by
          rw [hpowLx, Nat.pow_add]; ring
      _ ≤ (3 * ((allWordsOfLen d).filter
            (fun t => decide (M.accepts (ofPrefix (p ++ t)) x = L x))).length) *
            2 ^ (M.queryBound.eval x.length + p.length) :=
          Nat.mul_le_mul_right _ hgood_ge
      _ = 3 * (((allWordsOfLen d).filter
            (fun t => decide (M.accepts (ofPrefix (p ++ t)) x = L x))).length *
            2 ^ (M.queryBound.eval x.length + p.length)) := by ring
      _ = 3 * (countTrueWords (M.queryBound.eval x.length)
            (fun coins => decide (B.accepts (pairWord x coins) = L x)) * 2 ^ Lx) := by
          rw [← hcount]
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hscaled (Nat.pow_pos (by omega : 0 < 2))

/-- Helper: `Computable` for parameterized list fold via `Computable.nat_rec`. -/
theorem computable_list_fold_natRec {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    (dflt : β) (init : α → γ) (step : (α × β) × γ → γ)
    (hinit : Computable init) (hstep : Computable step) :
    Computable (fun p : α × List β =>
      p.2.foldl (fun acc b => step ((p.1, b), acc)) (init p.1)) := by
  have hcode : Computable (fun p : α × List β =>
      Nat.rec (motive := fun _ => γ) (init p.1)
        (fun i acc => step ((p.1, p.2.getD i dflt), acc)) p.2.length) := by
    have hget : Computable (fun q : (α × List β) × Nat × γ => q.1.2.getD q.2.1 dflt) :=
      (Primrec.list_getD dflt).to_comp.comp
        (Computable.snd.comp Computable.fst) (Computable.fst.comp Computable.snd)
    have hst : Computable (fun q : (α × List β) × Nat × γ =>
        step ((q.1.1, q.1.2.getD q.2.1 dflt), q.2.2)) :=
      hstep.comp (Computable.pair (Computable.pair (Computable.fst.comp Computable.fst) hget)
        (Computable.snd.comp Computable.snd))
    exact @Computable.nat_rec (α × List β) γ _ _
      (fun p => p.2.length) (fun p => init p.1)
      (fun p q => step ((p.1, p.2.getD q.1 dflt), q.2))
      (Primrec.list_length.to_comp.comp Computable.snd)
      (hinit.comp Computable.fst) (Computable.to₂ hst)
  refine hcode.of_eq fun ⟨a, l⟩ => ?_
  have hgen : ∀ k ≤ l.length,
      Nat.rec (motive := fun _ => γ) (init a)
        (fun i acc => step ((a, l.getD i dflt), acc)) k =
      (l.take k).foldl (fun acc b => step ((a, b), acc)) (init a) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      dsimp only
      rw [ih (Nat.le_of_succ_le hk)]
      have hlt : k < l.length := by omega
      have hget : l.getD k dflt = l[k]'hlt := by simp [List.getD, List.getElem?_eq_getElem hlt]
      rw [hget, List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
  simpa [List.take_length] using hgen l.length (le_refl _)

/-- Helper: `Computable` for `List.filter` with a computable binary predicate. -/
theorem computable_list_filter_param {α β : Type} [Primcodable α] [Primcodable β]
    (dflt : β) {f : α × β → Bool} (hf : Computable f) :
    Computable (fun p : α × List β => p.2.filter (fun b => f (p.1, b))) := by
  have hstep : Computable (fun q : (α × β) × List β =>
      if f q.1 then q.2 ++ [q.1.2] else q.2) :=
    (Computable.cond (hf.comp Computable.fst)
      (Primrec.list_append.to_comp.comp Computable.snd
        (Primrec.list_cons.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const [])))
      Computable.snd).of_eq fun q => by cases f q.1 <;> rfl
  have hfold := computable_list_fold_natRec (α := α) (β := β) (γ := List β)
    dflt (fun _ => []) (fun q => if f q.1 then q.2 ++ [q.1.2] else q.2)
    (Computable.const []) hstep
  refine hfold.of_eq fun ⟨a, l⟩ => ?_
  have haux : ∀ (xs acc : List β),
      xs.foldl (fun acc b => if f (a, b) then acc ++ [b] else acc) acc =
      acc ++ xs.filter (fun b => f (a, b)) := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.filter_cons]
      cases hfa : f (a, hd) with
      | true => simpa [List.append_assoc] using ih (acc ++ [hd])
      | false => simpa using ih acc
  simpa using haux l []

/-- Generic effective `Π⁰_1` constructor for any computable bounded-locality oracle evaluator
agreeing with a computable language `L`. -/
theorem isEffectivePi01_of_bounded_eval
    (evalO : Seq → Word → Bool) (lenBound : Word → Nat)
    (hloc : ∀ O₁ O₂ x, (∀ i < lenBound x, O₁ i = O₂ i) → evalO O₁ x = evalO O₂ x)
    (hcompLen : Computable lenBound)
    (hcompEval : Computable (fun p : Prefix × Word => evalO (ofPrefix p.1) p.2))
    {L : Lang} (hL : IsComputableLang L) :
    IsEffectivePi01 {O : Seq | ∀ x : Word, evalO O x = L x} := by
  let badFor (x : Word) : List Prefix :=
    (allWordsOfLen (lenBound x)).filter (fun w => evalO (ofPrefix w) x != L x)
  let U : PrefixTest := fun n =>
    let pr := Nat.unpair n
    (badFor (natToWord pr.1))[pr.2]?
  have hbadComp : Computable badFor := by
    let f : Word × Prefix → Bool := fun p => evalO (ofPrefix p.2) p.1 != L p.1
    have hf : Computable f := by
      have hxor : Primrec₂ (fun (a b : Bool) => a != b) :=
        Primrec₂.mk ((Primrec.cond Primrec.fst (Primrec.not.comp Primrec.snd) Primrec.snd).of_eq
          fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)
      exact hxor.to_comp.comp
        (hcompEval.comp (Computable.pair Computable.snd Computable.fst))
        (hL.comp Computable.fst)
    have hfilt := computable_list_filter_param (α := Word) (β := Prefix) [] hf
    exact hfilt.comp (Computable.pair Computable.id (primrec_allWordsOfLen.to_comp.comp hcompLen))
  have hUcomp : IsComputablePrefixTest U := by
    refine isComputablePrefixTest_of_computable U ?_
    have hget : Computable U :=
      Primrec.list_getElem?.to_comp.comp
        (hbadComp.comp (primrec_natToWord.to_comp.comp (Computable.fst.comp Primrec.unpair.to_comp)))
        (Computable.snd.comp Primrec.unpair.to_comp)
    exact primrec_encodeOptPrefix.to_comp.comp hget
  refine ⟨U, hUcomp, fun O => ?_⟩
  constructor
  · intro hgood ⟨n, w, hUn, hOw⟩
    let x := natToWord (Nat.unpair n).1
    have hwMem : w ∈ badFor x := List.mem_of_getElem? hUn
    have hwF := List.mem_filter.mp hwMem
    have hwLen : w.length = lenBound x := (mem_allWordsOfLen_iff _ w).mp hwF.1
    have hne : evalO (ofPrefix w) x ≠ L x := by simpa [bne_iff_ne] using hwF.2
    have hEq : evalO (ofPrefix w) x = evalO O x :=
      hloc (ofPrefix w) O x fun i hi => by
        have hi' : i < w.length := by omega
        have hmem := hOw i hi'
        simp only [ofPrefix, List.getD, List.getElem?_eq_getElem hi', Option.getD_some]
        exact hmem.symm
    exact hne (hEq.trans (hgood x))
  · intro hnot x
    by_contra hne
    let w := takeSeq O (lenBound x)
    have hEq : evalO (ofPrefix w) x = evalO O x :=
      hloc (ofPrefix w) O x fun i hi => by
        have hi' : i < w.length := by rw [takeSeq_length]; exact hi
        have hmem := mem_cyl_takeSeq O (lenBound x) i hi'
        simp only [ofPrefix, List.getD, List.getElem?_eq_getElem hi', Option.getD_some]
        exact hmem.symm
    have hwMem : w ∈ badFor x := by
      refine List.mem_filter.mpr ⟨(mem_allWordsOfLen_iff (lenBound x) w).mpr (takeSeq_length O _), ?_⟩
      simp [hEq, hne]
    obtain ⟨j, hj, hEqw⟩ := List.getElem_of_mem hwMem
    apply hnot
    refine ⟨Nat.pair (wordToNat x) j, w, ?_, mem_cyl_takeSeq O (lenBound x)⟩
    simp [U, natToWord_wordToNat, List.getElem?_eq_getElem hj, hEqw]

/-- Generic effective `Σ⁰_2` constructor for a countable union of effective `Π⁰_1` classes indexed
by an encodable type `α`. -/
theorem isEffectiveSigma02_of_enc {α : Type} (enc : α → Nat)
    (hInj : Function.Injective enc) (P : α → Set Seq) (hPi : ∀ a, IsEffectivePi01 (P a)) :
    IsEffectiveSigma02 {O : Seq | ∃ a : α, O ∈ P a} := by
  classical
  let S : Nat → Set Seq := fun e =>
    if h : ∃ a : α, enc a = e then P (Classical.choose h) else ∅
  refine ⟨S, fun e => ?_, ?_⟩
  · by_cases h : ∃ a : α, enc a = e
    · have hEq : S e = P (Classical.choose h) := by simp [S, h]
      rw [hEq]; exact hPi (Classical.choose h)
    · have hEq : S e = ∅ := by simp [S, h]
      rw [hEq]
      refine ⟨fun _ => some [],
        isComputablePrefixTest_of_computable _ (Computable.const (encodeOptPrefix (some []))),
        fun _ => ⟨False.elim, fun hnot => absurd ⟨0, [], rfl, fun _ hi => by simp at hi⟩ hnot⟩⟩
  · ext O
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨enc a, ?_⟩
      have hex : ∃ a' : α, enc a' = enc a := ⟨a, rfl⟩
      have hEq : S (enc a) = P (Classical.choose hex) := by simp [S, hex]
      rw [hEq, hInj (Classical.choose_spec hex)]
      exact ha
    · rintro ⟨e, hOe⟩
      by_cases h : ∃ a : α, enc a = e
      · have hEq : S e = P (Classical.choose h) := by simp [S, h]
        rw [hEq] at hOe
        exact ⟨Classical.choose h, hOe⟩
      · have hEq : S e = ∅ := by simp [S, h]
        rw [hEq] at hOe
        exact False.elim hOe

/-- For every computable language `L`, the oracle class `{O | OracleInP O L}` is effective `Σ⁰_2`. -/
theorem isEffectiveSigma02_oracleInP {L : Lang} (hL : IsComputableLang L) :
    IsEffectiveSigma02 {O : Seq | OracleInP O L} :=
  isEffectiveSigma02_of_enc encodeOracleWordProg encodeOracleWordProg_injective
    (fun M => {O : Seq | ∀ x, M.accepts O x = L x}) fun M =>
    isEffectivePi01_of_bounded_eval M.accepts (fun x => 2 ^ (M.queryLen.eval x.length + 1))
      (fun O₁ O₂ x h => by unfold OracleWordProg.accepts; congr 1; exact M.eval_congr_prefix O₁ O₂ x h)
      (primrec_nat_pow.to_comp.comp (Computable.const 2)
        (Primrec.succ.to_comp.comp
          ((primrec_polyBound_eval M.queryLen).to_comp.comp Primrec.list_length.to_comp)))
      (primrec_oracleWordProg_accepts_prefix M).to_comp
      hL

/-- **Flagship Theorem 2a (`blw94_almost_p_eq_bpp_unconditional`):**
Unconditionally for every language `L`, `L ∈ BPP` iff `μ({O | L ∈ P^O}) = 1` iff
`L ∈ P^R` for every algorithmically random oracle `R`. -/
theorem blw94_almost_p_eq_bpp_unconditional (L : Lang) :
    (InBPP L ↔ HasFullMeasure {O : Seq | OracleInP O L}) ∧
    (HasFullMeasure {O : Seq | OracleInP O L} ↔ ∀ R : Seq, IsRandomOracle R → OracleInP R L) := by
  have h1 : InBPP L ↔ HasFullMeasure {O : Seq | OracleInP O L} :=
    ⟨inBPP_subset_almostP, almostP_subset_inBPP⟩
  have h2 : HasFullMeasure {O : Seq | OracleInP O L} ↔
      ∀ R : Seq, IsRandomOracle R → OracleInP R L :=
    ⟨fun hFull _ hR => inBPP_subset_oracleInP_of_random (almostP_subset_inBPP hFull) hR,
     fun hall => hasFullMeasure_mono (fun R hR => hall R hR) hasFullMeasure_random⟩
  exact ⟨h1, h2⟩

/-- **Flagship Theorem 2b (`blw94_almost_p_eq_bpp_via_random_oracle` — Book–Lutz–Wagner 1994):**
For every computable language `L`, four characterizations coincide:
1. `L ∈ BPP`;
2. `L ∈ ALMOST(P)` (`HasFullMeasure {O | OracleInP O L}`);
3. There exists an algorithmically random oracle `R` with `L ∈ P^R`;
4. For every algorithmically random oracle `R`, `L ∈ P^R`. -/
theorem blw94_almost_p_eq_bpp_via_random_oracle {L : Lang} (hL : IsComputableLang L) :
    (InBPP L ↔ HasFullMeasure {O : Seq | OracleInP O L}) ∧
    (HasFullMeasure {O : Seq | OracleInP O L} ↔ ∃ R : Seq, IsRandomOracle R ∧ OracleInP R L) ∧
    (HasFullMeasure {O : Seq | OracleInP O L} ↔ ∀ R : Seq, IsRandomOracle R → OracleInP R L) := by
  have hUncond := blw94_almost_p_eq_bpp_unconditional L
  have hBLW := blw94_prob_one_iff_all_random
    (oracleInP_closedUnderFiniteVariations L)
    (oracleInP_closedUnderPrefixShifts L)
    (isEffectiveSigma02_oracleInP hL)
  exact ⟨hUncond.1, hBLW.1, hUncond.2⟩

/-- **Book–Lutz–Wagner (1994) Single-Random-Oracle `BPP` Theorem (`BPP = REC ∩ P^R`):**
For every fixed algorithmically random oracle `R`, `InBPP L ↔ IsComputableLang L ∧ OracleInP R L`. -/
theorem blw94_bpp_eq_rec_inter_oracleInP_random {R : Seq} (hR : IsRandomOracle R) (L : Lang) :
    InBPP L ↔ IsComputableLang L ∧ OracleInP R L := by
  constructor
  · intro hBPP
    exact ⟨inBPP_isComputableLang hBPP, inBPP_subset_oracleInP_of_random hBPP hR⟩
  · rintro ⟨hComp, hPR⟩
    have h := blw94_almost_p_eq_bpp_via_random_oracle hComp
    exact h.1.mpr (h.2.1.mpr ⟨R, hR, hPR⟩)

/-! ## Section 2: `ALMOST(NP)`, `AM`, `ALMOST(PH)`, & `ALMOST(PSPACE)` Random-Oracle Lifting -/

/-- Exact length formula for `pairWord u v`. -/
theorem length_pairWord (u v : Word) : (pairWord u v).length = 2 * u.length + 2 + v.length := by
  simp [pairWord]

/-- Helper: `Computable` for `List.any` with a computable binary predicate. -/
theorem computable_list_any {α β : Type} [Primcodable α] [Primcodable β] (dflt : β)
    {f : α × β → Bool} (hf : Computable f) :
    Computable (fun p : α × List β => p.2.any (fun b => f (p.1, b))) := by
  have hstep : Computable (fun q : (α × β) × Bool => q.2 || f q.1) :=
    Primrec.or.to_comp.comp Computable.snd (hf.comp Computable.fst)
  have hfold := computable_list_fold_natRec (α := α) (β := β) (γ := Bool)
    dflt (fun _ => false) (fun q => q.2 || f q.1) (Computable.const false) hstep
  refine hfold.of_eq fun ⟨a, l⟩ => ?_
  have haux : ∀ (xs : List β) (acc : Bool),
      xs.foldl (fun acc b => acc || f (a, b)) acc = (acc || xs.any (fun b => f (a, b))) := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc; simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]
  simpa using haux l false

/-- Helper: `Computable` for `List.all` with a computable binary predicate. -/
theorem computable_list_all {α β : Type} [Primcodable α] [Primcodable β] (dflt : β)
    {f : α × β → Bool} (hf : Computable f) :
    Computable (fun p : α × List β => p.2.all (fun b => f (p.1, b))) := by
  have hstep : Computable (fun q : (α × β) × Bool => q.2 && f q.1) :=
    Primrec.and.to_comp.comp Computable.snd (hf.comp Computable.fst)
  have hfold := computable_list_fold_natRec (α := α) (β := β) (γ := Bool)
    dflt (fun _ => true) (fun q => q.2 && f q.1) (Computable.const true) hstep
  refine hfold.of_eq fun ⟨a, l⟩ => ?_
  have haux : ∀ (xs : List β) (acc : Bool),
      xs.foldl (fun acc b => acc && f (a, b)) acc = (acc && xs.all (fun b => f (a, b))) := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc; simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]
  simpa using haux l true

/-- Exact Boolean evaluator for a nondeterministic oracle machine `(M, wBound)`. -/
def npOracleEval (M : OracleWordProg) (wBound : PolyBound) (O : Seq) (x : Word) : Bool :=
  (allWordsOfLen (wBound.eval x.length)).any (fun w => M.accepts O (pairWord x w))

/-- `npOracleEval M wBound O x = true` iff there exists a `wBound(|x|)`-bit witness `w` accepted by
`M` with oracle `O`. -/
theorem npOracleEval_eq_true_iff (M : OracleWordProg) (wBound : PolyBound) (O : Seq) (x : Word) :
    npOracleEval M wBound O x = true ↔
      ∃ w : Word, w.length = wBound.eval x.length ∧ M.accepts O (pairWord x w) = true := by
  unfold npOracleEval
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w, hw, hacc⟩
    exact ⟨w, (mem_allWordsOfLen_iff _ w).mp hw, hacc⟩
  · rintro ⟨w, hwL, hacc⟩
    exact ⟨w, (mem_allWordsOfLen_iff _ w).mpr hwL, hacc⟩

/-- For every computable language `L`, the oracle class `{O | OracleInNP O L}` is effective `Σ⁰_2`. -/
theorem isEffectiveSigma02_oracleInNP {L : Lang} (hL : IsComputableLang L) :
    IsEffectiveSigma02 {O : Seq | OracleInNP O L} := by
  let enc : OracleWordProg × PolyBound → Nat := fun p =>
    Nat.pair (encodeOracleWordProg p.1) (encodePolyBound p.2)
  have hInj : Function.Injective enc := fun ⟨M1, b1⟩ ⟨M2, b2⟩ h => by
    have h1 := congrArg Nat.unpair h
    simp only [enc, Nat.unpair_pair, Prod.mk.injEq] at h1
    exact Prod.ext (encodeOracleWordProg_injective h1.1) (encodePolyBound_injective h1.2)
  have hEq : {O : Seq | OracleInNP O L} =
      {O : Seq | ∃ p : OracleWordProg × PolyBound, ∀ x, npOracleEval p.1 p.2 O x = L x} := by
    ext O
    constructor
    · rintro ⟨M, wBound, hM⟩
      refine ⟨(M, wBound), fun x => ?_⟩
      apply Bool.eq_iff_iff.mpr
      exact (npOracleEval_eq_true_iff M wBound O x).trans (hM x).symm
    · rintro ⟨⟨M, wBound⟩, hM⟩
      refine ⟨M, wBound, fun x => ?_⟩
      rw [← hM x]
      exact npOracleEval_eq_true_iff M wBound O x
  rw [hEq]
  refine isEffectiveSigma02_of_enc enc hInj
    (fun p => {O : Seq | ∀ x, npOracleEval p.1 p.2 O x = L x}) fun ⟨M, wBound⟩ => ?_
  let qLenBound : Word → Nat := fun x =>
    2 ^ (M.queryLen.eval (2 * x.length + 2 + wBound.eval x.length) + 1)
  refine isEffectivePi01_of_bounded_eval (npOracleEval M wBound) qLenBound ?_ ?_ ?_ hL
  · intro O₁ O₂ x h
    unfold npOracleEval
    have haux : ∀ l : List Word, (∀ w ∈ l, w.length = wBound.eval x.length) →
        l.any (fun w => M.accepts O₁ (pairWord x w)) =
        l.any (fun w => M.accepts O₂ (pairWord x w)) := by
      intro l hl; induction l with
      | nil => rfl
      | cons w tl ih =>
        simp only [List.any_cons]
        have hw : w.length = wBound.eval x.length := hl w List.mem_cons_self
        have h1 : M.accepts O₁ (pairWord x w) = M.accepts O₂ (pairWord x w) := by
          unfold OracleWordProg.accepts; congr 1
          refine M.eval_congr_prefix O₁ O₂ (pairWord x w) fun i hi => h i ?_
          have hlen : (pairWord x w).length = 2 * x.length + 2 + wBound.eval x.length := by
            rw [length_pairWord, hw]
          rwa [hlen] at hi
        rw [h1, ih (fun w' hw' => hl w' (List.mem_cons_of_mem _ hw'))]
    exact haux (allWordsOfLen (wBound.eval x.length))
      (fun w hw => (mem_allWordsOfLen_iff _ w).mp hw)
  · exact primrec_nat_pow.to_comp.comp (Computable.const 2)
      (Primrec.succ.to_comp.comp ((primrec_polyBound_eval M.queryLen).to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp
            (Primrec.nat_mul.to_comp.comp (Computable.const 2) Primrec.list_length.to_comp)
            (Computable.const 2))
          ((primrec_polyBound_eval wBound).to_comp.comp Primrec.list_length.to_comp))))
  · have hpred : Computable (fun q : (Prefix × Word) × Word =>
        M.accepts (ofPrefix q.1.1) (pairWord q.1.2 q.2)) :=
      (primrec_oracleWordProg_accepts_prefix M).to_comp.comp
        (Computable.fst.comp Computable.fst)
        (primrec_pairWord.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
    exact (computable_list_any ([] : Word) hpred).comp
      (Computable.pair Computable.id
        (primrec_allWordsOfLen.to_comp.comp
          ((primrec_polyBound_eval wBound).to_comp.comp
            (Primrec.list_length.to_comp.comp Computable.snd))))

/-- **Book–Lutz–Wagner (1994) `ALMOST(NP)` Random-Oracle Equivalence:**
For every computable language `L`, `μ({O | L ∈ NP^O}) = 1` iff `∃ R` random with `L ∈ NP^R`
iff `∀ R` random, `L ∈ NP^R`. -/
theorem blw94_almost_np_via_random_oracle {L : Lang} (hL : IsComputableLang L) :
    (HasFullMeasure {O : Seq | OracleInNP O L} ↔ ∃ R : Seq, IsRandomOracle R ∧ OracleInNP R L) ∧
    (HasFullMeasure {O : Seq | OracleInNP O L} ↔ ∀ R : Seq, IsRandomOracle R → OracleInNP R L) :=
  blw94_prob_one_iff_all_random
    (oracleInNP_closedUnderFiniteVariations L)
    (oracleInNP_closedUnderPrefixShifts L)
    (isEffectiveSigma02_oracleInNP hL)

/-- Witness-oblivious relativized `NP^O` (`OracleInNPOblivious O L`):
an adaptive oracle machine `Q` makes polynomial-many oracle queries depending only on `x` (producing
state `Q.eval O x`), and a deterministic verifier `V` checks `V.accepts (pairWord x (pairWord (Q.eval O x) w))`
over `wBound(|x|)`-bit witnesses `w`. -/
def OracleInNPOblivious (O : Seq) (L : Lang) : Prop :=
  ∃ (Q : OracleWordProg) (V : WordProg) (wBound : PolyBound), ∀ x : Word,
    (allWordsOfLen (wBound.eval x.length)).any
      (fun w => V.accepts (pairWord x (pairWord (Q.eval O x) w))) = L x

/-- **Inclusion `ALMOST(NP_oblivious) ⊆ AM` (`blw94_almost_np_oblivious_subset_am`):**
Every language `L` in witness-oblivious `NP^O` for measure-`1` many oracles `O` lies in `AM`,
proved directly by compiling `(Q, V, p)` into an Arthur–Merlin protocol via `lazySimLoop_count_exact`. -/
theorem blw94_almost_np_oblivious_subset_am {L : Lang}
    (hFull : HasFullMeasure {O : Seq | OracleInNPOblivious O L}) :
    InAM L := by
  let enc : OracleWordProg × WordProg × PolyBound → Nat := fun t =>
    Nat.pair (encodeOracleWordProg t.1) (Nat.pair (encodeWordProg t.2.1) (encodePolyBound t.2.2))
  have hInj : Function.Injective enc := fun ⟨Q1, V1, b1⟩ ⟨Q2, V2, b2⟩ h => by
    have h1 := congrArg Nat.unpair h
    simp only [enc, Nat.unpair_pair, Prod.mk.injEq] at h1
    have h2 := congrArg Nat.unpair h1.2
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
    exact Prod.ext (encodeOracleWordProg_injective h1.1)
      (Prod.ext (encodeWordProg_injective h2.1) (encodePolyBound_injective h2.2))
  obtain ⟨⟨Q, V, wBound⟩, hpos⟩ := exists_not_hasMeasureZero_of_enc enc hInj
    (fun t => {O : Seq | ∀ x, (allWordsOfLen (t.2.2.eval x.length)).any
      (fun w => t.2.1.accepts (pairWord x (pairWord (t.1.eval O x) w))) = L x})
    hFull (fun _ ⟨Q, V, wb, h⟩ => ⟨(Q, V, wb), h⟩)
  let evalO : Seq → Word → Bool := fun O x =>
    (allWordsOfLen (wBound.eval x.length)).any
      (fun w => V.accepts (pairWord x (pairWord (Q.eval O x) w)))
  obtain ⟨p, hp⟩ := exists_good_prefix_two_thirds evalO
    (fun x => 2 ^ (Q.queryLen.eval x.length + 1))
    (fun O₁ O₂ x h => by
      dsimp only [evalO]; rw [Q.eval_congr_prefix O₁ O₂ x h])
    hpos
  let simQ : WordProg :=
    .lazySim Q.queryBound Q.queryLen Q.initState Q.makeQuery Q.stepState Q.finishOut p
  let Vam : WordProg :=
    .comp (.pair .fst (.pair (.comp (.pair .fst (.comp .snd .fst)) simQ) (.comp .snd .snd))) V
  refine ⟨Vam, Q.queryBound, wBound, fun x => ?_⟩
  let qL := 2 ^ (Q.queryLen.eval x.length + 1)
  let Lx := max p.length qL
  let d := Lx - p.length
  have hLx_eq : p.length + d = Lx := by omega
  have hgood_ge := hp x
  dsimp only at hgood_ge
  let predSt : Word → Bool := fun stF =>
    decide ((allWordsOfLen (wBound.eval x.length)).any
      (fun w => V.accepts (pairWord x (pairWord (Q.finishOut.eval (pairWord x stF)) w))) = L x)
  let specP : Nat → Option Bool := fun i => p[i]?
  have hsp : ∀ (i : Nat) (hi : i < p.length), specP i = some p[i] := fun i hi =>
    List.getElem?_eq_getElem hi
  have hsc : ∀ i, p.length ≤ i → specP i = cacheLookup i [] := fun i hi => by
    simp [specP, cacheLookup, List.getElem?_eq_none hi]
  have hcard : ((Finset.range Lx).filter (fun i => (specP i).isSome)).card = p.length := by
    have hset : (Finset.range Lx).filter (fun i => (specP i).isSome) = Finset.range p.length := by
      ext i
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      constructor
      · rintro ⟨_, hsome⟩
        dsimp only [specP] at hsome
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsome
        simp at hsome
      · intro hi
        refine ⟨lt_of_lt_of_le hi (le_max_left _ _), ?_⟩
        dsimp only [specP]
        rw [List.getElem?_eq_getElem hi]; rfl
    rw [hset, Finset.card_range]
  have hmain := lazySimLoop_count_exact (Q.queryLen.eval x.length) Lx
    Q.makeQuery.eval Q.stepState.eval p x (le_max_left _ _) (le_max_right _ _) predSt
    (Q.queryBound.eval x.length) (Q.initState.eval x) [] specP hsp hsc
  rw [hcard] at hmain
  have hLhs :
      countTrueWords (Q.queryBound.eval x.length)
        (fun r => decide (((allWordsOfLen (wBound.eval x.length)).any
          (fun w => Vam.accepts (pairWord x (pairWord r w)))) = L x)) =
      ((allWordsOfLen (Q.queryBound.eval x.length)).filter
        (fun coins => predSt (lazySimLoop (Q.queryLen.eval x.length) Q.makeQuery.eval
          Q.stepState.eval p x (Q.queryBound.eval x.length) (Q.initState.eval x) [] coins))).length := by
    unfold countTrueWords
    congr 1
    refine List.filter_congr fun r _ => ?_
    dsimp only [predSt]
    have hany : (allWordsOfLen (wBound.eval x.length)).any
        (fun w => Vam.accepts (pairWord x (pairWord r w))) =
        (allWordsOfLen (wBound.eval x.length)).any
        (fun w => V.accepts (pairWord x (pairWord
          (Q.finishOut.eval (pairWord x
            (lazySimLoop (Q.queryLen.eval x.length) Q.makeQuery.eval Q.stepState.eval p x
              (Q.queryBound.eval x.length) (Q.initState.eval x) [] r))) w))) := by
      congr 1; funext w
      simp [Vam, simQ, WordProg.accepts, WordProg.eval, unpairWord_pairWord]
    rw [hany]
  have hRhs :
      ((allWordsOfLen Lx).filter
        (fun w => matchesSpec specP w &&
          predSt (oracleLoop (Q.queryLen.eval x.length) Q.makeQuery.eval Q.stepState.eval
            (ofPrefix w) x (Q.queryBound.eval x.length) (Q.initState.eval x)))).length =
      ((allWordsOfLen d).filter (fun t => decide (evalO (ofPrefix (p ++ t)) x = L x))).length := by
    exact count_matchesSpec_prefix_eq_suffix p Lx d hLx_eq
      (fun w => decide (evalO (ofPrefix w) x = L x))
  have hmain' :
      countTrueWords (Q.queryBound.eval x.length)
        (fun r => decide (((allWordsOfLen (wBound.eval x.length)).any
          (fun w => Vam.accepts (pairWord x (pairWord r w)))) = L x)) * 2 ^ Lx =
      ((allWordsOfLen d).filter (fun t => decide (evalO (ofPrefix (p ++ t)) x = L x))).length *
        2 ^ (Q.queryBound.eval x.length + p.length) := by
    rw [hLhs, ← hRhs]
    exact hmain
  have hpowLx : 2 ^ Lx = 2 ^ p.length * 2 ^ d := by rw [← Nat.pow_add, hLx_eq]
  have hscaled : 2 * 2 ^ (Q.queryBound.eval x.length) * 2 ^ Lx ≤
      3 * countTrueWords (Q.queryBound.eval x.length)
        (fun r => decide (((allWordsOfLen (wBound.eval x.length)).any
          (fun w => Vam.accepts (pairWord x (pairWord r w)))) = L x)) * 2 ^ Lx := by
    calc 2 * 2 ^ (Q.queryBound.eval x.length) * 2 ^ Lx
        = (2 * 2 ^ d) * 2 ^ (Q.queryBound.eval x.length + p.length) := by
          rw [hpowLx, Nat.pow_add]; ring
      _ ≤ (3 * ((allWordsOfLen d).filter
            (fun t => decide (evalO (ofPrefix (p ++ t)) x = L x))).length) *
            2 ^ (Q.queryBound.eval x.length + p.length) :=
          Nat.mul_le_mul_right _ hgood_ge
      _ = 3 * (((allWordsOfLen d).filter
            (fun t => decide (evalO (ofPrefix (p ++ t)) x = L x))).length *
            2 ^ (Q.queryBound.eval x.length + p.length)) := by ring
      _ = 3 * (countTrueWords (Q.queryBound.eval x.length)
            (fun r => decide (((allWordsOfLen (wBound.eval x.length)).any
              (fun w => Vam.accepts (pairWord x (pairWord r w)))) = L x)) * 2 ^ Lx) := by
          rw [← hmain']
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hscaled (Nat.pow_pos (by omega : 0 < 2))

/-- Upper bound on the accumulator word length after `k` `pairWord` quantifier blocks of width `wL`. -/
def iterPairLen : Nat → Nat → Nat → Nat
  | 0, _, n => n
  | k + 1, wL, n => iterPairLen k wL (2 * n + 2 + wL)

/-- `iterPairLen` is primitive recursive in `(wL, n)` for each fixed depth `k`. -/
theorem primrec_iterPairLen (k : Nat) : Primrec₂ (iterPairLen k) := by
  induction k with
  | zero => exact Primrec.snd
  | succ k ih =>
    exact ih.comp Primrec.fst
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 2))
        Primrec.fst)

/-- Exact oracle locality for `evalPHBlocks`: agreeing below `2 ^ (M.queryLen.eval (iterPairLen k wL acc.length) + 1)`
preserves `evalPHBlocks wL (M.accepts O) k ex acc`. -/
theorem evalPHBlocks_congr_prefix (M : OracleWordProg) (wL : Nat) :
    ∀ (k : Nat) (ex : Bool) (acc : Word) (O₁ O₂ : Seq),
      (∀ i < 2 ^ (M.queryLen.eval (iterPairLen k wL acc.length) + 1), O₁ i = O₂ i) →
      evalPHBlocks wL (M.accepts O₁) k ex acc = evalPHBlocks wL (M.accepts O₂) k ex acc := by
  intro k; induction k with
  | zero =>
    intro ex acc O₁ O₂ h
    unfold evalPHBlocks OracleWordProg.accepts
    congr 1; exact M.eval_congr_prefix O₁ O₂ acc h
  | succ k ih =>
    intro ex acc O₁ O₂ h
    cases ex with
    | true =>
      simp only [evalPHBlocks]
      have haux : ∀ l : List Word, (∀ w ∈ l, w.length = wL) →
          l.any (fun w => evalPHBlocks wL (M.accepts O₁) k false (pairWord acc w)) =
          l.any (fun w => evalPHBlocks wL (M.accepts O₂) k false (pairWord acc w)) := by
        intro l hl; induction l with
        | nil => rfl
        | cons w tl ihtl =>
          simp only [List.any_cons]
          have hwL : w.length = wL := hl w List.mem_cons_self
          have h1 := ih false (pairWord acc w) O₁ O₂ (by
            have hlen : (pairWord acc w).length = 2 * acc.length + 2 + wL := by
              rw [length_pairWord, hwL]
            simpa [iterPairLen, hlen] using h)
          rw [h1, ihtl (fun w' hw' => hl w' (List.mem_cons_of_mem _ hw'))]
      exact haux (allWordsOfLen wL) (fun w hw => (mem_allWordsOfLen_iff wL w).mp hw)
    | false =>
      simp only [evalPHBlocks]
      have haux : ∀ l : List Word, (∀ w ∈ l, w.length = wL) →
          l.all (fun w => evalPHBlocks wL (M.accepts O₁) k true (pairWord acc w)) =
          l.all (fun w => evalPHBlocks wL (M.accepts O₂) k true (pairWord acc w)) := by
        intro l hl; induction l with
        | nil => rfl
        | cons w tl ihtl =>
          simp only [List.all_cons]
          have hwL : w.length = wL := hl w List.mem_cons_self
          have h1 := ih true (pairWord acc w) O₁ O₂ (by
            have hlen : (pairWord acc w).length = 2 * acc.length + 2 + wL := by
              rw [length_pairWord, hwL]
            simpa [iterPairLen, hlen] using h)
          rw [h1, ihtl (fun w' hw' => hl w' (List.mem_cons_of_mem _ hw'))]
      exact haux (allWordsOfLen wL) (fun w hw => (mem_allWordsOfLen_iff wL w).mp hw)

/-- Computability of `evalPHBlocks` on prefix-induced oracles for each fixed depth `k` and polarity `ex`. -/
theorem computable_evalPHBlocks (M : OracleWordProg) :
    ∀ (k : Nat) (ex : Bool),
      Computable (fun p : (Prefix × Nat) × Word =>
        evalPHBlocks p.1.2 (M.accepts (ofPrefix p.1.1)) k ex p.2) := by
  intro k; induction k with
  | zero =>
    intro ex
    exact (primrec_oracleWordProg_accepts_prefix M).to_comp.comp
      (Computable.fst.comp Computable.fst) Computable.snd
  | succ k ih =>
    intro ex
    cases ex with
    | true =>
      have hbody : Computable (fun q : ((Prefix × Nat) × Word) × Word =>
          evalPHBlocks q.1.1.2 (M.accepts (ofPrefix q.1.1.1)) k false (pairWord q.1.2 q.2)) :=
        (ih false).comp (Computable.pair (Computable.fst.comp Computable.fst)
          (primrec_pairWord.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd))
      have hany := computable_list_any (α := (Prefix × Nat) × Word) (β := Word) [] hbody
      refine (hany.comp
        (Computable.pair Computable.id
          (primrec_allWordsOfLen.to_comp.comp (Computable.snd.comp Computable.fst)))).of_eq
        fun _ => rfl
    | false =>
      have hbody : Computable (fun q : ((Prefix × Nat) × Word) × Word =>
          evalPHBlocks q.1.1.2 (M.accepts (ofPrefix q.1.1.1)) k true (pairWord q.1.2 q.2)) :=
        (ih true).comp (Computable.pair (Computable.fst.comp Computable.fst)
          (primrec_pairWord.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd))
      have hall := computable_list_all (α := (Prefix × Nat) × Word) (β := Word) [] hbody
      refine (hall.comp
        (Computable.pair Computable.id
          (primrec_allWordsOfLen.to_comp.comp (Computable.snd.comp Computable.fst)))).of_eq
        fun _ => rfl

/-- Closure of `OracleInSigmaP O k L` under finite oracle variations. -/
theorem oracleInSigmaP_closedUnderFiniteVariations (k : Nat) (L : Lang) :
    ClosedUnderFiniteVariations {O : Seq | OracleInSigmaP O k L} := by
  intro A B hdiff
  obtain ⟨F, rfl⟩ := (finiteDiff_iff_exists_xorPatch A B).mp hdiff
  constructor
  · rintro ⟨M, wBound, hM⟩
    refine ⟨patchOracleProg F M, wBound, fun x => ?_⟩
    have heq : (patchOracleProg F M).accepts (xorPatch F A) = M.accepts A := by
      funext y; simp [OracleWordProg.accepts, patchOracleProg_eval]
    rw [heq]; exact hM x
  · rintro ⟨M, wBound, hM⟩
    refine ⟨patchOracleProg F M, wBound, fun x => ?_⟩
    have heq : (patchOracleProg F M).accepts A = M.accepts (xorPatch F A) := by
      funext y; simp [OracleWordProg.accepts, patchOracleProg_eval]
    rw [heq]; exact hM x

/-- Closure of `OracleInSigmaP O k L` under prefix shifts. -/
theorem oracleInSigmaP_closedUnderPrefixShifts (k : Nat) (L : Lang) :
    ClosedUnderPrefixShifts {O : Seq | OracleInSigmaP O k L} := by
  rintro m A ⟨M, wBound, hM⟩
  refine ⟨shiftOracleProg m M, wBound, fun x => ?_⟩
  have heq : (shiftOracleProg m M).accepts A = M.accepts (shiftSeq m A) := by
    funext w
    unfold OracleWordProg.accepts
    rw [shiftOracleProg_eval]
  rw [heq]; exact hM x

/-- For every computable language `L` and level `k`, `{O | OracleInSigmaP O k L}` is effective `Σ⁰_2`. -/
theorem isEffectiveSigma02_oracleInSigmaP (k : Nat) {L : Lang} (hL : IsComputableLang L) :
    IsEffectiveSigma02 {O : Seq | OracleInSigmaP O k L} := by
  let enc : OracleWordProg × PolyBound → Nat := fun p =>
    Nat.pair (encodeOracleWordProg p.1) (encodePolyBound p.2)
  have hInj : Function.Injective enc := fun ⟨M1, b1⟩ ⟨M2, b2⟩ h => by
    have h1 := congrArg Nat.unpair h
    simp only [enc, Nat.unpair_pair, Prod.mk.injEq] at h1
    exact Prod.ext (encodeOracleWordProg_injective h1.1) (encodePolyBound_injective h1.2)
  have hEq : {O : Seq | OracleInSigmaP O k L} =
      {O : Seq | ∃ p : OracleWordProg × PolyBound,
        ∀ x, evalPHBlocks (p.2.eval x.length) (p.1.accepts O) k true x = L x} := by
    ext O; constructor
    · rintro ⟨M, wb, h⟩; exact ⟨(M, wb), h⟩
    · rintro ⟨⟨M, wb⟩, h⟩; exact ⟨M, wb, h⟩
  rw [hEq]
  refine isEffectiveSigma02_of_enc enc hInj
    (fun p => {O : Seq | ∀ x, evalPHBlocks (p.2.eval x.length) (p.1.accepts O) k true x = L x})
    fun ⟨M, wBound⟩ => ?_
  refine isEffectivePi01_of_bounded_eval
    (fun O x => evalPHBlocks (wBound.eval x.length) (M.accepts O) k true x)
    (fun x => 2 ^ (M.queryLen.eval (iterPairLen k (wBound.eval x.length) x.length) + 1))
    (fun O₁ O₂ x h => evalPHBlocks_congr_prefix M (wBound.eval x.length) k true x O₁ O₂ h)
    (primrec_nat_pow.to_comp.comp (Computable.const 2)
      (Primrec.succ.to_comp.comp ((primrec_polyBound_eval M.queryLen).to_comp.comp
        ((primrec_iterPairLen k).to_comp.comp
          ((primrec_polyBound_eval wBound).to_comp.comp Primrec.list_length.to_comp)
          Primrec.list_length.to_comp))))
    ((computable_evalPHBlocks M k true).comp
      (Computable.pair
        (Computable.pair Computable.fst
          ((primrec_polyBound_eval wBound).to_comp.comp
            (Primrec.list_length.to_comp.comp Computable.snd)))
        Computable.snd))
    hL

/-- For every computable language `L`, `{O | OracleInPH O L}` is effective `Σ⁰_2`. -/
theorem isEffectiveSigma02_oracleInPH {L : Lang} (hL : IsComputableLang L) :
    IsEffectiveSigma02 {O : Seq | OracleInPH O L} := by
  let enc : Nat × OracleWordProg × PolyBound → Nat := fun t =>
    Nat.pair t.1 (Nat.pair (encodeOracleWordProg t.2.1) (encodePolyBound t.2.2))
  have hInj : Function.Injective enc := fun ⟨k1, M1, b1⟩ ⟨k2, M2, b2⟩ h => by
    have h1 := congrArg Nat.unpair h
    simp only [enc, Nat.unpair_pair, Prod.mk.injEq] at h1
    have h2 := congrArg Nat.unpair h1.2
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
    exact Prod.ext h1.1 (Prod.ext (encodeOracleWordProg_injective h2.1)
      (encodePolyBound_injective h2.2))
  have hEq : {O : Seq | OracleInPH O L} =
      {O : Seq | ∃ t : Nat × OracleWordProg × PolyBound,
        ∀ x, evalPHBlocks (t.2.2.eval x.length) (t.2.1.accepts O) t.1 true x = L x} := by
    ext O; constructor
    · rintro ⟨k, M, wb, h⟩; exact ⟨(k, M, wb), h⟩
    · rintro ⟨⟨k, M, wb⟩, h⟩; exact ⟨k, M, wb, h⟩
  rw [hEq]
  refine isEffectiveSigma02_of_enc enc hInj
    (fun t => {O : Seq | ∀ x, evalPHBlocks (t.2.2.eval x.length) (t.2.1.accepts O) t.1 true x = L x})
    fun ⟨k, M, wBound⟩ => ?_
  refine isEffectivePi01_of_bounded_eval
    (fun O x => evalPHBlocks (wBound.eval x.length) (M.accepts O) k true x)
    (fun x => 2 ^ (M.queryLen.eval (iterPairLen k (wBound.eval x.length) x.length) + 1))
    (fun O₁ O₂ x h => evalPHBlocks_congr_prefix M (wBound.eval x.length) k true x O₁ O₂ h)
    (primrec_nat_pow.to_comp.comp (Computable.const 2)
      (Primrec.succ.to_comp.comp ((primrec_polyBound_eval M.queryLen).to_comp.comp
        ((primrec_iterPairLen k).to_comp.comp
          ((primrec_polyBound_eval wBound).to_comp.comp Primrec.list_length.to_comp)
          Primrec.list_length.to_comp))))
    ((computable_evalPHBlocks M k true).comp
      (Computable.pair
        (Computable.pair Computable.fst
          ((primrec_polyBound_eval wBound).to_comp.comp
            (Primrec.list_length.to_comp.comp Computable.snd)))
        Computable.snd))
    hL

/-- **Book–Lutz–Wagner (1994) `ALMOST(Σ_k^p)` Random-Oracle Equivalence:**
For every computable language `L` and level `k`, `μ({O | L ∈ Σ_k^{p,O}}) = 1` iff
`∃ R` random with `L ∈ Σ_k^{p,R}` iff `∀ R` random, `L ∈ Σ_k^{p,R}`. -/
theorem blw94_almost_sigmaP_via_random_oracle (k : Nat) {L : Lang} (hL : IsComputableLang L) :
    (HasFullMeasure {O : Seq | OracleInSigmaP O k L} ↔
      ∃ R : Seq, IsRandomOracle R ∧ OracleInSigmaP R k L) ∧
    (HasFullMeasure {O : Seq | OracleInSigmaP O k L} ↔
      ∀ R : Seq, IsRandomOracle R → OracleInSigmaP R k L) :=
  blw94_prob_one_iff_all_random
    (oracleInSigmaP_closedUnderFiniteVariations k L)
    (oracleInSigmaP_closedUnderPrefixShifts k L)
    (isEffectiveSigma02_oracleInSigmaP k hL)

/-- **Book–Lutz–Wagner (1994) `ALMOST(PH)` Random-Oracle Lifting:**
For every computable language `L`, `μ({O | L ∈ PH^O}) = 1` iff `∃ R` random with `L ∈ PH^R`
iff `∀ R` random, `L ∈ PH^R`. -/
theorem blw94_almost_ph_via_random_oracle {L : Lang} (hL : IsComputableLang L) :
    (HasFullMeasure {O : Seq | OracleInPH O L} ↔ ∃ R : Seq, IsRandomOracle R ∧ OracleInPH R L) ∧
    (HasFullMeasure {O : Seq | OracleInPH O L} ↔ ∀ R : Seq, IsRandomOracle R → OracleInPH R L) :=
  blw94_prob_one_iff_all_random
    (oracleInPH_closedUnderFiniteVariations L)
    (oracleInPH_closedUnderPrefixShifts L)
    (isEffectiveSigma02_oracleInPH hL)

/-- Bottom-up suffix-ordered word list for computing `evalAltTree` primitive-recursively. -/
def allWordsSuffix : Nat → List Word
  | 0 => [[]]
  | d + 1 => (allWordsSuffix d).flatMap fun w => [w ++ [false], w ++ [true]]

/-- Pairwise Boolean reduction of adjacent elements `(a :: b :: rest) ↦ op a b :: pairReduce op rest`. -/
def pairReduce (isOr : Bool) : List Bool → List Bool
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (if isOr then a || b else a && b) :: pairReduce isOr rest

/-- `pairReduce` distributes over list append on even-length prefixes. -/
theorem pairReduce_cons_cons (isOr : Bool) (a b : Bool) (rest : List Bool) :
    pairReduce isOr (a :: b :: rest) =
      (if isOr then a || b else a && b) :: pairReduce isOr rest := rfl

/-- Single bottom-up reduction step on `(allWordsSuffix (d + 1)).map f`. -/
theorem pairReduce_map_allWordsSuffix (isOr : Bool) (d : Nat) (f : Word → Bool) :
    pairReduce isOr ((allWordsSuffix (d + 1)).map f) =
      (allWordsSuffix d).map (fun w =>
        if isOr then f (w ++ [false]) || f (w ++ [true])
        else f (w ++ [false]) && f (w ++ [true])) := by
  have haux : ∀ l : List Word,
      pairReduce isOr ((l.flatMap fun w => [w ++ [false], w ++ [true]]).map f) =
      l.map (fun w =>
        if isOr then f (w ++ [false]) || f (w ++ [true])
        else f (w ++ [false]) && f (w ++ [true])) := by
    intro l; induction l with
    | nil => rfl
    | cons w tl ih =>
      simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append,
        pairReduce_cons_cons, ih]
  exact haux (allWordsSuffix d)

/-- Bottom-up iterative evaluator matching `evalAltTree`. -/
def evalAltIter : Nat → Bool → List Bool → Bool
  | 0, _, bs => bs.headD false
  | d + 1, botOr, bs => evalAltIter d (!botOr) (pairReduce botOr bs)

/-- Exact equivalence between top-down `evalAltTree` and bottom-up `evalAltIter`. -/
theorem evalAltIter_eq_evalAltTree :
    ∀ (d : Nat) (ex : Bool) (pred : Word → Bool) (acc : Word),
      evalAltIter d (if d % 2 = 1 then ex else !ex)
        ((allWordsSuffix d).map (fun s => pred (acc ++ s))) =
      evalAltTree pred d ex acc := by
  intro d; induction d with
  | zero =>
    intro ex pred acc
    simp [evalAltIter, allWordsSuffix, evalAltTree]
  | succ d ih =>
    intro ex pred acc
    simp only [evalAltIter, pairReduce_map_allWordsSuffix]
    let botOr := if (d + 1) % 2 = 1 then ex else !ex
    have hflip : (!botOr) = (if d % 2 = 1 then ex else !ex) := by
      dsimp only [botOr]
      rcases Nat.mod_two_eq_zero_or_one d with h | h
      · have h1 : (d + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h1 : (d + 1) % 2 = 0 := by omega
        simp [h, h1]
    have hstep : (allWordsSuffix d).map (fun w =>
        if botOr then pred (acc ++ (w ++ [false])) || pred (acc ++ (w ++ [true]))
        else pred (acc ++ (w ++ [false])) && pred (acc ++ (w ++ [true]))) =
      (allWordsSuffix d).map (fun w =>
        evalAltTree pred 1 botOr (acc ++ w)) := by
      congr 1; funext w
      cases hbot : botOr <;> simp [evalAltTree, List.append_assoc]
    change evalAltIter d (!botOr)
      ((allWordsSuffix d).map (fun w =>
        if botOr then pred (acc ++ (w ++ [false])) || pred (acc ++ (w ++ [true]))
        else pred (acc ++ (w ++ [false])) && pred (acc ++ (w ++ [true])))) = _
    rw [hflip, hstep]
    have htree : ∀ (m : Nat) (e : Bool) (a : Word),
        evalAltTree (fun z => evalAltTree pred 1 (if (m + 1) % 2 = 1 then e else !e) z) m e a =
        evalAltTree pred (m + 1) e a := by
      intro m; induction m with
      | zero =>
        intro e a
        simp [evalAltTree]
      | succ m ihm =>
        intro e a
        have hpol : (if (m + 1 + 1) % 2 = 1 then e else !e) =
            (if (m + 1) % 2 = 1 then !e else !!e) := by
          rcases Nat.mod_two_eq_zero_or_one m with h | h
          · have h1 : (m + 1) % 2 = 1 := by omega
            have h2 : (m + 1 + 1) % 2 = 0 := by omega
            simp [h1, h2]
          · have h1 : (m + 1) % 2 = 0 := by omega
            have h2 : (m + 1 + 1) % 2 = 1 := by omega
            simp [h1, h2]
        cases e with
        | true =>
          have hpol' : (if (m + 1 + 1) % 2 = 1 then true else !true) =
              (if (m + 1) % 2 = 1 then false else !false) := hpol
          change (evalAltTree (fun z => evalAltTree pred 1 (if (m + 1 + 1) % 2 = 1 then true else !true) z)
              m false (a ++ [false]) ||
            evalAltTree (fun z => evalAltTree pred 1 (if (m + 1 + 1) % 2 = 1 then true else !true) z)
              m false (a ++ [true])) =
            (evalAltTree pred (m + 1) false (a ++ [false]) ||
            evalAltTree pred (m + 1) false (a ++ [true]))
          rw [hpol', ihm false (a ++ [false]), ihm false (a ++ [true])]
        | false =>
          have hpol' : (if (m + 1 + 1) % 2 = 1 then false else !false) =
              (if (m + 1) % 2 = 1 then true else !true) := hpol
          change (evalAltTree (fun z => evalAltTree pred 1 (if (m + 1 + 1) % 2 = 1 then false else !false) z)
              m true (a ++ [false]) &&
            evalAltTree (fun z => evalAltTree pred 1 (if (m + 1 + 1) % 2 = 1 then false else !false) z)
              m true (a ++ [true])) =
            (evalAltTree pred (m + 1) true (a ++ [false]) &&
            evalAltTree pred (m + 1) true (a ++ [true]))
          rw [hpol', ihm true (a ++ [false]), ihm true (a ++ [true])]
    have hih := ih ex (fun z => evalAltTree pred 1 botOr z) acc
    rw [hih]
    exact htree d ex acc

/-- `allWordsSuffix` is computable. -/
theorem computable_allWordsSuffix : Computable allWordsSuffix := by
  have hstep : Computable (fun l : List Word => l.flatMap fun w => [w ++ [false], w ++ [true]]) := by
    have hst : Computable (fun q : (Unit × Word) × List Word =>
        q.2 ++ [q.1.2 ++ [false], q.1.2 ++ [true]]) :=
      Primrec.list_append.to_comp.comp Computable.snd
        (Primrec.list_cons.to_comp.comp
          (Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const [false]))
          (Primrec.list_cons.to_comp.comp
            (Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const [true]))
            (Computable.const [])))
    have hfold := computable_list_fold_natRec (α := Unit) (β := Word) (γ := List Word)
      [] (fun _ => []) (fun q => q.2 ++ [q.1.2 ++ [false], q.1.2 ++ [true]])
      (Computable.const []) hst
    refine (hfold.comp (Computable.pair (Computable.const ()) Computable.id)).of_eq fun l => ?_
    have haux : ∀ (xs acc : List Word),
        xs.foldl (fun acc w => acc ++ [w ++ [false], w ++ [true]]) acc =
        acc ++ xs.flatMap (fun w => [w ++ [false], w ++ [true]]) := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons w tl ih =>
        intro acc
        simpa [List.flatMap_cons, List.append_assoc] using ih (acc ++ [w ++ [false], w ++ [true]])
    simpa using haux l []
  have hrec : Computable (fun d : Nat =>
      Nat.rec (motive := fun _ => List Word) [[]]
        (fun _ acc => acc.flatMap fun w => [w ++ [false], w ++ [true]]) d) :=
    @Computable.nat_rec Nat (List Word) _ _ id (fun _ => [[]])
      (fun _ p => p.2.flatMap fun w => [w ++ [false], w ++ [true]])
      Computable.id (Computable.const [[]])
      (Computable.to₂ (hstep.comp (Computable.snd.comp Computable.snd)))
  refine hrec.of_eq fun d => ?_
  induction d with
  | zero => rfl
  | succ d ih =>
    change (Nat.rec (motive := fun _ => List Word) [[]]
      (fun _ acc => acc.flatMap fun w => [w ++ [false], w ++ [true]]) d).flatMap
        (fun w => [w ++ [false], w ++ [true]]) = _
    rw [ih]; rfl

/-- `pairReduce` is computable. -/
theorem computable_pairReduce : Computable (fun p : Bool × List Bool => pairReduce p.1 p.2) := by
  have hpairs : Computable (fun p : Bool × List Bool =>
      Nat.rec (motive := fun _ => List Bool) ([] : List Bool)
        (fun i acc => acc ++ [if p.1 then p.2.getD (2 * i) false || p.2.getD (2 * i + 1) false
          else p.2.getD (2 * i) false && p.2.getD (2 * i + 1) false])
        (p.2.length / 2)) := by
    have ha : Computable (fun q : (Bool × List Bool) × Nat × List Bool =>
        q.1.2.getD (2 * q.2.1) false) :=
      (Primrec.list_getD false).to_comp.comp (Computable.snd.comp Computable.fst)
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.fst.comp Computable.snd))
    have hb : Computable (fun q : (Bool × List Bool) × Nat × List Bool =>
        q.1.2.getD (2 * q.2.1 + 1) false) :=
      (Primrec.list_getD false).to_comp.comp (Computable.snd.comp Computable.fst)
        (Primrec.succ.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.fst.comp Computable.snd)))
    have hbit : Computable (fun q : (Bool × List Bool) × Nat × List Bool =>
        if q.1.1 then q.1.2.getD (2 * q.2.1) false || q.1.2.getD (2 * q.2.1 + 1) false
        else q.1.2.getD (2 * q.2.1) false && q.1.2.getD (2 * q.2.1 + 1) false) :=
      (Computable.cond (Computable.fst.comp Computable.fst) (Primrec.or.to_comp.comp ha hb)
        (Primrec.and.to_comp.comp ha hb)).of_eq fun q => by cases q.1.1 <;> rfl
    have hst : Computable (fun q : (Bool × List Bool) × Nat × List Bool =>
        q.2.2 ++ [if q.1.1 then q.1.2.getD (2 * q.2.1) false || q.1.2.getD (2 * q.2.1 + 1) false
          else q.1.2.getD (2 * q.2.1) false && q.1.2.getD (2 * q.2.1 + 1) false]) :=
      Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.snd)
        (Primrec.list_cons.to_comp.comp hbit (Computable.const []))
    exact @Computable.nat_rec (Bool × List Bool) (List Bool) _ _
      (fun p => p.2.length / 2) (fun _ => [])
      (fun p q => q.2 ++ [if p.1 then p.2.getD (2 * q.1) false || p.2.getD (2 * q.1 + 1) false
        else p.2.getD (2 * q.1) false && p.2.getD (2 * q.1 + 1) false])
      (Primrec.nat_div.to_comp.comp (Primrec.list_length.to_comp.comp Computable.snd)
        (Computable.const 2))
      (Computable.const []) (Computable.to₂ hst)
  have hodd : Computable (fun p : Bool × List Bool => decide (p.2.length % 2 = 1)) :=
    (Primrec.ite (Primrec.eq.comp
      (Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))
      (Primrec.const 1)) (Primrec.const true) (Primrec.const false)).to_comp.of_eq fun p => by
      by_cases h : p.2.length % 2 = 1 <;> simp [h]
  have hlast : Computable (fun p : Bool × List Bool => [p.2.getD (p.2.length - 1) false]) :=
    Primrec.list_cons.to_comp.comp
      ((Primrec.list_getD false).to_comp.comp Computable.snd
        (Primrec.nat_sub.to_comp.comp (Primrec.list_length.to_comp.comp Computable.snd)
          (Computable.const 1)))
      (Computable.const [])
  have hfull : Computable (fun p : Bool × List Bool =>
      (Nat.rec (motive := fun _ => List Bool) ([] : List Bool)
        (fun i acc => acc ++ [if p.1 then p.2.getD (2 * i) false || p.2.getD (2 * i + 1) false
          else p.2.getD (2 * i) false && p.2.getD (2 * i + 1) false])
        (p.2.length / 2)) ++
      if p.2.length % 2 = 1 then [p.2.getD (p.2.length - 1) false] else []) :=
    Primrec.list_append.to_comp.comp hpairs
      ((Computable.cond hodd hlast (Computable.const [])).of_eq fun p => by
        by_cases h : p.2.length % 2 = 1 <;> simp [h])
  refine hfull.of_eq fun ⟨isOr, xs⟩ => ?_
  have hmain : ∀ (k : Nat) (l : List Bool), l.length / 2 = k →
      (Nat.rec (motive := fun _ => List Bool) ([] : List Bool)
        (fun i acc => acc ++ [if isOr then l.getD (2 * i) false || l.getD (2 * i + 1) false
          else l.getD (2 * i) false && l.getD (2 * i + 1) false]) k) ++
      (if l.length % 2 = 1 then [l.getD (l.length - 1) false] else []) =
      pairReduce isOr l := by
    intro k; induction k with
    | zero =>
      intro l hl
      cases l with
      | nil => simp [pairReduce]
      | cons a tl =>
        cases tl with
        | nil => simp [pairReduce]
        | cons b rest => simp at hl; omega
    | succ k ih =>
      intro l hl
      cases l with
      | nil => simp at hl
      | cons a tl =>
        cases tl with
        | nil => simp at hl
        | cons b rest =>
          have hrestLen : rest.length / 2 = k := by simp at hl; omega
          have hmod : (a :: b :: rest).length % 2 = rest.length % 2 := by simp; omega
          have hshift : ∀ (m : Nat),
              Nat.rec (motive := fun _ => List Bool) ([] : List Bool)
                (fun i acc => acc ++ [if isOr then (a :: b :: rest).getD (2 * i) false ||
                    (a :: b :: rest).getD (2 * i + 1) false
                  else (a :: b :: rest).getD (2 * i) false &&
                    (a :: b :: rest).getD (2 * i + 1) false]) (m + 1) =
              (if isOr then a || b else a && b) ::
              Nat.rec (motive := fun _ => List Bool) ([] : List Bool)
                (fun i acc => acc ++ [if isOr then rest.getD (2 * i) false ||
                    rest.getD (2 * i + 1) false
                  else rest.getD (2 * i) false && rest.getD (2 * i + 1) false]) m := by
            intro m; induction m with
            | zero => simp
            | succ m ihm =>
              change (Nat.rec (motive := fun _ => List Bool) ([] : List Bool)
                (fun i acc => acc ++ [if isOr then (a :: b :: rest).getD (2 * i) false ||
                    (a :: b :: rest).getD (2 * i + 1) false
                  else (a :: b :: rest).getD (2 * i) false &&
                    (a :: b :: rest).getD (2 * i + 1) false]) (m + 1)) ++ _ = _
              rw [ihm, List.cons_append]
              have h1 : (a :: b :: rest).getD (2 * (m + 1)) false = rest.getD (2 * m) false := by
                have heq : 2 * (m + 1) = (2 * m) + 2 := by omega
                rw [heq]; rfl
              have h2 : (a :: b :: rest).getD (2 * (m + 1) + 1) false =
                  rest.getD (2 * m + 1) false := by
                have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
                rw [heq]; rfl
              rw [h1, h2]
          rw [hshift k, List.cons_append, pairReduce_cons_cons]
          congr 1
          have htail : (if (a :: b :: rest).length % 2 = 1 then
              [(a :: b :: rest).getD ((a :: b :: rest).length - 1) false] else []) =
            (if rest.length % 2 = 1 then [rest.getD (rest.length - 1) false] else []) := by
            rw [hmod]
            by_cases hm : rest.length % 2 = 1
            · simp only [hm, ↓reduceIte]
              have hsub : (a :: b :: rest).length - 1 = (rest.length - 1) + 2 := by
                have hpos : 1 ≤ rest.length := by omega
                simp; omega
              rw [hsub]; rfl
            · simp [hm]
          rw [htail]
          exact ih rest hrestLen
  exact hmain (xs.length / 2) xs rfl

/-- Single bottom-up alternating reduction step packed into `botOr :: bs`. -/
def altStepFlat (s : List Bool) : List Bool :=
  (!s.headD false) :: pairReduce (s.headD false) s.tail

/-- `altStepFlat` is computable. -/
theorem computable_altStepFlat : Computable altStepFlat :=
  Primrec.list_cons.to_comp.comp
    (Primrec.not.to_comp.comp primrec_word_headD.to_comp)
    (computable_pairReduce.comp (Computable.pair primrec_word_headD.to_comp Primrec.list_tail.to_comp))

/-- `evalAltIter` is computable in `(d, botOr :: bs)` (flattened state avoids nested products). -/
theorem computable_evalAltIter_flat :
    Computable (fun p : Nat × List Bool => evalAltIter p.1 (p.2.headD false) p.2.tail) := by
  have hstep : Computable (fun q : (Nat × List Bool) × Nat × List Bool => altStepFlat q.2.2) :=
    computable_altStepFlat.comp (Computable.snd.comp Computable.snd)
  have hrec : Computable (fun p : Nat × List Bool =>
      Nat.rec (motive := fun _ => List Bool) p.2 (fun _ s => altStepFlat s) p.1) :=
    @Computable.nat_rec (Nat × List Bool) (List Bool) _ _
      Prod.fst Prod.snd (fun _ q => altStepFlat q.2)
      Computable.fst Computable.snd (Computable.to₂ hstep)
  have hhead : Computable (fun p : Nat × List Bool =>
      (Nat.rec (motive := fun _ => List Bool) p.2 (fun _ s => altStepFlat s) p.1).tail.headD false) :=
    primrec_word_headD.to_comp.comp (Primrec.list_tail.to_comp.comp hrec)
  refine hhead.of_eq fun ⟨d, s⟩ => ?_
  have haux : ∀ n (b : Bool) (l : List Bool),
      (Nat.rec (motive := fun _ => List Bool) (b :: l) (fun _ st => altStepFlat st) n).tail.headD false =
      evalAltIter n b l := by
    intro n; induction n with
    | zero => intro b l; rfl
    | succ n ih =>
      intro b l
      have hshift : ∀ (m : Nat) (s0 : List Bool) (f : List Bool → List Bool),
          Nat.rec (motive := fun _ => List Bool) s0 (fun _ st => f st) (m + 1) =
          Nat.rec (motive := fun _ => List Bool) (f s0) (fun _ st => f st) m := by
        intro m; induction m with
        | zero => intro s0 f; rfl
        | succ m ihm => intro s0 f; exact congrArg f (ihm s0 f)
      rw [hshift n (b :: l) altStepFlat]
      exact ih (!b) (pairReduce b l)
  cases s with
  | nil =>
    have h0 : ∀ n,
        (Nat.rec (motive := fun _ => List Bool) ([] : List Bool) (fun _ st => altStepFlat st) n).tail.headD false =
        evalAltIter n false [] := by
      intro n; cases n with
      | zero => rfl
      | succ n =>
        have hshift : ∀ (m : Nat) (s0 : List Bool) (f : List Bool → List Bool),
            Nat.rec (motive := fun _ => List Bool) s0 (fun _ st => f st) (m + 1) =
            Nat.rec (motive := fun _ => List Bool) (f s0) (fun _ st => f st) m := by
          intro m; induction m with
          | zero => intro s0 f; rfl
          | succ m ihm => intro s0 f; exact congrArg f (ihm s0 f)
        rw [hshift n [] altStepFlat]
        exact haux n true []
    exact h0 d
  | cons b l => exact haux d b l

/-- Exact oracle locality for `evalAltTree`: agreeing below
`2 ^ (M.queryLen.eval (2 * x.length + 2 + (acc.length + d)) + 1)` preserves
`evalAltTree (fun w => M.accepts O (pairWord x w)) d ex acc`. -/
theorem evalAltTree_congr_prefix (M : OracleWordProg) (x : Word) :
    ∀ (d : Nat) (ex : Bool) (acc : Word) (O₁ O₂ : Seq),
      (∀ i < 2 ^ (M.queryLen.eval (2 * x.length + 2 + (acc.length + d)) + 1), O₁ i = O₂ i) →
      evalAltTree (fun w => M.accepts O₁ (pairWord x w)) d ex acc =
      evalAltTree (fun w => M.accepts O₂ (pairWord x w)) d ex acc := by
  intro d; induction d with
  | zero =>
    intro ex acc O₁ O₂ h
    unfold evalAltTree OracleWordProg.accepts
    congr 1
    refine M.eval_congr_prefix O₁ O₂ (pairWord x acc) fun i hi => h i ?_
    have hlen : (pairWord x acc).length = 2 * x.length + 2 + (acc.length + 0) := by
      rw [length_pairWord]; omega
    rwa [hlen] at hi
  | succ d ih =>
    intro ex acc O₁ O₂ h
    have hlenF : (acc ++ [false]).length + d = acc.length + (d + 1) := by simp; omega
    have hlenT : (acc ++ [true]).length + d = acc.length + (d + 1) := by simp; omega
    have hF : ∀ i < 2 ^ (M.queryLen.eval (2 * x.length + 2 + ((acc ++ [false]).length + d)) + 1),
        O₁ i = O₂ i := by rw [hlenF]; exact h
    have hT : ∀ i < 2 ^ (M.queryLen.eval (2 * x.length + 2 + ((acc ++ [true]).length + d)) + 1),
        O₁ i = O₂ i := by rw [hlenT]; exact h
    cases ex with
    | true =>
      simp only [evalAltTree]
      rw [ih false (acc ++ [false]) O₁ O₂ hF, ih false (acc ++ [true]) O₁ O₂ hT]
    | false =>
      simp only [evalAltTree]
      rw [ih true (acc ++ [false]) O₁ O₂ hF, ih true (acc ++ [true]) O₁ O₂ hT]

/-- For every computable language `L`, `{O | OracleInPSPACE O L}` is effective `Σ⁰_2`. -/
theorem isEffectiveSigma02_oracleInPSPACE {L : Lang} (hL : IsComputableLang L) :
    IsEffectiveSigma02 {O : Seq | OracleInPSPACE O L} := by
  let enc : OracleWordProg × PolyBound → Nat := fun p =>
    Nat.pair (encodeOracleWordProg p.1) (encodePolyBound p.2)
  have hInj : Function.Injective enc := fun ⟨M1, b1⟩ ⟨M2, b2⟩ h => by
    have h1 := congrArg Nat.unpair h
    simp only [enc, Nat.unpair_pair, Prod.mk.injEq] at h1
    exact Prod.ext (encodeOracleWordProg_injective h1.1) (encodePolyBound_injective h1.2)
  have hEq : {O : Seq | OracleInPSPACE O L} =
      {O : Seq | ∃ p : OracleWordProg × PolyBound,
        ∀ x, evalAltTree (fun w => p.1.accepts O (pairWord x w)) (p.2.eval x.length) true [] = L x} := by
    ext O; constructor
    · rintro ⟨M, db, h⟩; exact ⟨(M, db), h⟩
    · rintro ⟨⟨M, db⟩, h⟩; exact ⟨M, db, h⟩
  rw [hEq]
  refine isEffectiveSigma02_of_enc enc hInj
    (fun p => {O : Seq | ∀ x, evalAltTree (fun w => p.1.accepts O (pairWord x w))
      (p.2.eval x.length) true [] = L x})
    fun ⟨M, dBound⟩ => ?_
  have hcompEval : Computable (fun p : Prefix × Word =>
      evalAltTree (fun w => M.accepts (ofPrefix p.1) (pairWord p.2 w))
        (dBound.eval p.2.length) true []) := by
    have hd : Computable (fun p : Prefix × Word => dBound.eval p.2.length) :=
      (primrec_polyBound_eval dBound).to_comp.comp (Primrec.list_length.to_comp.comp Computable.snd)
    have hpol : Computable (fun p : Prefix × Word =>
        if (dBound.eval p.2.length) % 2 = 1 then true else false) := by
      have hmod : Primrec (fun n : Nat => decide (n % 2 = 1)) :=
        Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
          (Primrec.const 1)) (Primrec.const true) (Primrec.const false)
      exact (hmod.to_comp.comp hd).of_eq fun p => by
        by_cases h : (dBound.eval p.2.length) % 2 = 1 <;> simp [h]
    have hleaf : Computable (fun q : (Prefix × Word) × Word =>
        M.accepts (ofPrefix q.1.1) (pairWord q.1.2 q.2)) :=
      (primrec_oracleWordProg_accepts_prefix M).to_comp.comp
        (Computable.fst.comp Computable.fst)
        (primrec_pairWord.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
    have hmap : Computable (fun q : (Prefix × Word) × List Word =>
        q.2.map (fun s => M.accepts (ofPrefix q.1.1) (pairWord q.1.2 s))) := by
      have hstep : Computable (fun r : ((Prefix × Word) × Word) × List Bool =>
          r.2 ++ [M.accepts (ofPrefix r.1.1.1) (pairWord r.1.1.2 r.1.2)]) :=
        Primrec.list_append.to_comp.comp Computable.snd
          (Primrec.list_cons.to_comp.comp (hleaf.comp Computable.fst) (Computable.const []))
      have hfold := computable_list_fold_natRec (α := Prefix × Word) (β := Word) (γ := List Bool)
        [] (fun _ => []) (fun r => r.2 ++ [M.accepts (ofPrefix r.1.1.1) (pairWord r.1.1.2 r.1.2)])
        (Computable.const []) hstep
      refine hfold.of_eq fun ⟨p, l⟩ => ?_
      have haux : ∀ (xs : List Word) (acc : List Bool),
          xs.foldl (fun acc s => acc ++ [M.accepts (ofPrefix p.1) (pairWord p.2 s)]) acc =
          acc ++ xs.map (fun s => M.accepts (ofPrefix p.1) (pairWord p.2 s)) := by
        intro xs; induction xs with
        | nil => intro acc; simp
        | cons s tl ih =>
          intro acc; simpa [List.append_assoc] using ih (acc ++ [M.accepts (ofPrefix p.1) (pairWord p.2 s)])
      simpa using haux l []
    have hleaves := hmap.comp (Computable.pair Computable.id (computable_allWordsSuffix.comp hd))
    refine (computable_evalAltIter_flat.comp
      (Computable.pair hd (Primrec.list_cons.to_comp.comp hpol hleaves))).of_eq fun ⟨u, x⟩ => ?_
    have heq := evalAltIter_eq_evalAltTree (dBound.eval x.length) true
      (fun w => M.accepts (ofPrefix u) (pairWord x w)) []
    have hpolEq : (if dBound.eval x.length % 2 = 1 then true else false) =
        (if dBound.eval x.length % 2 = 1 then true else !true) := rfl
    have hmapEq : (allWordsSuffix (dBound.eval x.length)).map
        (fun s => M.accepts (ofPrefix u) (pairWord x s)) =
        (allWordsSuffix (dBound.eval x.length)).map
        (fun s => M.accepts (ofPrefix u) (pairWord x ([] ++ s))) := rfl
    change evalAltIter (dBound.eval x.length)
      (if dBound.eval x.length % 2 = 1 then true else false)
      ((allWordsSuffix (dBound.eval x.length)).map
        (fun s => M.accepts (ofPrefix u) (pairWord x s))) = _
    rw [hpolEq, hmapEq]
    exact heq
  refine isEffectivePi01_of_bounded_eval
    (fun O x => evalAltTree (fun w => M.accepts O (pairWord x w)) (dBound.eval x.length) true [])
    (fun x => 2 ^ (M.queryLen.eval (2 * x.length + 2 + dBound.eval x.length) + 1))
    (fun O₁ O₂ x h => by
      exact evalAltTree_congr_prefix M x (dBound.eval x.length) true [] O₁ O₂ (by simpa using h))
    (primrec_nat_pow.to_comp.comp (Computable.const 2)
      (Primrec.succ.to_comp.comp ((primrec_polyBound_eval M.queryLen).to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp
            (Primrec.nat_mul.to_comp.comp (Computable.const 2) Primrec.list_length.to_comp)
            (Computable.const 2))
          ((primrec_polyBound_eval dBound).to_comp.comp Primrec.list_length.to_comp)))))
    hcompEval hL

/-- **Book–Lutz–Wagner (1994) `ALMOST(PSPACE)` Random-Oracle Lifting:**
For every computable language `L`, `μ({O | L ∈ PSPACE^O}) = 1` iff `∃ R` random with
`L ∈ PSPACE^R` iff `∀ R` random, `L ∈ PSPACE^R`. -/
theorem blw94_almost_pspace_via_random_oracle {L : Lang} (hL : IsComputableLang L) :
    (HasFullMeasure {O : Seq | OracleInPSPACE O L} ↔
      ∃ R : Seq, IsRandomOracle R ∧ OracleInPSPACE R L) ∧
    (HasFullMeasure {O : Seq | OracleInPSPACE O L} ↔
      ∀ R : Seq, IsRandomOracle R → OracleInPSPACE R L) :=
  blw94_prob_one_iff_all_random
    (oracleInPSPACE_closedUnderFiniteVariations L)
    (oracleInPSPACE_closedUnderPrefixShifts L)
    (isEffectiveSigma02_oracleInPSPACE hL)

/-! ## Section 3: Flagship Theorem 3 (Random-Oracle `P = NP` & `NP ⊆ BPP` Collapse Theorems) -/

/-- Every deterministic polynomial-time language `L ∈ P` lies in `NP` (using `0`-bit witnesses). -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  obtain ⟨P, hP⟩ := hL
  refine ⟨.comp .fst P, .const 0, fun x => ?_⟩
  constructor
  · intro hx
    refine ⟨[], rfl, ?_⟩
    have heq : (WordProg.comp .fst P).accepts (pairWord x []) = L x := by
      simpa [WordProg.accepts, WordProg.eval, unpairWord_pairWord] using hP x
    rw [heq]; exact hx
  · rintro ⟨w, hw, hacc⟩
    have hwnil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hwnil
    have heq : (WordProg.comp .fst P).accepts (pairWord x []) = L x := by
      simpa [WordProg.accepts, WordProg.eval, unpairWord_pairWord] using hP x
    rwa [heq] at hacc

/-- **Book–Lutz–Wagner (1994) Random-Oracle Uselessness Theorem:**
No algorithmically random oracle `R` can compute any computable language `L ∉ BPP` in `P^R`. -/
theorem blw94_fixed_lang_random_uselessness {L : Lang} (hComp : IsComputableLang L)
    (hNotBPP : ¬ InBPP L) :
    ∀ R : Seq, IsRandomOracle R → ¬ OracleInP R L := fun _ hR hPR =>
  hNotBPP ((blw94_bpp_eq_rec_inter_oracleInP_random hR L).mpr ⟨hComp, hPR⟩)

/-- **Flagship Theorem 3a (`blw94_np_subset_bpp_iff_random_p_hard_for_np` — Unconditional):**
Unconditionally (with zero extra hypotheses), four statements are equivalent:
1. `NP ⊆ BPP` (`∀ L, InNP L → InBPP L`);
2. There exists an algorithmically random oracle `R` that is `P`-hard for `NP`
   (`∃ R, IsRandomOracle R ∧ ∀ L, InNP L → OracleInP R L`);
3. Every algorithmically random oracle `R` satisfies `NP ⊆ P^R`;
4. `μ({O | NP ⊆ P^O}) = 1` (`HasFullMeasure {O | ∀ L, InNP L → OracleInP O L}`). -/
theorem blw94_np_subset_bpp_iff_random_p_hard_for_np :
    ((∀ L : Lang, InNP L → InBPP L) ↔
      ∃ R : Seq, IsRandomOracle R ∧ ∀ L : Lang, InNP L → OracleInP R L) ∧
    ((∀ L : Lang, InNP L → InBPP L) ↔
      ∀ R : Seq, IsRandomOracle R → ∀ L : Lang, InNP L → OracleInP R L) ∧
    ((∀ L : Lang, InNP L → InBPP L) ↔
      HasFullMeasure {O : Seq | ∀ L : Lang, InNP L → OracleInP O L}) := by
  have h1 : (∀ L : Lang, InNP L → InBPP L) →
      ∀ R : Seq, IsRandomOracle R → ∀ L : Lang, InNP L → OracleInP R L :=
    fun hNB R hR L hL => inBPP_subset_oracleInP_of_random (hNB L hL) hR
  have h2 : (∀ R : Seq, IsRandomOracle R → ∀ L : Lang, InNP L → OracleInP R L) →
      HasFullMeasure {O : Seq | ∀ L : Lang, InNP L → OracleInP O L} :=
    fun hall => hasFullMeasure_mono (fun R hR => hall R hR) hasFullMeasure_random
  have h3 : HasFullMeasure {O : Seq | ∀ L : Lang, InNP L → OracleInP O L} →
      ∃ R : Seq, IsRandomOracle R ∧ ∀ L : Lang, InNP L → OracleInP R L := by
    intro hFull
    obtain ⟨R, hRNP, hRnot⟩ := exists_mem_inter_of_hasFullMeasure hFull hasMeasureZero_nonRandom
    exact ⟨R, not_not.mp hRnot, hRNP⟩
  have h4 : (∃ R : Seq, IsRandomOracle R ∧ ∀ L : Lang, InNP L → OracleInP R L) →
      ∀ L : Lang, InNP L → InBPP L := by
    rintro ⟨R, hR, hRNP⟩ L hL
    exact (blw94_bpp_eq_rec_inter_oracleInP_random hR L).mpr ⟨inNP_isComputableLang hL, hRNP L hL⟩
  exact ⟨⟨fun h => h3 (h2 (h1 h)), h4⟩, ⟨h1, fun h => h4 (h3 (h2 h))⟩,
    ⟨fun h => h2 (h1 h), fun h => h4 (h3 h)⟩⟩

/-- **Flagship Theorem 3b (`blw94_p_eq_np_iff_random_p_hard_for_np` — Book–Lutz–Wagner 1994):**
Under the explicit derandomization premise `P = BPP` (`∀ L, InBPP L → InP L`), `P = NP` holds
**if and only if** there exists an algorithmically random oracle `R` that is `P`-hard for `NP`
(`NP ⊆ P^R`), **if and only if** every random oracle satisfies `NP ⊆ P^R`, **if and only if**
`μ({O | NP ⊆ P^O}) = 1`. -/
theorem blw94_p_eq_np_iff_random_p_hard_for_np
    (hBPP : ∀ L : Lang, InBPP L → InP L) :
    ((∀ L : Lang, InNP L ↔ InP L) ↔
      ∃ R : Seq, IsRandomOracle R ∧ ∀ L : Lang, InNP L → OracleInP R L) ∧
    ((∀ L : Lang, InNP L ↔ InP L) ↔
      ∀ R : Seq, IsRandomOracle R → ∀ L : Lang, InNP L → OracleInP R L) ∧
    ((∀ L : Lang, InNP L ↔ InP L) ↔
      HasFullMeasure {O : Seq | ∀ L : Lang, InNP L → OracleInP O L}) := by
  have hNPeq : (∀ L : Lang, InNP L ↔ InP L) ↔ (∀ L : Lang, InNP L → InBPP L) := by
    constructor
    · intro h L hL; exact inP_subset_inBPP ((h L).mp hL)
    · intro h L; exact ⟨fun hL => hBPP L (h L hL), inP_subset_inNP⟩
  have h3a := blw94_np_subset_bpp_iff_random_p_hard_for_np
  exact ⟨hNPeq.trans h3a.1, hNPeq.trans h3a.2.1, hNPeq.trans h3a.2.2⟩

/-- **Flagship Theorem 3c (`blw94_p_eq_np_iff_bpp_and_random_p_hard` — Zero-Hypothesis Form):**
Completely unconditionally (without assuming `P = BPP`), `P = NP ∧ P = BPP` holds **if and only if**
`BPP ⊆ P` and there exists an algorithmically random oracle `R` with `NP ⊆ P^R`. -/
theorem blw94_p_eq_np_iff_bpp_and_random_p_hard :
    ((∀ L : Lang, InNP L ↔ InP L) ∧ (∀ L : Lang, InBPP L ↔ InP L)) ↔
      ((∀ L : Lang, InBPP L → InP L) ∧
        ∃ R : Seq, IsRandomOracle R ∧ ∀ L : Lang, InNP L → OracleInP R L) := by
  constructor
  · rintro ⟨hNP, hBPP⟩
    have hBPPsub : ∀ L, InBPP L → InP L := fun L h => (hBPP L).mp h
    exact ⟨hBPPsub, (blw94_p_eq_np_iff_random_p_hard_for_np hBPPsub).1.mp hNP⟩
  · rintro ⟨hBPPsub, hRand⟩
    exact ⟨(blw94_p_eq_np_iff_random_p_hard_for_np hBPPsub).1.mpr hRand,
      fun L => ⟨hBPPsub L, inP_subset_inBPP⟩⟩

/-- Unrelativized polynomial hierarchy `InPH L := OracleInPH (fun _ => false) L`. -/
def InPH (L : Lang) : Prop :=
  OracleInPH (fun _ => false) L

/-- Every language in `InPH` is computable (`IsComputableLang`). -/
theorem inPH_isComputableLang {L : Lang} (hL : InPH L) : IsComputableLang L := by
  obtain ⟨k, M, wBound, hM⟩ := hL
  have hEq : L = fun x =>
      evalPHBlocks (wBound.eval x.length) (M.accepts (ofPrefix [])) k true x := by
    funext x
    rw [← hM x]
    exact evalPHBlocks_congr_prefix M (wBound.eval x.length) k true x (fun _ => false)
      (ofPrefix []) (fun _ _ => by simp [ofPrefix])
  rw [hEq]
  exact (computable_evalPHBlocks M k true).comp
    (Computable.pair
      (Computable.pair (Computable.const [])
        ((primrec_polyBound_eval wBound).to_comp.comp Primrec.list_length.to_comp))
      Computable.id)

/-- **Book–Lutz–Wagner (1994) `PH` Random-Oracle Collapse Characterization:**
`PH ⊆ BPP` iff `∃ R` random with `PH ⊆ P^R` iff `∀ R` random, `PH ⊆ P^R` iff
`μ({O | PH ⊆ P^O}) = 1`. -/
theorem blw94_ph_subset_bpp_iff_random_p_hard_for_ph :
    ((∀ L : Lang, InPH L → InBPP L) ↔
      ∃ R : Seq, IsRandomOracle R ∧ ∀ L : Lang, InPH L → OracleInP R L) ∧
    ((∀ L : Lang, InPH L → InBPP L) ↔
      ∀ R : Seq, IsRandomOracle R → ∀ L : Lang, InPH L → OracleInP R L) ∧
    ((∀ L : Lang, InPH L → InBPP L) ↔
      HasFullMeasure {O : Seq | ∀ L : Lang, InPH L → OracleInP O L}) := by
  have h1 : (∀ L : Lang, InPH L → InBPP L) →
      ∀ R : Seq, IsRandomOracle R → ∀ L : Lang, InPH L → OracleInP R L :=
    fun hPB R hR L hL => inBPP_subset_oracleInP_of_random (hPB L hL) hR
  have h2 : (∀ R : Seq, IsRandomOracle R → ∀ L : Lang, InPH L → OracleInP R L) →
      HasFullMeasure {O : Seq | ∀ L : Lang, InPH L → OracleInP O L} :=
    fun hall => hasFullMeasure_mono (fun R hR => hall R hR) hasFullMeasure_random
  have h3 : HasFullMeasure {O : Seq | ∀ L : Lang, InPH L → OracleInP O L} →
      ∃ R : Seq, IsRandomOracle R ∧ ∀ L : Lang, InPH L → OracleInP R L := by
    intro hFull
    obtain ⟨R, hRPH, hRnot⟩ := exists_mem_inter_of_hasFullMeasure hFull hasMeasureZero_nonRandom
    exact ⟨R, not_not.mp hRnot, hRPH⟩
  have h4 : (∃ R : Seq, IsRandomOracle R ∧ ∀ L : Lang, InPH L → OracleInP R L) →
      ∀ L : Lang, InPH L → InBPP L := by
    rintro ⟨R, hR, hRPH⟩ L hL
    exact (blw94_bpp_eq_rec_inter_oracleInP_random hR L).mpr ⟨inPH_isComputableLang hL, hRPH L hL⟩
  exact ⟨⟨fun h => h3 (h2 (h1 h)), h4⟩, ⟨h1, fun h => h4 (h3 (h2 h))⟩,
    ⟨fun h => h2 (h1 h), fun h => h4 (h3 h)⟩⟩

end PNP.BLW94
