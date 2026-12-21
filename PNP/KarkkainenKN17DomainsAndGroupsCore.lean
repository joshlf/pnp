/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KarkkainenKN17LyndonLZFoundationsCore

/-!
# Tandem Domains and `p`-Groups Core (Karkkainen-Kempa-Nakashima-Puglisi-Shur)

This module builds the domain, tandem-domain, and `p`-group theory over the standalone
zero-Mathlib Lyndon/LZ77 core in `PNP.KarkkainenKN17LyndonLZFoundationsCore`, formalizing
Sections 3.2 and 3.3 of:
- Juha Karkkainen, Dominik Kempa, Yuto Nakashima, Simon J. Puglisi, and Arseny M. Shur,
  *"On the Size of Lempel-Ziv and Lyndon Factorizations"*,
  *STACS 2017*, LIPIcs Vol. 66, Article 45 (`doi:10.4230/LIPIcs.STACS.2017.45`,
  `arXiv:1611.08898v1`).

## Contents

1. **Domain Helpers and Proper-Prefix Separation (Section 1):**
   - `runBlock_proper_prefix_of_domStart_le`: whenever `domStart s R i d <= k < i`,
     `F_i ... F_{i+d-1}` is a strictly proper prefix of `f_k` and hence of `F_k`.
   - `runBlock_sub_occurs_in_prefix`: interior run containment lifts earlier occurrences.
2. **Tandem Domains (`Definitions 9 and 10`, `Lemmas 11 and 12`, Section 2):**
   - `IsTandemDomain`, equivalence with extended-domain equality (`isTandemDomain_iff_extdom_eq`),
     explicit decomposition `F_i = F_{i+1} ... F_{i+d} x` with `x != []` (`tandem_decomp`),
     `tandemAssocInterval`, Remark containment (`tandemAssocInterval_in_first_run`,
     `tandemAssocInterval_sub_extdom`), `lemma11_tandem_boundary`, and all four cases of
     `lemma12_disjoint_tandems`.
3. **`p`-Groups (`Definitions 13 and 15`, `Lemmas 14, 16, 18`, `Corollary 17`, Section 3):**
   - `IsPGroup`, `isPGroup_iff_tandems`, `groupAssocInterval`, `group_decomp`,
     `lemma14_pgroup_tandems_disjoint`, `lemma16_pgroup_reverse_concat`,
     `cor17_pgroup_boundaries`, and `lemma18_disjoint_pgroups`.
-/

set_option autoImplicit false

namespace PNP.KarkkainenKN17DomainsAndGroupsCore

open PNP.KarkkainenKN17LyndonLZFoundationsCore

/-! ## Section 1: Domain Helpers and Proper-Prefix Separation -/

/-- Disjointness predicate for two half-open intervals `[a1, b1)` and `[a2, b2)`. -/
def IntervalsDisjoint (I1 I2 : Prod Nat Nat) : Prop :=
  I1.2 <= I2.1 \/ I2.2 <= I1.1

/-- Symmetry of `IntervalsDisjoint`. -/
theorem intervalsDisjoint_symm {I1 I2 : Prod Nat Nat} (h : IntervalsDisjoint I1 I2) :
    IntervalsDisjoint I2 I1 :=
  h.elim Or.inr Or.inl

/-- Two non-empty half-open intervals are disjoint iff no point lies in both. -/
theorem intervalsDisjoint_iff_no_point {I1 I2 : Prod Nat Nat}
    (h1 : I1.1 < I1.2) (h2 : I2.1 < I2.2) :
    IntervalsDisjoint I1 I2 <->
    forall pos, Not (I1.1 <= pos /\ pos < I1.2 /\ I2.1 <= pos /\ pos < I2.2) := by
  constructor
  . intro h pos hp
    cases h with
    | inl ha => omega
    | inr hb => omega
  . intro h
    by_cases ha : I1.2 <= I2.1
    . exact Or.inl ha
    . by_cases hb : I2.2 <= I1.1
      . exact Or.inr hb
      . exfalso
        by_cases hle : I1.1 <= I2.1
        . exact h I2.1 (by omega)
        . exact h I1.1 (by omega)

/-- Any non-empty `d`-domain prefix `F_i ... F_{i+d-1}` of `f_k` (for `domStart <= k < i`)
is strictly shorter than `f_k`, so the remainder `x` in `f_k = F_i ... F_{i+d-1} x` is
non-empty. -/
theorem runBlock_proper_prefix_of_domStart_le {alpha : Type} [AlphabetOrder alpha]
    [DecidableEq alpha] {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {i d k : Nat} (hd : 1 <= d) (hid : i + d <= R.length)
    (hjk : domStart s R i d <= k) (hki : k < i) :
    exists x, Not (x = []) /\ runBlock R i d ++ x = (R[k]'(by omega)).word := by
  have hk : k < R.length := by omega
  have hpre := runBlock_prefix_of_domStart_le hR hd hid hjk hki
  cases hpre with
  | intro x hx =>
    refine Exists.intro x (And.intro ?_ hx)
    intro hnil
    subst hnil
    rw [List.append_nil] at hx
    by_cases hd1 : d = 1
    . subst hd1
      rw [runBlock_one R (show i < R.length by omega)] at hx
      have hlt := lemma3_f_vs_F hR hk (show i < R.length by omega) hki
      rw [hx] at hlt
      exact lexLt_irrefl _ hlt
    . have hd2 : 2 <= d := by omega
      have hsplit : runBlock R i d = runBlock R i (d - 1) ++ (R[i + (d - 1)]'(by omega)).expand := by
        conv => lhs; rw [show d = (d - 1) + 1 by omega]
        rw [runBlock_add, runBlock_one R (by omega)]
      have hl_idx : i + (d - 1) < R.length := by omega
      have hl_props := hR.2.1 (R[i + (d - 1)]'hl_idx) (List.getElem_mem hl_idx)
      have hl_exp : (R[i + (d - 1)]'hl_idx).expand =
          repeatWord (R[i + (d - 1)]'hl_idx).word ((R[i + (d - 1)]'hl_idx).exp - 1) ++
          (R[i + (d - 1)]'hl_idx).word := by
        unfold LyndonRun.expand
        rw [show (R[i + (d - 1)]'hl_idx).exp = ((R[i + (d - 1)]'hl_idx).exp - 1) + 1 by have := hl_props.2; omega]
        exact repeatWord_succ_right _ _
      have hfk_eq : (runBlock R i (d - 1) ++
            repeatWord (R[i + (d - 1)]'hl_idx).word ((R[i + (d - 1)]'hl_idx).exp - 1)) ++
          (R[i + (d - 1)]'hl_idx).word = (R[k]'hk).word := by
        rw [List.append_assoc, <- hl_exp, <- hsplit, hx]
      have hpref_ne : Not (runBlock R i (d - 1) ++
            repeatWord (R[i + (d - 1)]'hl_idx).word ((R[i + (d - 1)]'hl_idx).exp - 1) = []) := by
        intro hnil2
        have h1 := (List.append_eq_nil_iff.mp hnil2).1
        have hpos := runBlock_length_pos hR (show 1 <= d - 1 by omega) (show i + (d - 1) <= R.length by omega)
        rw [h1] at hpos; simp at hpos
      have hfk_lt := (hR.2.1 (R[k]'hk) (List.getElem_mem hk)).1.2 _ _ hpref_ne hl_props.1.1 hfk_eq
      have hfl_lt := isStrictDecRuns_get hR.2.2 k (i + (d - 1)) hk hl_idx (by omega)
      exact lexLt_asymm hfk_lt hfl_lt

/-- Proper prefix lifts from `f_k` to the full Lyndon run `F_k = f_k^{e_k}`. -/
theorem runBlock_proper_prefix_expand_of_domStart_le {alpha : Type} [AlphabetOrder alpha]
    [DecidableEq alpha] {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {i d k : Nat} (hd : 1 <= d) (hid : i + d <= R.length)
    (hjk : domStart s R i d <= k) (hki : k < i) :
    exists x, Not (x = []) /\ runBlock R i d ++ x = (R[k]'(by omega)).expand := by
  have hk : k < R.length := by omega
  cases runBlock_proper_prefix_of_domStart_le hR hd hid hjk hki with
  | intro x0 hx0 =>
    have hpre_exp := isPrefix_repeatWord (R[k]'hk).word (hR.2.1 (R[k]'hk) (List.getElem_mem hk)).2
    cases hpre_exp with
    | intro y hy =>
      refine Exists.intro (x0 ++ y) (And.intro ?_ ?_)
      . intro hnil; exact hx0.1 (List.append_eq_nil_iff.mp hnil).1
      . rw [<- List.append_assoc, hx0.2]; exact hy

/-- If `F_r` lies inside `runBlock R a len` and `u` is a prefix of `f_r`, while `runBlock R a len`
occurs at `pos`, then `u` occurs at `pos + (runBlock R a (r - a)).length`. -/
theorem occursAt_prefix_of_inner_run {alpha : Type} [AlphabetOrder alpha] {s : List alpha}
    {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {a len r pos : Nat} {u : List alpha}
    (ha : a <= r) (hr : r < a + len) (hlen : a + len <= R.length)
    (hocc : OccursAt s (runBlock R a len) pos)
    (hpre : IsPrefix u (R[r]'(by omega)).word) :
    OccursAt s u (pos + (runBlock R a (r - a)).length) := by
  have hsplit1 : runBlock R a len =
      runBlock R a (r - a) ++ (R[r]'(by omega)).expand ++ runBlock R (r + 1) (a + len - (r + 1)) := by
    have h1 : len = (r - a) + (1 + (a + len - (r + 1))) := by omega
    conv => lhs; rw [h1]
    rw [runBlock_add, runBlock_add, show a + (r - a) = r by omega, runBlock_one R (by omega),
      List.append_assoc]
  rw [hsplit1] at hocc
  have hocc_Fr := occursAt_of_sub hocc
  have hpre_Fr : IsPrefix u (R[r]'(by omega)).expand :=
    isPrefix_trans hpre (isPrefix_repeatWord _ (hR.2.1 (R[r]'(by omega)) (List.getElem_mem (by omega))).2)
  exact occursAt_of_prefix hocc_Fr hpre_Fr

/-- `domStart s R 0 d = 0` for any valid order `d`. -/
theorem domStart_zero {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {d : Nat} (hd : 1 <= d) (h0d : d <= R.length) : domStart s R 0 d = 0 := by
  have hle := (domStart_spec hR hd (show 0 + d <= R.length by omega)).1
  omega

/-- If `domStart s R i d = j`, then `domStart s R j d' = j` for every valid `d'`. -/
theorem domStart_at_domStart {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {i d d' : Nat} (hd : 1 <= d) (hid : i + d <= R.length)
    (hne : domStart s R i d < i) (hd' : 1 <= d') (hjd' : domStart s R i d + d' <= R.length) :
    domStart s R (domStart s R i d) d' = domStart s R i d := by
  have hle := (domStart_spec hR hd' hjd').1
  have hge := lemma6_domain_sub hR hd hid (Nat.le_refl _) hne hd' hjd'
  omega

/-! ## Section 2: Tandem Domains (Definitions 9 and 10, Lemmas 11 and 12) -/

/-- Definition 9 of Karkkainen et al. (STACS 2017): the pair `dom_{d+1}(F_i), dom_d(F_{i+1})`
is a tandem domain if both domains start at the same Lyndon run `F_j` (`j <= i`). -/
def IsTandemDomain {alpha : Type} [DecidableEq alpha] (s : List alpha)
    (R : List (LyndonRun alpha)) (i d : Nat) : Prop :=
  1 <= d /\ i + d + 1 <= R.length /\ domStart s R i (d + 1) = domStart s R (i + 1) d

/-- Equivalence between `IsTandemDomain` and equality of extended domains
`extdom_{d+1}(F_i) = extdom_d(F_{i+1})`. -/
theorem isTandemDomain_iff_extdom_eq {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i d : Nat}
    (hd : 1 <= d) (hid : i + d + 1 <= R.length) :
    IsTandemDomain s R i d <-> extdomInterval s R i (d + 1) = extdomInterval s R (i + 1) d := by
  unfold IsTandemDomain extdomInterval
  constructor
  . intro h
    rw [h.2.2, show i + (d + 1) = i + 1 + d by omega]
  . intro h
    refine And.intro hd (And.intro hid ?_)
    have h1 : runStart R (domStart s R i (d + 1)) = runStart R (domStart s R (i + 1) d) :=
      congrArg Prod.fst h
    have hle1 := (domStart_spec hR (show 1 <= d + 1 by omega) (show i + (d + 1) <= R.length by omega)).1
    have hle2 := (domStart_spec hR hd (show (i + 1) + d <= R.length by omega)).1
    exact runStart_inj hR (by omega) (by omega) h1

/-- Definition 10 decomposition with explicit `x != []` proof: in a tandem domain
`(dom_{d+1}(F_i), dom_d(F_{i+1}))`, `F_i = F_{i+1} ... F_{i+d} ++ x` with `x != []`. -/
theorem tandem_decomp {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i d : Nat}
    (ht : IsTandemDomain s R i d) :
    exists x, Not (x = []) /\
      (R[i]'(by have := ht.2.1; omega)).expand = runBlock R (i + 1) d ++ x := by
  have hd : 1 <= d := ht.1
  have hid : i + d + 1 <= R.length := ht.2.1
  have hle1 := (domStart_spec hR (show 1 <= d + 1 by omega) (by omega)).1
  have hjle : domStart s R (i + 1) d <= i := by rw [<- ht.2.2]; exact hle1
  cases runBlock_proper_prefix_expand_of_domStart_le hR hd (show (i + 1) + d <= R.length by omega)
      hjle (by omega) with
  | intro x hx => exact Exists.intro x (And.intro hx.1 hx.2.symm)

/-- Character interval `[a, b)` of the substring `x F_{i+1} ... F_{i+d}` associated with the
tandem domain `(dom_{d+1}(F_i), dom_d(F_{i+1}))` (Definition 10). -/
def tandemAssocInterval {alpha : Type} [DecidableEq alpha] (s : List alpha)
    (R : List (LyndonRun alpha)) (i d : Nat) : Prod Nat Nat :=
  let j := domStart s R i (d + 1)
  (runStart R j + (runBlock R (i + 1) d).length, runStart R j + (runBlock R i (d + 1)).length)

/-- Length and slice characterization of `tandemAssocInterval`: its string content equals
`x ++ F_{i+1} ... F_{i+d}` and its length equals `|F_i| > 0`. -/
theorem tandemAssocInterval_slice {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i d : Nat}
    (ht : IsTandemDomain s R i d) {x : List alpha}
    (hx : (R[i]'(by have := ht.2.1; omega)).expand = runBlock R (i + 1) d ++ x) :
    let I := tandemAssocInterval s R i d
    I.1 < I.2 /\ I.2 <= s.length /\
    I.2 - I.1 = (R[i]'(by have := ht.2.1; omega)).expand.length /\
    slice s I.1 I.2 = x ++ runBlock R (i + 1) d := by
  have hd : 1 <= d := ht.1
  have hid : i + d + 1 <= R.length := ht.2.1
  have hi : i < R.length := by omega
  have hblk : runBlock R i (d + 1) = (R[i]'hi).expand ++ runBlock R (i + 1) d := by
    rw [show d + 1 = 1 + d by omega, runBlock_add, runBlock_one R hi]
  have hblen : (runBlock R i (d + 1)).length = (R[i]'hi).expand.length + (runBlock R (i + 1) d).length := by
    rw [hblk, List.length_append]
  have hFi_pos := run_expand_length_pos hR hi
  have hds := domStart_spec hR (show 1 <= d + 1 by omega) (by omega)
  have hocc := hds.2.2.1
  dsimp only [tandemAssocInterval]
  refine And.intro (by omega) (And.intro (by have := hocc.1; omega) (And.intro (by omega) ?_))
  have hfull : runBlock R i (d + 1) = runBlock R (i + 1) d ++ (x ++ runBlock R (i + 1) d) ++ [] := by
    rw [List.append_nil, <- List.append_assoc, <- hx, <- hblk]
  rw [hfull] at hocc
  have hsub := occursAt_of_sub hocc
  have hlen_eq : (runBlock R (i + 1) d).length + (x ++ runBlock R (i + 1) d).length =
      (runBlock R i (d + 1)).length := by
    rw [List.length_append, hblen, hx, List.length_append]; omega
  have hsub2 := hsub.2
  rw [Nat.add_assoc, hlen_eq] at hsub2
  exact hsub2

/-- Remark after Definition 10 (non-empty domain case): if `dom_{d+1}(F_i) != []`, then the
tandem-associated substring lies inside `F_j` (`[runStart R j, runStart R (j + 1))`). -/
theorem tandemAssocInterval_in_first_run {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i d : Nat}
    (ht : IsTandemDomain s R i d) (hne : domStart s R i (d + 1) < i) :
    let j := domStart s R i (d + 1)
    runStart R j <= (tandemAssocInterval s R i d).1 /\
    (tandemAssocInterval s R i d).2 <= runStart R (j + 1) := by
  have hid : i + d + 1 <= R.length := ht.2.1
  have hin := domAssocInterval_in_first_run hR (show 1 <= d + 1 by omega) (by omega) hne
  dsimp only [tandemAssocInterval, domAssocInterval] at hin |-
  exact And.intro (Nat.le_add_right _ _) hin

/-- Remark after Definition 10 (general case): the tandem-associated substring always lies
inside `extdom_{d+1}(F_i)`. -/
theorem tandemAssocInterval_sub_extdom {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i d : Nat}
    (ht : IsTandemDomain s R i d) :
    (extdomInterval s R i (d + 1)).1 <= (tandemAssocInterval s R i d).1 /\
    (tandemAssocInterval s R i d).2 <= (extdomInterval s R i (d + 1)).2 := by
  have hid : i + d + 1 <= R.length := ht.2.1
  have hsub := domAssocInterval_sub_extdom hR (show 1 <= d + 1 by omega) (by omega)
  dsimp only [tandemAssocInterval, domAssocInterval, extdomInterval] at hsub |-
  exact And.intro (Nat.le_add_right _ _) hsub.2

/-- Lemma 11 of Karkkainen et al. (STACS 2017): every substring associated with a tandem
domain contains at least one non-overlapping LZ77 phrase boundary. -/
theorem lemma11_tandem_boundary {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} {P : List (List alpha)}
    (hR : IsLyndonRuns s R) (hP : IsLZ77No s P) {i d : Nat} (ht : IsTandemDomain s R i d) :
    1 <= boundaryCount P (tandemAssocInterval s R i d).1 (tandemAssocInterval s R i d).2 := by
  apply boundaryCount_pos_of_hasBoundary
  cases tandem_decomp hR ht with
  | intro x hx =>
    have hsl := tandemAssocInterval_slice hR ht hx.2
    let I := tandemAssocInterval s R i d
    by_cases hhas : HasBoundaryIn P I.1 I.2
    . exact hhas
    . exfalso
      cases no_boundary_implies_strict_prev_occ hP hsl.1 hsl.2.1 hhas with
      | intro q hq =>
        have hq_occ : OccursAt s (x ++ runBlock R (i + 1) d ++ []) q := by
          rw [List.append_nil, <- hsl.2.2.2]; exact hq.2
        have hbeta_occ := occursAt_of_sub hq_occ
        have hlen_x : I.2 - I.1 = x.length + (runBlock R (i + 1) d).length := by
          rw [hsl.2.2.1, hx.2, List.length_append]; omega
        have hqlt : q + x.length < runStart R (domStart s R (i + 1) d) := by
          have h1 : q + (I.2 - I.1) < I.1 := hq.1
          rw [hlen_x] at h1
          dsimp only [I, tandemAssocInterval] at h1
          rw [ht.2.2] at h1
          omega
        have hlm := (domStart_spec hR ht.1 (show (i + 1) + d <= R.length by have := ht.2.1; omega)).2.2
        exact hlm.2 (q + x.length) hqlt hbeta_occ

/-- Disjointness predicate for two tandem domains `(i, i+1)` and `(k, k+1)`. -/
def AreDisjointTandems (i k : Nat) : Prop :=
  i + 1 < k \/ k + 1 < i

/-- Directed version of Lemma 12 (`i + 1 < k`), covering all four domain-emptiness cases. -/
theorem lemma12_disjoint_tandems_lt {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {i d k e : Nat} (hti : IsTandemDomain s R i d) (htk : IsTandemDomain s R k e)
    (hik : i + 1 < k) :
    IntervalsDisjoint (tandemAssocInterval s R i d) (tandemAssocInterval s R k e) := by
  let j1 := domStart s R i (d + 1)
  let j2 := domStart s R k (e + 1)
  have hj1_le : j1 <= i := (domStart_spec hR (show 1 <= d + 1 by omega) (by have := hti.2.1; omega)).1
  have hj2_le : j2 <= k := (domStart_spec hR (show 1 <= e + 1 by omega) (by have := htk.2.1; omega)).1
  -- Shared subcase: `j1 = j2` (covers Case 1b and Case 4c simultaneously).
  have hsame : j1 = j2 ->
      IntervalsDisjoint (tandemAssocInterval s R i d) (tandemAssocInterval s R k e) := by
    intro heq
    right
    have hpre_k := runBlock_prefix_of_domStart_le hR (show 1 <= e + 1 by omega)
      (by have := htk.2.1; omega) (show j2 <= i + 1 by omega) hik
    have hlen1 := isPrefix_length_le hpre_k
    have hlen2 := isPrefix_length_le (isPrefix_repeatWord (R[i + 1]'(by have := htk.2.1; omega)).word
      (hR.2.1 (R[i + 1]'(by have := htk.2.1; omega)) (List.getElem_mem (by have := htk.2.1; omega))).2)
    have hlen3 : (R[i + 1]'(by have := htk.2.1; omega)).expand.length <= (runBlock R (i + 1) d).length := by
      have hd1 : d = 1 + (d - 1) := by have := hti.1; omega
      conv => rhs; rw [hd1, runBlock_add, runBlock_one R (by have := htk.2.1; omega)]
      rw [List.length_append]; omega
    dsimp only [tandemAssocInterval]
    change runStart R j2 + (runBlock R k (e + 1)).length <=
      runStart R j1 + (runBlock R (i + 1) d).length
    rw [heq]; unfold LyndonRun.expand at hlen3; omega
  by_cases hj1_lt : j1 < i
  . by_cases hj2_lt : j2 < k
    . -- Case 1: both `dom_{d+1}(F_i)` and `dom_{e+1}(F_k)` are non-empty.
      by_cases heq : j1 = j2
      . exact hsame heq
      . have hin1 := tandemAssocInterval_in_first_run hR hti hj1_lt
        have hin2 := tandemAssocInterval_in_first_run hR htk hj2_lt
        by_cases h12 : j1 < j2
        . left
          have hmono := runStart_mono hR (show j1 + 1 <= j2 by omega) (by have := htk.2.1; omega)
          exact Nat.le_trans hin1.2 (Nat.le_trans hmono hin2.1)
        . right
          have hmono := runStart_mono hR (show j2 + 1 <= j1 by omega) (by have := hti.2.1; omega)
          exact Nat.le_trans hin2.2 (Nat.le_trans hmono hin1.1)
    . -- Case 2: `dom_{d+1}(F_i)` non-empty and `dom_{e+1}(F_k)` empty (`j2 = k`).
      have hin1 := tandemAssocInterval_in_first_run hR hti hj1_lt
      have hsub2 := tandemAssocInterval_sub_extdom hR htk
      have hj2k : j2 = k := by omega
      left
      have hmono := runStart_mono hR (show j1 + 1 <= k by omega) (by have := htk.2.1; omega)
      dsimp only [extdomInterval] at hsub2
      change (tandemAssocInterval s R i d).2 <= (tandemAssocInterval s R k e).1
      have h21 : runStart R k <= (tandemAssocInterval s R k e).1 := by
        have := hsub2.1; change runStart R j2 <= _ at this; rwa [hj2k] at this
      exact Nat.le_trans hin1.2 (Nat.le_trans hmono h21)
  . have hj1i : j1 = i := by omega
    have hsub1 := tandemAssocInterval_sub_extdom hR hti
    dsimp only [extdomInterval] at hsub1
    have h1_end : (tandemAssocInterval s R i d).2 <= runStart R (i + d + 1) := by
      have := hsub1.2; rwa [show i + (d + 1) = i + d + 1 by omega] at this
    by_cases hj2_lt : j2 < k
    . -- Case 4: `dom_{d+1}(F_i)` empty (`j1 = i`) and `dom_{e+1}(F_k)` non-empty (`j2 < k`).
      by_cases heq : j1 = j2
      . exact hsame heq
      . have hin2 := tandemAssocInterval_in_first_run hR htk hj2_lt
        by_cases h21 : j2 < i
        . right
          have hmono := runStart_mono hR (show j2 + 1 <= i by omega) (by have := hti.2.1; omega)
          have h1s : runStart R i <= (tandemAssocInterval s R i d).1 := by
            have := hsub1.1; change runStart R j1 <= _ at this; rwa [hj1i] at this
          exact Nat.le_trans hin2.2 (Nat.le_trans hmono h1s)
        . -- Subcase 4b: `i < j2`, prove `i + d < j2`.
          have hi_lt_j2 : i < j2 := by omega
          have hid_lt_j2 : i + d < j2 := by
            by_cases hlt : i + d < j2
            . exact hlt
            . exfalso
              have hpre_k := runBlock_prefix_of_domStart_le hR (show 1 <= e + 1 by omega)
                (by have := htk.2.1; omega) (Nat.le_refl j2) hj2_lt
              have hocc_i : OccursAt s (runBlock R (i + 1) d) (runStart R i) := by
                have hlm_i := (domStart_spec hR hti.1 (show (i + 1) + d <= R.length by have := hti.2.1; omega)).2.2
                have hdi1 : domStart s R (i + 1) d = i := by rw [<- hti.2.2]; exact hj1i
                rw [hdi1] at hlm_i; exact hlm_i.1
              have hocc_k := occursAt_prefix_of_inner_run hR (a := i + 1) (len := d) (r := j2)
                (by omega) (by omega) (by have := hti.2.1; omega) hocc_i hpre_k
              have hpos_lt : runStart R i + (runBlock R (i + 1) (j2 - (i + 1))).length < runStart R j2 := by
                have hlen_sub : (runBlock R (i + 1) (j2 - (i + 1))).length <= (runBlock R (i + 1) d).length := by
                  have h1 := runStart_add_runBlock R (i := i + 1) (d := j2 - (i + 1))
                  have h2 := runStart_add_runBlock R (i := i + 1) (d := d)
                  have h3 := runStart_mono hR (show i + 1 + (j2 - (i + 1)) <= i + 1 + d by omega)
                    (by have := hti.2.1; omega)
                  omega
                have hlt_Fi : (runBlock R (i + 1) d).length <
                    (R[i]'(by have := hti.2.1; omega)).expand.length := by
                  cases runBlock_proper_prefix_expand_of_domStart_le hR hti.1
                      (show (i + 1) + d <= R.length by have := hti.2.1; omega)
                      (by rw [<- hti.2.2]; exact hj1_le) (by omega) with
                  | intro x hx =>
                    have hxp : 0 < x.length := by
                      cases hxv : x with | nil => exact False.elim (hx.1 hxv) | cons _ _ => simp
                    have := congrArg List.length hx.2; rw [List.length_append] at this; omega
                have hsucc_i := runStart_succ R (show i < R.length by have := hti.2.1; omega)
                have hmono_j2 := runStart_mono hR (show i + 1 <= j2 by omega) (by have := htk.2.1; omega)
                omega
              exact (domStart_spec hR (show 1 <= e + 1 by omega) (by have := htk.2.1; omega)).2.2.2
                (runStart R i + (runBlock R (i + 1) (j2 - (i + 1))).length) hpos_lt hocc_k
          left
          have hmono := runStart_mono hR (show i + d + 1 <= j2 by omega) (by have := htk.2.1; omega)
          exact Nat.le_trans h1_end (Nat.le_trans hmono hin2.1)
    . -- Case 3: both `dom_{d+1}(F_i)` and `dom_{e+1}(F_k)` are empty (`j1 = i, j2 = k`).
      have hj2k : j2 = k := by omega
      have hid_lt_k : i + d < k := by
        by_cases hlt : i + d < k
        . exact hlt
        . exfalso
          have hpre_k1 := runBlock_prefix_of_domStart_le hR htk.1
            (show (k + 1) + e <= R.length by have := htk.2.1; omega)
            (by rw [<- htk.2.2]; exact hj2_le) (by omega)
          have hocc_i : OccursAt s (runBlock R (i + 1) d) (runStart R i) := by
            have hlm_i := (domStart_spec hR hti.1 (show (i + 1) + d <= R.length by have := hti.2.1; omega)).2.2
            have hdi1 : domStart s R (i + 1) d = i := by rw [<- hti.2.2]; exact hj1i
            rw [hdi1] at hlm_i; exact hlm_i.1
          have hocc_k1 := occursAt_prefix_of_inner_run hR (a := i + 1) (len := d) (r := k)
            (by omega) (by omega) (by have := hti.2.1; omega) hocc_i hpre_k1
          have hlen_le : (runBlock R (i + 1) (k - (i + 1))).length <= (runBlock R (i + 1) d).length := by
            have h1 := runStart_add_runBlock R (i := i + 1) (d := k - (i + 1))
            have h2 := runStart_add_runBlock R (i := i + 1) (d := d)
            have h3 := runStart_mono hR (show i + 1 + (k - (i + 1)) <= i + 1 + d by omega)
              (by have := hti.2.1; omega)
            omega
          have hlt_Fi : (runBlock R (i + 1) d).length < (R[i]'(by have := hti.2.1; omega)).expand.length := by
            cases runBlock_proper_prefix_expand_of_domStart_le hR hti.1
                (show (i + 1) + d <= R.length by have := hti.2.1; omega)
                (by rw [<- hti.2.2]; exact hj1_le) (by omega) with
            | intro x hx =>
              have hxp : 0 < x.length := by
                cases hxv : x with | nil => exact False.elim (hx.1 hxv) | cons _ _ => simp
              have := congrArg List.length hx.2; rw [List.length_append] at this; omega
          have hsucc_i := runStart_succ R (show i < R.length by have := hti.2.1; omega)
          have hmono_k := runStart_mono hR (show i + 1 <= k by omega) (by have := htk.2.1; omega)
          have hlm_k1 := (domStart_spec hR htk.1 (show (k + 1) + e <= R.length by have := htk.2.1; omega)).2.2
          have hdk1 : domStart s R (k + 1) e = k := by rw [<- htk.2.2]; exact hj2k
          rw [hdk1] at hlm_k1
          exact hlm_k1.2 (runStart R i + (runBlock R (i + 1) (k - (i + 1))).length)
            (by omega) hocc_k1
      left
      have hsub2 := tandemAssocInterval_sub_extdom hR htk
      dsimp only [extdomInterval] at hsub2
      have h2s : runStart R k <= (tandemAssocInterval s R k e).1 := by
        have := hsub2.1; change runStart R j2 <= _ at this; rwa [hj2k] at this
      have hmono := runStart_mono hR (show i + d + 1 <= k by omega) (by have := htk.2.1; omega)
      exact Nat.le_trans h1_end (Nat.le_trans hmono h2s)

/-- Lemma 12 of Karkkainen et al. (STACS 2017): substrings associated with disjoint tandem
domains do not overlap. -/
theorem lemma12_disjoint_tandems {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {i d k e : Nat} (hti : IsTandemDomain s R i d) (htk : IsTandemDomain s R k e)
    (hdisj : AreDisjointTandems i k) :
    IntervalsDisjoint (tandemAssocInterval s R i d) (tandemAssocInterval s R k e) := by
  cases hdisj with
  | inl hik => exact lemma12_disjoint_tandems_lt hR hti htk hik
  | inr hki => exact intervalsDisjoint_symm (lemma12_disjoint_tandems_lt hR htk hti hki)

/-! ## Section 3: `p`-Groups (Definitions 13 and 15, Lemmas 14, 16, 18, Corollary 17) -/

/-- Definition 13 of Karkkainen et al. (STACS 2017): a `p`-group (`p >= 2`) consists of `p`
domains `dom_{d+p-1}(F_i), ..., dom_d(F_{i+p-1})` sharing the same starting run `F_j`. -/
def IsPGroup {alpha : Type} [DecidableEq alpha] (s : List alpha)
    (R : List (LyndonRun alpha)) (i d p : Nat) : Prop :=
  1 <= d /\ 2 <= p /\ i + d + p - 1 <= R.length /\
  forall t, t < p -> domStart s R (i + t) (d + p - 1 - t) = domStart s R i (d + p - 1)

/-- Each adjacent pair `t < p - 1` inside a `p`-group forms a tandem domain. -/
theorem isPGroup_tandem {alpha : Type} [DecidableEq alpha] {s : List alpha}
    {R : List (LyndonRun alpha)} {i d p : Nat} (hg : IsPGroup s R i d p) {t : Nat}
    (ht : t < p - 1) : IsTandemDomain s R (i + t) (d + p - 2 - t) := by
  refine And.intro (by have := hg.1; omega) (And.intro (by have := hg.2.2.1; omega) ?_)
  have h1 := hg.2.2.2 t (by omega)
  have h2 := hg.2.2.2 (t + 1) (by omega)
  have heq1 : d + p - 2 - t + 1 = d + p - 1 - t := by have := hg.1; omega
  have heq2 : i + t + 1 = i + (t + 1) := by omega
  have heq3 : d + p - 2 - t = d + p - 1 - (t + 1) := by have := hg.1; omega
  rw [heq1, heq2, heq3, h1, h2]

/-- Conversely, `p - 1` consecutive tandem domains form a `p`-group. -/
theorem isPGroup_of_tandems {alpha : Type} [DecidableEq alpha] {s : List alpha}
    {R : List (LyndonRun alpha)} {i d p : Nat} (hd : 1 <= d) (hp : 2 <= p)
    (hbound : i + d + p - 1 <= R.length)
    (htan : forall t, t < p - 1 -> IsTandemDomain s R (i + t) (d + p - 2 - t)) :
    IsPGroup s R i d p := by
  refine And.intro hd (And.intro hp (And.intro hbound ?_))
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have hprev := ih (by omega)
    have htand := (htan t (by omega)).2.2
    have heq1 : d + p - 2 - t + 1 = d + p - 1 - t := by omega
    have heq2 : i + t + 1 = i + (t + 1) := by omega
    have heq3 : d + p - 2 - t = d + p - 1 - (t + 1) := by omega
    rw [heq1, heq2, heq3] at htand
    rw [<- htand, hprev]

/-- Character interval of the substring `x F_{i+1} ... F_{i+p+d-2}` associated with a
`p`-group (Definition 15). -/
def groupAssocInterval {alpha : Type} [DecidableEq alpha] (s : List alpha)
    (R : List (LyndonRun alpha)) (i d p : Nat) : Prod Nat Nat :=
  let j := domStart s R i (d + p - 1)
  (runStart R j + (runBlock R (i + p - 1) d).length,
   runStart R j + (runBlock R i (d + p - 1)).length)

/-- Exact coordinates of tandem `t < p - 1` inside a `p`-group share the common start `j`. -/
theorem pgroup_tandem_coords {alpha : Type} [DecidableEq alpha] {s : List alpha}
    {R : List (LyndonRun alpha)} {i d p : Nat} (hg : IsPGroup s R i d p) {t : Nat}
    (ht : t < p - 1) :
    let j := domStart s R i (d + p - 1)
    tandemAssocInterval s R (i + t) (d + p - 2 - t) =
      (runStart R j + (runBlock R (i + t + 1) (d + p - 2 - t)).length,
       runStart R j + (runBlock R (i + t) (d + p - 1 - t)).length) := by
  have h1 := hg.2.2.2 t (by omega)
  have heq1 : d + p - 2 - t + 1 = d + p - 1 - t := by have := hg.1; omega
  unfold tandemAssocInterval
  rw [heq1, h1]

/-- Monotonicity of suffix block lengths inside a `p`-group. -/
theorem pgroup_suffix_len_mono {alpha : Type} [AlphabetOrder alpha] {s : List alpha}
    {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i d p t1 t2 : Nat}
    (hd : 1 <= d) (hp : 2 <= p) (hbound : i + d + p - 1 <= R.length)
    (ht12 : t1 <= t2) (ht2 : t2 <= p - 1) :
    (runBlock R (i + t2) (d + p - 1 - t2)).length <=
    (runBlock R (i + t1) (d + p - 1 - t1)).length := by
  have h1 := runStart_add_runBlock R (i := i + t1) (d := d + p - 1 - t1)
  have h2 := runStart_add_runBlock R (i := i + t2) (d := d + p - 1 - t2)
  have heq : i + t1 + (d + p - 1 - t1) = i + t2 + (d + p - 1 - t2) := by omega
  rw [heq] at h1
  have hmono := runStart_mono hR (show i + t1 <= i + t2 by omega) (by omega)
  omega

/-- Lemma 14 of Karkkainen et al. (STACS 2017): substrings associated with distinct tandem
domains from the same `p`-group do not overlap. -/
theorem lemma14_pgroup_tandems_disjoint {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {i d p t1 t2 : Nat} (hg : IsPGroup s R i d p)
    (ht1 : t1 < p - 1) (ht2 : t2 < p - 1) (hne : Not (t1 = t2)) :
    IntervalsDisjoint
      (tandemAssocInterval s R (i + t1) (d + p - 2 - t1))
      (tandemAssocInterval s R (i + t2) (d + p - 2 - t2)) := by
  rw [pgroup_tandem_coords hg ht1, pgroup_tandem_coords hg ht2]
  by_cases hlt : t1 < t2
  . right
    have hmono := pgroup_suffix_len_mono hR hg.1 hg.2.1 hg.2.2.1
      (show t1 + 1 <= t2 by omega) (by omega)
    have hEq1 : d + p - 2 - t1 = d + p - 1 - (t1 + 1) := by have := hg.1; omega
    have hEq2 : i + t1 + 1 = i + (t1 + 1) := by omega
    rw [hEq1, hEq2]; omega
  . left
    have hmono := pgroup_suffix_len_mono hR hg.1 hg.2.1 hg.2.2.1
      (show t2 + 1 <= t1 by omega) (by omega)
    have hEq1 : d + p - 2 - t2 = d + p - 1 - (t2 + 1) := by have := hg.1; omega
    have hEq2 : i + t2 + 1 = i + (t2 + 1) := by omega
    rw [hEq1, hEq2]; omega

/-- Adjacent telescoping identity: the end of tandem `t + 1` equals the start of tandem `t`. -/
theorem pgroup_tandem_adjacent {alpha : Type} [DecidableEq alpha] {s : List alpha}
    {R : List (LyndonRun alpha)} {i d p : Nat} (hg : IsPGroup s R i d p) {t : Nat}
    (ht : t + 1 < p - 1) :
    (tandemAssocInterval s R (i + (t + 1)) (d + p - 2 - (t + 1))).2 =
    (tandemAssocInterval s R (i + t) (d + p - 2 - t)).1 := by
  rw [pgroup_tandem_coords hg ht, pgroup_tandem_coords hg (by omega)]
  dsimp only
  rw [show i + (t + 1) = i + t + 1 by omega, show d + p - 1 - (t + 1) = d + p - 2 - t by have := hg.1; omega]

/-- Lemma 16 of Karkkainen et al. (STACS 2017): the substring associated with a `p`-group is
the contiguous concatenation, in reverse order, of the substrings associated with its `p - 1`
tandem domains. -/
theorem lemma16_pgroup_reverse_concat {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {i d p : Nat} (hg : IsPGroup s R i d p) :
    ((List.range (p - 1)).reverse.map
      (fun t => slice s (tandemAssocInterval s R (i + t) (d + p - 2 - t)).1
                        (tandemAssocInterval s R (i + t) (d + p - 2 - t)).2)).flatten =
    slice s (groupAssocInterval s R i d p).1 (groupAssocInterval s R i d p).2 := by
  let j := domStart s R i (d + p - 1)
  have hgen : forall k, 1 <= k -> k <= p - 1 ->
      ((List.range k).reverse.map
        (fun t => slice s (tandemAssocInterval s R (i + (p - 1 - k + t))
                                              (d + p - 2 - (p - 1 - k + t))).1
                          (tandemAssocInterval s R (i + (p - 1 - k + t))
                                              (d + p - 2 - (p - 1 - k + t))).2)).flatten =
      slice s (runStart R j + (runBlock R (i + p - 1) d).length)
              (runStart R j + (runBlock R (i + (p - 1 - k)) (d + k)).length) := by
    intro k hk hkle
    induction k with
    | zero => omega
    | succ k' ih =>
      cases k' with
      | zero =>
        simp only [List.range_succ, List.range_zero, List.nil_append, List.reverse_cons,
          List.reverse_nil, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil]
        have hlt : p - 2 < p - 1 := by have := hg.2.1; omega
        have hcoords := pgroup_tandem_coords hg hlt
        have heq1 : p - 1 - 1 + 0 = p - 2 := by omega
        rw [heq1, hcoords]
        dsimp only
        rw [show i + (p - 2) + 1 = i + p - 1 by have := hg.2.1; omega,
            show d + p - 2 - (p - 2) = d by have := hg.2.1; omega,
            show p - 1 - 1 = p - 2 by omega,
            show d + p - 1 - (p - 2) = d + 1 by have := hg.2.1; omega]
      | succ k'' =>
        have hih := ih (by omega) (by omega)
        have hrange_zero : forall n,
            (List.range (n + 1)).reverse = ((List.range n).reverse.map (fun t => t + 1)) ++ [0] := by
          intro n
          induction n with
          | zero => rfl
          | succ m ihm =>
            conv => lhs; rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
            conv => rhs; rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.map_cons, List.cons_append]
            exact congrArg (fun l => (m + 1) :: l) ihm
        rw [hrange_zero (k'' + 1), List.map_append, List.flatten_append, List.map_map]
        have hleft_eq : (List.range (k'' + 1)).reverse.map
            (Function.comp
              (fun t => slice s (tandemAssocInterval s R (i + (p - 1 - (k'' + 2) + t))
                                                    (d + p - 2 - (p - 1 - (k'' + 2) + t))).1
                                (tandemAssocInterval s R (i + (p - 1 - (k'' + 2) + t))
                                                    (d + p - 2 - (p - 1 - (k'' + 2) + t))).2)
              (fun t => t + 1)) =
            (List.range (k'' + 1)).reverse.map
              (fun t => slice s (tandemAssocInterval s R (i + (p - 1 - (k'' + 1) + t))
                                                    (d + p - 2 - (p - 1 - (k'' + 1) + t))).1
                                (tandemAssocInterval s R (i + (p - 1 - (k'' + 1) + t))
                                                    (d + p - 2 - (p - 1 - (k'' + 1) + t))).2) := by
          apply List.map_congr_left
          intro t _
          dsimp only [Function.comp]
          rw [show p - 1 - (k'' + 2) + (t + 1) = p - 1 - (k'' + 1) + t by omega]
        rw [hleft_eq, hih]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
        have hlt0 : p - 1 - (k'' + 2) < p - 1 := by omega
        rw [show p - 1 - (k'' + 2) + 0 = p - 1 - (k'' + 2) by omega, pgroup_tandem_coords hg hlt0]
        dsimp only
        rw [show i + (p - 1 - (k'' + 2)) + 1 = i + (p - 1 - (k'' + 1)) by omega,
            show d + p - 2 - (p - 1 - (k'' + 2)) = d + (k'' + 1) by omega,
            show d + p - 1 - (p - 1 - (k'' + 2)) = d + (k'' + 2) by omega]
        have hle1 : (runBlock R (i + p - 1) d).length <=
            (runBlock R (i + (p - 1 - (k'' + 1))) (d + (k'' + 1))).length := by
          have hm := pgroup_suffix_len_mono hR hg.1 hg.2.1 hg.2.2.1
            (t1 := p - 1 - (k'' + 1)) (t2 := p - 1) (by omega) (Nat.le_refl _)
          rw [show i + (p - 1) = i + p - 1 by have := hg.2.1; omega,
              show d + p - 1 - (p - 1) = d by have := hg.2.1; omega,
              show d + p - 1 - (p - 1 - (k'' + 1)) = d + (k'' + 1) by omega] at hm
          exact hm
        have hle2 : (runBlock R (i + (p - 1 - (k'' + 1))) (d + (k'' + 1))).length <=
            (runBlock R (i + (p - 1 - (k'' + 2))) (d + (k'' + 2))).length := by
          have hm := pgroup_suffix_len_mono hR hg.1 hg.2.1 hg.2.2.1
            (t1 := p - 1 - (k'' + 2)) (t2 := p - 1 - (k'' + 1)) (by omega) (by omega)
          rw [show d + p - 1 - (p - 1 - (k'' + 1)) = d + (k'' + 1) by omega,
              show d + p - 1 - (p - 1 - (k'' + 2)) = d + (k'' + 2) by omega] at hm
          exact hm
        exact slice_append s
          (Nat.add_le_add_left hle1 (runStart R j))
          (Nat.add_le_add_left hle2 (runStart R j))
  have hfull := hgen (p - 1) (by have := hg.2.1; omega) (Nat.le_refl _)
  simp only [Nat.sub_self, Nat.zero_add, Nat.add_zero] at hfull
  rw [show d + (p - 1) = d + p - 1 by have := hg.2.1; omega] at hfull
  exact hfull

/-- Every point inside `groupAssocInterval s R i d p` belongs to one of its `p - 1` tandem
associated intervals. -/
theorem pgroup_point_in_tandem {alpha : Type} [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)}
    {i d p pos : Nat} (hg : IsPGroup s R i d p)
    (h1 : (groupAssocInterval s R i d p).1 <= pos)
    (h2 : pos < (groupAssocInterval s R i d p).2) :
    exists t, t < p - 1 /\
      (tandemAssocInterval s R (i + t) (d + p - 2 - t)).1 <= pos /\
      pos < (tandemAssocInterval s R (i + t) (d + p - 2 - t)).2 := by
  let j := domStart s R i (d + p - 1)
  have hgen : forall k, k <= p - 1 ->
      runStart R j + (runBlock R (i + p - 1) d).length <= pos ->
      pos < runStart R j + (runBlock R (i + (p - 1 - k)) (d + k)).length ->
      exists t, p - 1 - k <= t /\ t < p - 1 /\
        (tandemAssocInterval s R (i + t) (d + p - 2 - t)).1 <= pos /\
        pos < (tandemAssocInterval s R (i + t) (d + p - 2 - t)).2 := by
    intro k
    induction k with
    | zero =>
      intro _ ha hb
      rw [Nat.sub_zero, Nat.add_zero, show i + (p - 1) = i + p - 1 by have := hg.2.1; omega] at hb
      omega
    | succ k' ih =>
      intro hkle ha hb
      by_cases hprev : pos < runStart R j + (runBlock R (i + (p - 1 - k')) (d + k')).length
      . cases ih (by omega) ha hprev with
        | intro t ht => exact Exists.intro t (And.intro (by omega) ht.2)
      . have htlt : p - 1 - (k' + 1) < p - 1 := by omega
        refine Exists.intro (p - 1 - (k' + 1)) (And.intro (Nat.le_refl _) (And.intro htlt ?_))
        rw [pgroup_tandem_coords hg htlt]
        dsimp only
        rw [show i + (p - 1 - (k' + 1)) + 1 = i + (p - 1 - k') by omega,
            show d + p - 2 - (p - 1 - (k' + 1)) = d + k' by omega,
            show d + p - 1 - (p - 1 - (k' + 1)) = d + (k' + 1) by omega]
        exact And.intro (Nat.le_of_not_lt hprev) hb
  dsimp only [groupAssocInterval] at h1 h2
  have hb : pos < runStart R j + (runBlock R (i + (p - 1 - (p - 1))) (d + (p - 1))).length := by
    rw [Nat.sub_self, Nat.add_zero, show d + (p - 1) = d + p - 1 by have := hg.2.1; omega]
    exact h2
  cases hgen (p - 1) (Nat.le_refl _) h1 hb with
  | intro t ht => exact Exists.intro t ht.2

/-- Corollary 17 of Karkkainen et al. (STACS 2017): the substring associated with a `p`-group
(`p >= 2`) contains at least `p - 1` distinct non-overlapping LZ77 phrase boundaries. -/
theorem cor17_pgroup_boundaries {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} {P : List (List alpha)}
    (hR : IsLyndonRuns s R) (hP : IsLZ77No s P) {i d p : Nat} (hg : IsPGroup s R i d p) :
    p - 1 <= boundaryCount P (groupAssocInterval s R i d p).1 (groupAssocInterval s R i d p).2 := by
  let Is := (List.range (p - 1)).map (fun t => tandemAssocInterval s R (i + t) (d + p - 2 - t))
  have hsub : forall I, Membership.mem Is I ->
      (groupAssocInterval s R i d p).1 <= I.1 /\ I.2 <= (groupAssocInterval s R i d p).2 := by
    intro I hI
    cases List.mem_map.mp hI with
    | intro t ht =>
      have htlt : t < p - 1 := List.mem_range.mp ht.1
      rw [<- ht.2, pgroup_tandem_coords hg htlt]
      dsimp only [groupAssocInterval]
      have h1 := pgroup_suffix_len_mono hR hg.1 hg.2.1 hg.2.2.1 (t1 := t + 1) (t2 := p - 1)
        (by omega) (Nat.le_refl _)
      have h2 := pgroup_suffix_len_mono hR hg.1 hg.2.1 hg.2.2.1 (t1 := 0) (t2 := t)
        (Nat.zero_le _) (by omega)
      rw [show i + (p - 1) = i + p - 1 by have := hg.2.1; omega,
          show d + p - 1 - (p - 1) = d by have := hg.2.1; omega,
          show d + p - 1 - (t + 1) = d + p - 2 - t by have := hg.1; omega,
          show i + (t + 1) = i + t + 1 by omega] at h1
      rw [Nat.add_zero, Nat.sub_zero] at h2
      omega
  have hdisj : forall a b (ha : a < Is.length) (hb : b < Is.length),
      Not (a = b) -> (Is[a]'ha).2 <= (Is[b]'hb).1 \/ (Is[b]'hb).2 <= (Is[a]'ha).1 := by
    intro a b ha hb hne
    have ha' : a < p - 1 := by simpa [Is] using ha
    have hb' : b < p - 1 := by simpa [Is] using hb
    have hget_a : Is[a]'ha = tandemAssocInterval s R (i + a) (d + p - 2 - a) := by
      simp [Is, List.getElem_map, List.getElem_range]
    have hget_b : Is[b]'hb = tandemAssocInterval s R (i + b) (d + p - 2 - b) := by
      simp [Is, List.getElem_map, List.getElem_range]
    rw [hget_a, hget_b]
    exact lemma14_pgroup_tandems_disjoint hR hg ha' hb' hne
  have hsum_le := boundaryCount_disjoint_list_le P
    (groupAssocInterval s R i d p).1 (groupAssocInterval s R i d p).2 Is hsub hdisj
  have hsum_ge : p - 1 <= (Is.map (fun I => boundaryCount P I.1 I.2)).sum := by
    have hlen_each : forall I, Membership.mem Is I -> 1 <= boundaryCount P I.1 I.2 := by
      intro I hI
      cases List.mem_map.mp hI with
      | intro t ht =>
        have htlt : t < p - 1 := List.mem_range.mp ht.1
        rw [<- ht.2]
        exact lemma11_tandem_boundary hR hP (isPGroup_tandem hg htlt)
    have hsum_len : forall (L : List (Prod Nat Nat)),
        (forall I, Membership.mem L I -> 1 <= boundaryCount P I.1 I.2) ->
        L.length <= (L.map (fun I => boundaryCount P I.1 I.2)).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons I rest ih =>
        intro h1
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have ha := h1 I List.mem_cons_self
        have hb := ih (fun J hJ => h1 J (List.mem_cons_of_mem I hJ))
        omega
    have h := hsum_len Is hlen_each
    simpa [Is] using h
  exact Nat.le_trans hsum_ge hsum_le

/-- Disjointness predicate for a `p`-group at `i` and a `q`-group at `k`. -/
def AreDisjointPGroups (i p k q : Nat) : Prop :=
  i + p - 1 < k \/ k + q - 1 < i

/-- Every `p`-group has a non-empty associated interval (`G.1 < G.2`). -/
theorem groupAssocInterval_nonempty {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {i d p : Nat} (hg : IsPGroup s R i d p) :
    (groupAssocInterval s R i d p).1 < (groupAssocInterval s R i d p).2 := by
  dsimp only [groupAssocInterval]
  have h1 := runStart_add_runBlock R (i := i + p - 1) (d := d)
  have h2 := runStart_add_runBlock R (i := i) (d := d + p - 1)
  have heq : i + p - 1 + d = i + (d + p - 1) := by have := hg.2.1; omega
  rw [heq] at h1
  have hlt := runStart_strictMono hR (show i < i + p - 1 by have := hg.2.1; omega)
    (show i + p - 1 <= R.length by have := hg.1; have := hg.2.2.1; omega)
  omega

/-- Lemma 18 of Karkkainen et al. (STACS 2017): substrings associated with disjoint groups
(each of size `>= 2`) do not overlap. -/
theorem lemma18_disjoint_pgroups {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {i d p k e q : Nat} (hg1 : IsPGroup s R i d p) (hg2 : IsPGroup s R k e q)
    (hdisj : AreDisjointPGroups i p k q) :
    IntervalsDisjoint (groupAssocInterval s R i d p) (groupAssocInterval s R k e q) := by
  rw [intervalsDisjoint_iff_no_point (groupAssocInterval_nonempty hR hg1)
      (groupAssocInterval_nonempty hR hg2)]
  intro pos hp
  cases pgroup_point_in_tandem hg1 hp.1 hp.2.1 with
  | intro t ht =>
    cases pgroup_point_in_tandem hg2 hp.2.2.1 hp.2.2.2 with
    | intro u hu =>
      have htan1 := isPGroup_tandem hg1 ht.1
      have htan2 := isPGroup_tandem hg2 hu.1
      have hdt : AreDisjointTandems (i + t) (k + u) := by
        cases hdisj with
        | inl h1 => left; omega
        | inr h2 => right; omega
      have hnd := lemma12_disjoint_tandems hR htan1 htan2 hdt
      have hne1 : (tandemAssocInterval s R (i + t) (d + p - 2 - t)).1 <
          (tandemAssocInterval s R (i + t) (d + p - 2 - t)).2 := by
        cases tandem_decomp hR htan1 with | intro x hx => exact (tandemAssocInterval_slice hR htan1 hx.2).1
      have hne2 : (tandemAssocInterval s R (k + u) (e + q - 2 - u)).1 <
          (tandemAssocInterval s R (k + u) (e + q - 2 - u)).2 := by
        cases tandem_decomp hR htan2 with | intro x hx => exact (tandemAssocInterval_slice hR htan2 hx.2).1
      exact (intervalsDisjoint_iff_no_point hne1 hne2).mp hnd pos
        (And.intro ht.2.1 (And.intro ht.2.2 (And.intro hu.2.1 hu.2.2)))

/-- When a `p`-group starts at a non-empty domain (`domStart < i`), its associated substring
lies inside `F_j` (`[runStart R j, runStart R (j + 1))`). -/
theorem groupAssocInterval_in_first_run {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {i d p : Nat} (hg : IsPGroup s R i d p) (hne : domStart s R i (d + p - 1) < i) :
    let j := domStart s R i (d + p - 1)
    runStart R j <= (groupAssocInterval s R i d p).1 /\
    (groupAssocInterval s R i d p).2 <= runStart R (j + 1) := by
  have hin := domAssocInterval_in_first_run hR (show 1 <= d + p - 1 by have := hg.1; have := hg.2.1; omega)
    (show i + (d + p - 1) <= R.length by have := hg.2.2.1; have := hg.2.1; omega) hne
  dsimp only [groupAssocInterval, domAssocInterval] at hin |-
  exact And.intro (Nat.le_add_right _ _) hin

/-- A `p`-group's associated substring always lies inside `extdom_{d+p-1}(F_i)`. -/
theorem groupAssocInterval_sub_extdom {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {i d p : Nat} (hg : IsPGroup s R i d p) :
    (extdomInterval s R i (d + p - 1)).1 <= (groupAssocInterval s R i d p).1 /\
    (groupAssocInterval s R i d p).2 <= (extdomInterval s R i (d + p - 1)).2 := by
  have hsub := domAssocInterval_sub_extdom hR
    (show 1 <= d + p - 1 by have := hg.1; have := hg.2.1; omega)
    (show i + (d + p - 1) <= R.length by have := hg.2.2.1; have := hg.2.1; omega)
  dsimp only [groupAssocInterval, domAssocInterval, extdomInterval] at hsub |-
  exact And.intro (Nat.le_add_right _ _) hsub.2

end PNP.KarkkainenKN17DomainsAndGroupsCore
