/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KarkkainenKN17DomainsAndGroupsCore

/-!
# Subdomains, Canonical Decomposition, and the `m < 2z` Upper Bound Theorem

This module completes the upper-bound proof of:
- Juha Karkkainen, Dominik Kempa, Yuto Nakashima, Simon J. Puglisi, and Arseny M. Shur,
  *"On the Size of Lempel-Ziv and Lyndon Factorizations"*,
  *STACS 2017*, LIPIcs Vol. 66, Article 45 (`doi:10.4230/LIPIcs.STACS.2017.45`,
  `arXiv:1611.08898v1`).

## Contents

1. **Subdomains and `Lemma 20` (Section 1):**
   - `IsSubdomain` (Definition 19), `lemma20_domain_vs_tandem` (Lemma 20, using the corrected
     `dom_d(F_i)` order rather than the source's typographical `dom_k(F_i)`), and its `p`-group
     extension `lemma20_domain_vs_pgroup`.
2. **Canonical Subdomain Decomposition `C_{i,d}` and Equations (1)-(4) (Section 2):**
   - `CanonicalCluster`, `LooseSubdomain`, right-to-left scan `scanCanonical`, exact partition
     of `extdom_d(F_i)` (Eq. (1)), loose-size identity (Eq. (3)), cluster-boundary count `S`
     (Eq. (4)), and disjoint cluster containment inside `F_j ... F_{j+ell-1}`.
3. **Strong Induction `Lemma 21` and `Theorem 1` (Section 3):**
   - `ceilDiv2`, `lemma21_extdom_boundaries` (`extdom_d(F_i)` contains at least
     `ceil(k / 2) + 1` non-overlapping LZ77 phrase boundaries, Eq. (2)),
   - Right-to-left `extdom_1` partition `extdom1Partition` (`sum k_h = m - t`,
     `z >= ceil((m + t) / 2)`),
   - `thm1_upper_bound_nonempty` (`m < 2 * z` for all `s != []`), `thm1_upper_bound_all`
     (`m <= 2 * z` universally), and `thm1_empty_witness` (`m = 0, z = 0` on `s = []`).
-/

set_option autoImplicit false

namespace PNP.KarkkainenKN17UpperBoundTheorem

open PNP.KarkkainenKN17LyndonLZFoundationsCore
open PNP.KarkkainenKN17DomainsAndGroupsCore

/-! ## Section 1: Subdomains and Lemma 20 -/

/-- Definition 19 of Karkkainen et al. (STACS 2017): `dom_e(F_k)` is a subdomain of
`dom_d(F_i) = F_j ... F_{i-1}` if either `(k, e) = (i, d)` or `j <= k < i` and
`k + e <= i + d`. -/
def IsSubdomain {alpha : Type} [DecidableEq alpha] (s : List alpha)
    (R : List (LyndonRun alpha)) (k e i d : Nat) : Prop :=
  (k = i /\ e = d) \/ (domStart s R i d <= k /\ k < i /\ k + e <= i + d)

/-- Lemma 20 of Karkkainen et al. (STACS 2017): if both halves of a tandem domain
`dom_{e+1}(F_k), dom_e(F_{k+1})` are subdomains of `dom_d(F_i)`, then the substring
associated with the tandem domain does not overlap the substring associated with
`dom_d(F_i)`. -/
theorem lemma20_domain_vs_tandem {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {k e i d : Nat} (hd : 1 <= d) (hid : i + d <= R.length)
    (ht : IsTandemDomain s R k e)
    (hs1 : IsSubdomain s R k (e + 1) i d) (hs2 : IsSubdomain s R (k + 1) e i d) :
    IntervalsDisjoint (domAssocInterval s R i d) (tandemAssocInterval s R k e) := by
  let j := domStart s R i d
  have hj_le : j <= k /\ k < i := by
    cases hs1 with
    | inl hki =>
      exfalso
      cases hs2 with
      | inl h2 => omega
      | inr h2 => omega
    | inr h1 => exact And.intro h1.1 h1.2.1
  have hji : j < i := by omega
  let j' := domStart s R k (e + 1)
  have hj'_ge : j <= j' :=
    lemma6_domain_sub hR hd hid hj_le.1 hj_le.2 (show 1 <= e + 1 by omega)
      (show k + (e + 1) <= R.length by have := ht.2.1; omega)
  have hj'_le : j' <= k :=
    (domStart_spec hR (show 1 <= e + 1 by omega)
      (show k + (e + 1) <= R.length by have := ht.2.1; omega)).1
  by_cases hgt : j < j'
  . left
    have hin := domAssocInterval_in_first_run hR hd hid hji
    have hmono := runStart_mono hR (show j + 1 <= j' by omega) (by have := ht.2.1; omega)
    dsimp only [tandemAssocInterval]
    change (domAssocInterval s R i d).2 <= runStart R j' + (runBlock R (k + 1) e).length
    have hdom : (domAssocInterval s R i d).2 <= runStart R (j + 1) := hin
    omega
  . have hjeq : j' = j := by omega
    left
    dsimp only [domAssocInterval, tandemAssocInterval]
    change runStart R j + (runBlock R i d).length <=
      runStart R j' + (runBlock R (k + 1) e).length
    rw [hjeq]
    by_cases hk1 : k + 1 < i
    . have hpre := runBlock_prefix_of_domStart_le hR hd hid (show j <= k + 1 by omega) hk1
      have hlen1 := isPrefix_length_le hpre
      have hk1_lt : k + 1 < R.length := by omega
      have hlen2 := isPrefix_length_le (isPrefix_repeatWord (R[k + 1]'hk1_lt).word
        (hR.2.1 (R[k + 1]'hk1_lt) (List.getElem_mem hk1_lt)).2)
      have hlen3 : (R[k + 1]'hk1_lt).expand.length <= (runBlock R (k + 1) e).length := by
        have he1 : e = 1 + (e - 1) := by have := ht.1; omega
        conv => rhs; rw [he1, runBlock_add, runBlock_one R hk1_lt]
        rw [List.length_append]; omega
      unfold LyndonRun.expand at hlen3
      omega
    . have hk1_eq : k + 1 = i := by omega
      have hed : e = d := by
        cases hs2 with
        | inl h2 => exact h2.2
        | inr h2 => omega
      rw [hk1_eq, hed]
      exact Nat.le_refl _

/-- Corollary of Lemma 20 for a `p`-group (`p >= 2`) whose constituent domains are all
subdomains of `dom_d(F_i)`: its associated substring does not overlap `domAssocInterval s R i d`. -/
theorem lemma20_domain_vs_pgroup {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {k e p i d : Nat} (hd : 1 <= d) (hid : i + d <= R.length)
    (hg : IsPGroup s R k e p)
    (hsub : forall t, t < p -> IsSubdomain s R (k + t) (e + p - 1 - t) i d) :
    IntervalsDisjoint (domAssocInterval s R i d) (groupAssocInterval s R k e p) := by
  have hne_dom : (domAssocInterval s R i d).1 < (domAssocInterval s R i d).2 := by
    dsimp only [domAssocInterval]
    have hpos := runBlock_length_pos hR hd hid
    omega
  rw [intervalsDisjoint_iff_no_point hne_dom (groupAssocInterval_nonempty hR hg)]
  intro pos hp
  cases pgroup_point_in_tandem hg hp.2.2.1 hp.2.2.2 with
  | intro t ht =>
    have htan := isPGroup_tandem hg ht.1
    have hs1 : IsSubdomain s R (k + t) (e + p - 2 - t + 1) i d := by
      have heq : e + p - 2 - t + 1 = e + p - 1 - t := by have := hg.1; omega
      rw [heq]; exact hsub t (by omega)
    have hs2 : IsSubdomain s R (k + t + 1) (e + p - 2 - t) i d := by
      have heq1 : k + t + 1 = k + (t + 1) := by omega
      have heq2 : e + p - 2 - t = e + p - 1 - (t + 1) := by have := hg.1; omega
      rw [heq1, heq2]; exact hsub (t + 1) (by omega)
    have hnd := lemma20_domain_vs_tandem hR hd hid htan hs1 hs2
    have hne_tan : (tandemAssocInterval s R (k + t) (e + p - 2 - t)).1 <
        (tandemAssocInterval s R (k + t) (e + p - 2 - t)).2 := by
      cases tandem_decomp hR htan with | intro x hx => exact (tandemAssocInterval_slice hR htan hx.2).1
    exact (intervalsDisjoint_iff_no_point hne_dom hne_tan).mp hnd pos
      (And.intro hp.1 (And.intro hp.2.1 (And.intro ht.2.1 ht.2.2)))

/-! ## Section 2: Canonical Subdomain Decomposition `C_{i,d}` and Equations (1)-(4) -/

/-- A cluster (single domain or `p`-group with `p >= 2`) inside `C_{i,d}`. -/
structure CanonicalCluster where
  -- Leftmost run index of the cluster.
  startRun : Nat
  -- Order of the rightmost domain in the cluster.
  rightOrder : Nat
  -- Number of domains in the cluster (`>= 1`).
  size : Nat

/-- A loose subdomain `dom_{order}(F_{runIdx}) = F_{domStartIdx} ... F_{runIdx - 1}` inside `C_{i,d}`. -/
structure LooseSubdomain where
  -- Run index `i_h` of the loose subdomain.
  runIdx : Nat
  -- Order `d_h >= 1` of the loose subdomain.
  order : Nat
  -- Leftmost run index `j_h = domStart s R i_h d_h`.
  domStartIdx : Nat

/-- Output of the right-to-left canonical subdomain scan on `dom_d(F_i) = F_j ... F_{i-1}`. -/
structure CanonicalDecomp where
  -- Size `ell >= 1` of the leftmost cluster ending at `F_j`.
  leftSize : Nat
  -- All clusters ordered left-to-right (first element is the leftmost cluster).
  clusters : List CanonicalCluster
  -- All loose subdomains ordered left-to-right.
  looses : List LooseSubdomain

/-- Right-to-left canonical scan over `F_j ... F_t`, carrying the current right boundary
`rightEnd`, the number `cSize` of domains already placed in the active cluster immediately
to the right of `t`, and the already-closed clusters and loose subdomains to the right. -/
def scanCanonicalFuel {alpha : Type} [DecidableEq alpha] (s : List alpha)
    (R : List (LyndonRun alpha)) (j : Nat) :
    Nat -> Nat -> Nat -> Nat -> List CanonicalCluster -> List LooseSubdomain -> CanonicalDecomp
  | 0, t, rightEnd, cSize, accC, accL =>
    let sz := cSize + 1
    let rOrd := rightEnd - (t + cSize)
    { leftSize := sz
      clusters := { startRun := t, rightOrder := rOrd, size := sz } :: accC
      looses := accL }
  | fuel + 1, t, rightEnd, cSize, accC, accL =>
    if t <= j then
      let sz := cSize + 1
      let rOrd := rightEnd - (t + cSize)
      { leftSize := sz
        clusters := { startRun := j, rightOrder := rOrd, size := sz } :: accC
        looses := accL }
    else
      let candOrd := rightEnd - t
      let j' := domStart s R t candOrd
      if j' = j then
        scanCanonicalFuel s R j fuel (t - 1) rightEnd (cSize + 1) accC accL
      else
        let accC' :=
          if cSize = 0 then accC
          else { startRun := t + 1, rightOrder := rightEnd - (t + cSize), size := cSize } :: accC
        let loose : LooseSubdomain := { runIdx := t, order := candOrd, domStartIdx := j' }
        scanCanonicalFuel s R j fuel (j' - 1) j' 0 accC' (loose :: accL)

/-- Canonical subdomain decomposition `C_{i,d}` of a non-empty domain
`dom_d(F_i) = F_j ... F_{i-1}` (`j < i`). -/
def canonicalDecomp {alpha : Type} [DecidableEq alpha] (s : List alpha)
    (R : List (LyndonRun alpha)) (i d : Nat) : CanonicalDecomp :=
  let j := domStart s R i d
  scanCanonicalFuel s R j (i - j) (i - 1) (i + d) 1 [] []

/-- Sum of `C.size - 1` across all clusters (quantity `S` in Eq. (4)). -/
def clusterBoundarySum (cs : List CanonicalCluster) : Nat :=
  (cs.map (fun C => C.size - 1)).sum

/-- Sum of `domSize` (`runIdx - domStartIdx`) across all loose subdomains (`sum k_h` in Eq. (3)). -/
def looseSizeSum (ls : List LooseSubdomain) : Nat :=
  (ls.map (fun L => L.runIdx - L.domStartIdx)).sum

/-- Sum of orders `d_h` across all loose subdomains. -/
def looseOrderSum (ls : List LooseSubdomain) : Nat :=
  (ls.map (fun L => L.order)).sum

/-- Count of loose subdomains with `order > 1` (Iverson sum `sum [d_h > 1]`). -/
def looseGtOneCount (ls : List LooseSubdomain) : Nat :=
  (ls.map (fun L => if 1 < L.order then 1 else 0)).sum

/-- Validity predicate for a cluster inside `dom_d(F_i)` with `j = domStart s R i d`. -/
def ValidCluster {alpha : Type} [DecidableEq alpha] (s : List alpha)
    (R : List (LyndonRun alpha)) (i d : Nat) (C : CanonicalCluster) : Prop :=
  let j := domStart s R i d
  1 <= C.size /\ 1 <= C.rightOrder /\
  j <= C.startRun /\ C.startRun + C.size - 1 <= i /\
  C.startRun + C.size - 1 + C.rightOrder <= i + d /\
  (forall u, u < C.size ->
    domStart s R (C.startRun + u) (C.rightOrder + C.size - 1 - u) = j /\
    IsSubdomain s R (C.startRun + u) (C.rightOrder + C.size - 1 - u) i d)

/-- Validity predicate for a loose subdomain inside `dom_d(F_i)`. -/
def ValidLoose {alpha : Type} [DecidableEq alpha] (s : List alpha)
    (R : List (LyndonRun alpha)) (i d : Nat) (L : LooseSubdomain) : Prop :=
  let j := domStart s R i d
  1 <= L.order /\ j < L.domStartIdx /\ L.domStartIdx <= L.runIdx /\ L.runIdx < i /\
  L.runIdx + L.order <= i + d /\ L.domStartIdx = domStart s R L.runIdx L.order

/-- Chain predicate asserting consecutive loose subdomains form a contiguous partition
ending at `topEnd`. -/
def LooseContig (ls : List LooseSubdomain) (leftPos topEnd : Nat) : Prop :=
  match ls with
  | [] => leftPos = topEnd
  | L :: rest => L.domStartIdx = leftPos /\ LooseContig rest (L.runIdx + L.order) topEnd

/-- Strictly separated cluster-index chain (`C1.startRun + C1.size - 1 < C2.startRun`). -/
def ClustersSeparated : List CanonicalCluster -> Prop
  | [] => True
  | [_] => True
  | C1 :: C2 :: rest => C1.startRun + C1.size - 1 < C2.startRun /\ ClustersSeparated (C2 :: rest)

/-- Helper: every cluster in a separated list has `startRun` strictly greater than every earlier
cluster's right endpoint `startRun + size - 1`. -/
theorem clustersSeparated_all_gt {cs : List CanonicalCluster}
    (hsep : ClustersSeparated cs) :
    forall idx1 idx2 (h1 : idx1 < cs.length) (h2 : idx2 < cs.length),
      idx1 < idx2 -> (cs[idx1]'h1).startRun + (cs[idx1]'h1).size - 1 < (cs[idx2]'h2).startRun := by
  induction cs with
  | nil => intro _ _ h1; simp at h1
  | cons C1 rest ih =>
    intro idx1 idx2 h1 h2 hlt
    cases rest with
    | nil => simp at h2; omega
    | cons C2 ws =>
      cases idx1 with
      | zero =>
        cases idx2 with
        | zero => omega
        | succ m =>
          cases m with
          | zero => exact hsep.1
          | succ m' =>
            have h12 := hsep.1
            have h2m := ih hsep.2 0 (m' + 1) (by simp) (by rw [List.length_cons] at h2; omega) (by omega)
            have hpos : 0 <= C2.size - 1 := Nat.zero_le _
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at h2m |-
            omega
      | succ n =>
        cases idx2 with
        | zero => omega
        | succ m =>
          exact ih hsep.2 n m (by rw [List.length_cons] at h1; omega)
            (by rw [List.length_cons] at h2; omega) (by omega)

/-- Inductive invariant for `scanCanonicalFuel` tracking the exact cluster sum
`clusterBoundarySum` and loose sums directly as exact equations without subtraction pitfalls. -/
theorem scanCanonicalFuel_spec {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {i d : Nat} (hd : 1 <= d) (hid : i + d <= R.length)
    (hji : domStart s R i d < i) :
    let j := domStart s R i d
    forall fuel t rightEnd cSize accC accL,
      j <= t -> t - j <= fuel -> t < i ->
      t + cSize <= i ->
      t + 1 <= rightEnd -> rightEnd <= i + d ->
      (accL = [] -> t + cSize = i /\ rightEnd = i + d /\ 1 <= cSize /\ accC = []) ->
      (forall L0 restL, accL = L0 :: restL ->
        t + 1 + cSize = rightEnd /\ rightEnd <= i /\
        (forall C restC, accC = C :: restC -> t + cSize < C.startRun) /\
        -- Sum of cluster boundaries already in `accC` satisfies Eq. (4) modulo the pending left part.
        clusterBoundarySum accC + accL.length + d + looseGtOneCount accL.dropLast =
          looseOrderSum accL) ->
      (forall u, u < cSize ->
        domStart s R (t + 1 + u) (rightEnd - (t + 1 + u)) = j /\
        IsSubdomain s R (t + 1 + u) (rightEnd - (t + 1 + u)) i d) ->
      (forall C, Membership.mem accC C -> ValidCluster s R i d C /\ j < C.startRun) ->
      ClustersSeparated accC ->
      (forall L, Membership.mem accL L -> ValidLoose s R i d L) ->
      LooseContig accL rightEnd (i + d) ->
      let res := scanCanonicalFuel s R j fuel t rightEnd cSize accC accL
      1 <= res.leftSize /\
      (forall C, Membership.mem res.clusters C -> ValidCluster s R i d C) /\
      ClustersSeparated res.clusters /\
      (forall L, Membership.mem res.looses L -> ValidLoose s R i d L) /\
      -- Leftmost cluster is head of `res.clusters`, and all non-leftmost clusters have `j < startRun`.
      (exists C0 restC, res.clusters = C0 :: restC /\
        C0.startRun = j /\ C0.size = res.leftSize /\
        (forall C, Membership.mem restC C -> j < C.startRun) /\
        (res.looses = [] -> C0.rightOrder = d /\ res.leftSize = i - j + 1 /\ restC = []) /\
        (Not (res.looses = []) ->
          C0.rightOrder = 1 /\
          LooseContig res.looses (j + res.leftSize) (i + d) /\
          -- Eq. (3): `looseSizeSum + leftSize + looseOrderSum = (i - j) + d`.
          looseSizeSum res.looses + res.leftSize + looseOrderSum res.looses = (i - j) + d /\
          -- Eq. (4): `S + 1 + looses.length + d + looseGtOneCount looses.dropLast = leftSize + looseOrderSum`.
          clusterBoundarySum res.clusters + 1 + res.looses.length + d +
            looseGtOneCount res.looses.dropLast = res.leftSize + looseOrderSum res.looses /\
          -- Rightmost loose subdomain has `order > d`.
          (forall Llast, res.looses.getLast? = some Llast -> d < Llast.order))) := by
  intro j fuel
  induction fuel with
  | zero =>
    intro t rightEnd cSize accC accL hjt hfuel hti htc htr hre hnil hcons hact haccC hsep haccL hcontig
    have htj : t = j := by omega
    subst htj
    have hdj : domStart s R j (rightEnd - j) = j := by
      have hle := (domStart_spec hR (show 1 <= rightEnd - j by omega)
        (show j + (rightEnd - j) <= R.length by omega)).1
      have hge := lemma6_domain_sub hR hd hid (Nat.le_refl j) hji
        (show 1 <= rightEnd - j by omega) (show j + (rightEnd - j) <= R.length by omega)
      omega
    have hvalid0 : ValidCluster s R i d
        { startRun := j, rightOrder := rightEnd - (j + cSize), size := cSize + 1 } := by
      dsimp only [ValidCluster]
      refine And.intro (by omega) (And.intro ?_ (And.intro (Nat.le_refl j) (And.intro (by omega) (And.intro ?_ ?_))))
      . cases accL with
        | nil => have hn := hnil rfl; have := hn.1; have := hn.2.1; omega
        | cons L0 restL => have hc := hcons L0 restL rfl; have := hc.1; omega
      . cases accL with
        | nil => have hn := hnil rfl; have := hn.1; have := hn.2.1; omega
        | cons L0 restL => have hc := hcons L0 restL rfl; have := hc.1; omega
      . intro u hu
        cases u with
        | zero =>
          have hord : rightEnd - (j + cSize) + (cSize + 1) - 1 - 0 = rightEnd - j := by
            cases accL with
            | nil => have hn := hnil rfl; have := hn.1; have := hn.2.1; omega
            | cons L0 restL => have hc := hcons L0 restL rfl; have := hc.1; omega
          rw [Nat.add_zero, hord]
          refine And.intro hdj (Or.inr (And.intro (Nat.le_refl j) (And.intro hji (by omega))))
        | succ u' =>
          have hord : rightEnd - (j + cSize) + (cSize + 1) - 1 - (u' + 1) = rightEnd - (j + 1 + u') := by
            cases accL with
            | nil => have hn := hnil rfl; have := hn.1; have := hn.2.1; omega
            | cons L0 restL => have hc := hcons L0 restL rfl; have := hc.1; omega
          rw [show j + (u' + 1) = j + 1 + u' by omega, hord]
          exact hact u' (by omega)
    have hsep' :
        ClustersSeparated ({ startRun := j, rightOrder := rightEnd - (j + cSize), size := cSize + 1 } :: accC) := by
      cases hc_eq : accC with
      | nil => trivial
      | cons C1 restC =>
        dsimp only [ClustersSeparated]
        refine And.intro ?_ (by rw [<- hc_eq]; exact hsep)
        cases accL with
        | nil => have hn := hnil rfl; rw [hn.2.2.2] at hc_eq; cases hc_eq
        | cons L0 restL =>
          have hc := hcons L0 restL rfl
          have hgt := hc.2.2.1 C1 restC hc_eq
          omega
    -- Helper: `LooseContig` implies Eq. (3) and `d < Llast.order`.
    have hcontig_sum : forall (ls : List LooseSubdomain) (lp : Nat),
        LooseContig ls lp (i + d) ->
        (forall L, Membership.mem ls L -> ValidLoose s R i d L) ->
        lp <= i + d ->
        looseSizeSum ls + lp + looseOrderSum ls = i + d := by
      intro ls; induction ls with
      | nil => intro lp hc _ _; simp [LooseContig] at hc; simp [looseSizeSum, looseOrderSum, hc]
      | cons L rs ihls =>
        intro lp hc hv _
        have hvL := hv L List.mem_cons_self
        have hrec := ihls (L.runIdx + L.order) hc.2 (fun M hM => hv M (List.mem_cons_of_mem L hM)) hvL.2.2.2.2.1
        simp only [looseSizeSum, looseOrderSum, List.map_cons, List.sum_cons] at hrec |-
        have hlp : L.domStartIdx = lp := hc.1
        have hle1 : L.domStartIdx <= L.runIdx := hvL.2.2.1
        omega
    have hlast_gt : forall (ls : List LooseSubdomain) (lp : Nat) (Llast : LooseSubdomain),
        LooseContig ls lp (i + d) ->
        (forall L, Membership.mem ls L -> ValidLoose s R i d L) ->
        ls.getLast? = some Llast -> d < Llast.order := by
      intro ls; induction ls with
      | nil => intro _ _ _ _ h; cases h
      | cons L rs ihls =>
        intro lp Llast hc hv hgl
        cases rs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hgl
          subst hgl
          have hvL := hv L List.mem_cons_self
          have hend : L.runIdx + L.order = i + d := hc.2
          have hlti : L.runIdx < i := hvL.2.2.2.1
          omega
        | cons L2 rs' =>
          have hgl' : (L2 :: rs').getLast? = some Llast := by
            simpa [List.getLast?_cons_cons] using hgl
          exact ihls (L.runIdx + L.order) Llast hc.2 (fun M hM => hv M (List.mem_cons_of_mem L hM)) hgl'
    dsimp only [scanCanonicalFuel]
    refine And.intro (by omega) (And.intro ?_ (And.intro hsep' (And.intro haccL ?_)))
    . intro C hC
      cases hC with
      | head => exact hvalid0
      | tail _ hmem => exact (haccC C hmem).1
    . refine Exists.intro { startRun := j, rightOrder := rightEnd - (j + cSize), size := cSize + 1 }
        (Exists.intro accC (And.intro rfl (And.intro rfl (And.intro rfl
          (And.intro (fun C hC => (haccC C hC).2) (And.intro ?_ ?_))))))
      . intro hlnil
        have hn := hnil hlnil; have := hn.1; have := hn.2.1; have := hn.2.2.1
        dsimp only
        refine And.intro (by omega) (And.intro (by omega) hn.2.2.2)
      . intro hlne
        cases hl_eq : accL with
        | nil => exact False.elim (hlne hl_eq)
        | cons L0 restL =>
          have hc := hcons L0 restL hl_eq; have := hc.1; have := hc.2.1
          have hre_eq : j + (cSize + 1) = rightEnd := by omega
          dsimp only
          refine And.intro (by omega) (And.intro (by rw [hre_eq, <- hl_eq]; exact hcontig)
            (And.intro ?_ (And.intro ?_ ?_)))
          . have hcs := hcontig_sum (L0 :: restL) rightEnd
              (by rwa [<- hl_eq]) (by rwa [<- hl_eq]) hre
            omega
          . have hS : clusterBoundarySum
                ({ startRun := j, rightOrder := rightEnd - (j + cSize), size := cSize + 1 } :: accC) =
                cSize + clusterBoundarySum accC := by
              simp [clusterBoundarySum]
            have hsum := hc.2.2.2
            rw [hl_eq] at hsum
            rw [hS]; omega
          . intro Llast hgl
            exact hlast_gt (L0 :: restL) rightEnd Llast
              (by rwa [<- hl_eq]) (by rwa [<- hl_eq]) hgl
  | succ fuel ih =>
    intro t rightEnd cSize accC accL hjt hfuel hti htc htr hre hnil hcons hact haccC hsep haccL hcontig
    unfold scanCanonicalFuel
    by_cases hle : t <= j
    . simp only [hle, ite_true]
      -- Identical base case `t = j`!
      have htj : t = j := by omega
      subst htj
      have hrec0 := ih j rightEnd cSize accC accL (Nat.le_refl j) (by omega) hti htc htr hre
        hnil hcons hact haccC hsep haccL hcontig
      have hbase_eq : scanCanonicalFuel s R j fuel j rightEnd cSize accC accL =
          { leftSize := cSize + 1
            clusters := { startRun := j, rightOrder := rightEnd - (j + cSize), size := cSize + 1 } :: accC
            looses := accL } := by
        cases fuel with
        | zero => rfl
        | succ _ => unfold scanCanonicalFuel; simp
      rwa [hbase_eq] at hrec0
    . simp only [hle, ite_false]
      have hjt_lt : j < t := by omega
      let candOrd := rightEnd - t
      have hcand_pos : 1 <= candOrd := by dsimp only [candOrd]; omega
      have hcand_bound : t + candOrd <= R.length := by dsimp only [candOrd]; omega
      let j' := domStart s R t candOrd
      have hj'_ge : j <= j' :=
        lemma6_domain_sub hR hd hid (by omega) hti hcand_pos hcand_bound
      have hj'_le : j' <= t := (domStart_spec hR hcand_pos hcand_bound).1
      by_cases hj'eq : j' = j
      . have hj'raw : domStart s R t (rightEnd - t) = j := hj'eq
        simp only [hj'raw, ite_true]
        apply ih (t - 1) rightEnd (cSize + 1) accC accL
          (by omega) (by omega) (by omega) (by omega) (by omega) hre
        . intro hlnil
          have hn := hnil hlnil; have := hn.1; have := hn.2.2.1
          exact And.intro (by omega) (And.intro hn.2.1 (And.intro (by omega) hn.2.2.2))
        . intro L0 restL hl_eq
          have hc := hcons L0 restL hl_eq; have := hc.1
          refine And.intro (by omega) (And.intro hc.2.1 (And.intro ?_ hc.2.2.2))
          intro C restC hC
          have := hc.2.2.1 C restC hC; omega
        . intro u hu
          cases u with
          | zero =>
            rw [Nat.add_zero, show t - 1 + 1 = t by omega]
            refine And.intro hj'eq (Or.inr (And.intro hjt (And.intro hti (by omega))))
          | succ u' =>
            rw [show t - 1 + 1 + (u' + 1) = t + 1 + u' by omega]
            exact hact u' (by omega)
        . exact haccC
        . exact hsep
        . exact haccL
        . exact hcontig
      . have hj'raw : Not (domStart s R t (rightEnd - t) = j) := hj'eq
        simp only [hj'raw, ite_false]
        have hj'_gt : j < j' := by omega
        let accC' :=
          if cSize = 0 then accC
          else { startRun := t + 1, rightOrder := rightEnd - (t + cSize), size := cSize } :: accC
        let loose : LooseSubdomain := { runIdx := t, order := candOrd, domStartIdx := j' }
        have hvalid_L : ValidLoose s R i d loose := by
          dsimp only [ValidLoose, loose, candOrd]
          refine And.intro hcand_pos (And.intro hj'_gt (And.intro hj'_le (And.intro hti (And.intro ?_ rfl))))
          omega
        have haccC'_valid : forall C, Membership.mem accC' C -> ValidCluster s R i d C /\ j < C.startRun := by
          intro C hC
          dsimp only [accC'] at hC
          by_cases hcz : cSize = 0
          . simp only [hcz, ite_true] at hC; exact haccC C hC
          . simp only [hcz, ite_false] at hC
            cases hC with
            | head =>
              dsimp only [ValidCluster]
              refine And.intro ?_ (by omega)
              refine And.intro (by omega) (And.intro ?_ (And.intro (by omega) (And.intro (by omega) (And.intro ?_ ?_))))
              . cases accL with
                | nil => have hn := hnil rfl; have := hn.1; have := hn.2.1; omega
                | cons L0 restL => have hc := hcons L0 restL rfl; have := hc.1; omega
              . cases accL with
                | nil => have hn := hnil rfl; have := hn.1; have := hn.2.1; omega
                | cons L0 restL => have hc := hcons L0 restL rfl; have := hc.1; omega
              . intro u hu
                have hord : rightEnd - (t + cSize) + cSize - 1 - u = rightEnd - (t + 1 + u) := by
                  cases accL with
                  | nil => have hn := hnil rfl; have := hn.1; have := hn.2.1; omega
                  | cons L0 restL => have hc := hcons L0 restL rfl; have := hc.1; omega
                rw [hord]; exact hact u hu
            | tail _ hmem => exact haccC C hmem
        have hsep' : ClustersSeparated accC' := by
          dsimp only [accC']
          by_cases hcz : cSize = 0
          . simp only [hcz, ite_true]; exact hsep
          . simp only [hcz, ite_false]
            cases hc_eq : accC with
            | nil => trivial
            | cons C1 restC =>
              dsimp only [ClustersSeparated]
              refine And.intro ?_ (by rw [<- hc_eq]; exact hsep)
              cases accL with
              | nil => have hn := hnil rfl; rw [hn.2.2.2] at hc_eq; cases hc_eq
              | cons L0 restL =>
                have hc := hcons L0 restL rfl
                have hgt := hc.2.2.1 C1 restC hc_eq
                omega
        have haccC'_gt : forall C restC, accC' = C :: restC -> j' - 1 + 0 < C.startRun := by
          intro C restC hC
          dsimp only [accC'] at hC
          by_cases hcz : cSize = 0
          . simp only [hcz, ite_true] at hC
            cases accL with
            | nil => have hn := hnil rfl; rw [hn.2.2.2] at hC; cases hC
            | cons L0 restL =>
              have hc := hcons L0 restL rfl
              have hgt := hc.2.2.1 C restC hC; omega
          . simp only [hcz, ite_false] at hC
            injection hC with hCeq _; subst hCeq; dsimp only; omega
        have hsum' : clusterBoundarySum accC' + (loose :: accL).length + d +
            looseGtOneCount (loose :: accL).dropLast = looseOrderSum (loose :: accL) := by
          cases hl_eq : accL with
          | nil =>
            have hn := hnil hl_eq; have := hn.1; have := hn.2.1; have := hn.2.2.1
            have hcz : Not (cSize = 0) := by omega
            have hacc_eq : accC' = [{ startRun := t + 1, rightOrder := rightEnd - (t + cSize), size := cSize }] := by
              dsimp only [accC']; simp only [hcz, ite_false, hn.2.2.2]
            rw [hacc_eq]
            simp only [clusterBoundarySum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              List.length_cons, List.length_nil, List.dropLast, looseGtOneCount, looseOrderSum]
            dsimp only [loose, candOrd]; omega
          | cons L0 restL =>
            have hc := hcons L0 restL hl_eq; have := hc.1; have := hc.2.1
            have hdl : (loose :: L0 :: restL).dropLast = loose :: (L0 :: restL).dropLast := rfl
            rw [hdl]
            have hc4 := hc.2.2.2
            rw [hl_eq] at hc4
            simp only [List.length_cons, looseGtOneCount, looseOrderSum, List.map_cons, List.sum_cons] at hc4 |-
            dsimp only [accC', loose, candOrd]
            by_cases hcz : cSize = 0
            . simp only [hcz, ite_true]
              have hord1 : rightEnd - t = 1 := by omega
              have hnotgt : Not (1 < rightEnd - t) := by omega
              simp only [hnotgt, ite_false]; omega
            . simp only [hcz, ite_false]
              have hgt1 : 1 < rightEnd - t := by omega
              simp only [clusterBoundarySum] at hc4
              simp only [hgt1, ite_true, clusterBoundarySum, List.map_cons, List.sum_cons]
              omega
        apply ih (j' - 1) j' 0 accC' (loose :: accL)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        . intro hcon; cases hcon
        . intro L0 restL hl_eq
          injection hl_eq with hL0 hrest; subst hL0; subst hrest
          exact And.intro (by omega) (And.intro (by omega) (And.intro haccC'_gt hsum'))
        . intro u hu; omega
        . exact haccC'_valid
        . exact hsep'
        . intro L hL
          cases hL with
          | head => exact hvalid_L
          | tail _ hmem => exact haccL L hmem
        . refine And.intro rfl ?_
          dsimp only [loose, candOrd]
          rw [show t + (rightEnd - t) = rightEnd by omega]
          exact hcontig

/-- Top-level specialization of `scanCanonicalFuel_spec` to `canonicalDecomp s R i d`. -/
theorem canonicalDecomp_spec {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R)
    {i d : Nat} (hd : 1 <= d) (hid : i + d <= R.length)
    (hji : domStart s R i d < i) :
    let j := domStart s R i d
    let res := canonicalDecomp s R i d
    1 <= res.leftSize /\
    (forall C, Membership.mem res.clusters C -> ValidCluster s R i d C) /\
    ClustersSeparated res.clusters /\
    (forall L, Membership.mem res.looses L -> ValidLoose s R i d L) /\
    (exists C0 restC, res.clusters = C0 :: restC /\
      C0.startRun = j /\ C0.size = res.leftSize /\
      (forall C, Membership.mem restC C -> j < C.startRun) /\
      (res.looses = [] -> C0.rightOrder = d /\ res.leftSize = i - j + 1 /\ restC = []) /\
      (Not (res.looses = []) ->
        C0.rightOrder = 1 /\
        LooseContig res.looses (j + res.leftSize) (i + d) /\
        looseSizeSum res.looses + res.leftSize + looseOrderSum res.looses = (i - j) + d /\
        clusterBoundarySum res.clusters + 1 + res.looses.length + d +
          looseGtOneCount res.looses.dropLast = res.leftSize + looseOrderSum res.looses /\
        (forall Llast, res.looses.getLast? = some Llast -> d < Llast.order))) := by
  let j := domStart s R i d
  apply scanCanonicalFuel_spec hR hd hid hji (i - j) (i - 1) (i + d) 1 [] []
    (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.le_refl _)
  . intro _; exact And.intro (by omega) (And.intro rfl (And.intro (Nat.le_refl 1) rfl))
  . intro _ _ h; cases h
  . intro u hu
    have hu0 : u = 0 := by omega
    subst hu0
    rw [Nat.add_zero, show i - 1 + 1 = i by omega, show i + d - i = d by omega]
    exact And.intro rfl (Or.inl (And.intro rfl rfl))
  . intro _ h; cases h
  . trivial
  . intro _ h; cases h
  . rfl

/-! ## Section 3: Strong Induction Lemma 21 and Main Theorem 1 -/

/-- Ceiling division by 2 on natural numbers: `ceil(k / 2) = (k + 1) / 2`. -/
def ceilDiv2 (k : Nat) : Nat := (k + 1) / 2

/-- Pure-`Nat` arithmetic bridge: `2 * B >= k + 2` implies `ceilDiv2 k + 1 <= B`. -/
theorem ceilDiv2_add_one_le_of_double {k B : Nat} (h : k + 2 <= 2 * B) :
    ceilDiv2 k + 1 <= B := by
  unfold ceilDiv2; omega

/-- Helper: `2 * looseGtOneCount ls <= looseOrderSum ls` whenever every loose subdomain has `order >= 1`. -/
theorem double_looseGtOneCount_le_orderSum {ls : List LooseSubdomain}
    (hpos : forall L, Membership.mem ls L -> 1 <= L.order) :
    2 * looseGtOneCount ls <= looseOrderSum ls := by
  induction ls with
  | nil => simp [looseGtOneCount, looseOrderSum]
  | cons L rest ih =>
    have hL := hpos L List.mem_cons_self
    have hrec := ih (fun M hM => hpos M (List.mem_cons_of_mem L hM))
    simp only [looseGtOneCount, looseOrderSum, List.map_cons, List.sum_cons] at hrec |-
    by_cases hgt : 1 < L.order
    . simp only [hgt, ite_true]; omega
    . simp only [hgt, ite_false]; omega

/-- Splitting a non-empty list at its last element preserves `looseOrderSum`. -/
theorem looseOrderSum_dropLast_add_last {ls : List LooseSubdomain} {Llast : LooseSubdomain}
    (hgl : ls.getLast? = some Llast) :
    looseOrderSum ls = looseOrderSum ls.dropLast + Llast.order := by
  induction ls with
  | nil => cases hgl
  | cons L rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hgl
      subst hgl
      simp [looseOrderSum]
    | cons L2 rs' =>
      have hgl' : (L2 :: rs').getLast? = some Llast := by
        simpa [List.getLast?_cons_cons] using hgl
      have hrec := ih hgl'
      have hdl : (L :: L2 :: rs').dropLast = L :: (L2 :: rs').dropLast := rfl
      rw [hdl]
      simp only [looseOrderSum, List.map_cons, List.sum_cons] at hrec |-
      omega

/-- Boundary lower bound inside `F_j ... F_{j+ell-1}` contributed by `dom_d(F_i)` and all
canonical clusters of size `>= 2`. -/
theorem clusters_prefix_boundaries {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} {P : List (List alpha)}
    (hR : IsLyndonRuns s R) (hP : IsLZ77No s P)
    {i d : Nat} (hd : 1 <= d) (hid : i + d <= R.length)
    (hji : domStart s R i d < i)
    {rightBound : Nat} (hright_ge : domStart s R i d + 1 <= rightBound)
    (hright_le : rightBound <= R.length)
    {cs : List CanonicalCluster}
    (hvalid : forall C, Membership.mem cs C -> ValidCluster s R i d C)
    (hsep : ClustersSeparated cs)
    (hsub_bound : forall C, Membership.mem cs C -> 2 <= C.size ->
      (groupAssocInterval s R C.startRun C.rightOrder C.size).2 <= runStart R rightBound) :
    1 + clusterBoundarySum cs <=
      boundaryCount P (runStart R (domStart s R i d)) (runStart R rightBound) := by
  let j := domStart s R i d
  -- Filter to clusters with `size >= 2` (size 1 contributes 0).
  let bigCs := cs.filter (fun C => decide (2 <= C.size))
  have hsum_big : clusterBoundarySum cs = (bigCs.map (fun C => C.size - 1)).sum := by
    clear hvalid hsep hsub_bound
    induction cs with
    | nil => rfl
    | cons C rest ih =>
      simp only [clusterBoundarySum, List.map_cons, List.sum_cons, bigCs, List.filter_cons] at ih |-
      by_cases h2 : 2 <= C.size
      . have hd2 : decide (2 <= C.size) = true := decide_eq_true h2
        rw [hd2]; simp only [ite_true, List.map_cons, List.sum_cons]; omega
      . have hd2 : decide (2 <= C.size) = false := decide_eq_false h2
        rw [hd2]; simp only [Bool.false_eq_true, ite_false]; omega
  -- Helper: filtering preserves `ClustersSeparated`.
  have hsep_big : ClustersSeparated bigCs := by
    have hgen : forall (L : List CanonicalCluster), ClustersSeparated L ->
        forall (f : CanonicalCluster -> Bool), ClustersSeparated (L.filter f) := by
      intro L hL f
      induction L with
      | nil => trivial
      | cons C rest ihL =>
        have htail : ClustersSeparated rest := by
          cases rest with | nil => trivial | cons _ _ => exact hL.2
        have hih := ihL htail
        simp only [List.filter_cons]
        cases f C with
        | false => exact hih
        | true =>
          cases hfilt : rest.filter f with
          | nil => trivial
          | cons C2 ws =>
            refine And.intro ?_ (by rw [<- hfilt]; exact hih)
            have hmemC2 : Membership.mem rest C2 := (List.mem_filter.mp (by rw [hfilt]; exact List.mem_cons_self)).1
            cases List.mem_iff_getElem.mp hmemC2 with
            | intro idx hidx =>
              cases hidx with
              | intro hlt hget =>
                have hgt := clustersSeparated_all_gt hL
                  0 (idx + 1) (by simp) (by simp; omega) (by omega)
                dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hgt
                rwa [hget] at hgt
    exact hgen cs hsep _
  have hpg : forall C, Membership.mem bigCs C -> IsPGroup s R C.startRun C.rightOrder C.size := by
    intro C hC
    have hmem := List.mem_filter.mp hC
    have hv := hvalid C hmem.1
    have hsum_le := hv.2.2.2.2.1
    have h2 : 2 <= C.size := of_decide_eq_true hmem.2
    refine And.intro hv.2.1 (And.intro h2 (And.intro (by omega) ?_))
    intro t ht
    have h0 := (hv.2.2.2.2.2 0 (by omega)).1
    have ht1 := (hv.2.2.2.2.2 t ht).1
    rw [Nat.add_zero, Nat.sub_zero] at h0
    rw [ht1, h0]
  -- Build the combined list of intervals: `domAssocInterval` followed by `groupAssocInterval`s.
  let Is : List (Prod Nat Nat) :=
    domAssocInterval s R i d :: bigCs.map (fun C => groupAssocInterval s R C.startRun C.rightOrder C.size)
  have hsub_Is : forall I, Membership.mem Is I ->
      runStart R j <= I.1 /\ I.2 <= runStart R rightBound := by
    intro I hI
    dsimp only [Is] at hI
    cases hI with
    | head =>
      have hin := domAssocInterval_in_first_run hR hd hid hji
      have hmono := runStart_mono hR hright_ge hright_le
      refine And.intro (Nat.le_refl _) ?_
      dsimp only [domAssocInterval] at hin |-
      exact Nat.le_trans hin hmono
    | tail _ hmem =>
      cases List.mem_map.mp hmem with
      | intro C hC =>
        have hmf := List.mem_filter.mp hC.1
        have hv := hvalid C hmf.1
        have h2 : 2 <= C.size := of_decide_eq_true hmf.2
        have h0 := (hv.2.2.2.2.2 0 (by omega)).1
        rw [Nat.add_zero, Nat.sub_zero] at h0
        rw [<- hC.2]
        refine And.intro ?_ (hsub_bound C hmf.1 h2)
        dsimp only [groupAssocInterval]; rw [h0]; exact Nat.le_add_right _ _
  have hdisj_Is : forall a b (ha : a < Is.length) (hb : b < Is.length),
      Not (a = b) -> (Is[a]'ha).2 <= (Is[b]'hb).1 \/ (Is[b]'hb).2 <= (Is[a]'ha).1 := by
    intro a b ha hb hne
    have hdom_vs_big : forall k (hk : k < bigCs.length),
        IntervalsDisjoint (domAssocInterval s R i d)
          (groupAssocInterval s R (bigCs[k]'hk).startRun (bigCs[k]'hk).rightOrder (bigCs[k]'hk).size) := by
      intro k hk
      have hCmem := List.getElem_mem hk
      have hv := hvalid _ (List.mem_filter.mp hCmem).1
      exact lemma20_domain_vs_pgroup hR hd hid (hpg _ hCmem)
        (fun t ht => (hv.2.2.2.2.2 t ht).2)
    cases a with
    | zero =>
      cases b with
      | zero => exact False.elim (hne rfl)
      | succ b' =>
        have hb' : b' < bigCs.length := by simp [Is] at hb; omega
        simpa [Is, IntervalsDisjoint] using hdom_vs_big b' hb'
    | succ a' =>
      have ha' : a' < bigCs.length := by simp [Is] at ha; omega
      cases b with
      | zero =>
        simpa [Is, IntervalsDisjoint] using intervalsDisjoint_symm (hdom_vs_big a' ha')
      | succ b' =>
        have hb' : b' < bigCs.length := by simp [Is] at hb; omega
        have hg1 := hpg _ (List.getElem_mem ha')
        have hg2 := hpg _ (List.getElem_mem hb')
        have hdpg : AreDisjointPGroups (bigCs[a']'ha').startRun (bigCs[a']'ha').size
            (bigCs[b']'hb').startRun (bigCs[b']'hb').size := by
          by_cases hab : a' < b'
          . left; exact clustersSeparated_all_gt hsep_big a' b' ha' hb' hab
          . right; exact clustersSeparated_all_gt hsep_big b' a' hb' ha' (by omega)
        simpa [Is, IntervalsDisjoint] using lemma18_disjoint_pgroups hR hg1 hg2 hdpg
  have hle_bc := boundaryCount_disjoint_list_le P (runStart R j) (runStart R rightBound) Is hsub_Is hdisj_Is
  have hge_Is : 1 + (bigCs.map (fun C => C.size - 1)).sum <=
      (Is.map (fun I => boundaryCount P I.1 I.2)).sum := by
    simp only [Is, List.map_cons, List.sum_cons]
    have h1 := lemma8_domain_assoc_boundary hR hP hd hid
    have h2 : (bigCs.map (fun C => C.size - 1)).sum <=
        ((bigCs.map (fun C => groupAssocInterval s R C.startRun C.rightOrder C.size)).map
          (fun I => boundaryCount P I.1 I.2)).sum := by
      have hgen : forall (L : List CanonicalCluster),
          (forall C, Membership.mem L C -> IsPGroup s R C.startRun C.rightOrder C.size) ->
          (L.map (fun C => C.size - 1)).sum <=
          ((L.map (fun C => groupAssocInterval s R C.startRun C.rightOrder C.size)).map
            (fun I => boundaryCount P I.1 I.2)).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons C rest ihL =>
          intro hL
          simp only [List.map_cons, List.sum_cons]
          have hc1 := cor17_pgroup_boundaries hR hP (hL C List.mem_cons_self)
          have hc2 := ihL (fun D hD => hL D (List.mem_cons_of_mem C hD))
          omega
      exact hgen bigCs hpg
    omega
  rw [hsum_big]
  exact Nat.le_trans hge_Is hle_bc

/-- Lemma 21 of Karkkainen et al. (STACS 2017): for every domain `dom_d(F_i)` of size `k`,
its extended domain `extdom_d(F_i)` contains at least `ceil(k / 2) + 1` distinct
non-overlapping LZ77 phrase boundaries. -/
theorem lemma21_extdom_boundaries {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} {P : List (List alpha)}
    (hR : IsLyndonRuns s R) (hP : IsLZ77No s P) :
    forall k i d,
      1 <= d -> i + d <= R.length -> domSize s R i d = k ->
      ceilDiv2 k + 1 <= boundaryCount P (extdomInterval s R i d).1 (extdomInterval s R i d).2 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i d hd hid hk
    let j := domStart s R i d
    have hj_le : j <= i := (domStart_spec hR hd hid).1
    by_cases hk0 : k = 0
    . subst hk0
      have hji : j = i := by unfold domSize at hk; change i - j = 0 at hk; omega
      have h1 := lemma8_domain_assoc_boundary hR hP hd hid
      have hsub := domAssocInterval_sub_extdom hR hd hid
      have hmono := boundaryCount_mono P hsub.1 hsub.2
      unfold ceilDiv2; omega
    . have hji : j < i := by unfold domSize at hk; change i - j = k at hk; omega
      have hspec := canonicalDecomp_spec hR hd hid hji
      let res := canonicalDecomp s R i d
      cases hspec.2.2.2.2 with
      | intro C0 hC0 =>
        cases hC0 with
        | intro restC hrestC =>
          by_cases hlnil : res.looses = []
          . -- Case A: no loose subdomains (`C_{i,d}` is a single `(k + 1)`-group).
            have hA := hrestC.2.2.2.2.1 hlnil
            have hC0_valid : ValidCluster s R i d C0 :=
              hspec.2.1 C0 (by rw [hrestC.1]; exact List.mem_cons_self)
            have hbound := clusters_prefix_boundaries hR hP hd hid hji
              (rightBound := i + d) (by omega) hid (cs := res.clusters)
              hspec.2.1 hspec.2.2.1 (by
                intro C hC h2
                rw [hrestC.1, hA.2.2] at hC
                cases hC with
                | head =>
                  have hpg : IsPGroup s R C0.startRun C0.rightOrder C0.size := by
                    have hsum_le := hC0_valid.2.2.2.2.1
                    refine And.intro hC0_valid.2.1 (And.intro h2 (And.intro (by omega) ?_))
                    intro t ht
                    have h0 := (hC0_valid.2.2.2.2.2 0 (by omega)).1
                    have ht1 := (hC0_valid.2.2.2.2.2 t ht).1
                    rw [Nat.add_zero, Nat.sub_zero] at h0; rw [ht1, h0]
                  have hsub := groupAssocInterval_sub_extdom hR hpg
                  dsimp only [extdomInterval] at hsub
                  have hend : C0.startRun + (C0.rightOrder + C0.size - 1) = i + d := by
                    rw [hrestC.2.1, hrestC.2.2.1, hA.1, hA.2.1]; omega
                  rw [hend] at hsub; exact hsub.2
                | tail _ hn => cases hn)
            have hS : clusterBoundarySum res.clusters = k := by
              rw [hrestC.1, hA.2.2]
              simp only [clusterBoundarySum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
              rw [hrestC.2.2.1, hA.2.1]
              unfold domSize at hk; change i - j = k at hk; omega
            rw [hS] at hbound
            apply ceilDiv2_add_one_le_of_double
            dsimp only [extdomInterval]
            omega
          . -- Case B: `t >= 1` loose subdomains.
            have hB := hrestC.2.2.2.2.2 hlnil
            have hell_pos : 1 <= res.leftSize := hspec.1
            have hj_ell_le : j + res.leftSize <= i + d := by
              have h3 := hB.2.2.1
              dsimp only [res, j] at h3 |-; omega
            -- Bound boundaries in `F_j ... F_{j+ell-1}` by `1 + S`.
            have hpref_bound : 1 + clusterBoundarySum res.clusters <=
                boundaryCount P (runStart R j) (runStart R (j + res.leftSize)) := by
              apply clusters_prefix_boundaries hR hP hd hid hji
                (rightBound := j + res.leftSize) (by omega) (by omega) (cs := res.clusters)
                hspec.2.1 hspec.2.2.1
              intro C hC h2
              have hv := hspec.2.1 C hC
              have hpg : IsPGroup s R C.startRun C.rightOrder C.size := by
                have hsum_le := hv.2.2.2.2.1
                refine And.intro hv.2.1 (And.intro h2 (And.intro (by omega) ?_))
                intro t ht
                have h0 := (hv.2.2.2.2.2 0 (by omega)).1
                have ht1 := (hv.2.2.2.2.2 t ht).1
                rw [Nat.add_zero, Nat.sub_zero] at h0; rw [ht1, h0]
              have hdom0 : domStart s R C.startRun (C.rightOrder + C.size - 1) = j := by
                have h0 := (hv.2.2.2.2.2 0 (by omega)).1
                rwa [Nat.add_zero, Nat.sub_zero] at h0
              rw [hrestC.1] at hC
              cases hC with
              | head =>
                have hsub := groupAssocInterval_sub_extdom hR hpg
                dsimp only [extdomInterval] at hsub
                have hend : C0.startRun + (C0.rightOrder + C0.size - 1) = j + res.leftSize := by
                  rw [hrestC.2.1, hrestC.2.2.1, hB.1]
                  dsimp only [res, j] at hell_pos |-; omega
                rw [hend] at hsub; exact hsub.2
              | tail _ hmem =>
                have hgt : j < C.startRun := hrestC.2.2.2.1 C hmem
                have hin := groupAssocInterval_in_first_run hR hpg (by rw [hdom0]; exact hgt)
                rw [hdom0] at hin
                exact Nat.le_trans hin.2 (runStart_mono hR (by omega) (by omega))
            -- Bound boundaries across all loose subdomains by IH + Eq. (1).
            have hloose_bound : forall (ls : List LooseSubdomain) (lp : Nat),
                LooseContig ls lp (i + d) ->
                (forall L, Membership.mem ls L -> ValidLoose s R i d L) ->
                (ls.map (fun L => ceilDiv2 (L.runIdx - L.domStartIdx) + 1)).sum <=
                  boundaryCount P (runStart R lp) (runStart R (i + d)) := by
              intro ls; induction ls with
              | nil =>
                intro lp hc _
                simp [LooseContig] at hc; subst hc; simp
              | cons L rs ihls =>
                intro lp hc hv
                have hvL := hv L List.mem_cons_self
                have hkh_lt : L.runIdx - L.domStartIdx < k := by
                  unfold domSize at hk; change i - j = k at hk
                  have := hvL.2.1; have := hvL.2.2.2.1; omega
                have hihL := ih (L.runIdx - L.domStartIdx) hkh_lt L.runIdx L.order hvL.1
                  (show L.runIdx + L.order <= R.length by have := hvL.2.2.2.2.1; omega)
                  (by unfold domSize; rw [<- hvL.2.2.2.2.2])
                dsimp only [extdomInterval] at hihL
                rw [<- hvL.2.2.2.2.2, hc.1] at hihL
                have hih_rest := ihls (L.runIdx + L.order) hc.2
                  (fun M hM => hv M (List.mem_cons_of_mem L hM))
                have hle1 : lp <= L.runIdx + L.order := by
                  rw [<- hc.1]; have := hvL.2.2.1; omega
                have hadj := boundaryCount_add_adjacent P
                  (runStart_mono hR hle1 (show L.runIdx + L.order <= R.length by have := hvL.2.2.2.2.1; omega))
                  (runStart_mono hR hvL.2.2.2.2.1 hid)
                simp only [List.map_cons, List.sum_cons]
                rw [hc.1]
                omega
            have hlb := hloose_bound res.looses (j + res.leftSize) hB.2.1 hspec.2.2.2.1
            have hadj_top := boundaryCount_add_adjacent P
              (runStart_mono hR (show j <= j + res.leftSize by omega) (by omega))
              (runStart_mono hR hj_ell_le hid)
            -- Eq. (2): total boundaries `B >= 1 + S + sum_h (ceilDiv2 k_h + 1)`.
            have htotal : 1 + clusterBoundarySum res.clusters +
                (res.looses.map (fun L => ceilDiv2 (L.runIdx - L.domStartIdx) + 1)).sum <=
                boundaryCount P (runStart R j) (runStart R (i + d)) := by
              omega
            -- Pure-Nat doubling estimate from Eqs. (2), (3), (4).
            have hdouble_loose : looseSizeSum res.looses + 2 * res.looses.length <=
                2 * (res.looses.map (fun L => ceilDiv2 (L.runIdx - L.domStartIdx) + 1)).sum := by
              generalize res.looses = ls
              induction ls with
              | nil => simp [looseSizeSum]
              | cons L rs ihls =>
                simp only [looseSizeSum, List.map_cons, List.sum_cons, List.length_cons] at ihls |-
                unfold ceilDiv2 at ihls |-; omega
            cases hgl : res.looses.getLast? with
            | none => exact False.elim (hlnil (List.getLast?_eq_none_iff.mp hgl))
            | some Llast =>
              have hdt_gt : d < Llast.order := hB.2.2.2.2 Llast hgl
              have hord_split := looseOrderSum_dropLast_add_last hgl
              have hdl_pos : forall L, Membership.mem res.looses.dropLast L -> 1 <= L.order := by
                intro L hL
                have hmem : Membership.mem res.looses L := List.dropLast_subset _ hL
                exact (hspec.2.2.2.1 L hmem).1
              have hgt1_le := double_looseGtOneCount_le_orderSum hdl_pos
              have heq3 := hB.2.2.1
              have heq4 := hB.2.2.2.1
              have hk_eq : i - j = k := hk
              dsimp only [res, j] at hell_pos heq3 heq4 htotal hdouble_loose hord_split hdt_gt hgt1_le hk_eq
              apply ceilDiv2_add_one_le_of_double
              dsimp only [extdomInterval]
              omega

/-- Right-to-left partition of `F_0 ... F_{r-1}` into extended `1`-domains `extdom_1(F_{i_h})`. -/
def extdom1PartitionFuel {alpha : Type} [DecidableEq alpha] (s : List alpha)
    (R : List (LyndonRun alpha)) : Nat -> Nat -> List Nat
  | 0, _ => []
  | _, 0 => []
  | fuel + 1, r =>
    let j := domStart s R (r - 1) 1
    extdom1PartitionFuel s R fuel j ++ [r - 1]

/-- Right-to-left `extdom_1` partition of the entire Lyndon run sequence. -/
def extdom1Partition {alpha : Type} [DecidableEq alpha] (s : List alpha)
    (R : List (LyndonRun alpha)) : List Nat :=
  extdom1PartitionFuel s R R.length R.length

/-- Strong induction boundary count over any prefix `F_0 ... F_{r-1}` (`r >= 1`) via the
`extdom_1` partition: `2 * boundaryCount P 0 (runStart R r) >= r + 1`. -/
theorem prefix_extdom1_double_bound {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} {P : List (List alpha)}
    (hR : IsLyndonRuns s R) (hP : IsLZ77No s P) :
    forall r, 1 <= r -> r <= R.length ->
      r + 1 <= 2 * boundaryCount P 0 (runStart R r) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr1 hrlen
    let j := domStart s R (r - 1) 1
    have hj_le : j <= r - 1 := (domStart_spec hR (Nat.le_refl 1) (by omega)).1
    have hlem := lemma21_extdom_boundaries hR hP (domSize s R (r - 1) 1) (r - 1) 1
      (Nat.le_refl 1) (by omega) rfl
    dsimp only [extdomInterval, domSize] at hlem
    rw [show r - 1 + 1 = r by omega] at hlem
    have hlem2 : (r - 1 - j) + 2 <= 2 * boundaryCount P (runStart R j) (runStart R r) := by
      dsimp only [j]; unfold ceilDiv2 at hlem; omega
    by_cases hj0 : j = 0
    . rw [hj0, runStart_zero] at hlem2
      omega
    . have hj_pos : 1 <= j := by omega
      have hih := ih j (by omega) hj_pos (by omega)
      have hadj := boundaryCount_add_adjacent P (Nat.zero_le (runStart R j))
        (runStart_mono hR (show j <= r by omega) hrlen)
      omega

/-- Exact `extdom_1` partition accounting matching the proof of Theorem 1:
`sum_h k_h = m - t` and `ceil((m + t) / 2) <= z` with `t >= 1` for `s != []`. -/
theorem extdom1Partition_spec {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} {P : List (List alpha)}
    (hR : IsLyndonRuns s R) (hP : IsLZ77No s P) :
    forall fuel r, r <= fuel -> r <= R.length ->
      let idxs := extdom1PartitionFuel s R fuel r
      (1 <= r -> 1 <= idxs.length) /\
      (idxs.map (fun idx => domSize s R idx 1)).sum + idxs.length = r /\
      r + idxs.length <= 2 * boundaryCount P 0 (runStart R r) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hrf _
    have hr0 : r = 0 := by omega
    subst hr0
    simp [extdom1PartitionFuel]
  | succ fuel ih =>
    intro r hrf hrlen
    cases r with
    | zero => simp [extdom1PartitionFuel]
    | succ r' =>
      let j := domStart s R r' 1
      have hj_le : j <= r' := (domStart_spec hR (Nat.le_refl 1) (by omega)).1
      have hrec := ih j (by omega) (by omega)
      have hrec1 := hrec.2.1
      have hrec2 := hrec.2.2
      have hlem := lemma21_extdom_boundaries hR hP (domSize s R r' 1) r' 1
        (Nat.le_refl 1) (by omega) rfl
      dsimp only [extdomInterval] at hlem
      have hlem2 : domSize s R r' 1 + 2 <= 2 * boundaryCount P (runStart R j) (runStart R (r' + 1)) := by
        dsimp only [j]; unfold ceilDiv2 at hlem; omega
      have hadj := boundaryCount_add_adjacent P (Nat.zero_le (runStart R j))
        (runStart_mono hR (show j <= r' + 1 by omega) hrlen)
      unfold extdom1PartitionFuel
      simp only [Nat.add_sub_cancel, List.length_append, List.length_singleton,
        List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hds_eq : domSize s R r' 1 = r' - j := rfl
      dsimp only [j] at hj_le hrec1 hrec2 hlem2 hadj hds_eq
      refine And.intro (fun _ => by omega) (And.intro (by omega) (by omega))

/-- Theorem 1 of Karkkainen et al. (STACS 2017) with non-empty guard: for every non-empty
string `s`, the number `m` of Lyndon runs is strictly less than twice the number `z` of
non-overlapping LZ77 phrases (`m < 2 * z`). -/
theorem thm1_upper_bound_nonempty {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} {P : List (List alpha)}
    (hne : Not (s = [])) (hR : IsLyndonRuns s R) (hP : IsLZ77No s P) :
    R.length < 2 * P.length := by
  have hm_pos : 1 <= R.length := by
    cases h : R with
    | nil =>
      have hf := hR.1; rw [h] at hf; simp [flattenRuns] at hf
      exact False.elim (hne hf)
    | cons _ _ => simp
  have hbound := prefix_extdom1_double_bound hR hP R.length hm_pos (Nat.le_refl _)
  rw [runStart_length, hR.1, boundaryCount_full hP.1 hP.2.1] at hbound
  omega

/-- Theorem 1 (universal weak form): for every string `s` (including the empty string),
`m <= 2 * z`. -/
theorem thm1_upper_bound_all {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} {P : List (List alpha)}
    (hR : IsLyndonRuns s R) (hP : IsLZ77No s P) :
    R.length <= 2 * P.length := by
  by_cases hnil : s = []
  . subst hnil
    have hR0 : R = [] := by
      cases R with
      | nil => rfl
      | cons r rest =>
        have hpos := run_expand_length_pos hR (i := 0) (by simp)
        have hf := congrArg List.length hR.1
        simp only [flattenRuns, List.map_cons, List.flatten_cons, List.length_append,
          List.length_nil] at hf
        simp at hpos; omega
    rw [hR0]; simp
  . exact Nat.le_of_lt (thm1_upper_bound_nonempty hnil hR hP)

/-- Negative control for Theorem 1 on the empty string `s = []`: `m = 0` and `z = 0`,
so `m <= 2 * z` holds while strict `m < 2 * z` fails, proving the non-empty hypothesis
is necessary. -/
theorem thm1_empty_witness {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha] :
    (lyndonRuns ([] : List alpha)).length = 0 /\
    (lz77No ([] : List alpha)).length = 0 /\
    (lyndonRuns ([] : List alpha)).length <= 2 * (lz77No ([] : List alpha)).length /\
    Not ((lyndonRuns ([] : List alpha)).length < 2 * (lz77No ([] : List alpha)).length) := by
  have h1 : lyndonRuns ([] : List alpha) = [] := by
    have hR := lyndonRuns_spec ([] : List alpha)
    generalize h : lyndonRuns ([] : List alpha) = R at hR
    cases R with
    | nil => rfl
    | cons r rest =>
      have hpos := run_expand_length_pos hR (i := 0) (by simp)
      have hf := congrArg List.length hR.1
      simp only [flattenRuns, List.map_cons, List.flatten_cons, List.length_append,
        List.length_nil] at hf
      simp at hpos; omega
  have h2 : lz77No ([] : List alpha) = [] := by
    have hP := lz77No_spec ([] : List alpha)
    generalize h : lz77No ([] : List alpha) = P at hP
    cases P with
    | nil => rfl
    | cons p rest =>
      have hne := hP.2.1 p List.mem_cons_self
      have hf := hP.1
      simp [List.flatten] at hf
      exact False.elim (hne hf.1)
  rw [h1, h2]
  exact And.intro rfl (And.intro rfl (And.intro (Nat.le_refl 0) (by simp)))

end PNP.KarkkainenKN17UpperBoundTheorem
