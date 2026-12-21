/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SchmitzS24OrderIdealsAndThinnessCore

/-!
# Strongly Monotone Descending Chains, Thinness Lemma, and Linear-Control Bounds

This module formalizes Sections 2.4, 3.2, 3.3, and the linear-control arithmetic bounds of
Section 4.2 of:
- Sylvain Schmitz and Lia Schutze,
  *"On the Length of Strongly Monotone Descending Chains over N^d"*,
  *51st International Colloquium on Automata, Languages, and Programming (ICALP 2024)*,
  LIPIcs Vol. 297, Article 153 (`doi:10.4230/LIPIcs.ICALP.2024.153`, `arXiv:2310.02847v2`).

## Contents

1. **Descending Chains, Proper Ideals, Monotonicity, and Control (Section 1):**
   - `DescendingChain`, `DescendingChain.layer`, `IsProperAt`, `exists_properAt`,
     `properAt_not_le_later`, `properAt_not_mem_later`, `properAt_ne_of_lt`,
     `IsStronglyMonotone`, `IsOmegaMonotone`, `omegaMonotone_implies_stronglyMonotone`,
     and `IsControlled`.
2. **Thinness Lemma and Main Length Bound (Section 2):**
   - `claim3_5_thin_of_dim_ih` (Claim 3.5), `lemma3_4_thinness` (Lemma 3.4),
     `theorem3_6_length_bound` (Theorem 3.6: `len <= L_d + 1`), and
     `corollary3_7_all_ideals_thin` (Corollary 3.7).
3. **Nearly Thin Filters, Proposition 3.8, and Repaired Example 3.9 (Section 3):**
   - `IsNearlyThin`, `IsNearlyThinPerm`, `isNearlyThin_iff_perm`, `isNearlyThin_norm_le`,
     constructive finite enumeration `allNearlyThin` with cardinality bound
     `d! * prod_{i=1..d} (N_i + 2)`, `choiceVec`, `proposition3_8_nearly_thin_filter`,
     repaired `example3_9_repaired` (`I_4 = (1, 3, 7, 6)`), and printed-typo verification
     `example3_9_printed_typo`.
4. **Linear-Control Arithmetic Bounds (Section 4):**
   - `clog2`, `le_two_pow_clog2`, `one_le_clog2`, `geomSum3`, uniform exponent repair
     `claim4_3_exponent_repair` covering `i = 0` as well as `i > 0`, `claim4_3_linear_bounds`
     (Claim 4.3, guarded `d >= 2, n >= 2`), `theorem4_2_linear_chain_bound` (Theorem 4.2),
     and `corollary4_5_filter_and_ideal_bounds` (Corollary 4.5, guarded `d >= 2, n >= 2, d <= n`).
-/

set_option autoImplicit false

namespace PNP.SchmitzS24StronglyMonotoneChainsTheorem

open PNP.SchmitzS24OrderIdealsAndThinnessCore

/-! ## Section 1: Descending Chains, Proper Ideals, Monotonicity, and Control -/

/-- A strict descending chain `D_0 supsetneq D_1 supsetneq ... supsetneq D_len` of
downwards-closed subsets of `N^d`, stored via their canonical ideal decompositions. -/
structure DescendingChain (d : Nat) : Type where
  -- Number of strict descent steps (the chain has `len + 1` layers `D_0, ..., D_len`).
  len : Nat
  -- Canonical ideal decomposition of each layer `D_k` (`0 <= k <= len`).
  sets : Fin (len + 1) -> List (Ideal d)
  -- Every layer is a canonical (duplicate-free, pairwise incomparable) ideal decomposition.
  canonical : forall k : Fin (len + 1), IsCanonicalDecomp (sets k)
  -- Monotone inclusion: `D_{k+1} subseteq D_k` for every `k < len`.
  desc : forall (k : Nat) (hk : k < len) (v : Vec d),
    DCSet.denote (sets (Fin.mk (k + 1) (by omega))) v ->
    DCSet.denote (sets (Fin.mk k (by omega))) v
  -- Strictness: at every step `k < len`, some vector lies in `D_k \ D_{k+1}`.
  strict : forall (k : Nat) (hk : k < len),
    exists v : Vec d,
      DCSet.denote (sets (Fin.mk k (by omega))) v /\
      Not (DCSet.denote (sets (Fin.mk (k + 1) (by omega))) v)

/-- Access layer `D_k` of a descending chain at any natural index `k <= C.len`. -/
def DescendingChain.layer {d : Nat} (C : DescendingChain d) (k : Nat) (hk : k <= C.len) :
    List (Ideal d) :=
  C.sets (Fin.mk k (Nat.lt_succ_of_le hk))

/-- Every layer `C.layer k hk` is a canonical decomposition. -/
theorem DescendingChain.layer_canonical {d : Nat} (C : DescendingChain d)
    (k : Nat) (hk : k <= C.len) : IsCanonicalDecomp (C.layer k hk) :=
  C.canonical (Fin.mk k (Nat.lt_succ_of_le hk))

/-- Transitive inclusion along a descending chain: `a <= b <= C.len` implies `D_b subseteq D_a`. -/
theorem DescendingChain.desc_le {d : Nat} (C : DescendingChain d)
    {a b : Nat} (hab : a <= b) (hb : b <= C.len) {v : Vec d}
    (hv : DCSet.denote (C.layer b hb) v) :
    DCSet.denote (C.layer a (Nat.le_trans hab hb)) v := by
  induction hab with
  | refl => exact hv
  | @step m ham ih =>
    have hmLt : m < C.len := hb
    have hstep : DCSet.denote (C.layer m (Nat.le_of_lt hmLt)) v := C.desc m hmLt v hv
    exact ih (Nat.le_of_lt hmLt) hstep

/-- Ideal domination along a descending chain: every ideal in `D_b` lies below some ideal in `D_a`. -/
theorem DescendingChain.dom_of_le {d : Nat} (C : DescendingChain d)
    {a b : Nat} (hab : a <= b) (hb : b <= C.len) {I : Ideal d}
    (hI : Membership.mem (C.layer b hb) I) :
    exists J : Ideal d, Membership.mem (C.layer a (Nat.le_trans hab hb)) J /\ Ideal.le I J :=
  (dcset_denote_subset_iff (C.layer b hb) (C.layer a (Nat.le_trans hab hb))).mp
    (fun _ hv => C.desc_le hab hb hv) I hI

/-- An order ideal `I` is proper at step `k < C.len` if `I in D_k` and `I notin D_{k+1}`. -/
def IsProperAt {d : Nat} (C : DescendingChain d) (k : Nat) (hk : k < C.len) (I : Ideal d) : Prop :=
  Membership.mem (C.layer k (Nat.le_of_lt hk)) I /\ Not (Membership.mem (C.layer (k + 1) hk) I)

/-- Every strict descent step `k < C.len` admits at least one proper order ideal. -/
theorem exists_properAt {d : Nat} (C : DescendingChain d) (k : Nat) (hk : k < C.len) :
    exists I : Ideal d, IsProperAt C k hk I := by
  match C.strict k hk with
  | Exists.intro v (And.intro hvk hnot) =>
    match hvk with
    | Exists.intro I (And.intro hI hvI) =>
      refine Exists.intro I (And.intro hI (fun hInext => ?_))
      exact hnot (Exists.intro I (And.intro hInext hvI))

/-- An ideal `I` proper at step `a` cannot be dominated by any ideal in any later layer `D_b` (`a < b`). -/
theorem properAt_not_le_later {d : Nat} {C : DescendingChain d}
    {a b : Nat} (ha : a < C.len) (hab : a < b) (hb : b <= C.len)
    {I J : Ideal d} (hprop : IsProperAt C a ha I) (hJ : Membership.mem (C.layer b hb) J) :
    Not (Ideal.le I J) := by
  intro hIJ
  match C.dom_of_le hab hb hJ with
  | Exists.intro K (And.intro hK hJK) =>
    have hIK : Ideal.le I K := Ideal.le_trans hIJ hJK
    match C.dom_of_le (Nat.le_succ a) ha hK with
    | Exists.intro I' (And.intro hI' hKI') =>
      have hII' : Ideal.le I I' := Ideal.le_trans hIK hKI'
      have hEq1 : I = I' := (C.layer_canonical a (Nat.le_of_lt ha)).2 I hprop.1 I' hI' hII'
      subst hEq1
      have hEq2 : I = K := Ideal.le_antisymm hIK hKI'
      rw [hEq2] at hprop
      exact hprop.2 hK

/-- An ideal `I` proper at step `a` never reappears in any later layer `D_b` (`a < b`). -/
theorem properAt_not_mem_later {d : Nat} {C : DescendingChain d}
    {a b : Nat} (ha : a < C.len) (hab : a < b) (hb : b <= C.len)
    {I : Ideal d} (hprop : IsProperAt C a ha I) :
    Not (Membership.mem (C.layer b hb) I) :=
  fun hmem => properAt_not_le_later ha hab hb hprop hmem (Ideal.le_refl I)

/-- Proper ideals at distinct steps are pairwise distinct. -/
theorem properAt_ne_of_lt {d : Nat} {C : DescendingChain d}
    {a b : Nat} (ha : a < C.len) (hb : b < C.len) (hab : a < b)
    {I J : Ideal d} (hI : IsProperAt C a ha I) (hJ : IsProperAt C b hb J) :
    Not (I = J) := by
  intro hEq
  subst hEq
  exact properAt_not_mem_later ha hab (Nat.le_of_lt hb) hI hJ.1

/-- If `J in D_{k+1}`, `I in D_k`, `J <= I`, and `dim(J) < dim(I)`, then `I` is proper at step `k`. -/
theorem properAt_of_le_dim_lt {d : Nat} {C : DescendingChain d}
    {k : Nat} (hk : k < C.len) {I J : Ideal d}
    (hI : Membership.mem (C.layer k (Nat.le_of_lt hk)) I)
    (hJ : Membership.mem (C.layer (k + 1) hk) J)
    (hle : Ideal.le J I) (hdim : J.dim < I.dim) :
    IsProperAt C k hk I := by
  refine And.intro hI (fun hInext => ?_)
  have hEq : J = I := (C.layer_canonical (k + 1) hk).2 J hJ I hInext hle
  rw [hEq] at hdim
  omega

/-- A descending chain is strongly monotone if every ideal proper at step `k + 1` has a
proper predecessor at step `k` of dimension at least as large. -/
def IsStronglyMonotone {d : Nat} (C : DescendingChain d) : Prop :=
  forall (k : Nat) (hk : k + 1 < C.len) (I : Ideal d),
    IsProperAt C (k + 1) hk I ->
    exists J : Ideal d, IsProperAt C k (Nat.lt_of_succ_lt hk) J /\ I.dim <= J.dim

/-- A descending chain is `omega`-monotone if every ideal proper at step `k + 1` has a
proper predecessor at step `k` containing its set of infinite coordinates. -/
def IsOmegaMonotone {d : Nat} (C : DescendingChain d) : Prop :=
  forall (k : Nat) (hk : k + 1 < C.len) (I : Ideal d),
    IsProperAt C (k + 1) hk I ->
    exists J : Ideal d,
      IsProperAt C k (Nat.lt_of_succ_lt hk) J /\
      (forall c : Fin d, I.isOmega c = true -> J.isOmega c = true)

private theorem countP_mono_list {alpha : Type} (l : List alpha) (p q : alpha -> Bool)
    (h : forall x, Membership.mem l x -> p x = true -> q x = true) :
    l.countP p <= l.countP q := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hpa : p a with
    | false =>
      cases hqa : q a <;> simp [hpa, hqa] <;> omega
    | true =>
      have hqa : q a = true := h a List.mem_cons_self hpa
      simp [hpa, hqa]
      omega

/-- Every `omega`-monotone descending chain is strongly monotone. -/
theorem omegaMonotone_implies_stronglyMonotone {d : Nat} {C : DescendingChain d}
    (h : IsOmegaMonotone C) : IsStronglyMonotone C := by
  intro k hk I hI
  match h k hk I hI with
  | Exists.intro J (And.intro hJ hsub) =>
    refine Exists.intro J (And.intro hJ ?_)
    exact countP_mono_list (List.finRange d) I.isOmega J.isOmega (fun c _ hc => hsub c hc)

/-- A descending chain is `(g, n0)`-controlled if `||D_k|| <= g^k(n0)` for every `0 <= k <= len`. -/
def IsControlled {d : Nat} (g : Nat -> Nat) (n0 : Nat) (C : DescendingChain d) : Prop :=
  forall (k : Nat) (hk : k <= C.len), DCSet.norm (C.layer k hk) <= iterNat g k n0

/-- Pointwise larger control functions and initial sizes preserve `IsControlled`. -/
theorem isControlled_mono {d : Nat} {g1 g2 : Nat -> Nat} {n1 n2 : Nat}
    (hg2 : IsControl g2) (hleG : forall x, g1 x <= g2 x) (hlen : n1 <= n2)
    {C : DescendingChain d} (hctrl : IsControlled g1 n1 C) :
    IsControlled g2 n2 C := by
  have hiter : forall k : Nat, iterNat g1 k n1 <= iterNat g2 k n2 := by
    intro k
    induction k with
    | zero => exact hlen
    | succ k ih =>
      exact Nat.le_trans (hleG (iterNat g1 k n1)) (hg2.1 _ _ ih)
  intro k hk
  exact Nat.le_trans (hctrl k hk) (hiter k)

/-! ## Section 2: Claim 3.5, Lemma 3.4 (Thinness), Theorem 3.6, and Corollary 3.7 -/

private theorem exists_backward_le_chain {d : Nat} (C : DescendingChain d) :
    forall (k : Nat) (hk : k <= C.len) (I : Ideal d),
      Membership.mem (C.layer k hk) I ->
      exists ch : Nat -> Ideal d,
        ch k = I /\
        (forall (m : Nat) (hm : m <= k), Membership.mem (C.layer m (Nat.le_trans hm hk)) (ch m)) /\
        (forall m : Nat, m < k -> Ideal.le (ch (m + 1)) (ch m)) := by
  intro k
  induction k with
  | zero =>
    intro hk I hI
    refine Exists.intro (fun _ => I) (And.intro rfl (And.intro ?_ (fun _ hm => by omega)))
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    exact hI
  | succ k ih =>
    intro hk I hI
    match C.dom_of_le (Nat.le_succ k) hk hI with
    | Exists.intro Iprev (And.intro hIprev hlePrev) =>
      match ih (Nat.le_of_succ_le hk) Iprev hIprev with
      | Exists.intro ch0 (And.intro h0k (And.intro h0mem h0step)) =>
        let ch : Nat -> Ideal d := fun m => if m = k + 1 then I else ch0 m
        refine Exists.intro ch (And.intro (by simp [ch]) (And.intro ?_ ?_))
        . intro m hm
          by_cases hEq : m = k + 1
          . subst hEq
            simp only [ch, ite_true]
            exact hI
          . simp only [ch, hEq, ite_false]
            exact h0mem m (by omega)
        . intro m hm
          by_cases hEq : m = k
          . subst hEq
            have hne : Not (m = m + 1) := by omega
            simp only [ch, ite_true, hne, ite_false, h0k]
            exact hlePrev
          . have hne1 : Not (m + 1 = k + 1) := by omega
            have hne2 : Not (m = k + 1) := by omega
            simp only [ch, hne1, hne2, ite_false]
            exact h0step m (by omega)

private theorem backward_le_chain_trans {d : Nat} {ch : Nat -> Ideal d} {k : Nat}
    (hstep : forall m : Nat, m < k -> Ideal.le (ch (m + 1)) (ch m))
    {a b : Nat} (hab : a <= b) (hb : b <= k) : Ideal.le (ch b) (ch a) := by
  induction hab with
  | refl => exact Ideal.le_refl _
  | @step m ham ih =>
    exact Ideal.le_trans (hstep m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hb))
      (ih (Nat.le_of_succ_le hb))

private theorem exists_largest_or_none (P : Nat -> Bool) :
    forall k : Nat,
      (forall m, m < k -> P m = false) \/
      (exists K, K < k /\ P K = true /\ forall m, K < m -> m < k -> P m = false) := by
  intro k
  induction k with
  | zero => exact Or.inl (fun _ hm => by omega)
  | succ k ih =>
    cases hPk : P k with
    | true =>
      exact Or.inr (Exists.intro k (And.intro (Nat.lt_succ_self k) (And.intro hPk (fun _ h1 h2 => by omega))))
    | false =>
      cases ih with
      | inl hall =>
        left
        intro m hm
        by_cases hEq : m = k
        . rw [hEq]; exact hPk
        . exact hall m (by omega)
      | inr hex =>
        match hex with
        | Exists.intro K (And.intro hKk (And.intro hPK habove)) =>
          right
          refine Exists.intro K (And.intro (Nat.lt_succ_of_lt hKk) (And.intro hPK ?_))
          intro m hKm hmk
          by_cases hEq : m = k
          . rw [hEq]; exact hPk
          . exact habove m hKm (by omega)

private theorem ideal_le_fin_subset {d : Nat} {I J : Ideal d} (hle : Ideal.le I J)
    (c : Fin d) (hJ : J.isFin c = true) : I.isFin c = true := by
  rw [Ideal.isFin_eq_not_isOmega] at hJ |-
  cases hIo : I.isOmega c with
  | false => rfl
  | true =>
    have hJo := ideal_le_omega_subset hle c hIo
    rw [hJo] at hJ
    cases hJ

private theorem ideal_le_val_le {d : Nat} {I J : Ideal d} (hle : Ideal.le I J)
    (c : Fin d) (hJ : J.isFin c = true) : (I c).val <= (J c).val := by
  have hle_c := hle c
  cases hJc : J c with
  | omega => simp [Ideal.isFin, hJc, NatOmega.isFin] at hJ
  | fin b =>
    cases hIc : I c with
    | omega => simp [hIc, hJc, NatOmega.le] at hle_c
    | fin a =>
      simp only [hIc, hJc, NatOmega.le] at hle_c
      exact hle_c

private theorem length_filter_eq_countP_m2 {alpha : Type} (l : List alpha) (p : alpha -> Bool) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a <;> simp [hpa, ih]

private theorem isThin_extend_below {d : Nat} {g : Nat -> Nat} (hg : IsControl g) (n0 : Nat)
    {I_K I_next : Ideal d} (hthinK : IsThin g n0 I_K) (hle : Ideal.le I_next I_K)
    (hnorm : I_next.norm <= thinN g n0 d (I_K.fdim + 1)) :
    IsThin g n0 I_next := by
  rw [isThin_iff_isThinList] at hthinK |-
  match hthinK with
  | Exists.intro cs (And.intro hcsNd (And.intro hcsLen (And.intro hcsMem hcsVal))) =>
    let extra : List (Fin d) :=
      (List.finRange d).filter (fun c => I_next.isFin c && !(I_K.isFin c))
    let cs' : List (Fin d) := cs ++ extra
    have hextraNd : extra.Nodup := (nodup_finRange d).filter _
    have hdisj : forall x, Membership.mem cs x -> forall y, Membership.mem extra y -> Not (x = y) := by
      intro x hx y hy hEq
      subst hEq
      have hK : I_K.isFin x = true := (hcsMem x).mp hx
      have hpred := (List.mem_filter.mp hy).2
      rw [Bool.and_eq_true] at hpred
      rw [hK] at hpred
      cases hpred.2
    have hcs'Nd : cs'.Nodup := List.nodup_append.mpr (And.intro hcsNd (And.intro hextraNd hdisj))
    have hcs'Mem : forall c : Fin d, Membership.mem cs' c <-> I_next.isFin c = true := by
      intro c
      constructor
      . intro hc
        cases List.mem_append.mp hc with
        | inl hInCs => exact ideal_le_fin_subset hle c ((hcsMem c).mp hInCs)
        | inr hInEx => exact (Bool.and_eq_true _ _).mp (List.mem_filter.mp hInEx).2 |>.1
      . intro hfin
        cases hKc : I_K.isFin c with
        | true => exact List.mem_append_left extra ((hcsMem c).mpr hKc)
        | false =>
          refine List.mem_append_right cs ?_
          exact List.mem_filter.mpr (And.intro (mem_finRange c) (by simp [hfin, hKc]))
    have hcs'Len : cs'.length = I_next.fdim := by
      let finNext := (List.finRange d).filter I_next.isFin
      have hfinNd : finNext.Nodup := (nodup_finRange d).filter _
      have hle1 : cs'.length <= finNext.length :=
        nodup_subset_length_le hcs'Nd
          (fun c hc => List.mem_filter.mpr (And.intro (mem_finRange c) ((hcs'Mem c).mp hc)))
      have hle2 : finNext.length <= cs'.length :=
        nodup_subset_length_le hfinNd
          (fun c hc => (hcs'Mem c).mpr (List.mem_filter.mp hc).2)
      have hlenEq : cs'.length = finNext.length := Nat.le_antisymm hle1 hle2
      rw [hlenEq]
      exact length_filter_eq_countP_m2 (List.finRange d) I_next.isFin
    refine Exists.intro cs' (And.intro hcs'Nd (And.intro hcs'Len (And.intro hcs'Mem ?_)))
    intro j hj
    by_cases hlt : j < cs.length
    . have hget : cs'[j]'hj = cs[j]'hlt := List.getElem_append_left hlt
      rw [hget]
      have hKfin : I_K.isFin (cs[j]'hlt) = true := (hcsMem _).mp (List.getElem_mem hlt)
      exact Nat.le_trans (ideal_le_val_le hle _ hKfin) (hcsVal j hlt)
    . have hvalNorm : (I_next (cs'[j]'hj)).val <= I_next.norm := Ideal.val_le_norm I_next _
      have hstep : I_K.fdim + 1 <= j + 1 := by omega
      exact Nat.le_trans (Nat.le_trans hvalNorm hnorm) (thinN_mono hg n0 d hstep)

/-- Claim 3.5: assuming Lemma 3.4 holds for all proper ideals of dimension strictly greater than `d'`,
every order ideal of dimension `d'` appearing in any layer of a `(g, n0)`-controlled chain is thin. -/
theorem claim3_5_thin_of_dim_ih {d : Nat} {g : Nat -> Nat} (hg : IsControl g) (n0 : Nat)
    {C : DescendingChain d} (hctrl : IsControlled g n0 C)
    {d' : Nat}
    (hih : forall (m : Nat) (hm : m < C.len) (I' : Ideal d),
      IsProperAt C m hm I' -> d' < I'.dim -> IsThin g n0 I' /\ m <= thinL g n0 d I'.fdim)
    {k : Nat} (hk : k <= C.len) {I : Ideal d}
    (hmem : Membership.mem (C.layer k hk) I) (hdim : I.dim = d') :
    IsThin g n0 I := by
  match exists_backward_le_chain C k hk I hmem with
  | Exists.intro ch (And.intro hchk (And.intro hchMem hchStep)) =>
    have hge : forall m, m <= k -> d' <= (ch m).dim := by
      intro m hm
      have hle := backward_le_chain_trans hchStep hm (Nat.le_refl k)
      rw [hchk] at hle
      have hdle := ideal_le_dim_le hle
      omega
    cases exists_largest_or_none (fun m => decide (d' < (ch m).dim)) k with
    | inl hall =>
      have h0le : Ideal.le I (ch 0) := by
        have h := backward_le_chain_trans hchStep (Nat.zero_le k) (Nat.le_refl k)
        rwa [hchk] at h
      have h0dim : I.dim = (ch 0).dim := by
        cases k with
        | zero => rw [hchk]
        | succ k' =>
          have hf := hall 0 (Nat.zero_lt_succ k')
          have hle0 : (ch 0).dim <= d' := by
            exact Classical.byContradiction fun hgt => by
              have ht : decide (d' < (ch 0).dim) = true := decide_eq_true (Nat.lt_of_not_le hgt)
              rw [ht] at hf
              cases hf
          have hge0 := hge 0 (Nat.zero_le _)
          omega
      have h0norm : (ch 0).norm <= n0 := by
        have h1 := DCSet.ideal_norm_le (hchMem 0 (Nat.zero_le k))
        have h2 := hctrl 0 (Nat.zero_le C.len)
        simpa [iterNat] using Nat.le_trans h1 h2
      exact isThin_of_le_of_dim_eq g n0 (isThin_of_norm_le_n0 hg n0 h0norm) h0le h0dim
    | inr hex =>
      match hex with
      | Exists.intro K (And.intro hKk (And.intro hPK habove)) =>
        have hKdim : d' < (ch K).dim := of_decide_eq_true hPK
        have hK1dim : (ch (K + 1)).dim = d' := by
          by_cases hEq : K + 1 = k
          . rw [hEq, hchk, hdim]
          . have hf := habove (K + 1) (Nat.lt_succ_self K) (by omega)
            have hle1 : (ch (K + 1)).dim <= d' :=
              Classical.byContradiction fun hgt => by
                have ht : decide (d' < (ch (K + 1)).dim) = true :=
                  decide_eq_true (Nat.lt_of_not_le hgt)
                rw [ht] at hf
                cases hf
            have hge1 := hge (K + 1) (by omega)
            omega
        have hKLt : K < C.len := Nat.lt_of_lt_of_le hKk hk
        have hKprop : IsProperAt C K hKLt (ch K) :=
          properAt_of_le_dim_lt hKLt (hchMem K (Nat.le_of_lt hKk))
            (hchMem (K + 1) hKk) (hchStep K hKk) (by omega)
        have hihK := hih K hKLt (ch K) hKprop hKdim
        have hK1norm : (ch (K + 1)).norm <= thinN g n0 d ((ch K).fdim + 1) := by
          have h1 := DCSet.ideal_norm_le (hchMem (K + 1) hKk)
          have h2 := hctrl (K + 1) (Nat.le_trans hKk hk)
          have h3 : iterNat g (K + 1) n0 <= iterNat g (thinL g n0 d (ch K).fdim + 1) n0 :=
            iterNat_mono_steps hg (Nat.add_le_add_right hihK.2 1) n0
          exact Nat.le_trans (Nat.le_trans h1 h2) h3
        have hK1thin : IsThin g n0 (ch (K + 1)) :=
          isThin_extend_below hg n0 hihK.1 (hchStep K hKk) hK1norm
        have hleK1 : Ideal.le I (ch (K + 1)) := by
          have h := backward_le_chain_trans hchStep hKk (Nat.le_refl k)
          rwa [hchk] at h
        exact isThin_of_le_of_dim_eq g n0 hK1thin hleK1 (by omega)

private theorem exists_backward_proper_chain {d : Nat} {C : DescendingChain d}
    (hmono : IsStronglyMonotone C) :
    forall (ell : Nat) (hell : ell < C.len) (I : Ideal d),
      IsProperAt C ell hell I ->
      exists ch : Nat -> Ideal d,
        ch ell = I /\
        (forall (m : Nat) (hm : m <= ell), IsProperAt C m (Nat.lt_of_le_of_lt hm hell) (ch m)) /\
        (forall m : Nat, m < ell -> (ch (m + 1)).dim <= (ch m).dim) := by
  intro ell
  induction ell with
  | zero =>
    intro hell I hI
    refine Exists.intro (fun _ => I) (And.intro rfl (And.intro ?_ (fun _ hm => by omega)))
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    exact hI
  | succ ell ih =>
    intro hell I hI
    match hmono ell hell I hI with
    | Exists.intro Iprev (And.intro hIprev hdimPrev) =>
      match ih (Nat.lt_of_succ_lt hell) Iprev hIprev with
      | Exists.intro ch0 (And.intro h0ell (And.intro h0prop h0step)) =>
        let ch : Nat -> Ideal d := fun m => if m = ell + 1 then I else ch0 m
        refine Exists.intro ch (And.intro (by simp [ch]) (And.intro ?_ ?_))
        . intro m hm
          by_cases hEq : m = ell + 1
          . subst hEq
            simp only [ch, ite_true]
            exact hI
          . simp only [ch, hEq, ite_false]
            exact h0prop m (by omega)
        . intro m hm
          by_cases hEq : m = ell
          . subst hEq
            have hne : Not (m = m + 1) := by omega
            simp only [ch, ite_true, hne, ite_false, h0ell]
            exact hdimPrev
          . have hne1 : Not (m + 1 = ell + 1) := by omega
            have hne2 : Not (m = ell + 1) := by omega
            simp only [ch, hne1, hne2, ite_false]
            exact h0step m (by omega)

private theorem backward_dim_chain_trans {d : Nat} {ch : Nat -> Ideal d} {ell : Nat}
    (hstep : forall m : Nat, m < ell -> (ch (m + 1)).dim <= (ch m).dim)
    {a b : Nat} (hab : a <= b) (hb : b <= ell) : (ch b).dim <= (ch a).dim := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m ham ih =>
    exact Nat.le_trans (hstep m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hb))
      (ih (Nat.le_of_succ_le hb))

private theorem top_proper_only_at_zero {d : Nat} {C : DescendingChain d}
    {ell : Nat} (hell : ell < C.len) (hprop : IsProperAt C ell hell (Ideal.top d)) :
    ell = 0 := by
  cases ell with
  | zero => rfl
  | succ k =>
    exfalso
    match C.strict 0 (Nat.lt_of_le_of_lt (Nat.zero_le (k + 1)) hell) with
    | Exists.intro v (And.intro _ hnot1) =>
      have hvEll : DCSet.denote (C.layer (k + 1) (Nat.le_of_lt hell)) v :=
        Exists.intro (Ideal.top d) (And.intro hprop.1 (ideal_mem_top v))
      have hv1 : DCSet.denote (C.layer 1 (Nat.lt_of_le_of_lt (Nat.zero_le (k + 1)) hell)) v :=
        C.desc_le (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_of_lt hell) hvEll
      exact hnot1 hv1

/-- Lemma 3.4 (Thinness): in any `(g, n0)`-controlled strongly monotone descending chain,
every order ideal `I` proper at step `ell` is thin and satisfies `ell <= L_{fdim I}`. -/
theorem lemma3_4_thinness {d : Nat} {g : Nat -> Nat} (hg : IsControl g) (n0 : Nat)
    {C : DescendingChain d} (hctrl : IsControlled g n0 C) (hmono : IsStronglyMonotone C)
    {ell : Nat} (hell : ell < C.len) {I : Ideal d} (hprop : IsProperAt C ell hell I) :
    IsThin g n0 I /\ ell <= thinL g n0 d I.fdim := by
  suffices h : forall f : Nat, forall (ell : Nat) (hell : ell < C.len) (I : Ideal d),
      I.fdim <= f -> IsProperAt C ell hell I ->
      IsThin g n0 I /\ ell <= thinL g n0 d I.fdim from
    h I.fdim ell hell I (Nat.le_refl _) hprop
  intro f
  induction f with
  | zero =>
    intro ell hell I hf hprop
    have hf0 : I.fdim = 0 := Nat.eq_zero_of_le_zero hf
    have htop : I = Ideal.top d := (ideal_fdim_eq_zero_iff_top I).mp hf0
    subst htop
    have hell0 : ell = 0 := top_proper_only_at_zero hell hprop
    rw [hell0, hf0]
    exact And.intro (isThin_top g n0 d) (Nat.le_refl 0)
  | succ f ih =>
    intro ell hell I hf hprop
    by_cases hle : I.fdim <= f
    . exact ih ell hell I hle hprop
    . have hfEq : I.fdim = f + 1 := by omega
      have hihDim : forall (m : Nat) (hm : m < C.len) (I' : Ideal d),
          IsProperAt C m hm I' -> I.dim < I'.dim ->
          IsThin g n0 I' /\ m <= thinL g n0 d I'.fdim := by
        intro m hm I' hI' hdimGt
        have hadd1 := ideal_dim_add_fdim I
        have hadd2 := ideal_dim_add_fdim I'
        exact ih m hm I' (by omega) hI'
      match exists_backward_proper_chain hmono ell hell I hprop with
      | Exists.intro ch (And.intro hchell (And.intro hchProp hchStep)) =>
        have hge : forall m, m <= ell -> I.dim <= (ch m).dim := by
          intro m hm
          have h := backward_dim_chain_trans hchStep hm (Nat.le_refl ell)
          rwa [hchell] at h
        cases exists_largest_or_none (fun m => decide (I.dim < (ch m).dim)) ell with
        | inl hall =>
          have hdimEq : forall m, m <= ell -> (ch m).dim = I.dim := by
            intro m hm
            by_cases hEq : m = ell
            . rw [hEq, hchell]
            . have hfFalse := hall m (by omega)
              have hleD : (ch m).dim <= I.dim :=
                Classical.byContradiction fun hgt => by
                  have ht : decide (I.dim < (ch m).dim) = true :=
                    decide_eq_true (Nat.lt_of_not_le hgt)
                  rw [ht] at hfFalse
                  cases hfFalse
              have hgeD := hge m hm
              omega
          have hthinAll : forall (m : Nat) (hm : m <= ell), IsThin g n0 (ch m) := by
            intro m hm
            exact claim3_5_thin_of_dim_ih hg n0 hctrl hihDim
              (Nat.le_of_lt (Nat.lt_of_le_of_lt hm hell)) (hchProp m hm).1 (hdimEq m hm)
          let Ls : List (Ideal d) := (List.range (ell + 1)).map ch
          have hLsNd : Ls.Nodup := by
            refine nodup_map_inj List.nodup_range ?_
            intro x y hx hy hEq
            have hxLt := List.mem_range.mp hx
            have hyLt := List.mem_range.mp hy
            exact Classical.byContradiction fun hne => by
              cases Nat.lt_or_gt_of_ne hne with
              | inl hxy =>
                exact properAt_ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hxLt) hell)
                  (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hyLt) hell) hxy
                  (hchProp x (Nat.le_of_lt_succ hxLt)) (hchProp y (Nat.le_of_lt_succ hyLt)) hEq
              | inr hyx =>
                exact properAt_ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hyLt) hell)
                  (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hxLt) hell) hyx
                  (hchProp y (Nat.le_of_lt_succ hyLt)) (hchProp x (Nat.le_of_lt_succ hxLt)) hEq.symm
          have hLsThin : forall J, Membership.mem Ls J -> IsThin g n0 J /\ J.fdim = I.fdim := by
            intro J hJ
            match List.mem_map.mp hJ with
            | Exists.intro m (And.intro hm hEq) =>
              subst hEq
              have hmLe : m <= ell := Nat.le_of_lt_succ (List.mem_range.mp hm)
              have hadd1 := ideal_dim_add_fdim (ch m)
              have hadd2 := ideal_dim_add_fdim I
              have hdEq := hdimEq m hmLe
              exact And.intro (hthinAll m hmLe) (by omega)
          have hcard := remark3_3_thin_fdim_card g n0 Ls hLsNd hLsThin
          have hlenLs : Ls.length = ell + 1 := by simp [Ls]
          rw [hlenLs] at hcard
          have hLstep : thinL g n0 d I.fdim = thinL g n0 d f + thinProd g n0 d I.fdim := by
            rw [hfEq, thinL_succ]
          refine And.intro ?_ (by omega)
          have ht := hthinAll ell (Nat.le_refl ell)
          rwa [hchell] at ht
        | inr hex =>
          match hex with
          | Exists.intro L (And.intro hLell (And.intro hPL habove)) =>
            have hLdim : I.dim < (ch L).dim := of_decide_eq_true hPL
            have hdimAbove : forall m, L < m -> m <= ell -> (ch m).dim = I.dim := by
              intro m hLm hm
              by_cases hEq : m = ell
              . rw [hEq, hchell]
              . have hfFalse := habove m hLm (by omega)
                have hleD : (ch m).dim <= I.dim :=
                  Classical.byContradiction fun hgt => by
                    have ht : decide (I.dim < (ch m).dim) = true :=
                      decide_eq_true (Nat.lt_of_not_le hgt)
                    rw [ht] at hfFalse
                    cases hfFalse
                have hgeD := hge m hm
                omega
            have hthinAbove : forall m, L < m -> m <= ell -> IsThin g n0 (ch m) := by
              intro m hLm hm
              exact claim3_5_thin_of_dim_ih hg n0 hctrl hihDim
                (Nat.le_of_lt (Nat.lt_of_le_of_lt hm hell)) (hchProp m hm).1 (hdimAbove m hLm hm)
            let Ls : List (Ideal d) := (List.range (ell - L)).map (fun j => ch (L + 1 + j))
            have hLsNd : Ls.Nodup := by
              refine nodup_map_inj List.nodup_range ?_
              intro x y hx hy hEq
              have hxLt := List.mem_range.mp hx
              have hyLt := List.mem_range.mp hy
              exact Classical.byContradiction fun hne => by
                cases Nat.lt_or_gt_of_ne hne with
                | inl hxy =>
                  exact properAt_ne_of_lt (Nat.lt_of_le_of_lt (by omega) hell)
                    (Nat.lt_of_le_of_lt (by omega) hell) (by omega)
                    (hchProp (L + 1 + x) (by omega)) (hchProp (L + 1 + y) (by omega)) hEq
                | inr hyx =>
                  exact properAt_ne_of_lt (Nat.lt_of_le_of_lt (by omega) hell)
                    (Nat.lt_of_le_of_lt (by omega) hell) (by omega)
                    (hchProp (L + 1 + y) (by omega)) (hchProp (L + 1 + x) (by omega)) hEq.symm
            have hLsThin : forall J, Membership.mem Ls J -> IsThin g n0 J /\ J.fdim = I.fdim := by
              intro J hJ
              match List.mem_map.mp hJ with
              | Exists.intro j (And.intro hj hEq) =>
                subst hEq
                have hjLt := List.mem_range.mp hj
                have hadd1 := ideal_dim_add_fdim (ch (L + 1 + j))
                have hadd2 := ideal_dim_add_fdim I
                have hdEq := hdimAbove (L + 1 + j) (by omega) (by omega)
                exact And.intro (hthinAbove (L + 1 + j) (by omega) (by omega)) (by omega)
            have hcard := remark3_3_thin_fdim_card g n0 Ls hLsNd hLsThin
            have hlenLs : Ls.length = ell - L := by simp [Ls]
            rw [hlenLs] at hcard
            have hihL := hihDim L (Nat.lt_trans hLell hell) (ch L)
              (hchProp L (Nat.le_of_lt hLell)) hLdim
            have hLfdimLe : (ch L).fdim <= f := by
              have hadd1 := ideal_dim_add_fdim (ch L)
              have hadd2 := ideal_dim_add_fdim I
              omega
            have hLbound : L <= thinL g n0 d f :=
              Nat.le_trans hihL.2 (thinL_mono g n0 d hLfdimLe)
            have hLstep : thinL g n0 d I.fdim = thinL g n0 d f + thinProd g n0 d I.fdim := by
              rw [hfEq, thinL_succ]
            refine And.intro ?_ (by omega)
            have ht := hthinAbove ell hLell (Nat.le_refl ell)
            rwa [hchell] at ht

/-- Theorem 3.6: every `(g, n0)`-controlled strongly monotone descending chain over `N^d`
has length at most `L_d + 1`. -/
theorem theorem3_6_length_bound {d : Nat} {g : Nat -> Nat} (hg : IsControl g) (n0 : Nat)
    {C : DescendingChain d} (hctrl : IsControlled g n0 C) (hmono : IsStronglyMonotone C) :
    C.len <= thinL g n0 d d + 1 := by
  cases hlen : C.len with
  | zero => exact Nat.zero_le _
  | succ m =>
    have hmLt : m < C.len := by rw [hlen]; exact Nat.lt_succ_self m
    match exists_properAt C m hmLt with
    | Exists.intro I hI =>
      have hres := lemma3_4_thinness hg n0 hctrl hmono hmLt hI
      have hfLe : I.fdim <= d := by
        have hadd := ideal_dim_add_fdim I
        omega
      have hle := Nat.le_trans hres.2 (thinL_mono g n0 d hfLe)
      omega

/-- Corollary 3.7: every order ideal appearing in any layer of a `(g, n0)`-controlled
strongly monotone descending chain over `N^d` is thin. -/
theorem corollary3_7_all_ideals_thin {d : Nat} {g : Nat -> Nat} (hg : IsControl g) (n0 : Nat)
    {C : DescendingChain d} (hctrl : IsControlled g n0 C) (hmono : IsStronglyMonotone C)
    {k : Nat} (hk : k <= C.len) {I : Ideal d} (hmem : Membership.mem (C.layer k hk) I) :
    IsThin g n0 I :=
  claim3_5_thin_of_dim_ih hg n0 hctrl
    (fun _ hm _ hprop _ => lemma3_4_thinness hg n0 hctrl hmono hm hprop) hk hmem rfl

/-! ## Section 3: Nearly Thin Filters, Proposition 3.8, and Repaired Example 3.9 -/

/-- A vector `v : Vec d` is nearly thin if its coordinates can be ordered in a duplicate-free list
`cs` of length `d` satisfying `v (cs[k]) <= N_{k+1} + 1` for every `0 <= k < d`. -/
def IsNearlyThin (g : Nat -> Nat) (n0 : Nat) {d : Nat} (v : Vec d) : Prop :=
  exists cs : List (Fin d),
    cs.Nodup /\ cs.length = d /\
    forall (k : Nat) (hk : k < cs.length), v (cs[k]) <= thinN g n0 d (k + 1) + 1

/-- Permutation formulation of near thinness: a bijection `sigma : Fin d -> {1, ..., d}`
such that `v i <= N_{sigma i} + 1` for every `i : Fin d`. -/
def IsNearlyThinPerm (g : Nat -> Nat) (n0 : Nat) {d : Nat} (v : Vec d) : Prop :=
  exists sigma : Fin d -> Nat,
    (forall i : Fin d, 1 <= sigma i /\ sigma i <= d) /\
    (forall i j : Fin d, sigma i = sigma j -> i = j) /\
    (forall i : Fin d, v i <= thinN g n0 d (sigma i) + 1)

/-- Equivalence between the ordered-list and permutation definitions of near thinness. -/
theorem isNearlyThin_iff_perm (g : Nat -> Nat) (n0 : Nat) {d : Nat} (v : Vec d) :
    IsNearlyThin g n0 v <-> IsNearlyThinPerm g n0 v := by
  constructor
  . intro hnt
    match hnt with
    | Exists.intro cs (And.intro hnd (And.intro hlen hval)) =>
      have hmemAll : forall c : Fin d, Membership.mem cs c := by
        intro c
        exact nodup_subset_eq_length_mem hnd (fun x _ => mem_finRange x)
          (by rw [hlen, List.length_finRange]) c (mem_finRange c)
      let sigma (i : Fin d) : Nat := cs.idxOf i + 1
      refine Exists.intro sigma (And.intro ?_ (And.intro ?_ ?_))
      . intro i
        have hidx : cs.idxOf i < cs.length := List.idxOf_lt_length_of_mem (hmemAll i)
        simp only [sigma]
        omega
      . intro i j hEq
        have hidxEq : cs.idxOf i = cs.idxOf j := by simp only [sigma] at hEq; omega
        have hlti : cs.idxOf i < cs.length := List.idxOf_lt_length_of_mem (hmemAll i)
        have hltj : cs.idxOf j < cs.length := List.idxOf_lt_length_of_mem (hmemAll j)
        have hiEq : cs[cs.idxOf i]'hlti = i := List.getElem_idxOf hlti
        have hjEq : cs[cs.idxOf j]'hltj = j := List.getElem_idxOf hltj
        rw [<- hiEq, <- hjEq]
        simp [hidxEq]
      . intro i
        have hlti : cs.idxOf i < cs.length := List.idxOf_lt_length_of_mem (hmemAll i)
        have hiEq : cs[cs.idxOf i]'hlti = i := List.getElem_idxOf hlti
        have hv := hval (cs.idxOf i) hlti
        rwa [hiEq] at hv
  . intro hperm
    match hperm with
    | Exists.intro sigma (And.intro hrange (And.intro hinj hval)) =>
      have himgNd : ((List.finRange d).map sigma).Nodup :=
        nodup_map_inj (nodup_finRange d) (fun x y _ _ => hinj x y)
      have himgSub : forall n, Membership.mem ((List.finRange d).map sigma) n ->
          Membership.mem ((List.range d).map (fun x => x + 1)) n := by
        intro n hn
        match List.mem_map.mp hn with
        | Exists.intro c (And.intro _ hEq) =>
          rw [<- hEq]
          have hr := hrange c
          exact List.mem_map.mpr (Exists.intro (sigma c - 1)
            (And.intro (List.mem_range.mpr (by omega)) (by omega)))
      have himgLen :
          ((List.finRange d).map sigma).length = ((List.range d).map (fun x => x + 1)).length := by
        simp
      have hsurj : forall k, k < d -> exists c : Fin d, sigma c = k + 1 := by
        intro k hk
        have hmem : Membership.mem ((List.range d).map (fun x => x + 1)) (k + 1) :=
          List.mem_map.mpr (Exists.intro k (And.intro (List.mem_range.mpr hk) rfl))
        have hin := nodup_subset_eq_length_mem himgNd himgSub himgLen (k + 1) hmem
        match List.mem_map.mp hin with
        | Exists.intro c (And.intro _ hEq) => exact Exists.intro c hEq
      cases d with
      | zero =>
        exact Exists.intro [] (And.intro List.nodup_nil (And.intro rfl (fun _ hk => by cases hk)))
      | succ d' =>
        let pick (k : Nat) : Fin (d' + 1) :=
          match (List.finRange (d' + 1)).find? (fun c => decide (sigma c = k + 1)) with
          | some c => c
          | none => Fin.mk 0 (Nat.zero_lt_succ d')
        have hpick : forall k, k < d' + 1 -> sigma (pick k) = k + 1 := by
          intro k hk
          match hsurj k hk with
          | Exists.intro c hsc =>
            have hsome : ((List.finRange (d' + 1)).find? (fun c => decide (sigma c = k + 1))).isSome = true :=
              List.find?_isSome.mpr (Exists.intro c (And.intro (mem_finRange c) (decide_eq_true hsc)))
            cases hf : (List.finRange (d' + 1)).find? (fun c => decide (sigma c = k + 1)) with
            | none => simp [hf] at hsome
            | some c0 =>
              have hpred := List.find?_some hf
              simp only [pick, hf]
              exact of_decide_eq_true hpred
        let cs : List (Fin (d' + 1)) := (List.range (d' + 1)).map pick
        have hcsLen : cs.length = d' + 1 := by simp [cs]
        have hcsNd : cs.Nodup := by
          refine nodup_map_inj List.nodup_range ?_
          intro x y hx hy hEq
          have h1 := hpick x (List.mem_range.mp hx)
          have h2 := hpick y (List.mem_range.mp hy)
          have hsig := congrArg sigma hEq
          rw [h1, h2] at hsig
          omega
        refine Exists.intro cs (And.intro hcsNd (And.intro hcsLen ?_))
        intro k hk
        have hk' : k < d' + 1 := by omega
        have hget : cs[k] = pick k := by simp [cs]
        rw [hget]
        have hv := hval (pick k)
        rwa [hpick k hk'] at hv

/-- Every nearly thin vector has norm bounded by `N_d + 1`. -/
theorem isNearlyThin_norm_le {g : Nat -> Nat} (hg : IsControl g) (n0 : Nat) {d : Nat}
    {v : Vec d} (hnt : IsNearlyThin g n0 v) : Vec.norm v <= thinN g n0 d d + 1 := by
  rw [Vec.norm_le_iff]
  match (isNearlyThin_iff_perm g n0 v).mp hnt with
  | Exists.intro sigma (And.intro hrange (And.intro _ hval)) =>
    intro i
    exact Nat.le_trans (hval i) (Nat.add_le_add_right (thinN_mono hg n0 d (hrange i).2) 1)

/-- Natural-number factorial `n!`. -/
def natFact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Falling factorial `d * (d - 1) * ... * (d - k + 1)`. -/
def fallingFact (d : Nat) : Nat -> Nat
  | 0 => 1
  | k + 1 => fallingFact d k * (d - k)

/-- Identity `fallingFact d k * (d - k)! = d!` for all `k <= d`. -/
theorem fallingFact_mul_natFact (d : Nat) :
    forall k : Nat, k <= d -> fallingFact d k * natFact (d - k) = natFact d := by
  intro k
  induction k with
  | zero => intro _; simp [fallingFact]
  | succ k ih =>
    intro hle
    have hsub : d - k = (d - (k + 1)) + 1 := by omega
    have hfact : natFact (d - k) = (d - k) * natFact (d - (k + 1)) := by
      conv => lhs; rw [hsub]
      simp only [natFact, <- hsub]
    calc
      fallingFact d (k + 1) * natFact (d - (k + 1))
          = fallingFact d k * ((d - k) * natFact (d - (k + 1))) := by
            simp only [fallingFact, Nat.mul_assoc]
      _ = fallingFact d k * natFact (d - k) := by rw [<- hfact]
      _ = natFact d := ih (Nat.le_of_succ_le hle)

/-- `fallingFact d d = d!`. -/
theorem fallingFact_self (d : Nat) : fallingFact d d = natFact d := by
  have h := fallingFact_mul_natFact d d (Nat.le_refl d)
  simp [natFact] at h
  exact h

/-- Product `prod_{1 <= j <= i} (N_j + 2)` of near-thin coordinate value cardinalities. -/
def nearlyThinValProd (g : Nat -> Nat) (n0 d : Nat) : Nat -> Nat
  | 0 => 1
  | i + 1 => nearlyThinValProd g n0 d i * (thinN g n0 d (i + 1) + 2)

/-- Product `prod_{1 <= j <= i} (d - j + 1) * (N_j + 2)` of near-thin code lengths. -/
def nearlyThinProd (g : Nat -> Nat) (n0 d : Nat) : Nat -> Nat
  | 0 => 1
  | i + 1 => nearlyThinProd g n0 d i * ((d - i) * (thinN g n0 d (i + 1) + 2))

/-- Factorization `nearlyThinProd g n0 d i = fallingFact d i * nearlyThinValProd g n0 d i`. -/
theorem nearlyThinProd_eq_falling_mul_val (g : Nat -> Nat) (n0 d : Nat) :
    forall i : Nat, nearlyThinProd g n0 d i = fallingFact d i * nearlyThinValProd g n0 d i := by
  intro i
  induction i with
  | zero => simp [nearlyThinProd, fallingFact, nearlyThinValProd]
  | succ i ih =>
    simp only [nearlyThinProd, fallingFact, nearlyThinValProd, ih]
    have h1 :
        fallingFact d i * nearlyThinValProd g n0 d i * ((d - i) * (thinN g n0 d (i + 1) + 2)) =
        (fallingFact d i * (d - i)) * (nearlyThinValProd g n0 d i * (thinN g n0 d (i + 1) + 2)) := by
      simp only [Nat.mul_assoc]
      congr 1
      rw [Nat.mul_left_comm]
    exact h1

/-- Enumerate all ordered code lists `[(c_0, v_0), ..., (c_{i-1}, v_{i-1})]` with distinct
coordinates `c_k : Fin d` and `v_k <= N_{k+1} + 1`. -/
def nearlyThinCodes (g : Nat -> Nat) (n0 d : Nat) : Nat -> List (List (Prod (Fin d) Nat))
  | 0 => [[]]
  | i + 1 =>
    (nearlyThinCodes g n0 d i).flatMap fun code =>
      let used := code.map Prod.fst
      let avail := (List.finRange d).filter (fun c => !(used.contains c))
      avail.flatMap fun c =>
        (List.range (thinN g n0 d (i + 1) + 2)).map fun v =>
          code ++ [(c, v)]

private theorem mem_iff_contains_m2 {alpha : Type} [DecidableEq alpha] (l : List alpha) (x : alpha) :
    l.contains x = true <-> Membership.mem l x := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    . intro h
      cases h with
      | inl hEq => exact Or.inl hEq
      | inr hrest => exact Or.inr (ih.mp hrest)
    . intro h
      cases h with
      | inl hEq => exact Or.inl hEq
      | inr hrest => exact Or.inr (ih.mpr hrest)

private theorem length_filter_not_contains_m2 {d : Nat} (used : List (Fin d)) (hnd : used.Nodup) :
    ((List.finRange d).filter (fun c => !(used.contains c))).length = d - used.length := by
  have hcount : (List.finRange d).countP (fun c => used.contains c) = used.length := by
    have h1 : ((List.finRange d).filter (fun c => used.contains c)).Nodup :=
      (nodup_finRange d).filter _
    have hle1 : ((List.finRange d).filter (fun c => used.contains c)).length <= used.length :=
      nodup_subset_length_le h1 (fun c hc => (mem_iff_contains_m2 used c).mp (List.mem_filter.mp hc).2)
    have hle2 : used.length <= ((List.finRange d).filter (fun c => used.contains c)).length :=
      nodup_subset_length_le hnd
        (fun c hc => List.mem_filter.mpr (And.intro (mem_finRange c) ((mem_iff_contains_m2 used c).mpr hc)))
    rw [<- length_filter_eq_countP_m2]
    exact Nat.le_antisymm hle1 hle2
  have hadd : (List.finRange d).countP (fun c => used.contains c) +
      (List.finRange d).countP (fun c => !(used.contains c)) = (List.finRange d).length := by
    have hgen : forall (l : List (Fin d)) (p : Fin d -> Bool),
        l.countP p + l.countP (fun x => !(p x)) = l.length := by
      intro l p
      induction l with
      | nil => simp
      | cons a as ih => cases hpa : p a <;> simp [hpa] <;> omega
    exact hgen (List.finRange d) (fun c => used.contains c)
  rw [List.length_finRange, hcount] at hadd
  rw [length_filter_eq_countP_m2]
  omega

private theorem length_flatMap_const_m2 {alpha beta : Type} (l : List alpha) (f : alpha -> List beta)
    (k : Nat) (h : forall x, Membership.mem l x -> (f x).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx)), Nat.succ_mul]
    omega

private theorem nearlyThinCodes_spec (g : Nat -> Nat) (n0 d : Nat) :
    forall i code, Membership.mem (nearlyThinCodes g n0 d i) code ->
      code.length = i /\ (code.map Prod.fst).Nodup := by
  intro i
  induction i with
  | zero =>
    intro code hcode
    simp only [nearlyThinCodes, List.mem_singleton] at hcode
    subst hcode
    simp
  | succ i ih =>
    intro code hcode
    match List.mem_flatMap.mp hcode with
    | Exists.intro prev (And.intro hprev h1) =>
      match List.mem_flatMap.mp h1 with
      | Exists.intro c (And.intro hc h2) =>
        match List.mem_map.mp h2 with
        | Exists.intro v (And.intro _ hEq) =>
          subst hEq
          have hspec := ih prev hprev
          have hcNotB : (!((prev.map Prod.fst).contains c)) = true := (List.mem_filter.mp hc).2
          have hcNot : Not (Membership.mem (prev.map Prod.fst) c) := fun hm => by
            have ht := (mem_iff_contains_m2 _ _).mpr hm
            rw [ht] at hcNotB
            cases hcNotB
          refine And.intro (by simp [hspec.1]) ?_
          rw [List.map_append, List.map_singleton, List.nodup_append]
          refine And.intro hspec.2
            (And.intro (List.nodup_cons.mpr (And.intro (by simp) List.nodup_nil)) ?_)
          intro x hx y hy hxy
          simp only [List.mem_singleton] at hy
          subst hy; subst hxy
          exact hcNot hx

/-- Exact length of `nearlyThinCodes g n0 d i`: equals `nearlyThinProd g n0 d i`. -/
theorem length_nearlyThinCodes (g : Nat -> Nat) (n0 d i : Nat) :
    (nearlyThinCodes g n0 d i).length = nearlyThinProd g n0 d i := by
  induction i with
  | zero => simp [nearlyThinCodes, nearlyThinProd]
  | succ i ih =>
    simp only [nearlyThinCodes, nearlyThinProd]
    rw [length_flatMap_const_m2 (nearlyThinCodes g n0 d i) _ ((d - i) * (thinN g n0 d (i + 1) + 2))]
    . rw [ih]
    . intro code hcode
      have hspec := nearlyThinCodes_spec g n0 d i code hcode
      have havail :
          ((List.finRange d).filter (fun c => !((code.map Prod.fst).contains c))).length = d - i := by
        rw [length_filter_not_contains_m2 _ hspec.2, List.length_map, hspec.1]
      rw [length_flatMap_const_m2 _ _ (thinN g n0 d (i + 1) + 2)]
      . rw [havail]
      . intro _ _; simp

/-- Decode a coordinate-value list `code` into a finite vector `Vec d` (`0` on unlisted coords). -/
def decodeNearlyThinCode {d : Nat} (code : List (Prod (Fin d) Nat)) : Vec d :=
  fun i =>
    match code.find? (fun p => decide (p.1 = i)) with
    | some p => p.2
    | none => 0

private theorem exists_snoc_m2 {alpha : Type} {l : List alpha} {n : Nat}
    (hlen : l.length = n + 1) :
    exists pref : List alpha, exists last : alpha, l = pref ++ [last] /\ pref.length = n := by
  induction l generalizing n with
  | nil => simp at hlen
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      have hn : n = 0 := by omega
      subst hn
      exact Exists.intro [] (Exists.intro a (And.intro rfl rfl))
    | cons b bs =>
      simp only [List.length_cons] at hlen
      cases n with
      | zero => omega
      | succ m =>
        match ih (by simp only [List.length_cons] at hlen |-; omega : (b :: bs).length = m + 1) with
        | Exists.intro pref (Exists.intro last (And.intro hEq hplen)) =>
          exact Exists.intro (a :: pref) (Exists.intro last (And.intro (by simp [hEq]) (by simp [hplen])))

private theorem mem_nearlyThinCodes_of_spec (g : Nat -> Nat) (n0 d : Nat) :
    forall i (code : List (Prod (Fin d) Nat)),
      code.length = i ->
      (code.map Prod.fst).Nodup ->
      (forall (k : Nat) (hk : k < code.length), (code[k]).2 <= thinN g n0 d (k + 1) + 1) ->
      Membership.mem (nearlyThinCodes g n0 d i) code := by
  intro i
  induction i with
  | zero =>
    intro code hlen _ _
    cases code with
    | nil => simp [nearlyThinCodes]
    | cons _ _ => simp at hlen
  | succ i ih =>
    intro code hlen hnd hval
    match exists_snoc_m2 hlen with
    | Exists.intro pref (Exists.intro last (And.intro hcodeEq hprefLen)) =>
      have hndApp : (pref.map Prod.fst ++ [last.1]).Nodup := by
        have h := hnd
        rw [hcodeEq, List.map_append, List.map_singleton] at h
        exact h
      have hndParts := List.nodup_append.mp hndApp
      have hlastNot : Not (Membership.mem (pref.map Prod.fst) last.1) :=
        fun hm => hndParts.2.2 last.1 hm last.1 List.mem_cons_self rfl
      have hprefVal : forall (k : Nat) (hk : k < pref.length),
          (pref[k]).2 <= thinN g n0 d (k + 1) + 1 := by
        intro k hk
        have hk' : k < code.length := by omega
        have hget : pref[k] = code[k] := by
          have h1 : code[k]'hk' = (pref ++ [last])[k]'(by rw [<- hcodeEq]; exact hk') := by
            simp [hcodeEq]
          rw [List.getElem_append_left hk] at h1
          exact h1.symm
        rw [hget]
        exact hval k hk'
      have hprefIn := ih pref hprefLen hndParts.1 hprefVal
      have hlastVal : last.2 <= thinN g n0 d (i + 1) + 1 := by
        have hiLt : i < code.length := by omega
        have hget : code[i]'hiLt = last := by
          have h1 : code[i]'hiLt = (pref ++ [last])[i]'(by rw [<- hcodeEq]; exact hiLt) := by
            simp [hcodeEq]
          rw [List.getElem_append_right (by omega)] at h1
          simp only [hprefLen, Nat.sub_self, List.getElem_singleton] at h1
          exact h1
        have hv := hval i hiLt
        rwa [hget] at hv
      rw [hcodeEq]
      simp only [nearlyThinCodes]
      refine List.mem_flatMap.mpr (Exists.intro pref (And.intro hprefIn ?_))
      have hnotCont : (!((pref.map Prod.fst).contains last.1)) = true := by
        cases hc : (pref.map Prod.fst).contains last.1 with
        | false => rfl
        | true => exact False.elim (hlastNot ((mem_iff_contains_m2 _ _).mp hc))
      refine List.mem_flatMap.mpr (Exists.intro last.1
        (And.intro (List.mem_filter.mpr (And.intro (mem_finRange last.1) hnotCont)) ?_))
      exact List.mem_map.mpr (Exists.intro last.2 (And.intro (List.mem_range.mpr (by omega)) rfl))

/-- Explicit duplicate-free finite list of all nearly thin vectors in `N^d`. -/
def allNearlyThin (g : Nat -> Nat) (n0 d : Nat) : List (Vec d) :=
  dedupList ((nearlyThinCodes g n0 d d).map decodeNearlyThinCode)

/-- `allNearlyThin g n0 d` is duplicate-free. -/
theorem nodup_allNearlyThin (g : Nat -> Nat) (n0 d : Nat) :
    (allNearlyThin g n0 d).Nodup :=
  nodup_dedupList _

/-- Every nearly thin vector in `N^d` appears in `allNearlyThin g n0 d`. -/
theorem mem_allNearlyThin_of_isNearlyThin (g : Nat -> Nat) (n0 : Nat) {d : Nat}
    {v : Vec d} (hnt : IsNearlyThin g n0 v) :
    Membership.mem (allNearlyThin g n0 d) v := by
  unfold allNearlyThin
  rw [mem_dedupList]
  match hnt with
  | Exists.intro cs (And.intro hnd (And.intro hlen hval)) =>
    let code := cs.map (fun c => (c, v c))
    have hcodeIn : Membership.mem (nearlyThinCodes g n0 d d) code := by
      refine mem_nearlyThinCodes_of_spec g n0 d d code (by simp [code, hlen]) ?_ ?_
      . have hmap : code.map Prod.fst = cs := by simp [code, List.map_map, Function.comp_def]
        rw [hmap]
        exact hnd
      . intro k hk
        have hk' : k < cs.length := by simpa [code] using hk
        have hget : (code[k]).2 = v (cs[k]'hk') := by simp [code]
        rw [hget]
        exact hval k hk'
    have hdec : decodeNearlyThinCode code = v := by
      have hmemAll : forall c : Fin d, Membership.mem cs c :=
        fun c => nodup_subset_eq_length_mem hnd (fun x _ => mem_finRange x)
          (by rw [hlen, List.length_finRange]) c (mem_finRange c)
      funext i
      unfold decodeNearlyThinCode
      cases hf : code.find? (fun p => decide (p.1 = i)) with
      | some p =>
        have hpmem := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        have hpeq : p.1 = i := of_decide_eq_true hpred
        match List.mem_map.mp hpmem with
        | Exists.intro c (And.intro _ hEq) =>
          rw [<- hEq] at hpeq |-
          simp only at hpeq
          subst hpeq
          rfl
      | none =>
        exfalso
        have hpmem : Membership.mem code (i, v i) := List.mem_map_of_mem (hmemAll i)
        have hfalse := List.find?_eq_none.mp hf (i, v i) hpmem
        simp at hfalse
    exact List.mem_map.mpr (Exists.intro code (And.intro hcodeIn hdec))

/-- Cardinality bound `|Fil^{thin+1}(N^d)| <= d! * prod_{1 <= i <= d} (N_i + 2)`. -/
theorem allNearlyThin_length_le (g : Nat -> Nat) (n0 d : Nat) :
    (allNearlyThin g n0 d).length <= natFact d * nearlyThinValProd g n0 d d := by
  unfold allNearlyThin
  have h1 := length_dedupList_le ((nearlyThinCodes g n0 d d).map decodeNearlyThinCode)
  rw [List.length_map, length_nearlyThinCodes, nearlyThinProd_eq_falling_mul_val,
      fallingFact_self] at h1
  exact h1

/-- Any duplicate-free list of nearly thin vectors has length at most `d! * prod (N_i + 2)`. -/
theorem nodup_nearlyThin_length_le (g : Nat -> Nat) (n0 : Nat) {d : Nat}
    (B : List (Vec d)) (hnd : B.Nodup) (hnt : forall v, Membership.mem B v -> IsNearlyThin g n0 v) :
    B.length <= natFact d * nearlyThinValProd g n0 d d :=
  Nat.le_trans (nodup_subset_length_le hnd (fun v hv => mem_allNearlyThin_of_isNearlyThin g n0 (hnt v hv)))
    (allNearlyThin_length_le g n0 d)

/-- The vector `v_{choice} = sup_j ((I_j(choice j) + 1) * e_{choice j})` from Equation (10)-(12). -/
def choiceVec {d : Nat} (D : List (Ideal d)) (choice : Fin D.length -> Fin d) : Vec d :=
  fun c =>
    listMax
      (((List.finRange D.length).filter (fun j => decide (choice j = c))).map
        (fun j => (D[j] c).val + 1))

private theorem choiceVec_not_mem {d : Nat} (D : List (Ideal d))
    (choice : Fin D.length -> Fin d)
    (hvalid : forall j : Fin D.length, (D[j]).isFin (choice j) = true) :
    Not (DCSet.denote D (choiceVec D choice)) := by
  intro hv
  match hv with
  | Exists.intro I (And.intro hI hvI) =>
    match List.getElem_of_mem hI with
    | Exists.intro idx (Exists.intro hidx hEq) =>
      let j : Fin D.length := Fin.mk idx hidx
      let c : Fin d := choice j
      have hjIn : Membership.mem
          ((List.finRange D.length).filter (fun j' => decide (choice j' = c))) j :=
        List.mem_filter.mpr (And.intro (mem_finRange j) (decide_eq_true rfl))
      have hle : (D[j] c).val + 1 <= choiceVec D choice c :=
        le_listMax (List.mem_map_of_mem hjIn)
      have hnotMem : Not (Ideal.mem (choiceVec D choice) D[j]) :=
        (ideal_not_mem_iff D[j] (choiceVec D choice)).mpr
          (Exists.intro c (And.intro (hvalid j) hle))
      have hDj : D[j] = I := hEq
      rw [hDj] at hnotMem
      exact hnotMem hvI

private def insertBy {d : Nat} (v : Vec d) (x : Fin d) : List (Fin d) -> List (Fin d)
  | [] => [x]
  | y :: ys => if v x <= v y then x :: y :: ys else y :: insertBy v x ys

private def sortBy {d : Nat} (v : Vec d) : List (Fin d) -> List (Fin d)
  | [] => []
  | x :: xs => insertBy v x (sortBy v xs)

private theorem mem_insertBy {d : Nat} (v : Vec d) (x : Fin d) (ys : List (Fin d)) (z : Fin d) :
    Membership.mem (insertBy v x ys) z <-> z = x \/ Membership.mem ys z := by
  induction ys with
  | nil => simp [insertBy]
  | cons y ys ih =>
    simp only [insertBy]
    by_cases h : v x <= v y
    . simp only [h, ite_true, List.mem_cons]
    . simp only [h, ite_false, List.mem_cons, ih]
      constructor
      . intro h1
        cases h1 with
        | inl hEq => exact Or.inr (Or.inl hEq)
        | inr h2 =>
          cases h2 with
          | inl hEq => exact Or.inl hEq
          | inr hm => exact Or.inr (Or.inr hm)
      . intro h1
        cases h1 with
        | inl hEq => exact Or.inr (Or.inl hEq)
        | inr h2 =>
          cases h2 with
          | inl hEq => exact Or.inl hEq
          | inr hm => exact Or.inr (Or.inr hm)

private theorem length_insertBy {d : Nat} (v : Vec d) (x : Fin d) (ys : List (Fin d)) :
    (insertBy v x ys).length = ys.length + 1 := by
  induction ys with
  | nil => simp [insertBy]
  | cons y ys ih =>
    simp only [insertBy]
    by_cases h : v x <= v y
    . simp [h]
    . simp [h, ih]

private theorem nodup_insertBy {d : Nat} (v : Vec d) (x : Fin d) {ys : List (Fin d)}
    (hnot : Not (Membership.mem ys x)) (hnd : ys.Nodup) : (insertBy v x ys).Nodup := by
  induction ys with
  | nil => simp [insertBy]
  | cons y ys ih =>
    simp only [insertBy]
    have hndC := List.nodup_cons.mp hnd
    have hnotX : Not (x = y) /\ Not (Membership.mem ys x) :=
      And.intro (fun hEq => hnot (by rw [hEq]; exact List.mem_cons_self))
        (fun hm => hnot (List.mem_cons_of_mem y hm))
    by_cases h : v x <= v y
    . simp only [h, ite_true]
      exact List.nodup_cons.mpr (And.intro hnot hnd)
    . simp only [h, ite_false]
      refine List.nodup_cons.mpr (And.intro ?_ (ih hnotX.2 hndC.2))
      intro hm
      cases (mem_insertBy v x ys y).mp hm with
      | inl hEq => exact hnotX.1 hEq.symm
      | inr hy => exact hndC.1 hy

private theorem pairwise_insertBy {d : Nat} (v : Vec d) (x : Fin d) {ys : List (Fin d)}
    (hp : ys.Pairwise (fun a b => v a <= v b)) :
    (insertBy v x ys).Pairwise (fun a b => v a <= v b) := by
  induction ys with
  | nil => simp [insertBy]
  | cons y ys ih =>
    simp only [insertBy]
    have hpC := List.pairwise_cons.mp hp
    by_cases h : v x <= v y
    . simp only [h, ite_true]
      refine List.pairwise_cons.mpr (And.intro ?_ hp)
      intro z hz
      cases List.mem_cons.mp hz with
      | inl hEq => rw [hEq]; exact h
      | inr hm => exact Nat.le_trans h (hpC.1 z hm)
    . simp only [h, ite_false]
      refine List.pairwise_cons.mpr (And.intro ?_ (ih hpC.2))
      intro z hz
      cases (mem_insertBy v x ys z).mp hz with
      | inl hEq => rw [hEq]; omega
      | inr hm => exact hpC.1 z hm

private theorem mem_sortBy {d : Nat} (v : Vec d) (l : List (Fin d)) (z : Fin d) :
    Membership.mem (sortBy v l) z <-> Membership.mem l z := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih =>
    simp only [sortBy, mem_insertBy, ih, List.mem_cons]

private theorem length_sortBy {d : Nat} (v : Vec d) (l : List (Fin d)) :
    (sortBy v l).length = l.length := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih => simp [sortBy, length_insertBy, ih]

private theorem nodup_sortBy {d : Nat} (v : Vec d) {l : List (Fin d)} (hnd : l.Nodup) :
    (sortBy v l).Nodup := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih =>
    have hndC := List.nodup_cons.mp hnd
    have hnot : Not (Membership.mem (sortBy v xs) x) :=
      fun hm => hndC.1 ((mem_sortBy v xs x).mp hm)
    exact nodup_insertBy v x hnot (ih hndC.2)

private theorem pairwise_sortBy {d : Nat} (v : Vec d) (l : List (Fin d)) :
    (sortBy v l).Pairwise (fun a b => v a <= v b) := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih => exact pairwise_insertBy v x ih

private theorem nodup_take_m2 {alpha : Type} :
    forall (n : Nat) (l : List alpha), l.Nodup -> (l.take n).Nodup := by
  intro n
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro l hnd
    cases l with
    | nil => simp
    | cons a as =>
      have hndC := List.nodup_cons.mp hnd
      simp only [List.take_succ_cons]
      refine List.nodup_cons.mpr (And.intro ?_ (ih as hndC.2))
      intro hm
      exact hndC.1 (List.mem_of_mem_take hm)

private theorem nodup_getElem_inj {alpha : Type} {l : List alpha} (hnd : l.Nodup) :
    forall {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] -> i = j := by
  induction l with
  | nil => intro i _ hi; cases hi
  | cons a as ih =>
    have hndC := List.nodup_cons.mp hnd
    intro i j hi hj hEq
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
        have hmem : Membership.mem as a := by
          rw [hEq]
          exact List.getElem_mem (by simp at hj; omega)
        exact hndC.1 hmem
    | succ i' =>
      cases j with
      | zero =>
        exfalso
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
        have hmem : Membership.mem as a := by
          rw [<- hEq]
          exact List.getElem_mem (by simp at hi; omega)
        exact hndC.1 hmem
      | succ j' =>
        simp only [List.getElem_cons_succ] at hEq
        have hEq' := ih hndC.2 (by simp at hi; omega) (by simp at hj; omega) hEq
        omega

/-- Proposition 3.8: if every ideal in `D` is thin, then every minimal element of `N^d \ D`
is nearly thin. -/
theorem proposition3_8_nearly_thin_filter {d : Nat} {g : Nat -> Nat} (hg : IsControl g) (n0 : Nat)
    {D : List (Ideal d)} (hthin : forall I, Membership.mem D I -> IsThin g n0 I)
    {v : Vec d} (hmin : IsMinimal (fun u => Not (DCSet.denote D u)) v) :
    IsNearlyThin g n0 v := by
  let cs : List (Fin d) := sortBy v (List.finRange d)
  have hcsNd : cs.Nodup := nodup_sortBy v (nodup_finRange d)
  have hcsLen : cs.length = d := by rw [length_sortBy, List.length_finRange]
  have hcsMem : forall c : Fin d, Membership.mem cs c :=
    fun c => (mem_sortBy v (List.finRange d) c).mpr (mem_finRange c)
  have hcsSorted : forall (a b : Nat) (ha : a < cs.length) (hb : b < cs.length),
      a <= b -> v (cs[a]) <= v (cs[b]) := by
    have hpw := List.pairwise_iff_getElem.mp (pairwise_sortBy v (List.finRange d))
    intro a b ha hb hab
    cases Nat.eq_or_lt_of_le hab with
    | inl hEq => subst hEq; exact Nat.le_refl _
    | inr hlt => exact hpw a b ha hb hlt
  exact Classical.byContradiction fun hnotNT => by
    have hexBad : exists k0 : Nat, exists hk0 : k0 < cs.length,
        thinN g n0 d (k0 + 1) + 1 < v (cs[k0]'hk0) :=
      Classical.byContradiction fun hno =>
        hnotNT (Exists.intro cs (And.intro hcsNd (And.intro hcsLen (fun k hk =>
          Classical.byContradiction fun hgt =>
            hno (Exists.intro k (Exists.intro hk (Nat.lt_of_not_le hgt)))))))
    match hexBad with
    | Exists.intro k0 (Exists.intro hk0 hbad) =>
      have hexChoice : forall j : Fin D.length,
          exists c : Fin d, (D[j]).isFin c = true /\ (D[j] c).val + 1 <= v c := by
        intro j
        have hnotMem : Not (Ideal.mem v D[j]) := fun hm =>
          hmin.1 (Exists.intro D[j] (And.intro (List.getElem_mem j.isLt) hm))
        exact (ideal_not_mem_iff D[j] v).mp hnotMem
      let choice : Fin D.length -> Fin d := fun j => Classical.choose (hexChoice j)
      have hchoiceSpec : forall j : Fin D.length,
          (D[j]).isFin (choice j) = true /\ (D[j] (choice j)).val + 1 <= v (choice j) :=
        fun j => Classical.choose_spec (hexChoice j)
      have hchoiceLe : Vec.le (choiceVec D choice) v := by
        intro c
        unfold choiceVec
        rw [listMax_le_iff]
        intro x hx
        match List.mem_map.mp hx with
        | Exists.intro j (And.intro hj hEq) =>
          rw [<- hEq]
          have hcj : choice j = c := of_decide_eq_true (List.mem_filter.mp hj).2
          have hsp := (hchoiceSpec j).2
          rwa [hcj] at hsp
      have hchoiceEq : choiceVec D choice = v :=
        hmin.2 (choiceVec D choice) (choiceVec_not_mem D choice (fun j => (hchoiceSpec j).1)) hchoiceLe
      let c0 : Fin d := cs[k0]'hk0
      have hbadC0 : thinN g n0 d (k0 + 1) + 1 < v c0 := hbad
      have hidxC0 : cs.idxOf c0 = k0 := by
        have hlt := List.idxOf_lt_length_of_mem (hcsMem c0)
        have hget : cs[cs.idxOf c0]'hlt = cs[k0]'hk0 := List.getElem_idxOf hlt
        exact nodup_getElem_inj hcsNd hlt hk0 hget
      let inVk (j : Fin D.length) : Prop :=
        choice j = c0 /\ thinN g n0 d (k0 + 1) < (D[j] c0).val
      have hexRepl : forall j : Fin D.length, inVk j ->
          exists c' : Fin d,
            (D[j]).isFin c' = true /\
            (D[j] c').val <= thinN g n0 d (k0 + 1) /\
            k0 < cs.idxOf c' := by
        intro j hVk
        have hthinJ : IsThinList g n0 D[j] :=
          (isThin_iff_isThinList g n0 D[j]).mp (hthin D[j] (List.getElem_mem j.isLt))
        match hthinJ with
        | Exists.intro tau (And.intro htauNd (And.intro _ (And.intro htauMem htauVal))) =>
          have hc0Fin : (D[j]).isFin c0 = true := by
            have h := (hchoiceSpec j).1
            rwa [hVk.1] at h
          have hc0InTau : Membership.mem tau c0 := (htauMem c0).mpr hc0Fin
          have hposLt : tau.idxOf c0 < tau.length := List.idxOf_lt_length_of_mem hc0InTau
          have hposVal : (D[j] c0).val <= thinN g n0 d (tau.idxOf c0 + 1) := by
            have hv := htauVal (tau.idxOf c0) hposLt
            rwa [List.getElem_idxOf hposLt] at hv
          have hk0LtPos : k0 < tau.idxOf c0 :=
            Classical.byContradiction fun hle => by
              have hmonoN := thinN_mono hg n0 d (by omega : tau.idxOf c0 + 1 <= k0 + 1)
              have hgt := hVk.2
              omega
          have htakeLen : (tau.take (k0 + 1)).length = k0 + 1 := by
            rw [List.length_take]
            omega
          have hcsTakeLen : (cs.take k0).length = k0 := by
            rw [List.length_take]
            omega
          have hexNotIn : exists c' : Fin d,
              Membership.mem (tau.take (k0 + 1)) c' /\ Not (Membership.mem (cs.take k0) c') :=
            Classical.byContradiction fun hno => by
              have hsub : forall x, Membership.mem (tau.take (k0 + 1)) x ->
                  Membership.mem (cs.take k0) x := fun x hx =>
                Classical.byContradiction fun hnot => hno (Exists.intro x (And.intro hx hnot))
              have hleLen := nodup_subset_length_le (nodup_take_m2 (k0 + 1) tau htauNd) hsub
              rw [htakeLen, hcsTakeLen] at hleLen
              omega
          match hexNotIn with
          | Exists.intro c' (And.intro hc'Take hc'NotCs) =>
            match (List.mem_take_iff_getElem).mp hc'Take with
            | Exists.intro p (Exists.intro hp hEqc') =>
              have hpLt : p < tau.length := by omega
              have hvalC' : (D[j] c').val <= thinN g n0 d (k0 + 1) := by
                have h1 := htauVal p hpLt
                rw [hEqc'] at h1
                exact Nat.le_trans h1 (thinN_mono hg n0 d (by omega : p + 1 <= k0 + 1))
              have hfinC' : (D[j]).isFin c' = true :=
                (htauMem c').mp (List.mem_of_mem_take hc'Take)
              have hidxGt : k0 < cs.idxOf c' := by
                have hltIdx : cs.idxOf c' < cs.length := List.idxOf_lt_length_of_mem (hcsMem c')
                have hnotLt : Not (cs.idxOf c' < k0) := fun hlt => by
                  have hmemTake : Membership.mem (cs.take k0) c' :=
                    List.mem_take_iff_getElem.mpr
                      (Exists.intro (cs.idxOf c') (Exists.intro (by omega) (List.getElem_idxOf hltIdx)))
                  exact hc'NotCs hmemTake
                have hnotEq : Not (cs.idxOf c' = k0) := fun hEqIdx => by
                  have hEq0 : c' = c0 := by
                    have h1 : cs[cs.idxOf c']'hltIdx = c' := List.getElem_idxOf hltIdx
                    rw [<- h1]
                    simp [hEqIdx, c0]
                  rw [hEq0] at hvalC'
                  have hgt := hVk.2
                  omega
                omega
              exact Exists.intro c' (And.intro hfinC' (And.intro hvalC' hidxGt))
      let choice' : Fin D.length -> Fin d := fun j =>
        if h : inVk j then Classical.choose (hexRepl j h) else choice j
      have hvalid' : forall j : Fin D.length, (D[j]).isFin (choice' j) = true := by
        intro j
        by_cases h : inVk j
        . have hdef : choice' j = Classical.choose (hexRepl j h) := by simp [choice', h]
          rw [hdef]
          exact (Classical.choose_spec (hexRepl j h)).1
        . have hdef : choice' j = choice j := by simp [choice', h]
          rw [hdef]
          exact (hchoiceSpec j).1
      let w' : Vec d := choiceVec D choice'
      have hw'U : Not (DCSet.denote D w') := choiceVec_not_mem D choice' hvalid'
      have hw'Le : Vec.le w' v := by
        intro c
        unfold w' choiceVec
        rw [listMax_le_iff]
        intro x hx
        match List.mem_map.mp hx with
        | Exists.intro j (And.intro hj hEq) =>
          rw [<- hEq]
          have hcj' : choice' j = c := of_decide_eq_true (List.mem_filter.mp hj).2
          by_cases hVk : inVk j
          . have hsp := Classical.choose_spec (hexRepl j hVk)
            have hce : Classical.choose (hexRepl j hVk) = c := by
              have hdef : choice' j = Classical.choose (hexRepl j hVk) := by simp [choice', hVk]
              rw [<- hdef, hcj']
            rw [hce] at hsp
            have hltIdx : cs.idxOf c < cs.length := List.idxOf_lt_length_of_mem (hcsMem c)
            have hvLe : v c0 <= v c := by
              have hs := hcsSorted k0 (cs.idxOf c) hk0 hltIdx (Nat.le_of_lt hsp.2.2)
              rwa [List.getElem_idxOf hltIdx] at hs
            have hval := hsp.2.1
            omega
          . have hce : choice j = c := by
              have hdef : choice' j = choice j := by simp [choice', hVk]
              rw [<- hdef, hcj']
            have hsp := (hchoiceSpec j).2
            rwa [hce] at hsp
      have hw'C0Lt : w' c0 < v c0 := by
        have hw'C0Le : w' c0 <= thinN g n0 d (k0 + 1) + 1 := by
          unfold w' choiceVec
          rw [listMax_le_iff]
          intro x hx
          match List.mem_map.mp hx with
          | Exists.intro j (And.intro hj hEq) =>
            rw [<- hEq]
            have hcj' : choice' j = c0 := of_decide_eq_true (List.mem_filter.mp hj).2
            by_cases hVk : inVk j
            . exfalso
              have hsp := Classical.choose_spec (hexRepl j hVk)
              have hce : Classical.choose (hexRepl j hVk) = c0 := by
                have hdef : choice' j = Classical.choose (hexRepl j hVk) := by simp [choice', hVk]
                rw [<- hdef, hcj']
              rw [hce, hidxC0] at hsp
              omega
            . have hce : choice j = c0 := by
                have hdef : choice' j = choice j := by simp [choice', hVk]
                rw [<- hdef, hcj']
              have hnotGt : Not (thinN g n0 d (k0 + 1) < (D[j] c0).val) :=
                fun hgt => hVk (And.intro hce hgt)
              omega
        omega
      have hw'Eq : w' = v := hmin.2 w' hw'U hw'Le
      rw [hw'Eq] at hw'C0Lt
      omega

/-- Helper building a 4-dimensional vector `(a, b, c, e)`. -/
def mkVec4 (a b c e : Nat) : Vec 4 :=
  fun i => match i.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => e

/-- Helper building a finite 4-dimensional order ideal `(a, b, c, e)`. -/
def mkFinIdeal4 (a b c e : Nat) : Ideal 4 :=
  Ideal.ofVec (mkVec4 a b c e)

/-- Stylized thinness thresholds `N_1 = 2, N_2 = 4, N_3 = 6, N_4 = 8` for Example 3.9. -/
def example3_9_threshold : Nat -> Nat
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 6
  | _ => 8

/-- Generalized thinness with respect to an arbitrary threshold sequence `thr : Nat -> Nat`. -/
def IsThinBy (thr : Nat -> Nat) {d : Nat} (I : Ideal d) : Prop :=
  exists cs : List (Fin d),
    cs.Nodup /\ cs.length = I.fdim /\
    (forall c : Fin d, Membership.mem cs c <-> I.isFin c = true) /\
    (forall (k : Nat) (hk : k < cs.length), (I (cs[k])).val <= thr (k + 1))

/-- Generalized near thinness with respect to an arbitrary threshold sequence `thr : Nat -> Nat`. -/
def IsNearlyThinBy (thr : Nat -> Nat) {d : Nat} (v : Vec d) : Prop :=
  exists cs : List (Fin d),
    cs.Nodup /\ cs.length = d /\
    forall (k : Nat) (hk : k < cs.length), v (cs[k]) <= thr (k + 1) + 1

/-- Ideal `I_1 = (1, 4, 6, 7)` of Example 3.9. -/
def example3_9_I1 : Ideal 4 := mkFinIdeal4 1 4 6 7

/-- Ideal `I_2 = (2, 6, 4, 8)` of Example 3.9. -/
def example3_9_I2 : Ideal 4 := mkFinIdeal4 2 6 4 8

/-- Ideal `I_3 = (3, 1, 7, 6)` of Example 3.9. -/
def example3_9_I3 : Ideal 4 := mkFinIdeal4 3 1 7 6

/-- Repaired ideal `I_4 = (1, 3, 7, 6)` of Example 3.9 (fixing the printed duplicate `I_4 = I_3`). -/
def example3_9_I4_repaired : Ideal 4 := mkFinIdeal4 1 3 7 6

/-- Printed ideal `I_4 = (3, 1, 7, 6)` from Example 3.9 (typo duplicating `I_3`). -/
def example3_9_I4_printed : Ideal 4 := mkFinIdeal4 3 1 7 6

/-- Ideal `I_5 = (4, 5, 3, 0)` of Example 3.9. -/
def example3_9_I5 : Ideal 4 := mkFinIdeal4 4 5 3 0

/-- Repaired 5-ideal family `D` for Example 3.9. -/
def example3_9_D_repaired : List (Ideal 4) :=
  [example3_9_I1, example3_9_I2, example3_9_I3, example3_9_I4_repaired, example3_9_I5]

/-- Printed 5-ideal family `D_printed` for Example 3.9 (containing duplicate `I_3 = I_4`). -/
def example3_9_D_printed : List (Ideal 4) :=
  [example3_9_I1, example3_9_I2, example3_9_I3, example3_9_I4_printed, example3_9_I5]

/-- Initial choice `(3, 2, 4, 1, 2)` (1-indexed), encoded 0-indexed as `(2, 1, 3, 0, 1)`. -/
def example3_9_choice : Fin 5 -> Fin 4
  | Fin.mk 0 _ => Fin.mk 2 (by omega)
  | Fin.mk 1 _ => Fin.mk 1 (by omega)
  | Fin.mk 2 _ => Fin.mk 3 (by omega)
  | Fin.mk 3 _ => Fin.mk 0 (by omega)
  | Fin.mk 4 _ => Fin.mk 1 (by omega)

/-- Replaced choice `(3, 3, 4, 1, 4)` (1-indexed), encoded 0-indexed as `(2, 2, 3, 0, 3)`. -/
def example3_9_choice_repaired : Fin 5 -> Fin 4
  | Fin.mk 0 _ => Fin.mk 2 (by omega)
  | Fin.mk 1 _ => Fin.mk 2 (by omega)
  | Fin.mk 2 _ => Fin.mk 3 (by omega)
  | Fin.mk 3 _ => Fin.mk 0 (by omega)
  | Fin.mk 4 _ => Fin.mk 3 (by omega)

private theorem fin4_cases {P : Fin 4 -> Prop}
    (h0 : P (Fin.mk 0 (by omega))) (h1 : P (Fin.mk 1 (by omega)))
    (h2 : P (Fin.mk 2 (by omega))) (h3 : P (Fin.mk 3 (by omega))) : forall i : Fin 4, P i := by
  intro i
  match i with
  | Fin.mk 0 _ => exact h0
  | Fin.mk 1 _ => exact h1
  | Fin.mk 2 _ => exact h2
  | Fin.mk 3 _ => exact h3

private theorem not_le_fin4 {I J : Ideal 4} (c : Fin 4)
    (h : Not (NatOmega.le (I c) (J c))) (hle : Ideal.le I J) : I = J :=
  False.elim (h (hle c))

private theorem example3_9_fin4_thin (I : Ideal 4) (cs : List (Fin 4))
    (hnd : cs.Nodup) (hlen : cs.length = 4)
    (hfin : forall c : Fin 4, I.isFin c = true)
    (h0 : (I (cs[0]'(by omega))).val <= example3_9_threshold 1)
    (h1 : (I (cs[1]'(by omega))).val <= example3_9_threshold 2)
    (h2 : (I (cs[2]'(by omega))).val <= example3_9_threshold 3)
    (h3 : (I (cs[3]'(by omega))).val <= example3_9_threshold 4) :
    IsThinBy example3_9_threshold I := by
  have hfdim : I.fdim = 4 := by
    unfold Ideal.fdim
    have h : (List.finRange 4).countP I.isFin = (List.finRange 4).length :=
      List.countP_eq_length.mpr (fun c _ => hfin c)
    rw [h, List.length_finRange]
  have hmemAll : forall c : Fin 4, Membership.mem cs c :=
    fun c => nodup_subset_eq_length_mem hnd (fun x _ => mem_finRange x)
      (by rw [hlen, List.length_finRange]) c (mem_finRange c)
  refine Exists.intro cs (And.intro hnd (And.intro (by omega)
    (And.intro (fun c => Iff.intro (fun _ => hfin c) (fun _ => hmemAll c)) ?_)))
  intro k hk
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | k + 4 => omega

/-- Repaired Example 3.9: with `I_4 = (1, 3, 7, 6)`, the 5-ideal family `D` is a canonical
decomposition of thin ideals, `v_{3,2,4,1,2} = (2, 7, 7, 7)` is not nearly thin, and the
Proposition 3.8 replacement `v_{3,3,4,1,4} = (2, 0, 7, 7)` lies in `N^4 \ D` strictly below `v`. -/
theorem example3_9_repaired :
    IsCanonicalDecomp example3_9_D_repaired /\
    (forall I, Membership.mem example3_9_D_repaired I -> IsThinBy example3_9_threshold I) /\
    choiceVec example3_9_D_repaired example3_9_choice = mkVec4 2 7 7 7 /\
    Not (IsNearlyThinBy example3_9_threshold (mkVec4 2 7 7 7)) /\
    choiceVec example3_9_D_repaired example3_9_choice_repaired = mkVec4 2 0 7 7 /\
    Vec.lt (mkVec4 2 0 7 7) (mkVec4 2 7 7 7) /\
    Not (DCSet.denote example3_9_D_repaired (mkVec4 2 0 7 7)) := by
  let c0 : Fin 4 := Fin.mk 0 (by omega)
  let c1 : Fin 4 := Fin.mk 1 (by omega)
  let c2 : Fin 4 := Fin.mk 2 (by omega)
  let c3 : Fin 4 := Fin.mk 3 (by omega)
  have hcan : IsCanonicalDecomp example3_9_D_repaired := by
    have hnd : example3_9_D_repaired.Nodup := by
      refine List.pairwise_cons.mpr (And.intro ?_ (List.pairwise_cons.mpr (And.intro ?_
        (List.pairwise_cons.mpr (And.intro ?_ (List.pairwise_cons.mpr (And.intro ?_
          (List.pairwise_singleton _ _))))))))
      . intro J hJ hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl | rfl | rfl
        . exact absurd (congrFun hEq c0) (by decide)
        . exact absurd (congrFun hEq c0) (by decide)
        . exact absurd (congrFun hEq c1) (by decide)
        . exact absurd (congrFun hEq c0) (by decide)
      . intro J hJ hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl | rfl
        . exact absurd (congrFun hEq c0) (by decide)
        . exact absurd (congrFun hEq c0) (by decide)
        . exact absurd (congrFun hEq c0) (by decide)
      . intro J hJ hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl
        . exact absurd (congrFun hEq c0) (by decide)
        . exact absurd (congrFun hEq c0) (by decide)
      . intro J hJ hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
        rw [hJ] at hEq
        exact absurd (congrFun hEq c0) (by decide)
    refine And.intro hnd ?_
    intro I hI J hJ hle
    simp only [example3_9_D_repaired, List.mem_cons, List.not_mem_nil, or_false] at hI hJ
    rcases hI with rfl | rfl | rfl | rfl | rfl <;> rcases hJ with rfl | rfl | rfl | rfl | rfl
    . rfl
    . exact not_le_fin4 c2 (by decide) hle
    . exact not_le_fin4 c1 (by decide) hle
    . exact not_le_fin4 c1 (by decide) hle
    . exact not_le_fin4 c2 (by decide) hle
    . exact not_le_fin4 c0 (by decide) hle
    . rfl
    . exact not_le_fin4 c1 (by decide) hle
    . exact not_le_fin4 c0 (by decide) hle
    . exact not_le_fin4 c1 (by decide) hle
    . exact not_le_fin4 c0 (by decide) hle
    . exact not_le_fin4 c0 (by decide) hle
    . rfl
    . exact not_le_fin4 c0 (by decide) hle
    . exact not_le_fin4 c2 (by decide) hle
    . exact not_le_fin4 c2 (by decide) hle
    . exact not_le_fin4 c2 (by decide) hle
    . exact not_le_fin4 c1 (by decide) hle
    . rfl
    . exact not_le_fin4 c2 (by decide) hle
    . exact not_le_fin4 c0 (by decide) hle
    . exact not_le_fin4 c0 (by decide) hle
    . exact not_le_fin4 c0 (by decide) hle
    . exact not_le_fin4 c0 (by decide) hle
    . rfl
  have hthinAll : forall I, Membership.mem example3_9_D_repaired I -> IsThinBy example3_9_threshold I := by
    intro I hI
    simp only [example3_9_D_repaired, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl
    . exact example3_9_fin4_thin example3_9_I1 [c0, c1, c2, c3]
        (by decide) rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide)
    . exact example3_9_fin4_thin example3_9_I2 [c0, c2, c1, c3]
        (by decide) rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide)
    . exact example3_9_fin4_thin example3_9_I3 [c1, c0, c3, c2]
        (by decide) rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide)
    . exact example3_9_fin4_thin example3_9_I4_repaired [c0, c1, c3, c2]
        (by decide) rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide)
    . exact example3_9_fin4_thin example3_9_I5 [c3, c2, c0, c1]
        (by decide) rfl (fun _ => rfl) (by decide) (by decide) (by decide) (by decide)
  have hv1 : choiceVec example3_9_D_repaired example3_9_choice = mkVec4 2 7 7 7 :=
    funext (fin4_cases (by decide) (by decide) (by decide) (by decide))
  have hnotNT : Not (IsNearlyThinBy example3_9_threshold (mkVec4 2 7 7 7)) := by
    intro hnt
    match hnt with
    | Exists.intro cs (And.intro hnd (And.intro hlen hval)) =>
      have h0 : mkVec4 2 7 7 7 (cs[0]'(by omega)) <= 3 := hval 0 (by omega)
      have h1 : mkVec4 2 7 7 7 (cs[1]'(by omega)) <= 5 := hval 1 (by omega)
      have hc0Eq : cs[0]'(by omega) = c0 := by
        cases h : cs[0]'(by omega) with
        | mk a ha =>
          match a with
          | 0 => rfl
          | 1 => rw [h] at h0; simp [mkVec4] at h0
          | 2 => rw [h] at h0; simp [mkVec4] at h0
          | 3 => rw [h] at h0; simp [mkVec4] at h0
          | a + 4 => omega
      have hc1Eq : cs[1]'(by omega) = c0 := by
        cases h : cs[1]'(by omega) with
        | mk a ha =>
          match a with
          | 0 => rfl
          | 1 => rw [h] at h1; simp [mkVec4] at h1
          | 2 => rw [h] at h1; simp [mkVec4] at h1
          | 3 => rw [h] at h1; simp [mkVec4] at h1
          | a + 4 => omega
      have hEqIdx : (0 : Nat) = 1 :=
        nodup_getElem_inj hnd (by omega) (by omega) (by rw [hc0Eq, hc1Eq])
      omega
  have hv2 : choiceVec example3_9_D_repaired example3_9_choice_repaired = mkVec4 2 0 7 7 :=
    funext (fin4_cases (by decide) (by decide) (by decide) (by decide))
  have hlt : Vec.lt (mkVec4 2 0 7 7) (mkVec4 2 7 7 7) := by
    refine And.intro (fin4_cases (by decide) (by decide) (by decide) (by decide)) ?_
    intro hEq
    exact absurd (congrFun hEq c1) (by decide)
  have hv2U : Not (DCSet.denote example3_9_D_repaired (mkVec4 2 0 7 7)) := by
    rw [<- hv2]
    refine choiceVec_not_mem example3_9_D_repaired example3_9_choice_repaired (fun j => ?_)
    match j with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
    | Fin.mk 2 _ => rfl
    | Fin.mk 3 _ => rfl
    | Fin.mk 4 _ => rfl
  exact And.intro hcan (And.intro hthinAll (And.intro hv1
    (And.intro hnotNT (And.intro hv2 (And.intro hlt hv2U)))))

/-- Verification of the printed typo in Example 3.9: setting `I_4 = (3, 1, 7, 6) = I_3` breaks
canonicity (duplicate ideal) and makes `v_{3,2,4,1,2}` evaluate to `4` (not `2`) in coordinate `0`. -/
theorem example3_9_printed_typo :
    example3_9_I4_printed = example3_9_I3 /\
    Not (IsCanonicalDecomp example3_9_D_printed) /\
    choiceVec example3_9_D_printed example3_9_choice (Fin.mk 0 (by omega)) = 4 /\
    Not (choiceVec example3_9_D_printed example3_9_choice = mkVec4 2 7 7 7) := by
  refine And.intro rfl (And.intro ?_ (And.intro (by decide) ?_))
  . intro hcan
    have hnd := hcan.1
    simp only [example3_9_D_printed, List.nodup_cons] at hnd
    have hdup : Membership.mem [example3_9_I4_printed, example3_9_I5] example3_9_I3 :=
      List.mem_cons_self
    exact hnd.2.2.1 hdup
  . intro hEq
    have h0 := congrFun hEq (Fin.mk 0 (by omega))
    have hv : choiceVec example3_9_D_printed example3_9_choice (Fin.mk 0 (by omega)) = 4 := by decide
    rw [hv] at h0
    simp [mkVec4] at h0

/-! ## Section 4: Arithmetic Bounds (`clog2`, Claim 4.3, Theorem 4.2, Corollary 4.5) -/

/-- Ceiling base-2 logarithm `lg d = ceil(log_2 d)` (`0` for `d <= 1`, `Nat.log2 (d - 1) + 1` for `d >= 2`). -/
def clog2 (d : Nat) : Nat :=
  if d <= 1 then 0 else Nat.log2 (d - 1) + 1

private theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  cases n with
  | zero => decide
  | succ m =>
    exact (Nat.log2_lt (Nat.succ_ne_zero m)).mp (Nat.lt_succ_self (Nat.log2 (m + 1)))

/-- Fundamental upper bound `d <= 2 ^ clog2 d` for every natural number `d`. -/
theorem le_two_pow_clog2 (d : Nat) : d <= 2 ^ clog2 d := by
  unfold clog2
  by_cases h : d <= 1
  . simp only [h, ite_true, Nat.pow_zero]
  . simp only [h, ite_false]
    have hlt := lt_two_pow_log2_succ (d - 1)
    omega

/-- Positivity `1 <= clog2 d` whenever `2 <= d`. -/
theorem one_le_clog2 {d : Nat} (hd : 2 <= d) : 1 <= clog2 d := by
  unfold clog2
  have hnot : Not (d <= 1) := by omega
  simp only [hnot, ite_false]
  omega

/-- Geometric sum `geomSum3 i = sum_{j=0}^i 3^j`. -/
def geomSum3 : Nat -> Nat
  | 0 => 1
  | i + 1 => geomSum3 i + 3 ^ (i + 1)

/-- Closed-form identity `2 * sum_{j=0}^i 3^j + 1 = 3 ^ (i + 1)`. -/
theorem two_mul_geomSum3_add_one (i : Nat) : 2 * geomSum3 i + 1 = 3 ^ (i + 1) := by
  induction i with
  | zero => decide
  | succ i ih =>
    simp only [geomSum3]
    rw [Nat.pow_succ (n := 3) (m := i + 1)]
    omega

/-- Linear lower bound `i + 1 <= sum_{j=0}^i 3^j` for all `i`. -/
theorem succ_le_geomSum3 (i : Nat) : i + 1 <= geomSum3 i := by
  induction i with
  | zero => exact Nat.le_refl 1
  | succ i ih =>
    simp only [geomSum3]
    have hpos : 1 <= 3 ^ (i + 1) := Nat.one_le_pow _ _ (by omega)
    omega

/-- Uniform exponent inequality for Claim 4.3, holding for ALL `i : Nat` (including `i = 0`)
without the `i > 0` gap in the printed intermediate step `sum_{j=0}^i 3^j >= 3^0 + 3^i`. -/
theorem claim4_3_exponent_repair (d i : Nat) :
    (i + 1) * (clog2 d + 1) + 1 + geomSum3 i * (clog2 d + 1) <= 3 ^ (i + 1) * (clog2 d + 1) := by
  have hid := two_mul_geomSum3_add_one i
  have hlin := succ_le_geomSum3 i
  have hmul : (i + 1) * (clog2 d + 1) <= geomSum3 i * (clog2 d + 1) :=
    Nat.mul_le_mul_right (clog2 d + 1) hlin
  calc
    (i + 1) * (clog2 d + 1) + 1 + geomSum3 i * (clog2 d + 1)
        <= geomSum3 i * (clog2 d + 1) + (clog2 d + 1) + geomSum3 i * (clog2 d + 1) := by omega
    _ = (2 * geomSum3 i + 1) * (clog2 d + 1) := by
          rw [Nat.add_mul, Nat.two_mul, Nat.add_mul]
          omega
    _ = 3 ^ (i + 1) * (clog2 d + 1) := by rw [hid]

/-- Concrete witness that the printed intermediate inequality `sum_{j=0}^i 3^j >= 3^0 + 3^i`
fails at `i = 0` (`1 < 2`), showing why `claim4_3_exponent_repair` is needed for `i = 0`. -/
theorem claim4_3_paper_intermediate_fails_at_zero : geomSum3 0 < 3 ^ 0 + 3 ^ 0 := by
  decide

/-- Exact linear-control recurrence `N_{i+1} = n * (L_i + 2)` for `g(x) = x + n`, `n0 = n`. -/
theorem claim4_3_thinN_linear (n d i : Nat) :
    thinN (fun x => x + n) n d (i + 1) = n * (thinL (fun x => x + n) n d i + 2) := by
  rw [thinN_succ, iterNat_add]
  rw [Nat.mul_add, Nat.mul_comm (thinL (fun x => x + n) n d i + 1) n, Nat.mul_add]
  omega

private def linLProd (n d : Nat) : Nat -> Nat
  | 0 => 1
  | k + 1 => linLProd n d k * (thinL (fun x => x + n) n d k + 3)

private theorem linLProd_pos (n d k : Nat) : 1 <= linLProd n d k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [linLProd]
    have h1 : 1 <= thinL (fun x => x + n) n d k + 3 := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left 1 h1) (Nat.mul_le_mul_right _ ih)

private theorem thinProd_linear_le (n d : Nat) (hn : 2 <= n) :
    forall k : Nat,
      thinProd (fun x => x + n) n d k <= (d * n) ^ k * linLProd n d k := by
  intro k
  induction k with
  | zero => simp [thinProd_zero, linLProd]
  | succ k ih =>
    rw [thinProd_succ, Nat.pow_succ]
    simp only [linLProd]
    have hN : thinN (fun x => x + n) n d (k + 1) + 1 <= n * (thinL (fun x => x + n) n d k + 3) := by
      rw [claim4_3_thinN_linear, Nat.mul_add, Nat.mul_add]
      omega
    have hstep : (d - k) * (thinN (fun x => x + n) n d (k + 1) + 1) <=
        (d * n) * (thinL (fun x => x + n) n d k + 3) := by
      have h1 := Nat.mul_le_mul (Nat.sub_le d k) hN
      simpa [Nat.mul_assoc] using h1
    have hmul := Nat.mul_le_mul ih hstep
    have hrearr :
        (d * n) ^ k * linLProd n d k * (d * n * (thinL (fun x => x + n) n d k + 3)) =
        (d * n) ^ k * (d * n) * (linLProd n d k * (thinL (fun x => x + n) n d k + 3)) := by
      simp only [Nat.mul_assoc]
      congr 1
      rw [Nat.mul_left_comm]
      congr 1
      rw [Nat.mul_left_comm]
    rwa [hrearr] at hmul

private theorem two_mul_dn_pow_le {d n : Nat} (hn : 2 <= n) (m : Nat) :
    2 * (d * n) ^ m <= n ^ (m * (clog2 d + 1) + 1) := by
  have hdPow : d <= n ^ clog2 d :=
    Nat.le_trans (le_two_pow_clog2 d) (Nat.pow_le_pow_left hn (clog2 d))
  have hdn : d * n <= n ^ (clog2 d + 1) := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right n hdPow
  have hpow : (d * n) ^ m <= n ^ (m * (clog2 d + 1)) := by
    have h1 := Nat.pow_le_pow_left hdn m
    rw [<- Nat.pow_mul, Nat.mul_comm (clog2 d + 1) m] at h1
    exact h1
  calc
    2 * (d * n) ^ m <= n * n ^ (m * (clog2 d + 1)) := Nat.mul_le_mul hn hpow
    _ = n ^ (m * (clog2 d + 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Claim 4.3 (guarded `2 <= d`, `2 <= n`): for `g(x) = x + n`, `n0 = n`, and every `i : Nat`
(covering `i = 0` and all `i <= d`), `N_{i+1} = n * (L_i + 2)` and
`L_i + 4 <= n ^ (3 ^ i * (clog2 d + 1))`. -/
theorem claim4_3_linear_bounds {d n : Nat} (hd : 2 <= d) (hn : 2 <= n) (i : Nat) :
    thinN (fun x => x + n) n d (i + 1) = n * (thinL (fun x => x + n) n d i + 2) /\
    thinL (fun x => x + n) n d i + 4 <= n ^ (3 ^ i * (clog2 d + 1)) := by
  refine And.intro (claim4_3_thinN_linear n d i) ?_
  suffices hstrong : forall k : Nat, forall j : Nat, j <= k ->
      thinL (fun x => x + n) n d j + 4 <= n ^ (3 ^ j * (clog2 d + 1)) from
    hstrong i i (Nat.le_refl i)
  intro k
  induction k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    rw [thinL_zero, Nat.pow_zero, Nat.one_mul]
    have hc : 2 <= clog2 d + 1 := Nat.add_le_add_right (one_le_clog2 hd) 1
    have h1 : 2 ^ 2 <= 2 ^ (clog2 d + 1) := Nat.pow_le_pow_right (by omega) hc
    have h2 : 2 ^ (clog2 d + 1) <= n ^ (clog2 d + 1) := Nat.pow_le_pow_left hn _
    omega
  | succ k ih =>
    intro j hj
    by_cases hle : j <= k
    . exact ih j hle
    . have hjEq : j = k + 1 := by omega
      subst hjEq
      have hprodLe := thinProd_linear_le n d hn (k + 1)
      have hLleTerm : thinL (fun x => x + n) n d k + 4 <=
          (d * n) ^ (k + 1) * linLProd n d (k + 1) := by
        have hdnGe : 2 <= (d * n) ^ (k + 1) := by
          have h1 : 2 <= d * n := by
            have := Nat.mul_le_mul hd hn
            omega
          exact Nat.le_trans h1 (Nat.le_self_pow (by omega : Not (k + 1 = 0)) (d * n))
        have hlinGe : thinL (fun x => x + n) n d k + 3 <= linLProd n d (k + 1) := by
          simp only [linLProd]
          have hp := linLProd_pos n d k
          calc
            thinL (fun x => x + n) n d k + 3
                = 1 * (thinL (fun x => x + n) n d k + 3) := (Nat.one_mul _).symm
            _ <= linLProd n d k * (thinL (fun x => x + n) n d k + 3) :=
                Nat.mul_le_mul_right _ hp
        have hmul := Nat.mul_le_mul hdnGe hlinGe
        omega
      have hstepSum : thinL (fun x => x + n) n d (k + 1) + 4 <=
          (2 * (d * n) ^ (k + 1)) * linLProd n d (k + 1) := by
        rw [thinL_succ]
        have h2mul : (2 * (d * n) ^ (k + 1)) * linLProd n d (k + 1) =
            (d * n) ^ (k + 1) * linLProd n d (k + 1) +
            (d * n) ^ (k + 1) * linLProd n d (k + 1) := by
          rw [Nat.two_mul, Nat.add_mul]
        omega
      have hlinPow : forall m : Nat, m <= k ->
          linLProd n d (m + 1) <= n ^ (geomSum3 m * (clog2 d + 1)) := by
        intro m
        induction m with
        | zero =>
          intro _
          simp only [linLProd, geomSum3, Nat.one_mul]
          have h0 := ih 0 (Nat.zero_le k)
          rw [Nat.pow_zero, Nat.one_mul] at h0
          omega
        | succ m ihm =>
          intro hm
          simp only [linLProd, geomSum3]
          have hprev := ihm (Nat.le_of_succ_le hm)
          have hcur := ih (m + 1) hm
          have hcur3 : thinL (fun x => x + n) n d (m + 1) + 3 <=
              n ^ (3 ^ (m + 1) * (clog2 d + 1)) := by omega
          calc
            linLProd n d (m + 1) * (thinL (fun x => x + n) n d (m + 1) + 3)
                <= n ^ (geomSum3 m * (clog2 d + 1)) * n ^ (3 ^ (m + 1) * (clog2 d + 1)) :=
                  Nat.mul_le_mul hprev hcur3
            _ = n ^ (geomSum3 m * (clog2 d + 1) + 3 ^ (m + 1) * (clog2 d + 1)) :=
                  (Nat.pow_add n _ _).symm
            _ = n ^ ((geomSum3 m + 3 ^ (m + 1)) * (clog2 d + 1)) := by
                  rw [Nat.add_mul]
      have hfactor1 := two_mul_dn_pow_le (d := d) hn (k + 1)
      have hfactor2 := hlinPow k (Nat.le_refl k)
      have hprodBound :
          (2 * (d * n) ^ (k + 1)) * linLProd n d (k + 1) <=
          n ^ ((k + 1) * (clog2 d + 1) + 1 + geomSum3 k * (clog2 d + 1)) := by
        calc
          (2 * (d * n) ^ (k + 1)) * linLProd n d (k + 1)
              <= n ^ ((k + 1) * (clog2 d + 1) + 1) * n ^ (geomSum3 k * (clog2 d + 1)) :=
                Nat.mul_le_mul hfactor1 hfactor2
          _ = n ^ ((k + 1) * (clog2 d + 1) + 1 + geomSum3 k * (clog2 d + 1)) :=
                (Nat.pow_add n _ _).symm
      have hexp := claim4_3_exponent_repair d k
      have hpowMono :
          n ^ ((k + 1) * (clog2 d + 1) + 1 + geomSum3 k * (clog2 d + 1)) <=
          n ^ (3 ^ (k + 1) * (clog2 d + 1)) :=
        Nat.pow_le_pow_right (by omega : 0 < n) hexp
      exact Nat.le_trans hstepSum (Nat.le_trans hprodBound hpowMono)

/-- Concrete witness that Claim 4.3's guard `2 <= d` is necessary: at `d = 1, n = 2, i = 0`,
`L_0 + 4 = 4 > 2 = 2 ^ (3 ^ 0 * (clog2 1 + 1))`. -/
theorem claim4_3_guard_needed_at_d1 :
    2 ^ (3 ^ 0 * (clog2 1 + 1)) < thinL (fun x => x + 2) 2 1 0 + 4 := by
  decide

/-- Theorem 4.2 (abstract strongly monotone chain form): for `2 <= d` and `2 <= n`, every
`(fun x => x + n, n)`-controlled strongly monotone descending chain over `N^d` has length
at most `L_d + 1 <= n ^ (3 ^ d * (clog2 d + 1))`. -/
theorem theorem4_2_linear_chain_bound {d n : Nat} (hd : 2 <= d) (hn : 2 <= n)
    {C : DescendingChain d} (hctrl : IsControlled (fun x => x + n) n C)
    (hmono : IsStronglyMonotone C) :
    C.len <= thinL (fun x => x + n) n d d + 1 /\
    thinL (fun x => x + n) n d d + 1 <= n ^ (3 ^ d * (clog2 d + 1)) := by
  have h1 := theorem3_6_length_bound (isControl_add n) n hctrl hmono
  have h2 := (claim4_3_linear_bounds hd hn d).2
  exact And.intro h1 (by omega)

/-- Elementary upper bound `d! <= d ^ d`. -/
theorem natFact_le_pow (d : Nat) : natFact d <= d ^ d := by
  suffices h : forall k : Nat, k <= d -> natFact k <= d ^ k from h d (Nat.le_refl d)
  intro k
  induction k with
  | zero => intro _; simp [natFact]
  | succ k ih =>
    intro hk
    simp only [natFact]
    rw [Nat.pow_succ, Nat.mul_comm (d ^ k) d]
    exact Nat.mul_le_mul hk (ih (Nat.le_of_succ_le hk))

private theorem nearlyThinValProd_linear_le {d n : Nat} (hd : 2 <= d) (hn : 2 <= n) :
    forall m : Nat,
      nearlyThinValProd (fun x => x + n) n d (m + 1) <=
      n ^ (m + 1 + geomSum3 m * (clog2 d + 1)) := by
  intro m
  induction m with
  | zero =>
    simp only [nearlyThinValProd, geomSum3, Nat.one_mul]
    have hcl := claim4_3_linear_bounds hd hn 0
    have hN2 : thinN (fun x => x + n) n d 1 + 2 <= n * (thinL (fun x => x + n) n d 0 + 4) := by
      rw [hcl.1, Nat.mul_add, Nat.mul_add]
      omega
    have hL := hcl.2
    rw [Nat.pow_zero, Nat.one_mul] at hL
    calc
      thinN (fun x => x + n) n d 1 + 2
          <= n * (thinL (fun x => x + n) n d 0 + 4) := hN2
      _ <= n * n ^ (clog2 d + 1) := Nat.mul_le_mul_left n hL
      _ = n ^ (1 + (clog2 d + 1)) := by rw [Nat.pow_add n 1 (clog2 d + 1), Nat.pow_one]
  | succ m ih =>
    simp only [nearlyThinValProd, geomSum3]
    have hcl := claim4_3_linear_bounds hd hn (m + 1)
    have hN2 : thinN (fun x => x + n) n d (m + 2) + 2 <=
        n * (thinL (fun x => x + n) n d (m + 1) + 4) := by
      rw [hcl.1, Nat.mul_add, Nat.mul_add]
      omega
    have hcur : thinN (fun x => x + n) n d (m + 2) + 2 <=
        n ^ (1 + 3 ^ (m + 1) * (clog2 d + 1)) := by
      calc
        thinN (fun x => x + n) n d (m + 2) + 2
            <= n * (thinL (fun x => x + n) n d (m + 1) + 4) := hN2
        _ <= n * n ^ (3 ^ (m + 1) * (clog2 d + 1)) := Nat.mul_le_mul_left n hcl.2
        _ = n ^ (1 + 3 ^ (m + 1) * (clog2 d + 1)) := by
              rw [Nat.pow_add n 1 (3 ^ (m + 1) * (clog2 d + 1)), Nat.pow_one]
    calc
      nearlyThinValProd (fun x => x + n) n d (m + 1) * (thinN (fun x => x + n) n d (m + 2) + 2)
          <= n ^ (m + 1 + geomSum3 m * (clog2 d + 1)) *
             n ^ (1 + 3 ^ (m + 1) * (clog2 d + 1)) := Nat.mul_le_mul ih hcur
      _ = n ^ ((m + 1 + geomSum3 m * (clog2 d + 1)) + (1 + 3 ^ (m + 1) * (clog2 d + 1))) :=
            (Nat.pow_add n _ _).symm
      _ = n ^ (m + 2 + (geomSum3 m + 3 ^ (m + 1)) * (clog2 d + 1)) := by
            congr 1
            rw [Nat.add_mul]
            omega

/-- Corollary 4.5 (Equation (16) and dual thin-ideal / norm bounds, guarded `2 <= d`, `2 <= n`,
`d <= n`): both the nearly thin filter family `|Fil^{thin+1}(N^d)|` and the thin order-ideal
family `|Idl^{thin}(N^d)|` (as well as `N_d + 1`) are bounded by `n ^ (3 ^ d * (clog2 d + 1))`. -/
theorem corollary4_5_filter_and_ideal_bounds {d n : Nat} (hd : 2 <= d) (hn : 2 <= n) (hdn : d <= n) :
    natFact d * nearlyThinValProd (fun x => x + n) n d d <= n ^ (3 ^ d * (clog2 d + 1)) /\
    (allNearlyThin (fun x => x + n) n d).length <= n ^ (3 ^ d * (clog2 d + 1)) /\
    1 + thinL (fun x => x + n) n d d <= n ^ (3 ^ d * (clog2 d + 1)) /\
    (allThinIdeals (fun x => x + n) n d).length <= n ^ (3 ^ d * (clog2 d + 1)) /\
    thinN (fun x => x + n) n d d + 1 <= n ^ (3 ^ d * (clog2 d + 1)) := by
  have hdEq : d = (d - 1) + 1 := by omega
  have hfact : natFact d <= n ^ d :=
    Nat.le_trans (natFact_le_pow d) (Nat.pow_le_pow_left hdn d)
  have hval : nearlyThinValProd (fun x => x + n) n d d <=
      n ^ (d + geomSum3 (d - 1) * (clog2 d + 1)) := by
    have h := nearlyThinValProd_linear_le hd hn (d - 1)
    rwa [<- hdEq] at h
  have hprodExp : 2 * d + geomSum3 (d - 1) * (clog2 d + 1) <= 3 ^ d * (clog2 d + 1) := by
    have hid : 2 * geomSum3 (d - 1) + 1 = 3 ^ d := by
      have h := two_mul_geomSum3_add_one (d - 1)
      rwa [<- hdEq] at h
    have hlin : d <= geomSum3 (d - 1) := by
      have h := succ_le_geomSum3 (d - 1)
      rwa [<- hdEq] at h
    have hc2 : 2 <= clog2 d + 1 := Nat.add_le_add_right (one_le_clog2 hd) 1
    have h2d : 2 * d <= geomSum3 (d - 1) * (clog2 d + 1) := by
      calc
        2 * d <= 2 * geomSum3 (d - 1) := Nat.mul_le_mul_left 2 hlin
        _ = geomSum3 (d - 1) * 2 := Nat.mul_comm 2 _
        _ <= geomSum3 (d - 1) * (clog2 d + 1) := Nat.mul_le_mul_left _ hc2
    calc
      2 * d + geomSum3 (d - 1) * (clog2 d + 1)
          <= geomSum3 (d - 1) * (clog2 d + 1) + geomSum3 (d - 1) * (clog2 d + 1) := by omega
      _ <= (2 * geomSum3 (d - 1) + 1) * (clog2 d + 1) := by
            rw [Nat.add_mul, Nat.two_mul, Nat.add_mul]
            omega
      _ = 3 ^ d * (clog2 d + 1) := by rw [hid]
  have hfil : natFact d * nearlyThinValProd (fun x => x + n) n d d <=
      n ^ (3 ^ d * (clog2 d + 1)) := by
    calc
      natFact d * nearlyThinValProd (fun x => x + n) n d d
          <= n ^ d * n ^ (d + geomSum3 (d - 1) * (clog2 d + 1)) := Nat.mul_le_mul hfact hval
      _ = n ^ (2 * d + geomSum3 (d - 1) * (clog2 d + 1)) := by
            rw [<- Nat.pow_add]
            congr 1
            omega
      _ <= n ^ (3 ^ d * (clog2 d + 1)) := Nat.pow_le_pow_right (by omega : 0 < n) hprodExp
  have hfilCard : (allNearlyThin (fun x => x + n) n d).length <= n ^ (3 ^ d * (clog2 d + 1)) :=
    Nat.le_trans (allNearlyThin_length_le (fun x => x + n) n d) hfil
  have hLbound := (claim4_3_linear_bounds hd hn d).2
  have h1L : 1 + thinL (fun x => x + n) n d d <= n ^ (3 ^ d * (clog2 d + 1)) := by omega
  have hidlCard : (allThinIdeals (fun x => x + n) n d).length <= n ^ (3 ^ d * (clog2 d + 1)) :=
    Nat.le_trans (remark3_3_all_thin_card (fun x => x + n) n d) h1L
  have hNd : thinN (fun x => x + n) n d d + 1 <= n ^ (3 ^ d * (clog2 d + 1)) := by
    have hcl := claim4_3_linear_bounds hd hn (d - 1)
    have hN1 : thinN (fun x => x + n) n d d + 1 <=
        n * (thinL (fun x => x + n) n d (d - 1) + 4) := by
      have h := hcl.1
      rw [<- hdEq] at h
      rw [h, Nat.mul_add, Nat.mul_add]
      omega
    have hexpNd : 1 + 3 ^ (d - 1) * (clog2 d + 1) <= 3 ^ d * (clog2 d + 1) := by
      have h3 : 3 ^ d = 3 * 3 ^ (d - 1) := by
        conv => lhs; rw [hdEq]
        rw [Nat.pow_succ, Nat.mul_comm]
      have hpos3 : 1 <= 3 ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
      have hmul3 : 3 ^ d * (clog2 d + 1) = 3 * (3 ^ (d - 1) * (clog2 d + 1)) := by
        rw [h3, Nat.mul_assoc]
      have hposP : 1 <= 3 ^ (d - 1) * (clog2 d + 1) := by
        calc
          1 = 1 * 1 := rfl
          _ <= 3 ^ (d - 1) * (clog2 d + 1) := Nat.mul_le_mul hpos3 (by omega)
      omega
    calc
      thinN (fun x => x + n) n d d + 1
          <= n * (thinL (fun x => x + n) n d (d - 1) + 4) := hN1
      _ <= n * n ^ (3 ^ (d - 1) * (clog2 d + 1)) := Nat.mul_le_mul_left n hcl.2
      _ = n ^ (1 + 3 ^ (d - 1) * (clog2 d + 1)) := by rw [Nat.pow_add, Nat.pow_one]
      _ <= n ^ (3 ^ d * (clog2 d + 1)) := Nat.pow_le_pow_right (by omega : 0 < n) hexpNd
  exact And.intro hfil (And.intro hfilCard (And.intro h1L (And.intro hidlCard hNd)))

end PNP.SchmitzS24StronglyMonotoneChainsTheorem
