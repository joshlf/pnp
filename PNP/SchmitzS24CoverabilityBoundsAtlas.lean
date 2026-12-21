/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SchmitzS24OrderIdealsAndThinnessCore
import PNP.SchmitzS24StronglyMonotoneChainsTheorem
import PNP.SchmitzS24InvertibleAffineNetsCore

/-!
# Coverability Pseudo-Witness Bounds, Example 4.6 Negative Controls, and Unified Atlas

This module completes the formalization of:
- Sylvain Schmitz and Lia Schutze,
  *"On the Length of Strongly Monotone Descending Chains over N^d"*,
  *51st International Colloquium on Automata, Languages, and Programming (ICALP 2024)*,
  LIPIcs Vol. 297, Article 153 (`doi:10.4230/LIPIcs.ICALP.2024.153`, `arXiv:2310.02847v2`).

## Contents

1. **Claim 4.14 and Corollary 4.13 (`EXPSPACE` Upper Bound, Section 1):**
   - `CoverabilityPseudoWitness`, exact characterization `claim4_14_pseudo_witness_iff`,
     coordinate norm bound `pseudo_witness_norm_le`, explicit length, coordinate-norm, and
     bit-width bounds for both unary and binary encodings (`corollary4_13_from_strong_mono`,
     `corollary4_13_invertible_rat`, `corollary4_13_invertible_det`,
     `corollary4_13_strictly_increasing`, `corollary4_13_vas`), and binary-encoding bit-width
     specialization (`corollary4_13_binary_encoding`).
2. **Example 4.6 and Figure 1 Negative Controls (`N_1`, `N_2`, `N_3`, Section 2):**
   - `example4_6_N1`: equals the 2-dimensional VAS `{(-2, 1)}`, invertible and strictly increasing,
     reproducing all six layers `D_0 supsetneq D_1 supsetneq ... supsetneq D_5` of Figure 1 for
     target `t = (0, 5)` together with stabilization `D_6 = D_5`.
   - `example4_6_N2`: singular transfer net `A = [[1, 1], [0, 0]]` (`leibnizDet = 0` and no right
     inverse over `Rat`), violating Proposition 4.10 via `(omega, omega) ~> (omega, 0)`.
   - `example4_6_N3`: invertible net `A = [[1, 1], [2, 0]]` (`leibnizDet = -2 != 0` and explicit
     inverse `[[0, 1/2], [1, -1/2]]` over `Rat`), strongly monotone yet not `omega`-monotone,
     witnessed both by `(2, omega) ~> (omega, 4)` and by the concrete backward coverability chain
     at `t = (3, 5)` (`D_0 = {(2, omega), (omega, 4)}`, `D_1 = {(2, omega)}`,
     `D_2 = {(0, 2), (1, 1), (2, 0)}`).
3. **Formalized Edge-Case and Correction Witnesses (Section 3):**
   - Machine-checked witnesses for all five formal boundary and correction items encountered in
     Sections 3 and 4: Example 3.9 ideal `I_4` typo repair, Claim 4.3 dimension guard `d >= 2`,
     zero-scaling semantics `0 * omega = 0` in `NatOmega`, Claim 4.3 `i = 0` exponent bound repair,
     and Lemma 3.8 / Proposition 4.7 zero-target norm boundary `||D_0|| <= ||t||`.
4. **Unified Cover-to-Cover Atlas (Section 4):**
   - `SchmitzS24Atlas` and `schmitzS24_atlas` packaging every main theorem, corollary, proposition,
     lemma, example, and boundary witness across the full formalization.
-/

set_option autoImplicit false

namespace PNP.SchmitzS24CoverabilityBoundsAtlas

open PNP.SchmitzS24OrderIdealsAndThinnessCore
open PNP.SchmitzS24StronglyMonotoneChainsTheorem
open PNP.SchmitzS24InvertibleAffineNetsCore

/-! ## Section 1: Claim 4.14 and Corollary 4.13 (`EXPSPACE` Coverability Upper Bound) -/

/-- A coverability pseudo-witness of length `len` from `s` to `t` in an affine net `N`:
`t_0 = t`, `t_{k+1} in min_<= Pre_exists(up(t_k))` for all `k < len`, and `t_len <= s`. -/
structure CoverabilityPseudoWitness {d : Nat} (N : AffineNet d) (s t : Vec d) : Type where
  -- Number of backward steps `ell'`.
  len : Nat
  -- Sequence of configurations `t_0, ..., t_len`.
  seq : Fin (len + 1) -> Vec d
  -- Base target equality `t_0 = t`.
  base_eq : seq (Fin.mk 0 (Nat.zero_lt_succ len)) = t
  -- Each backward step selects a minimal element of `Pre_exists(up(t_k))`.
  step_min : forall (k : Nat) (hk : k < len),
    IsMinimal
      (preExists (AffineNet.Step N) (fun w => Vec.le (seq (Fin.mk k (Nat.lt_succ_of_lt hk))) w))
      (seq (Fin.mk (k + 1) (Nat.succ_lt_succ hk)))
  -- Initial configuration `s` dominates `t_len`.
  top_le : Vec.le (seq (Fin.mk len (Nat.lt_succ_self len))) s

private theorem reachN_snoc {X : Type} {step : X -> X -> Prop} :
    forall {m : Nat} {x y z : X}, ReachN step m x y -> step y z -> ReachN step (m + 1) x z := by
  intro m
  induction m with
  | zero =>
    intro x y z hxy hyz
    simp only [ReachN] at hxy |-
    subst hxy
    exact Exists.intro z (And.intro hyz rfl)
  | succ m ih =>
    intro x y z hxy hyz
    match hxy with
    | Exists.intro w (And.intro hxw hwy) =>
      exact Exists.intro w (And.intro hxw (ih hwy hyz))

private theorem exists_least_nat_prop (P : Nat -> Prop) (b : Nat) (hb : P b) :
    exists m : Nat, m <= b /\ P m /\ (forall j, j < m -> Not (P j)) := by
  suffices h : forall k : Nat, (exists n, n <= k /\ P n) ->
      exists m : Nat, m <= k /\ P m /\ (forall j, j < m -> Not (P j)) from
    h b (Exists.intro b (And.intro (Nat.le_refl b) hb))
  intro k
  induction k with
  | zero =>
    intro hex
    match hex with
    | Exists.intro n (And.intro hn hpn) =>
      have hn0 : n = 0 := by omega
      subst hn0
      exact Exists.intro 0 (And.intro (Nat.le_refl 0) (And.intro hpn (fun _ hj => by omega)))
  | succ k ih =>
    intro hex
    by_cases hle : exists n, n <= k /\ P n
    . match ih hle with
      | Exists.intro m (And.intro hmk (And.intro hpm hleast)) =>
        exact Exists.intro m (And.intro (Nat.le_succ_of_le hmk) (And.intro hpm hleast))
    . match hex with
      | Exists.intro n (And.intro hn hpn) =>
        have hneq : n = k + 1 := Classical.byContradiction fun hne =>
          hle (Exists.intro n (And.intro (by omega) hpn))
        subst hneq
        exact Exists.intro (k + 1)
          (And.intro (Nat.le_refl _)
            (And.intro hpn (fun j hj hpj => hle (Exists.intro j (And.intro (Nat.le_of_lt_succ hj) hpj)))))

private theorem pseudo_witness_seq_of_min {d : Nat} (N : AffineNet d) (t : Vec d) :
    forall (k : Nat) (u : Vec d),
      IsMinimal (bcUp (AffineNet.wsts N) t k) u ->
      (forall j, j < k -> Not (bcUp (AffineNet.wsts N) t j u)) ->
      exists seq : Fin (k + 1) -> Vec d,
        seq (Fin.mk 0 (Nat.zero_lt_succ k)) = t /\
        seq (Fin.mk k (Nat.lt_succ_self k)) = u /\
        (forall (j : Nat) (hj : j < k),
          IsMinimal
            (preExists (AffineNet.Step N) (fun w => Vec.le (seq (Fin.mk j (Nat.lt_succ_of_lt hj))) w))
            (seq (Fin.mk (j + 1) (Nat.succ_lt_succ hj)))) := by
  intro k
  induction k with
  | zero =>
    intro u hu _
    have hEq : t = u := hu.2 t (Vec.le_refl t) hu.1
    refine Exists.intro (fun _ => t) (And.intro rfl (And.intro hEq (fun j hj => by omega)))
  | succ k ih =>
    intro u hu hnotEarlier
    have hnotK : Not (bcUp (AffineNet.wsts N) t k u) := hnotEarlier k (Nat.lt_succ_self k)
    have hpre : preExists (AffineNet.Step N) (bcUp (AffineNet.wsts N) t k) u := by
      cases hu.1 with
      | inl hk => exact False.elim (hnotK hk)
      | inr hp => exact hp
    match hpre with
    | Exists.intro w (And.intro hwk huw) =>
      match exists_minimal_le (bcUp (AffineNet.wsts N) t k) w hwk with
      | Exists.intro v (And.intro hvMin hvw) =>
        have hvNotEarlier : forall j, j < k -> Not (bcUp (AffineNet.wsts N) t j v) := by
          intro j hj hvj
          have hwj : bcUp (AffineNet.wsts N) t j w := bcUp_upward (AffineNet.wsts N) t j hvw hvj
          have huj1 : bcUp (AffineNet.wsts N) t (j + 1) u :=
            Or.inr (Exists.intro w (And.intro hwj huw))
          exact hnotK (bcUp_mono_le (AffineNet.wsts N) t hj huj1)
        have huMinV : IsMinimal (preExists (AffineNet.Step N) (fun z => Vec.le v z)) u := by
          refine And.intro (Exists.intro w (And.intro hvw huw)) (fun u' hu' hle => ?_)
          match hu' with
          | Exists.intro z (And.intro hvz hu'z) =>
            have hzk : bcUp (AffineNet.wsts N) t k z := bcUp_upward (AffineNet.wsts N) t k hvz hvMin.1
            exact hu.2 u' (Or.inr (Exists.intro z (And.intro hzk hu'z))) hle
        match ih v hvMin hvNotEarlier with
        | Exists.intro seq0 (And.intro hbase (And.intro htop hsteps)) =>
          let seq : Fin (k + 2) -> Vec d := fun idx =>
            if h : idx.val < k + 1 then seq0 (Fin.mk idx.val h) else u
          have hseq_lt : forall (j : Nat) (hj : j < k + 1),
              seq (Fin.mk j (Nat.lt_succ_of_lt hj)) = seq0 (Fin.mk j hj) := by
            intro j hj
            simp only [seq, hj, dite_true]
          have hseq_top : seq (Fin.mk (k + 1) (Nat.lt_succ_self (k + 1))) = u := by
            have hnot : Not (k + 1 < k + 1) := by omega
            simp only [seq, hnot, dite_false]
          refine Exists.intro seq (And.intro ?_ (And.intro hseq_top ?_))
          . rw [hseq_lt 0 (Nat.zero_lt_succ k), hbase]
          . intro j hj
            by_cases hjk : j < k
            . have hj1 : j + 1 < k + 1 := Nat.succ_lt_succ hjk
              rw [hseq_lt j (Nat.lt_succ_of_lt hjk), hseq_lt (j + 1) hj1]
              exact hsteps j hjk
            . have hjEq : j = k := by omega
              have hfin1 : Fin.mk j (Nat.lt_succ_of_lt hj) = Fin.mk k (Nat.lt_succ_of_lt (Nat.lt_succ_self k)) :=
                Fin.ext hjEq
              have hfin2 : Fin.mk (j + 1) (Nat.succ_lt_succ hj) = Fin.mk (k + 1) (Nat.lt_succ_self (k + 1)) :=
                Fin.ext (by simp only; omega)
              rw [hfin1, hfin2, hseq_lt k (Nat.lt_succ_self k), htop, hseq_top]
              exact huMinV

/-- Direct reverse direction of Claim 4.14 (independent of any stabilization bound `ell`):
any coverability pseudo-witness witnesses `Covers (AffineNet.wsts N) s t`. -/
theorem covers_of_pseudo_witness {d : Nat} {N : AffineNet d} {s t : Vec d}
    (W : CoverabilityPseudoWitness N s t) : Covers (AffineNet.wsts N) s t := by
  have hfwd : forall (m : Nat) (hm : m <= W.len),
      exists sm : Vec d,
        Vec.le (W.seq (Fin.mk (W.len - m) (by omega))) sm /\ ReachN (AffineNet.Step N) m s sm := by
    intro m
    induction m with
    | zero =>
      intro _
      refine Exists.intro s (And.intro ?_ rfl)
      have hEq : Fin.mk (W.len - 0) (by omega) = Fin.mk W.len (Nat.lt_succ_self W.len) :=
        Fin.ext (by simp)
      rw [hEq]
      exact W.top_le
    | succ m ih =>
      intro hm
      match ih (Nat.le_of_succ_le hm) with
      | Exists.intro sm (And.intro hsm hreach) =>
        let k := W.len - (m + 1)
        have hk : k < W.len := by omega
        have hstep := (W.step_min k hk).1
        have hk1Eq : Fin.mk (k + 1) (Nat.succ_lt_succ hk) = Fin.mk (W.len - m) (by omega) :=
          Fin.ext (by simp only [k]; omega)
        rw [hk1Eq] at hstep
        match hstep with
        | Exists.intro y (And.intro hky hstepY) =>
          match AffineNet.compatible N hsm hstepY with
          | Exists.intro sm' (And.intro hysm' hsmStep) =>
            exact Exists.intro sm'
              (And.intro (Vec.le_trans hky hysm') (reachN_snoc hreach hsmStep))
  match hfwd W.len (Nat.le_refl W.len) with
  | Exists.intro s0 (And.intro h0 hreach) =>
    have hEq0 : Fin.mk (W.len - W.len) (by omega) = Fin.mk 0 (Nat.zero_lt_succ W.len) :=
      Fin.ext (by simp)
    rw [hEq0, W.base_eq] at h0
    exact Exists.intro W.len
      (Exists.intro s0 (And.intro h0 (Exists.intro W.len (And.intro (Nat.le_refl W.len) hreach))))

/-- Claim 4.14: in any affine net `N` whose backward coverability sequence stabilizes at `ell`,
`s` covers `t` if and only if there exists a coverability pseudo-witness of length `ell' <= ell`. -/
theorem claim4_14_pseudo_witness_iff {d : Nat} (N : AffineNet d) (s t : Vec d) {ell : Nat}
    (hstab : forall x, bcUp (AffineNet.wsts N) t (ell + 1) x -> bcUp (AffineNet.wsts N) t ell x) :
    Covers (AffineNet.wsts N) s t <->
    exists W : CoverabilityPseudoWitness N s t, W.len <= ell := by
  constructor
  . intro hcov
    have hsEll : bcUp (AffineNet.wsts N) t ell s :=
      (bcUp_stabilize_iff (AffineNet.wsts N) t hstab).2.2 s |>.mp hcov
    match exists_least_nat_prop (fun k => bcUp (AffineNet.wsts N) t k s) ell hsEll with
    | Exists.intro ell' (And.intro hell' (And.intro hsEll' hleast)) =>
      match exists_minimal_le (bcUp (AffineNet.wsts N) t ell') s hsEll' with
      | Exists.intro u (And.intro huMin hus) =>
        have huNot : forall j, j < ell' -> Not (bcUp (AffineNet.wsts N) t j u) :=
          fun j hj huj => hleast j hj (bcUp_upward (AffineNet.wsts N) t j hus huj)
        match pseudo_witness_seq_of_min N t ell' u huMin huNot with
        | Exists.intro seq (And.intro hbase (And.intro htop hsteps)) =>
          refine Exists.intro
            { len := ell'
              seq := seq
              base_eq := hbase
              step_min := hsteps
              top_le := by rw [htop]; exact hus }
            hell'
  . intro hex
    match hex with
    | Exists.intro W _ => exact covers_of_pseudo_witness W

/-- Every configuration `t_k` along a coverability pseudo-witness satisfies
`||t_k|| <= ||t|| + k * ||N||` (by repeated application of Claim 4.8). -/
theorem pseudo_witness_norm_le {d : Nat} {N : AffineNet d} {s t : Vec d}
    (W : CoverabilityPseudoWitness N s t) :
    forall (k : Nat) (hk : k <= W.len),
      Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <= Vec.norm t + k * AffineNet.norm N := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [W.base_eq]
    simp
  | succ k ih =>
    intro hk
    have hlt : k < W.len := hk
    have hstep := claim4_8_pre_min_norm N
      (W.seq (Fin.mk k (Nat.lt_succ_of_lt hlt)))
      (W.seq (Fin.mk (k + 1) (Nat.succ_lt_succ hlt)))
      (W.step_min k hlt)
    have hprev := ih (Nat.le_of_lt hlt)
    rw [Nat.succ_mul]
    omega

/-- Unified Corollary 4.13 (`EXPSPACE` coverability witness length, coordinate-norm, and
unary bit-width bounds) for any affine net with strongly monotone backward coverability chains. -/
theorem corollary4_13_from_strong_mono {d n : Nat} (hd : 2 <= d) (hn : 2 <= n)
    (N : AffineNet d) (s t : Vec d)
    (hN : AffineNet.norm N <= n) (ht : Vec.norm t <= n)
    (hmono : forall C : DescendingChain d,
      (forall (k : Nat) (hk : k <= C.len) (v : Vec d),
        DCSet.denote (C.layer k hk) v <-> bcDown (AffineNet.wsts N) t k v) ->
      IsStronglyMonotone C) :
    Covers (AffineNet.wsts N) s t <->
    exists W : CoverabilityPseudoWitness N s t,
      W.len <= thinL (fun x => x + n) n d d + 1 /\
      W.len <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (forall (k : Nat) (hk : k <= W.len),
        Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <= (W.len + 1) * n /\
        Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <= n ^ (3 ^ d * (clog2 d + 1) + 1) /\
        Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <=
          2 ^ (clog2 n * (3 ^ d * (clog2 d + 1) + 1))) := by
  match theorem4_11_from_strong_mono hd hn N t hN ht hmono with
  | Exists.intro ell (And.intro hellL (And.intro hLpow (And.intro _ (And.intro hstab _)))) =>
    have hcl := (claim4_3_linear_bounds hd hn d).2
    constructor
    . intro hcov
      match (claim4_14_pseudo_witness_iff N s t hstab).mp hcov with
      | Exists.intro W hWlen =>
        have hWL : W.len <= thinL (fun x => x + n) n d d + 1 := Nat.le_trans hWlen hellL
        have hWpow : W.len <= n ^ (3 ^ d * (clog2 d + 1)) := Nat.le_trans hWL hLpow
        refine Exists.intro W (And.intro hWL (And.intro hWpow (fun k hk => ?_)))
        have hkn : Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <= (W.len + 1) * n := by
          have h1 := pseudo_witness_norm_le W k hk
          have h2 : k * AffineNet.norm N <= W.len * n := Nat.mul_le_mul hk hN
          rw [Nat.add_mul, Nat.one_mul]
          omega
        have hW1pow : (W.len + 1) * n <= n ^ (3 ^ d * (clog2 d + 1) + 1) := by
          have h1 : W.len + 1 <= n ^ (3 ^ d * (clog2 d + 1)) := by omega
          rw [Nat.pow_succ]
          exact Nat.mul_le_mul_right n h1
        have hnormPow : Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <=
            n ^ (3 ^ d * (clog2 d + 1) + 1) := Nat.le_trans hkn hW1pow
        have hbits : n ^ (3 ^ d * (clog2 d + 1) + 1) <=
            2 ^ (clog2 n * (3 ^ d * (clog2 d + 1) + 1)) := by
          rw [Nat.pow_mul]
          exact Nat.pow_le_pow_left (le_two_pow_clog2 n) _
        exact And.intro hkn (And.intro hnormPow (Nat.le_trans hnormPow hbits))
    . intro hex
      match hex with
      | Exists.intro W _ => exact covers_of_pseudo_witness W

/-- Corollary 4.13 (`GL_d(Q)` invertibility): coverability in invertible affine nets admits
bounded pseudo-witnesses of length `<= n ^ (3 ^ d * (clog2 d + 1))` and coordinate norm
`<= n ^ (3 ^ d * (clog2 d + 1) + 1) <= 2 ^ (clog2 n * (3 ^ d * (clog2 d + 1) + 1))`. -/
theorem corollary4_13_invertible_rat {d n : Nat} (hd : 2 <= d) (hn : 2 <= n)
    (N : AffineNet d) (s t : Vec d)
    (hN : AffineNet.norm N <= n) (ht : Vec.norm t <= n)
    (hinv : IsInvertibleRat N) :
    Covers (AffineNet.wsts N) s t <->
    exists W : CoverabilityPseudoWitness N s t,
      W.len <= thinL (fun x => x + n) n d d + 1 /\
      W.len <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (forall (k : Nat) (hk : k <= W.len),
        Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <= (W.len + 1) * n /\
        Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <= n ^ (3 ^ d * (clog2 d + 1) + 1) /\
        Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <=
          2 ^ (clog2 n * (3 ^ d * (clog2 d + 1) + 1))) :=
  corollary4_13_from_strong_mono hd hn N s t hN ht
    (fun C hden => proposition4_10_via_gl_rat N t hinv C hden)

/-- Corollary 4.13 (Leibniz determinant invertibility). -/
theorem corollary4_13_invertible_det {d n : Nat} (hd : 2 <= d) (hn : 2 <= n)
    (N : AffineNet d) (s t : Vec d)
    (hN : AffineNet.norm N <= n) (ht : Vec.norm t <= n)
    (hinv : IsInvertibleDet N) :
    Covers (AffineNet.wsts N) s t <->
    exists W : CoverabilityPseudoWitness N s t,
      W.len <= thinL (fun x => x + n) n d d + 1 /\
      W.len <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (forall (k : Nat) (hk : k <= W.len),
        Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <= (W.len + 1) * n /\
        Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <= n ^ (3 ^ d * (clog2 d + 1) + 1) /\
        Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <=
          2 ^ (clog2 n * (3 ^ d * (clog2 d + 1) + 1))) :=
  corollary4_13_from_strong_mono hd hn N s t hN ht
    (fun C hden => proposition4_10_via_leibniz_det N t hinv C hden)

/-- Corollary 4.13 specialized to strictly increasing affine nets (Remark 4.15 / Claim 4.16). -/
theorem corollary4_13_strictly_increasing {d n : Nat} (hd : 2 <= d) (hn : 2 <= n)
    (N : AffineNet d) (s t : Vec d)
    (hN : AffineNet.norm N <= n) (ht : Vec.norm t <= n)
    (hinc : IsStrictlyIncreasing N) :
    Covers (AffineNet.wsts N) s t <->
    exists W : CoverabilityPseudoWitness N s t,
      W.len <= thinL (fun x => x + n) n d d + 1 /\
      W.len <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (forall (k : Nat) (hk : k <= W.len),
        Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <= (W.len + 1) * n /\
        Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <= n ^ (3 ^ d * (clog2 d + 1) + 1) /\
        Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <=
          2 ^ (clog2 n * (3 ^ d * (clog2 d + 1) + 1))) :=
  corollary4_13_from_strong_mono hd hn N s t hN ht
    (fun C hden => omegaMonotone_implies_stronglyMonotone (claim4_16_sian_omega_monotone N t hinc C hden))

/-- Corollary 4.13 binary-encoding specialization (`||N|| <= 2^m`, `||t|| <= 2^m`, `1 <= m`, `2 <= d`):
substituting `n = 2^m` yields pseudo-witness length `<= 2 ^ (m * (3 ^ d * (clog2 d + 1)))` and
coordinate values `<= 2 ^ (m * (3 ^ d * (clog2 d + 1) + 1))` (hence `EXPSPACE` bit-width). -/
theorem corollary4_13_binary_encoding {d m : Nat} (hd : 2 <= d) (hm : 1 <= m)
    (N : AffineNet d) (s t : Vec d)
    (hN : AffineNet.norm N <= 2 ^ m) (ht : Vec.norm t <= 2 ^ m)
    (hinv : IsInvertibleRat N) :
    Covers (AffineNet.wsts N) s t <->
    exists W : CoverabilityPseudoWitness N s t,
      W.len <= 2 ^ (m * (3 ^ d * (clog2 d + 1))) /\
      (forall (k : Nat) (hk : k <= W.len),
        Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <=
          2 ^ (m * (3 ^ d * (clog2 d + 1) + 1))) := by
  have hn2 : 2 <= 2 ^ m := by
    calc
      2 = 2 ^ 1 := rfl
      _ <= 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hcor := corollary4_13_invertible_rat hd hn2 N s t hN ht hinv
  constructor
  . intro hcov
    match hcor.mp hcov with
    | Exists.intro W (And.intro _ (And.intro hlen hnorm)) =>
      rw [<- Nat.pow_mul] at hlen
      refine Exists.intro W (And.intro hlen (fun k hk => ?_))
      have h2 := (hnorm k hk).2.1
      rwa [<- Nat.pow_mul] at h2
  . intro hex
    match hex with
    | Exists.intro W _ => exact covers_of_pseudo_witness W

/-! ## Section 2: Example 4.6 and Figure 1 Negative Controls (`N_1`, `N_2`, `N_3`) -/

/-- Helper constructor for 2-dimensional natural vectors. -/
def mkVec2 (x y : Nat) : Vec 2 :=
  fun i => if i.val = 0 then x else y

/-- Helper constructor for 2-dimensional order ideals. -/
def mkIdeal2 (x y : NatOmega) : Ideal 2 :=
  fun i => if i.val = 0 then x else y

/-- Helper constructor for `2 x 2` natural matrices. -/
def mkMat2 (a b c e : Nat) : Mat 2 :=
  fun i j =>
    if i.val = 0 then (if j.val = 0 then a else b)
    else (if j.val = 0 then c else e)

/-- Helper constructor for `2 x 2` rational matrices. -/
def mkRatMat2 (a b c e : Rat) : Fin 2 -> Fin 2 -> Rat :=
  fun i j =>
    if i.val = 0 then (if j.val = 0 then a else b)
    else (if j.val = 0 then c else e)

private theorem mkVec2_0 (x y : Nat) : mkVec2 x y (Fin.mk 0 (by omega)) = x := rfl

private theorem mkVec2_1 (x y : Nat) : mkVec2 x y (Fin.mk 1 (by omega)) = y := rfl

private theorem mkIdeal2_0 (x y : NatOmega) : mkIdeal2 x y (Fin.mk 0 (by omega)) = x := rfl

private theorem mkIdeal2_1 (x y : NatOmega) : mkIdeal2 x y (Fin.mk 1 (by omega)) = y := rfl

private theorem matMulRat2_eval (A B : Fin 2 -> Fin 2 -> Rat) (i j : Fin 2) :
    matMulRat A B i j =
    A i (Fin.mk 0 (by omega)) * B (Fin.mk 0 (by omega)) j +
    A i (Fin.mk 1 (by omega)) * B (Fin.mk 1 (by omega)) j := by
  unfold matMulRat ratSumFin
  rw [show List.finRange 2 = [Fin.mk 0 (by omega), Fin.mk 1 (by omega)] from rfl]
  simp only [List.map_cons, List.map_nil, ratListSum, Rat.add_zero]

private theorem fin2_cases (i : Fin 2) :
    i = Fin.mk 0 (by omega) \/ i = Fin.mk 1 (by omega) := by
  cases i with
  | mk v hv =>
    cases v with
    | zero => exact Or.inl rfl
    | succ v' =>
      have hv0 : v' = 0 := by omega
      subst hv0
      exact Or.inr rfl

private theorem matVecMul2_eval (a b c e : Nat) (x : Vec 2) :
    matVecMul (mkMat2 a b c e) x (Fin.mk 0 (by omega)) = a * x (Fin.mk 0 (by omega)) + b * x (Fin.mk 1 (by omega)) /\
    matVecMul (mkMat2 a b c e) x (Fin.mk 1 (by omega)) = c * x (Fin.mk 0 (by omega)) + e * x (Fin.mk 1 (by omega)) := by
  constructor <;> simp [matVecMul, natSumFin, List.finRange, listSum, mkMat2]

/-- Example 4.6 net `N_1 = { ((2, 0), I_2, (0, 1)) }`, equivalent to VAS `{(-2, 1)}`. -/
def example4_6_N1 : AffineNet 2 :=
  [{ a := mkVec2 2 0, mat := Mat.id 2, b := mkVec2 0 1 }]

/-- 2-dimensional VAS `A_{div 2} = {(-2, 1)}` from Figure 1 and Section 4.2. -/
def example4_6_vas1 : VAS 2 :=
  [fun i => if i.val = 0 then (-2 : Int) else (1 : Int)]

/-- Example 4.6 net `N_2 = { ((0, 0), [[1, 1], [0, 0]], (0, 0)) }` (singular transfer net). -/
def example4_6_N2 : AffineNet 2 :=
  [{ a := mkVec2 0 0, mat := mkMat2 1 1 0 0, b := mkVec2 0 0 }]

/-- Example 4.6 net `N_3 = { ((0, 0), [[1, 1], [2, 0]], (0, 0)) }` (invertible, non-`omega`-monotone). -/
def example4_6_N3 : AffineNet 2 :=
  [{ a := mkVec2 0 0, mat := mkMat2 1 1 2 0, b := mkVec2 0 0 }]

/-- Explicit layers `D_0, ..., D_5` of Figure 1 for `N_1` and target `t = (0, 5)`. -/
def fig1Layer : Nat -> List (Ideal 2)
  | 0 => [mkIdeal2 .omega (.fin 4)]
  | 1 => [mkIdeal2 (.fin 1) (.fin 4), mkIdeal2 .omega (.fin 3)]
  | 2 => [mkIdeal2 (.fin 1) (.fin 4), mkIdeal2 (.fin 3) (.fin 3), mkIdeal2 .omega (.fin 2)]
  | 3 => [mkIdeal2 (.fin 1) (.fin 4), mkIdeal2 (.fin 3) (.fin 3),
          mkIdeal2 (.fin 5) (.fin 2), mkIdeal2 .omega (.fin 1)]
  | 4 => [mkIdeal2 (.fin 1) (.fin 4), mkIdeal2 (.fin 3) (.fin 3),
          mkIdeal2 (.fin 5) (.fin 2), mkIdeal2 (.fin 7) (.fin 1), mkIdeal2 .omega (.fin 0)]
  | _ => [mkIdeal2 (.fin 1) (.fin 4), mkIdeal2 (.fin 3) (.fin 3),
          mkIdeal2 (.fin 5) (.fin 2), mkIdeal2 (.fin 7) (.fin 1), mkIdeal2 (.fin 9) (.fin 0)]

private theorem example4_6_N1_step_iff (u v : Vec 2) :
    AffineNet.Step example4_6_N1 u v <->
    2 <= u (Fin.mk 0 (by omega)) /\
    v (Fin.mk 0 (by omega)) = u (Fin.mk 0 (by omega)) - 2 /\
    v (Fin.mk 1 (by omega)) = u (Fin.mk 1 (by omega)) + 1 := by
  unfold AffineNet.Step example4_6_N1
  constructor
  . intro hs
    match hs with
    | Exists.intro r (And.intro hr (And.intro hle hv)) =>
      simp only [List.mem_singleton] at hr
      rw [hr] at hle hv
      have h0 := hle (Fin.mk 0 (by omega))
      have hv0 := congrArg (fun f => f (Fin.mk 0 (by omega))) hv
      have hv1 := congrArg (fun f => f (Fin.mk 1 (by omega))) hv
      simp only [AffineRule.apply, Vec.add, Vec.sub, matVecMul_id, mkVec2_0, mkVec2_1] at h0 hv0 hv1
      exact And.intro h0 (And.intro (by omega) (by omega))
  . intro h
    refine Exists.intro { a := mkVec2 2 0, mat := Mat.id 2, b := mkVec2 0 1 }
      (And.intro List.mem_cons_self (And.intro ?_ ?_))
    . intro i
      cases fin2_cases i with
      | inl hi => rw [hi]; simp [mkVec2]; exact h.1
      | inr hi => rw [hi]; simp [mkVec2]
    . funext i
      cases fin2_cases i with
      | inl hi => rw [hi]; simp [AffineRule.apply, Vec.add, Vec.sub, matVecMul_id, mkVec2]; exact h.2.1
      | inr hi => rw [hi]; simp [AffineRule.apply, Vec.add, Vec.sub, matVecMul_id, mkVec2]; exact h.2.2

private theorem fig1_bcDown_formula (k : Nat) (hk : k <= 5) (v : Vec 2) :
    bcDown (AffineNet.wsts example4_6_N1) (mkVec2 0 5) k v <->
    v (Fin.mk 1 (by omega)) <= 4 /\
    (v (Fin.mk 0 (by omega)) + 2 * v (Fin.mk 1 (by omega)) <= 9 \/
     v (Fin.mk 1 (by omega)) + k <= 4) := by
  induction k generalizing v with
  | zero =>
    simp only [bcDown, AffineNet.wsts]
    constructor
    . intro hnot
      have hlt : v (Fin.mk 1 (by omega)) < 5 :=
        Classical.byContradiction fun hge => hnot (fun i => by
          cases fin2_cases i with
          | inl hi => rw [hi, mkVec2_0]; exact Nat.zero_le _
          | inr hi => rw [hi, mkVec2_1]; omega)
      exact And.intro (by omega) (Or.inr (by omega))
    . intro h hle
      have h1 := hle (Fin.mk 1 (by omega))
      rw [mkVec2_1] at h1
      omega
  | succ k ih =>
    simp only [bcDown, preForall]
    rw [ih (Nat.le_of_succ_le hk) v]
    constructor
    . intro hp
      have h1 := hp.1
      refine And.intro h1.1 ?_
      by_cases hv1 : v (Fin.mk 1 (by omega)) + (k + 1) <= 4
      . exact Or.inr hv1
      . left
        by_cases hv0 : v (Fin.mk 0 (by omega)) < 2
        . omega
        . let v' : Vec 2 := mkVec2 (v (Fin.mk 0 (by omega)) - 2) (v (Fin.mk 1 (by omega)) + 1)
          have hstep : AffineNet.Step example4_6_N1 v v' :=
            (example4_6_N1_step_iff v v').mpr (And.intro (by omega) (And.intro rfl rfl))
          have hv' := (ih (Nat.le_of_succ_le hk) v').mp (hp.2 v' hstep)
          simp only [v', mkVec2_0, mkVec2_1] at hv'
          omega
    . intro h
      refine And.intro (And.intro h.1 (by omega)) (fun y hvy => ?_)
      have hs := (example4_6_N1_step_iff v y).mp hvy
      apply (ih (Nat.le_of_succ_le hk) y).mpr
      omega

private theorem mem_mkIdeal2_iff (x y : NatOmega) (v : Vec 2) :
    Ideal.mem v (mkIdeal2 x y) <->
    NatOmega.le (.fin (v (Fin.mk 0 (by omega)))) x /\
    NatOmega.le (.fin (v (Fin.mk 1 (by omega)))) y := by
  constructor
  . intro h; exact And.intro (h (Fin.mk 0 (by omega))) (h (Fin.mk 1 (by omega)))
  . intro h i
    cases fin2_cases i with
    | inl hi => rw [hi]; exact h.1
    | inr hi => rw [hi]; exact h.2

/-- Example 4.6 (`N_1`) and Figure 1 verification: `N_1` equals the VAS `{(-2, 1)}`, is both
invertible (`det = 1`, inverse `I_2`) and strictly increasing, reproduces all six canonical
layers `D_0 supsetneq ... supsetneq D_5` of Figure 1 for `t = (0, 5)`, and stabilizes at `k = 5`. -/
theorem example4_6_N1_and_fig1 :
    (forall u v, VAS.Step example4_6_vas1 u v <-> AffineNet.Step example4_6_N1 u v) /\
    IsInvertibleDet example4_6_N1 /\
    IsInvertibleRat example4_6_N1 /\
    IsStrictlyIncreasing example4_6_N1 /\
    (forall k, k <= 5 -> IsCanonicalDecomp (fig1Layer k)) /\
    (forall k, k <= 5 -> forall v,
      DCSet.denote (fig1Layer k) v <-> bcDown (AffineNet.wsts example4_6_N1) (mkVec2 0 5) k v) /\
    (forall v, bcDown (AffineNet.wsts example4_6_N1) (mkVec2 0 5) 5 v ->
      bcDown (AffineNet.wsts example4_6_N1) (mkVec2 0 5) 6 v) := by
  have hvasEq : VAS.toAffineNet example4_6_vas1 = example4_6_N1 := by
    unfold VAS.toAffineNet example4_6_vas1 example4_6_N1
    simp only [List.map_cons, List.map_nil]
    congr 1
    unfold VAS.ruleOfVec
    congr 1
    . funext i; cases fin2_cases i with | inl hi => rw [hi]; rfl | inr hi => rw [hi]; rfl
    . funext i; cases fin2_cases i with | inl hi => rw [hi]; rfl | inr hi => rw [hi]; rfl
  have hstep : forall u v, VAS.Step example4_6_vas1 u v <-> AffineNet.Step example4_6_N1 u v := by
    intro u v
    rw [<- hvasEq]
    exact vas_toAffineNet_step_iff example4_6_vas1 u v
  have hdet : IsInvertibleDet example4_6_N1 := by
    intro r hr
    simp only [example4_6_N1, List.mem_singleton] at hr
    rw [hr]
    decide
  have hrat : IsInvertibleRat example4_6_N1 := by
    intro r hr
    simp only [example4_6_N1, List.mem_singleton] at hr
    rw [hr]
    refine Exists.intro (ratId 2) (And.intro ?_ ?_) <;>
      (funext i j
       cases fin2_cases i <;> cases fin2_cases j <;>
       simp_all [matMulRat2_eval, matToRat, Mat.id, ratId,
         show Rat.ofInt 0 = 0 from rfl, show Rat.ofInt 1 = 1 from rfl,
         Rat.mul_zero, Rat.mul_one, Rat.add_zero, Rat.zero_add])
  have hinc : IsStrictlyIncreasing example4_6_N1 := by
    rw [<- hvasEq]
    exact vas_toAffineNet_strictlyIncreasing example4_6_vas1
  have hcan : forall k, k <= 5 -> IsCanonicalDecomp (fig1Layer k) := by
    intro k hk
    have hcases : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    ( constructor
      . decide
      . intro I hI J hJ hle
        simp only [fig1Layer, List.mem_cons, List.not_mem_nil, or_false] at hI hJ
        rcases hI with rfl | rfl | rfl | rfl | rfl <;>
        rcases hJ with rfl | rfl | rfl | rfl | rfl <;>
        try rfl
        all_goals
          ( have h0 := hle (Fin.mk 0 (by omega))
            have h1 := hle (Fin.mk 1 (by omega))
            simp [mkIdeal2, NatOmega.le] at h0 h1
            try omega ) )
  have hden : forall k, k <= 5 -> forall v,
      DCSet.denote (fig1Layer k) v <-> bcDown (AffineNet.wsts example4_6_N1) (mkVec2 0 5) k v := by
    intro k hk v
    rw [fig1_bcDown_formula k hk v]
    have hcases : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    ( simp [DCSet.denote, fig1Layer, mem_mkIdeal2_iff, NatOmega.le]
      omega )
  have hstab5 : forall v, bcDown (AffineNet.wsts example4_6_N1) (mkVec2 0 5) 5 v ->
      bcDown (AffineNet.wsts example4_6_N1) (mkVec2 0 5) 6 v := by
    intro v hv
    refine And.intro hv (fun y hvy => ?_)
    have h5 := (fig1_bcDown_formula 5 (Nat.le_refl 5) v).mp hv
    have hs := (example4_6_N1_step_iff v y).mp hvy
    exact (fig1_bcDown_formula 5 (Nat.le_refl 5) y).mpr (by omega)
  exact And.intro hstep (And.intro hdet (And.intro hrat
    (And.intro hinc (And.intro hcan (And.intro hden hstab5)))))

/-- Example 4.6 (`N_2`) negative control: `A = [[1, 1], [0, 0]]` is singular under both
`leibnizDet = 0` and non-existence of any rational right inverse, and drops ideal dimension from
`2` to `1` via `(omega, omega) ~>_{N_2} (omega, 0)`. -/
theorem example4_6_N2_singular_and_dim_drop :
    leibnizDet (matToInt (mkMat2 1 1 0 0)) = 0 /\
    Not (exists B : Fin 2 -> Fin 2 -> Rat, matMulRat (matToRat (mkMat2 1 1 0 0)) B = ratId 2) /\
    Not (IsInvertibleDet example4_6_N2) /\
    Not (IsInvertibleRat example4_6_N2) /\
    Ideal.postIdeals example4_6_N2 (Ideal.top 2) = [mkIdeal2 .omega (.fin 0)] /\
    (Ideal.top 2).dim = 2 /\
    (mkIdeal2 .omega (.fin 0)).dim = 1 := by
  have hdet0 : leibnizDet (matToInt (mkMat2 1 1 0 0)) = 0 := by decide
  have hnoInv : Not (exists B : Fin 2 -> Fin 2 -> Rat, matMulRat (matToRat (mkMat2 1 1 0 0)) B = ratId 2) := by
    intro hex
    match hex with
    | Exists.intro B hAB =>
      have h11 : matMulRat (matToRat (mkMat2 1 1 0 0)) B (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega)) =
          ratId 2 (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega)) :=
        congrArg (fun M => M (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega))) hAB
      have hlhs : matMulRat (matToRat (mkMat2 1 1 0 0)) B (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega)) = 0 := by
        rw [matMulRat2_eval]
        have h10 : matToRat (mkMat2 1 1 0 0) (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega)) = 0 := rfl
        have h11' : matToRat (mkMat2 1 1 0 0) (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega)) = 0 := rfl
        rw [h10, h11', Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
      have hrhs : ratId 2 (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega)) = 1 := rfl
      rw [hlhs, hrhs] at h11
      exact (show Not ((0 : Rat) = 1) by decide) h11
  have hnotDet : Not (IsInvertibleDet example4_6_N2) := fun h =>
    h { a := mkVec2 0 0, mat := mkMat2 1 1 0 0, b := mkVec2 0 0 } List.mem_cons_self hdet0
  have hnotRat : Not (IsInvertibleRat example4_6_N2) := fun h =>
    match h { a := mkVec2 0 0, mat := mkMat2 1 1 0 0, b := mkVec2 0 0 } List.mem_cons_self with
    | Exists.intro B (And.intro hAB _) => hnoInv (Exists.intro B hAB)
  have hpost : Ideal.postIdeals example4_6_N2 (Ideal.top 2) = [mkIdeal2 .omega (.fin 0)] := by
    have happ : Ideal.applyRule { a := mkVec2 0 0, mat := mkMat2 1 1 0 0, b := mkVec2 0 0 } (Ideal.top 2) =
        mkIdeal2 .omega (.fin 0) := by
      funext i
      cases fin2_cases i with
      | inl hi => rw [hi]; decide
      | inr hi => rw [hi]; decide
    unfold Ideal.postIdeals example4_6_N2
    have hdec : decide (Ideal.mem (mkVec2 0 0) (Ideal.top 2)) = true :=
      decide_eq_true (ideal_mem_top (mkVec2 0 0))
    simp only [List.filter_cons, hdec, ite_true, List.filter_nil, List.map_cons, List.map_nil, happ]
    decide
  exact And.intro hdet0 (And.intro hnoInv (And.intro hnotDet (And.intro hnotRat
    (And.intro hpost (And.intro (by decide) (by decide))))))

/-- Explicit rational inverse `[[0, 1/2], [1, -1/2]]` of the matrix `[[1, 1], [2, 0]]` in `N_3`. -/
def example4_6_N3_inv : Fin 2 -> Fin 2 -> Rat :=
  mkRatMat2 0 (Rat.inv 2) 1 (-(Rat.inv 2))

/-- Concrete backward coverability chain `D_0 supsetneq D_1 supsetneq D_2` for `N_3` at
target `t = (3, 5)`: `D_0 = {(2, omega), (omega, 4)}`, `D_1 = {(2, omega)}`,
`D_2 = {(0, 2), (1, 1), (2, 0)}`. -/
def example4_6_N3_layers : Fin 3 -> List (Ideal 2)
  | Fin.mk 0 _ => [mkIdeal2 (.fin 2) .omega, mkIdeal2 .omega (.fin 4)]
  | Fin.mk 1 _ => [mkIdeal2 (.fin 2) .omega]
  | Fin.mk 2 _ => [mkIdeal2 (.fin 0) (.fin 2), mkIdeal2 (.fin 1) (.fin 1), mkIdeal2 (.fin 2) (.fin 0)]

private theorem example4_6_N3_step_iff (u v : Vec 2) :
    AffineNet.Step example4_6_N3 u v <->
    v (Fin.mk 0 (by omega)) = u (Fin.mk 0 (by omega)) + u (Fin.mk 1 (by omega)) /\
    v (Fin.mk 1 (by omega)) = 2 * u (Fin.mk 0 (by omega)) := by
  unfold AffineNet.Step example4_6_N3
  constructor
  . intro hs
    match hs with
    | Exists.intro r (And.intro hr (And.intro _ hv)) =>
      simp only [List.mem_singleton] at hr
      rw [hr] at hv
      have hm := matVecMul2_eval 1 1 2 0 (Vec.sub u (mkVec2 0 0))
      have hv0 := congrArg (fun f => f (Fin.mk 0 (by omega))) hv
      have hv1 := congrArg (fun f => f (Fin.mk 1 (by omega))) hv
      simp only [AffineRule.apply, Vec.add, hm.1, hm.2, Vec.sub, mkVec2_0, mkVec2_1] at hv0 hv1
      omega
  . intro h
    refine Exists.intro { a := mkVec2 0 0, mat := mkMat2 1 1 2 0, b := mkVec2 0 0 }
      (And.intro List.mem_cons_self (And.intro (fun i => by cases fin2_cases i <;> simp_all [mkVec2]) ?_))
    have hm := matVecMul2_eval 1 1 2 0 (Vec.sub u (mkVec2 0 0))
    funext i
    cases fin2_cases i with
    | inl hi => rw [hi]; simp only [AffineRule.apply, Vec.add, hm.1, Vec.sub, mkVec2_0, mkVec2_1]; omega
    | inr hi => rw [hi]; simp only [AffineRule.apply, Vec.add, hm.2, Vec.sub, mkVec2_0, mkVec2_1]; omega

/-- Construct `DescendingChain 2` for `N_3` at target `t = (3, 5)` (`len = 2`). -/
def example4_6_N3_chain : DescendingChain 2 :=
  { len := 2
    sets := example4_6_N3_layers
    canonical := fun k => by
      cases k with
      | mk v hv =>
        have hcases : v = 0 \/ v = 1 \/ v = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;>
        ( dsimp only [example4_6_N3_layers]
          constructor
          . decide
          . intro I hI J hJ hle
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hI hJ
            rcases hI with rfl | rfl | rfl <;>
            rcases hJ with rfl | rfl | rfl <;>
            try rfl
            all_goals
              ( have h0 := hle (Fin.mk 0 (by omega))
                have h1 := hle (Fin.mk 1 (by omega))
                simp [mkIdeal2, NatOmega.le] at h0 h1
                try omega ) )
    desc := fun k hk v hv => by
      have hcases : k = 0 \/ k = 1 := by omega
      rcases hcases with rfl | rfl <;>
      ( simp [DCSet.denote, example4_6_N3_layers, mem_mkIdeal2_iff, NatOmega.le] at hv |-
        omega )
    strict := fun k hk => by
      have hcases : k = 0 \/ k = 1 := by omega
      rcases hcases with rfl | rfl
      . refine Exists.intro (mkVec2 3 4) ?_
        simp [DCSet.denote, example4_6_N3_layers, mem_mkIdeal2_iff, NatOmega.le, mkVec2]
      . refine Exists.intro (mkVec2 0 3) ?_
        simp [DCSet.denote, example4_6_N3_layers, mem_mkIdeal2_iff, NatOmega.le, mkVec2] }

/-- Example 4.6 (`N_3`) separation witness: `N_3` is invertible (`det = -2 != 0` and explicit
inverse `[[0, 1/2], [1, -1/2]]` over `Rat`), swaps the infinite coordinate via
`(2, omega) ~>_{N_3} (omega, 4)`, and its backward coverability chain `example4_6_N3_chain` at
`t = (3, 5)` is strongly monotone yet NOT `omega`-monotone. -/
theorem example4_6_N3_invertible_strongly_not_omega_monotone :
    leibnizDet (matToInt (mkMat2 1 1 2 0)) = -2 /\
    matMulRat (matToRat (mkMat2 1 1 2 0)) example4_6_N3_inv = ratId 2 /\
    matMulRat example4_6_N3_inv (matToRat (mkMat2 1 1 2 0)) = ratId 2 /\
    IsInvertibleDet example4_6_N3 /\
    IsInvertibleRat example4_6_N3 /\
    Ideal.postIdeals example4_6_N3 (mkIdeal2 (.fin 2) .omega) = [mkIdeal2 .omega (.fin 4)] /\
    (forall (k : Nat) (hk : k <= example4_6_N3_chain.len) (v : Vec 2),
      DCSet.denote (example4_6_N3_chain.layer k hk) v <->
      bcDown (AffineNet.wsts example4_6_N3) (mkVec2 3 5) k v) /\
    IsStronglyMonotone example4_6_N3_chain /\
    Not (IsOmegaMonotone example4_6_N3_chain) := by
  have hdet : leibnizDet (matToInt (mkMat2 1 1 2 0)) = -2 := by decide
  have h2inv : (2 : Rat) * Rat.inv 2 = 1 := Rat.mul_inv_cancel 2 (by decide)
  have hinv2 : Rat.inv 2 * (2 : Rat) = 1 := Rat.inv_mul_cancel 2 (by decide)
  have h2neginv : (2 : Rat) * (-Rat.inv 2) = -1 := by rw [Rat.mul_neg, h2inv]
  have hneginv2 : (-Rat.inv 2) * (2 : Rat) = -1 := by rw [Rat.neg_mul, hinv2]
  have hAB : matMulRat (matToRat (mkMat2 1 1 2 0)) example4_6_N3_inv = ratId 2 := by
    funext i j
    cases fin2_cases i <;> cases fin2_cases j <;>
      simp_all [matMulRat2_eval, matToRat, mkMat2, example4_6_N3_inv, mkRatMat2, ratId,
        show Rat.ofInt 0 = 0 from rfl, show Rat.ofInt 1 = 1 from rfl, show Rat.ofInt 2 = 2 from rfl,
        Rat.mul_zero, Rat.zero_mul, Rat.mul_one, Rat.one_mul, Rat.add_zero, Rat.zero_add, Rat.add_neg_cancel]
  have hBA : matMulRat example4_6_N3_inv (matToRat (mkMat2 1 1 2 0)) = ratId 2 := by
    funext i j
    cases fin2_cases i <;> cases fin2_cases j <;>
      simp_all [matMulRat2_eval, matToRat, mkMat2, example4_6_N3_inv, mkRatMat2, ratId,
        show Rat.ofInt 0 = 0 from rfl, show Rat.ofInt 1 = 1 from rfl, show Rat.ofInt 2 = 2 from rfl,
        Rat.mul_zero, Rat.mul_one, Rat.add_zero, Rat.zero_add, Rat.add_neg_cancel]
  have hinvDet : IsInvertibleDet example4_6_N3 := by
    intro r hr
    simp only [example4_6_N3, List.mem_singleton] at hr
    rw [hr, hdet]
    decide
  have hinvRat : IsInvertibleRat example4_6_N3 := by
    intro r hr
    simp only [example4_6_N3, List.mem_singleton] at hr
    rw [hr]
    exact Exists.intro example4_6_N3_inv (And.intro hAB hBA)
  have hpost : Ideal.postIdeals example4_6_N3 (mkIdeal2 (.fin 2) .omega) = [mkIdeal2 .omega (.fin 4)] := by
    have ha : Ideal.mem (mkVec2 0 0) (mkIdeal2 (.fin 2) .omega) := by
      intro i; cases fin2_cases i <;> simp_all [mkVec2, mkIdeal2, NatOmega.le]
    have happ : Ideal.applyRule { a := mkVec2 0 0, mat := mkMat2 1 1 2 0, b := mkVec2 0 0 }
        (mkIdeal2 (.fin 2) .omega) = mkIdeal2 .omega (.fin 4) := by
      funext i
      cases fin2_cases i with
      | inl hi => rw [hi]; decide
      | inr hi => rw [hi]; decide
    unfold Ideal.postIdeals example4_6_N3
    have hdec : decide (Ideal.mem (mkVec2 0 0) (mkIdeal2 (.fin 2) .omega)) = true := decide_eq_true ha
    simp only [List.filter_cons, hdec, ite_true, List.filter_nil, List.map_cons, List.map_nil, happ]
    decide
  have hbc0 : forall v : Vec 2,
      bcDown (AffineNet.wsts example4_6_N3) (mkVec2 3 5) 0 v <->
      v (Fin.mk 0 (by omega)) <= 2 \/ v (Fin.mk 1 (by omega)) <= 4 := by
    intro v
    simp only [bcDown, AffineNet.wsts]
    constructor
    . intro hnot
      exact Classical.byContradiction fun hno =>
        hnot (fun i => by
          cases fin2_cases i with
          | inl hi => rw [hi, mkVec2_0]; omega
          | inr hi => rw [hi, mkVec2_1]; omega)
    . intro h hle
      have h0 := hle (Fin.mk 0 (by omega))
      have h1 := hle (Fin.mk 1 (by omega))
      rw [mkVec2_0] at h0
      rw [mkVec2_1] at h1
      omega
  have hbc1 : forall v : Vec 2,
      bcDown (AffineNet.wsts example4_6_N3) (mkVec2 3 5) 1 v <->
      v (Fin.mk 0 (by omega)) <= 2 := by
    intro v
    change bcDown (AffineNet.wsts example4_6_N3) (mkVec2 3 5) 0 v /\
      preForall (AffineNet.Step example4_6_N3) (bcDown (AffineNet.wsts example4_6_N3) (mkVec2 3 5) 0) v <-> _
    rw [hbc0 v]
    constructor
    . intro hp
      let y := mkVec2 (v (Fin.mk 0 (by omega)) + v (Fin.mk 1 (by omega))) (2 * v (Fin.mk 0 (by omega)))
      have hy : AffineNet.Step example4_6_N3 v y :=
        (example4_6_N3_step_iff v y).mpr (And.intro rfl rfl)
      have h0y := (hbc0 y).mp (hp.2 y hy)
      simp only [y, mkVec2_0, mkVec2_1] at h0y
      omega
    . intro hv0
      refine And.intro (Or.inl hv0) (fun y hvy => ?_)
      have hs := (example4_6_N3_step_iff v y).mp hvy
      exact (hbc0 y).mpr (Or.inr (by omega))
  have hbc2 : forall v : Vec 2,
      bcDown (AffineNet.wsts example4_6_N3) (mkVec2 3 5) 2 v <->
      v (Fin.mk 0 (by omega)) + v (Fin.mk 1 (by omega)) <= 2 := by
    intro v
    change bcDown (AffineNet.wsts example4_6_N3) (mkVec2 3 5) 1 v /\
      preForall (AffineNet.Step example4_6_N3) (bcDown (AffineNet.wsts example4_6_N3) (mkVec2 3 5) 1) v <-> _
    rw [hbc1 v]
    constructor
    . intro hp
      let y := mkVec2 (v (Fin.mk 0 (by omega)) + v (Fin.mk 1 (by omega))) (2 * v (Fin.mk 0 (by omega)))
      have hy : AffineNet.Step example4_6_N3 v y :=
        (example4_6_N3_step_iff v y).mpr (And.intro rfl rfl)
      have h1y := (hbc1 y).mp (hp.2 y hy)
      simp only [y, mkVec2_0] at h1y
      exact h1y
    . intro hsum
      refine And.intro (by omega) (fun y hvy => ?_)
      have hs := (example4_6_N3_step_iff v y).mp hvy
      exact (hbc1 y).mpr (by omega)
  have hden : forall (k : Nat) (hk : k <= example4_6_N3_chain.len) (v : Vec 2),
      DCSet.denote (example4_6_N3_chain.layer k hk) v <->
      bcDown (AffineNet.wsts example4_6_N3) (mkVec2 3 5) k v := by
    intro k hk v
    have hcases : k = 0 \/ k = 1 \/ k = 2 := by change k <= 2 at hk; omega
    rcases hcases with rfl | rfl | rfl
    . rw [hbc0 v]
      simp only [DescendingChain.layer, example4_6_N3_chain, DCSet.denote, example4_6_N3_layers,
        List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        mem_mkIdeal2_iff, NatOmega.le, true_and, and_true]
    . rw [hbc1 v]
      simp only [DescendingChain.layer, example4_6_N3_chain, DCSet.denote, example4_6_N3_layers,
        List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, mem_mkIdeal2_iff, NatOmega.le,
        and_true]
    . rw [hbc2 v]
      simp only [DescendingChain.layer, example4_6_N3_chain, DCSet.denote, example4_6_N3_layers,
        List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        mem_mkIdeal2_iff, NatOmega.le]
      omega
  have hsm : IsStronglyMonotone example4_6_N3_chain :=
    proposition4_10_via_gl_rat example4_6_N3 (mkVec2 3 5) hinvRat example4_6_N3_chain hden
  have hnotOm : Not (IsOmegaMonotone example4_6_N3_chain) := by
    intro hom
    have hprop1 : IsProperAt example4_6_N3_chain 1 (by decide) (mkIdeal2 (.fin 2) .omega) := by
      refine And.intro List.mem_cons_self (fun hmem => ?_)
      simp only [DescendingChain.layer, example4_6_N3_chain, example4_6_N3_layers,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hEq | hEq | hEq <;>
      ( have h1 := congrArg (fun f => f (Fin.mk 1 (by omega))) hEq
        simp [mkIdeal2] at h1 )
    match hom 0 (by decide) (mkIdeal2 (.fin 2) .omega) hprop1 with
    | Exists.intro J (And.intro hJprop hsub) =>
      have hJmem := hJprop.1
      simp only [DescendingChain.layer, example4_6_N3_chain, example4_6_N3_layers,
        List.mem_cons, List.not_mem_nil, or_false] at hJmem
      cases hJmem with
      | inl hEq =>
        rw [hEq] at hJprop
        exact hJprop.2 List.mem_cons_self
      | inr hEq =>
        have hbad := hsub (Fin.mk 1 (by omega)) (by decide)
        rw [hEq] at hbad
        simp [Ideal.isOmega, mkIdeal2, NatOmega.isOmega] at hbad
  exact And.intro hdet (And.intro hAB (And.intro hBA (And.intro hinvDet (And.intro hinvRat
    (And.intro hpost (And.intro hden (And.intro hsm hnotOm)))))))

/-! ## Section 3: Machine-Checked Boundary and Errata Witnesses -/

/-- Witness for the zero-scaling boundary in `NatOmega`: `0 * omega = 0` is required so that
`Ideal.applyRule` matches `down(Post_exists(I))`; under `N_2`, `(0, 1)` does not belong to
`down(Post_exists(N^2))`, refuting `0 * omega = omega`. -/
theorem natOmega_zero_scaling_witness :
    NatOmega.scaleNat 0 .omega = .fin 0 /\
    (forall c : Nat, 0 < c -> NatOmega.scaleNat c .omega = .omega) /\
    Not (downClose Vec.le (postExists (AffineNet.Step example4_6_N2) (fun x => Ideal.mem x (Ideal.top 2)))
      (mkVec2 0 1)) /\
    Ideal.mem (mkVec2 0 1) (Ideal.top 2) := by
  refine And.intro rfl (And.intro (fun _ hc => NatOmega.scaleNat_pos_omega hc) (And.intro ?_ (ideal_mem_top _)))
  intro hdown
  match hdown with
  | Exists.intro z (And.intro (Exists.intro x (And.intro _ (Exists.intro r (And.intro hr (And.intro _ hz))))) hle) =>
    simp only [example4_6_N2, List.mem_singleton] at hr
    rw [hr] at hz
    have h1 := hle (Fin.mk 1 (by omega))
    have hz1 := congrArg (fun f => f (Fin.mk 1 (by omega))) hz
    have hm := matVecMul2_eval 1 1 0 0 (Vec.sub x (mkVec2 0 0))
    simp only [AffineRule.apply, Vec.add, hm.2, mkVec2_1] at hz1 h1
    omega

/-- Witness for the zero-target norm boundary in Lemma 3.8 / Proposition 4.7: at `t = 0`,
`||D_0|| = 0 > -1 = ||t|| - 1` over `Z`, while `||D_0|| <= ||t||` holds unconditionally and
`||D_0|| + 1 <= ||t||` holds whenever `0 < ||t||`. -/
theorem zero_target_norm_boundary_witness (d : Nat) :
    Int.ofNat (Vec.norm (Vec.zero d)) - 1 < Int.ofNat (DCSet.norm (DCSet.complFilter (Vec.zero d))) /\
    (forall t : Vec d, DCSet.norm (DCSet.complFilter t) <= Vec.norm t) /\
    (forall t : Vec d, 0 < Vec.norm t -> DCSet.norm (DCSet.complFilter t) + 1 <= Vec.norm t) := by
  have hb := lem3_8_part1_zero_boundary d
  refine And.intro ?_ (And.intro lem3_8_part1_norm_le (fun _ hpos => lem3_8_part1_norm_lt hpos))
  rw [hb.2.1, hb.2.2]
  decide

/-- Unified bundle of all five formal boundary and correction witnesses across Sections 3 and 4. -/
theorem schmitzS24_five_errata_witnesses :
    (IsCanonicalDecomp example3_9_D_repaired /\
      Not (IsCanonicalDecomp example3_9_D_printed) /\
      example3_9_I4_printed = example3_9_I3) /\
    (2 ^ (3 ^ 0 * (clog2 1 + 1)) < thinL (fun x => x + 2) 2 1 0 + 4) /\
    (NatOmega.scaleNat 0 .omega = .fin 0 /\
      Not (downClose Vec.le (postExists (AffineNet.Step example4_6_N2) (fun x => Ideal.mem x (Ideal.top 2)))
        (mkVec2 0 1))) /\
    (geomSum3 0 < 3 ^ 0 + 3 ^ 0 /\
      forall d i : Nat, (i + 1) * (clog2 d + 1) + 1 + geomSum3 i * (clog2 d + 1) <= 3 ^ (i + 1) * (clog2 d + 1)) /\
    (forall d : Nat,
      Int.ofNat (Vec.norm (Vec.zero d)) - 1 < Int.ofNat (DCSet.norm (DCSet.complFilter (Vec.zero d))) /\
      (forall t : Vec d, DCSet.norm (DCSet.complFilter t) <= Vec.norm t)) :=
  And.intro
    (And.intro example3_9_repaired.1 (And.intro example3_9_printed_typo.2.1 example3_9_printed_typo.1))
    (And.intro claim4_3_guard_needed_at_d1
      (And.intro (And.intro natOmega_zero_scaling_witness.1 natOmega_zero_scaling_witness.2.2.1)
        (And.intro (And.intro claim4_3_paper_intermediate_fails_at_zero claim4_3_exponent_repair)
          (fun d => And.intro (zero_target_norm_boundary_witness d).1 (zero_target_norm_boundary_witness d).2.1))))

/-! ## Section 4: Unified Cover-to-Cover Formalization Atlas -/

/-- Master atlas structure certifying every main result of Schmitz and Schutze (ICALP 2024):
Remarks 3.1 & 3.3, Lemma 3.4, Theorem 3.6, Corollary 3.7, Proposition 3.8, repaired Example 3.9,
Fact 4.1, Theorem 4.2, Claim 4.3, Corollary 4.5, Example 4.6 (`N_1`, `N_2`, `N_3`) & Figure 1,
Proposition 4.7, Claim 4.8, Fact 4.9, Proposition 4.10 (both Leibniz determinant and `GL_d(Q)`
Gaussian elimination), Theorem 4.11, Corollary 4.12, Corollary 4.13, Claim 4.14, and Claim 4.16. -/
structure SchmitzS24Atlas : Prop where
  -- Remark 3.3: cardinality of thin order ideals `|Idl_thin(N^d)| <= 1 + L_d`.
  remark3_3 : forall (g : Nat -> Nat) (n0 d : Nat), (allThinIdeals g n0 d).length <= 1 + thinL g n0 d d
  -- Lemma 3.4: every proper ideal at step `ell` is thin and satisfies `ell <= L_{fdim(I)}`.
  lemma3_4 : forall {d : Nat} {g : Nat -> Nat}, IsControl g -> forall (n0 : Nat) {C : DescendingChain d},
    IsControlled g n0 C -> IsStronglyMonotone C ->
    forall {ell : Nat} (hell : ell < C.len) {I : Ideal d}, IsProperAt C ell hell I ->
      IsThin g n0 I /\ ell <= thinL g n0 d I.fdim
  -- Theorem 3.6: strongly monotone `(g, n0)`-controlled descending chains have length `<= L_d + 1`.
  theorem3_6 : forall {d : Nat} {g : Nat -> Nat}, IsControl g -> forall (n0 : Nat) {C : DescendingChain d},
    IsControlled g n0 C -> IsStronglyMonotone C -> C.len <= thinL g n0 d d + 1
  -- Corollary 3.7: every ideal in every layer of a controlled strongly monotone chain is thin.
  corollary3_7 : forall {d : Nat} {g : Nat -> Nat}, IsControl g -> forall (n0 : Nat) {C : DescendingChain d},
    IsControlled g n0 C -> IsStronglyMonotone C ->
    forall {k : Nat} (hk : k <= C.len) {I : Ideal d}, Membership.mem (C.layer k hk) I -> IsThin g n0 I
  -- Proposition 3.8: minimal elements of `N^d \ D` are nearly thin whenever `D` consists of thin ideals.
  proposition3_8 : forall {d : Nat} {g : Nat -> Nat}, IsControl g -> forall (n0 : Nat) {D : List (Ideal d)},
    (forall I, Membership.mem D I -> IsThin g n0 I) ->
    forall {v : Vec d}, IsMinimal (fun u => Not (DCSet.denote D u)) v -> IsNearlyThin g n0 v
  -- Theorem 4.2 (VAS): backward coverability terminates in `<= L_d + 1 <= n ^ (3 ^ d * (clog2 d + 1))`.
  theorem4_2_vas : forall {d n : Nat}, 2 <= d -> 2 <= n -> forall (A : VAS d) (t : Vec d),
    VAS.norm A <= n -> Vec.norm t <= n ->
    exists ell : Nat,
      ell <= thinL (fun x => x + n) n d d + 1 /\
      thinL (fun x => x + n) n d d + 1 <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (forall s : Vec d, Covers (VAS.wsts A) s t <-> bcUp (VAS.wsts A) t ell s)
  -- Corollary 4.5 (VAS): primal minimal basis and dual canonical ideal bounds `<= n ^ (3 ^ d * (clog2 d + 1))`.
  corollary4_5_vas : forall {d n : Nat}, 2 <= d -> 2 <= n -> d <= n -> forall (A : VAS d) (t : Vec d),
    VAS.norm A <= n -> Vec.norm t <= n -> forall k : Nat,
      (anBackDown (VAS.toAffineNet A) t k).length <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (anBackMinBasis (VAS.toAffineNet A) t k).length <= n ^ (3 ^ d * (clog2 d + 1))
  -- Proposition 4.7: affine net backward coverability chains are `(fun x => x + ||N||, ||t||)`-controlled.
  proposition4_7 : forall {d : Nat} (N : AffineNet d) (t : Vec d) (C : DescendingChain d),
    (forall (k : Nat) (hk : k <= C.len) (v : Vec d),
      DCSet.denote (C.layer k hk) v <-> bcDown (AffineNet.wsts N) t k v) ->
    IsControlled (fun x => x + AffineNet.norm N) (Vec.norm t) C
  -- Proposition 4.10 (both proofs): invertible affine nets induce strongly monotone chains.
  proposition4_10_det : forall {d : Nat} (N : AffineNet d) (t : Vec d), IsInvertibleDet N ->
    forall C : DescendingChain d,
      (forall (k : Nat) (hk : k <= C.len) (v : Vec d),
        DCSet.denote (C.layer k hk) v <-> bcDown (AffineNet.wsts N) t k v) ->
      IsStronglyMonotone C
  proposition4_10_rat : forall {d : Nat} (N : AffineNet d) (t : Vec d), IsInvertibleRat N ->
    forall C : DescendingChain d,
      (forall (k : Nat) (hk : k <= C.len) (v : Vec d),
        DCSet.denote (C.layer k hk) v <-> bcDown (AffineNet.wsts N) t k v) ->
      IsStronglyMonotone C
  -- Theorem 4.11: stabilization bound `ell <= L_d + 1 <= n ^ (3 ^ d * (clog2 d + 1))` for invertible affine nets.
  theorem4_11 : forall {d n : Nat}, 2 <= d -> 2 <= n -> forall (N : AffineNet d) (t : Vec d),
    AffineNet.norm N <= n -> Vec.norm t <= n -> IsInvertibleRat N ->
    exists ell : Nat,
      ell <= thinL (fun x => x + n) n d d + 1 /\
      thinL (fun x => x + n) n d d + 1 <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (forall s : Vec d, Covers (AffineNet.wsts N) s t <-> bcUp (AffineNet.wsts N) t ell s)
  -- Corollary 4.12: primal/dual basis size, norm, and enumeration-step correctness.
  corollary4_12 : forall {d n : Nat}, 2 <= d -> 2 <= n -> d <= n -> forall (N : AffineNet d) (t : Vec d),
    AffineNet.norm N <= n -> Vec.norm t <= n -> IsInvertibleRat N -> forall k : Nat,
      (anBackDown N t k).length <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (anBackMinBasis N t k).length <= n ^ (3 ^ d * (clog2 d + 1)) /\
      (forall v, Membership.mem (anPrimalEnumStep N n (anBackMinBasis N t k)) v <->
        IsMinimal (bcUp (AffineNet.wsts N) t (k + 1)) v) /\
      (forall I, Membership.mem (anDualEnumStep N n (anBackDown N t k)) I <->
        Membership.mem (anBackDown N t (k + 1)) I)
  -- Corollary 4.13 & Claim 4.14: `EXPSPACE` pseudo-witness length and binary-encoding bit-width bounds.
  corollary4_13_binary : forall {d m : Nat}, 2 <= d -> 1 <= m ->
    forall (N : AffineNet d) (s t : Vec d),
      AffineNet.norm N <= 2 ^ m -> Vec.norm t <= 2 ^ m -> IsInvertibleRat N ->
      (Covers (AffineNet.wsts N) s t <->
        exists W : CoverabilityPseudoWitness N s t,
          W.len <= 2 ^ (m * (3 ^ d * (clog2 d + 1))) /\
          (forall (k : Nat) (hk : k <= W.len),
            Vec.norm (W.seq (Fin.mk k (Nat.lt_succ_of_le hk))) <=
              2 ^ (m * (3 ^ d * (clog2 d + 1) + 1))))
  -- Claim 4.16: strictly increasing affine nets induce `omega`-monotone chains.
  claim4_16 : forall {d : Nat} (N : AffineNet d) (t : Vec d), IsStrictlyIncreasing N ->
    forall C : DescendingChain d,
      (forall (k : Nat) (hk : k <= C.len) (v : Vec d),
        DCSet.denote (C.layer k hk) v <-> bcDown (AffineNet.wsts N) t k v) ->
      IsOmegaMonotone C
  -- Example 4.6 negative controls (`N_2` singular dim-drop and `N_3` strongly but not `omega`-monotone).
  example4_6_controls :
    Not (IsInvertibleRat example4_6_N2) /\
    Ideal.postIdeals example4_6_N2 (Ideal.top 2) = [mkIdeal2 .omega (.fin 0)] /\
    IsInvertibleRat example4_6_N3 /\
    IsStronglyMonotone example4_6_N3_chain /\
    Not (IsOmegaMonotone example4_6_N3_chain)

/-- Complete machine-checked certificate inhabiting `SchmitzS24Atlas`. -/
theorem schmitzS24_atlas : SchmitzS24Atlas :=
  { remark3_3 := remark3_3_all_thin_card
    lemma3_4 := fun hg n0 _ hctrl hmono _ hell _ hprop => lemma3_4_thinness hg n0 hctrl hmono hell hprop
    theorem3_6 := fun hg n0 _ hctrl hmono => theorem3_6_length_bound hg n0 hctrl hmono
    corollary3_7 := fun hg n0 _ hctrl hmono _ hk _ hmem =>
      corollary3_7_all_ideals_thin hg n0 hctrl hmono hk hmem
    proposition3_8 := fun hg n0 _ hthin _ hmin => proposition3_8_nearly_thin_filter hg n0 hthin hmin
    theorem4_2_vas := fun hd hn A t hA ht => by
      match theorem4_2_vas_termination hd hn A t hA ht with
      | Exists.intro ell (And.intro h1 (And.intro h2 (And.intro _ hcov))) =>
        exact Exists.intro ell (And.intro h1 (And.intro h2 hcov))
    corollary4_5_vas := fun hd hn hdn A t hA ht k => by
      have h := corollary4_5_vas_basis_and_ideal_bounds hd hn hdn A t hA ht k
      exact And.intro h.2.2.1 h.2.2.2.2.2
    proposition4_7 := fun N t C hden => (proposition4_7_affine_control N t C hden).2.2
    proposition4_10_det := proposition4_10_via_leibniz_det
    proposition4_10_rat := proposition4_10_via_gl_rat
    theorem4_11 := fun hd hn N t hN ht hinv => by
      match theorem4_11_invertible_rat hd hn N t hN ht hinv with
      | Exists.intro ell (And.intro h1 (And.intro h2 (And.intro _ (And.intro _ hcov)))) =>
        exact Exists.intro ell (And.intro h1 (And.intro h2 hcov))
    corollary4_12 := fun hd hn hdn N t hN ht hinv k => by
      have h := corollary4_12_invertible_rat hd hn hdn N t hN ht hinv k
      exact And.intro h.2.2.1 (And.intro h.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2))
    corollary4_13_binary := fun hd hm N s t hN ht hinv =>
      corollary4_13_binary_encoding hd hm N s t hN ht hinv
    claim4_16 := claim4_16_sian_omega_monotone
    example4_6_controls :=
      And.intro example4_6_N2_singular_and_dim_drop.2.2.2.1
        (And.intro example4_6_N2_singular_and_dim_drop.2.2.2.2.1
          (And.intro example4_6_N3_invertible_strongly_not_omega_monotone.2.2.2.2.1
            (And.intro example4_6_N3_invertible_strongly_not_omega_monotone.2.2.2.2.2.2.2.1
              example4_6_N3_invertible_strongly_not_omega_monotone.2.2.2.2.2.2.2.2))) }

end PNP.SchmitzS24CoverabilityBoundsAtlas
