/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ChistikovV19RepairingCore
import PNP.ChistikovV19TreeDerivCore
import PNP.ChistikovV19FactorRecurCore
import PNP.ChistikovV19WidthLowerBoundTheorem
import PNP.ChistikovV19OCASCCCore
import PNP.ChistikovV19OCAParikhNFATheorem

/-!
# Re-pairing Brackets and One-Counter-to-NFA Lower Bounds Atlas

Zero-Mathlib synthesis atlas (`M4`) integrating all formalized results from Dmitry Chistikov and
Mikhail Vyalyi, *"Re-pairing brackets"* (*35th ACM/IEEE LICS 2020*, pp. 312-326,
`doi:10.1145/3373718.3394752`; full 54-page version `arXiv:1904.08402v1`):

1. **Master Theorem Atlas (`Section 1`):**
   - `Theorem 1` (`wordWidth w <= Nat.log 2 w.length <= 3 * Nat.log 2 w.length`).
   - `Theorem 6` (`wordWidth w <= minTreeWidth w <= wordWidth w + 1`).
   - `Theorem 4` (`ell / 5 <= wordWidth (wordYHard ell)` for `ell >= 128`,
     `Nat.log 2 n / (8 * Nat.log 2 (Nat.log 2 n)) <= wordWidth (wordZ n)` for `n >= 2 ^ 64`).
   - `(n + 2)`-state `universalOCA n` exact Parikh-image characterization (`U_n`).
   - `Theorem 5` (width-parameterized `1-OCA -> NFA` lower bound `(2 ^ r) ^ d <= Fintype.card Q`
     and `[E1, E2]` specialization `d = (2 * wordWidth sigma - 1) / 3 - 2`).
   - `Corollary 2` (quasi-polynomial `n ^ Omega(sqrt(log n / log log n))` lower bound and
     super-polynomial separation `cor2_oca_nfa_no_poly_translation`).
2. **Kernel-Checked Negative Controls (`Section 2`, `[ChistikovV19-E1..E7, P2-1..3]`):**
   - Explicit witnesses demonstrating the necessity of each repaired proof invariant, hypothesis
     guard, parity condition, and counter-acceptance check.
-/

set_option autoImplicit false

namespace PNP.ChistikovV19RepairingBracketsAtlas

open PNP.ChistikovV19RepairingCore
open PNP.ChistikovV19TreeDerivCore
open PNP.ChistikovV19FactorRecurCore
open PNP.ChistikovV19WidthLowerBoundTheorem
open PNP.ChistikovV19OCASCCCore
open PNP.ChistikovV19OCAParikhNFATheorem
open PNP.Parikh66CFGSemilinearCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Master Theorem Bundle (`Theorems 1, 4, 5, 6` and `Corollary 2`) -/

/-- Master bundle synthesizing all core theorems of Chistikov & Vyalyi (2020):
`Theorem 1` (`wordWidth` logarithmic upper bound), `Theorem 6` (tree-derivation equivalence),
`Theorem 4` (width lower bounds for `wordYHard` and `wordZ`), `(n + 2)`-state `universalOCA`,
`Theorem 5` (width-parameterized `1-OCA -> NFA` lower bound), and `Corollary 2` (quasi-polynomial
`1-OCA -> NFA` separation). -/
structure ChistikovV19RepairingAtlas : Prop where
  -- Theorem 1 (sharpened and paper log upper bounds).
  thm1_width_upper :
    forall {w : List Bool}, IsDyck w ->
      wordWidth w <= Nat.log 2 w.length /\ wordWidth w <= 3 * Nat.log 2 w.length
  -- Theorem 6 (equivalence between repairing width and binary tree-derivation width).
  thm6_tree_width_diff :
    forall {w : List Bool}, IsDyck w ->
      wordWidth w <= minTreeWidth w /\ minTreeWidth w <= wordWidth w + 1
  -- Theorem 4 on Y(ell) (exact lower bound and asymptotic witness properties).
  thm4_wordYHard_lb :
    forall {ell : Nat}, 128 <= ell ->
      ell / 5 <= wordWidth (wordYHard ell) /\ ell / 4 <= wordWidth (wordYHard ell) + 1
  -- Theorem 4 bundled asymptotic witness for Y(ell).
  thm4_wordYHard_witness :
    forall {ell : Nat}, 128 <= ell ->
      IsDyck (wordYHard ell) /\ IsSymmetric (wordYHard ell) /\
      ell / 5 <= wordWidth (wordYHard ell) /\
      2 ^ (Nat.log 2 (ell ^ ell) * ell) <= (wordYHard ell).length /\
      (wordYHard ell).length <= 3 * (ell ^ ell) ^ ell
  -- Theorem 4 on complete binary tree words Z(n).
  thm4_wordZ_lb :
    forall {n : Nat}, 2 ^ 64 <= n ->
      Nat.log 2 n / (8 * Nat.log 2 (Nat.log 2 n)) <= wordWidth (wordZ n)
  -- Universal (n + 2)-state 1-OCA recognizing U_n.
  universal_oca_exact :
    forall (n : Nat) (hn : 2 <= n),
      Fintype.card (Fin (n + 2)) = n + 2 /\
      (forall v : ParikhVec (ocaAlphaCard n),
        InUniversalOCASet n v <->
          Exists (fun w => (universalOCA n hn).accepts w /\ parikhVec w = v))
  -- Theorem 5 (Bertrand-free GaloisField 2 r width-parameterized NFA state lower bound).
  thm5_oca_nfa_lb :
    forall {Q : Type} [Fintype Q] [DecidableEq Q]
      {n r d : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))},
      NFAHasUniversalParikhImage n A -> 2 * (n / 2) = n -> 1 <= r ->
      (2 ^ r) ^ 2 <= n / 2 - 2 ->
      forall {sigma : List Bool}, IsDyck sigma -> Not (sigma = []) ->
      sigma.length <= 2 ^ r + 2 -> d + 1 < wordWidth sigma ->
      (2 ^ r) ^ d <= Fintype.card Q
  -- Theorem 5 specialization at repaired degree cap d = (2 * w - 1) / 3 - 2.
  thm5_oca_nfa_e1_lb :
    forall {Q : Type} [Fintype Q] [DecidableEq Q]
      {n r : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))},
      NFAHasUniversalParikhImage n A -> 2 * (n / 2) = n -> 1 <= r ->
      (2 ^ r) ^ 2 <= n / 2 - 2 ->
      forall {sigma : List Bool}, IsDyck sigma -> Not (sigma = []) ->
      sigma.length <= 2 ^ r + 2 ->
      (2 ^ r) ^ ((2 * wordWidth sigma - 1) / 3 - 2) <= Fintype.card Q
  -- Corollary 2 parameterized witness.
  cor2_param_lb :
    forall {Q : Type} [Fintype Q] [DecidableEq Q]
      {ell r n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))},
      128 <= ell -> 1 <= r -> 3 * (ell ^ ell) ^ ell <= 2 ^ r ->
      2 * (n / 2) = n -> (2 ^ r) ^ 2 <= n / 2 - 2 ->
      NFAHasUniversalParikhImage n A ->
      Exists (fun hn2 : 2 <= n =>
        Fintype.card (Fin (n + 2)) = n + 2 /\
        (forall v, InUniversalOCASet n v <->
          Exists (fun w => (universalOCA n hn2).accepts w /\ parikhVec w = v)) /\
        (2 ^ r) ^ (ell / 5 - 2) <= Fintype.card Q)
  -- Corollary 2 explicit pure-Nat quasi-polynomial lower bound.
  cor2_quasipoly_lb :
    forall {Q : Type} [Fintype Q] [DecidableEq Q]
      {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))},
      2 * (n / 2) = n -> 2 ^ (2 ^ 22) <= n -> NFAHasUniversalParikhImage n A ->
      let r := Nat.log 2 (n / 2 - 2) / 2
      let ell := Nat.sqrt (Nat.log 2 n / (4 * Nat.log 2 (Nat.log 2 n)))
      Exists (fun hn2 : 2 <= n =>
        128 <= ell /\ n <= 16 * (2 ^ r) ^ 2 /\
        Fintype.card (Fin (n + 2)) = n + 2 /\
        (forall v, InUniversalOCASet n v <->
          Exists (fun w => (universalOCA n hn2).accepts w /\ parikhVec w = v)) /\
        (2 ^ r) ^ (ell / 5 - 2) <= Fintype.card Q)
  -- Corollary 2 super-polynomial separation against all polynomial degrees C.
  cor2_no_poly_sep :
    forall C : Nat,
      Exists (fun N0 : Nat =>
        forall (Q : Type) [Fintype Q] [DecidableEq Q] (n : Nat)
          (A : RS59NFA Q (Fin (ocaAlphaCard n))),
          2 * (n / 2) = n -> N0 <= n -> NFAHasUniversalParikhImage n A ->
          Exists (fun hn2 : 2 <= n =>
            Fintype.card (Fin (n + 2)) = n + 2 /\
            (forall v, InUniversalOCASet n v <->
              Exists (fun w => (universalOCA n hn2).accepts w /\ parikhVec w = v)) /\
            (n + 2) ^ C < Fintype.card Q))

/-- Verified proof of `ChistikovV19RepairingAtlas` assembling all theorems across `M1` through `M3b`. -/
theorem chistikovV19_repairing_atlas : ChistikovV19RepairingAtlas where
  thm1_width_upper := fun hw => And.intro (wordWidth_le_log2 hw) (thm1_log_upper_bound hw)
  thm6_tree_width_diff := @thm6_tree_word_width_diff
  thm4_wordYHard_lb := @thm4_wordYHard_width_lower_bound
  thm4_wordYHard_witness := @thm4_wordYHard_asymptotic_witness
  thm4_wordZ_lb := @thm4_wordZ_width_lower_bound
  universal_oca_exact := fun n hn =>
    And.intro (universalOCA_state_card n hn) (universalOCA_parikh_image n hn)
  thm5_oca_nfa_lb := @thm5_oca_nfa_width_lower_bound
  thm5_oca_nfa_e1_lb := @thm5_oca_nfa_e1_repaired_bound
  cor2_param_lb := @cor2_oca_nfa_param_witness
  cor2_quasipoly_lb := @cor2_oca_nfa_quasipoly_lower_bound
  cor2_no_poly_sep := @cor2_oca_nfa_no_poly_translation

/-! ## Section 2: Kernel-Checked Negative Controls (`[ChistikovV19-E1..E7, P2-1..3]`) -/

/-- `[ChistikovV19-E1]` negative control: choosing `d = w - 1` yields pairwise overlap upper
bound `d + 1 = w`, failing to force `< w`. Concretely, on `p = 5`, `D = {0, 1, 2, 3}`, and
`w = 3` (`d = 2`), the distinct linear functions `f1(x) = (1 + x) % 5` and
`f2(x) = (1 + 2 * x) % 5` embed into `F1, F2 <= Fin 27` (`|F1| = |F2| = 6`, endpoints `0, 26`)
with overlap `(F1 inter F2).card = 3 = w`. -/
theorem nc_e1_d_eq_w_sub_one_collision :
    (forall w : Nat, 1 <= w -> let d := w - 1; Not (d + 1 < w)) /\
    Exists (fun F1 : Finset (Fin 27) => Exists (fun F2 : Finset (Fin 27) =>
      Not (F1 = F2) /\ F1.card = 6 /\ F2.card = 6 /\
      Membership.mem F1 (0 : Fin 27) /\ Membership.mem F2 (0 : Fin 27) /\
      Membership.mem F1 (26 : Fin 27) /\ Membership.mem F2 (26 : Fin 27) /\
      (Inter.inter F1 F2).card = 3)) := by
  refine And.intro (fun w hw => by have := Nat.sub_add_cancel hw; linarith) ?_
  let F1 : Finset (Fin 27) := ({0, 2, 8, 14, 20, 26} : Finset (Fin 27))
  let F2 : Finset (Fin 27) := ({0, 2, 9, 11, 18, 26} : Finset (Fin 27))
  refine Exists.intro F1 (Exists.intro F2 ?_)
  decide

/-- `[ChistikovV19-E2]` negative control: the intermediate-step transition bound
`max b1 b2 + s2 / 2` in `Claim 43` can strictly exceed `max b1 b2` (e.g. `b1 = b2 = s2 = 2`
gives `3 > 2`), yet always satisfies `2 * (max b1 b2 + s2 / 2) <= 3 * max b1 b2` whenever
`s2 <= b2`, matching the repaired `claim43_exists_large_scc` invariant. -/
theorem nc_e2_intermediate_step_slack :
    (max 2 2 < max 2 2 + 2 / 2 /\ 2 * (max 2 2 + 2 / 2) <= 3 * max 2 2) /\
    (forall b1 b2 s2 : Nat, s2 <= b2 -> 2 * (max b1 b2 + s2 / 2) <= 3 * max b1 b2) := by
  refine And.intro (by decide) (fun b1 b2 s2 hs => ?_)
  have hdiv : 2 * (s2 / 2) <= s2 := Nat.mul_div_le s2 2
  have hmax : b2 <= max b1 b2 := le_max_right b1 b2
  linarith

private def ncE3Tree : BinTree := BinTree.one (BinTree.one BinTree.leaf)

private def ncE3Deriv : TreeDeriv ncE3Tree where
  val p :=
    if p = ([false], false) then some true
    else if p = ([false], true) then some false
    else none
  depth_valid t := by
    cases t with
    | zero => decide
    | succ t1 =>
      cases t1 with
      | zero => decide
      | succ t2 =>
        cases t2 with
        | zero => decide
        | succ k =>
          have hemp : (traversal ncE3Tree).filter (fun p => p.1.length == k + 3) = [] := by
            refine List.filter_eq_nil_iff.mpr (fun p hp => ?_)
            have hle : p.1.length <= 2 := by
              have hmem : forall q, Membership.mem (traversal ncE3Tree) q -> q.1.length <= 2 := by decide
              exact hmem p hp
            simp only [beq_iff_eq]
            intro heq
            have h32 : k + 3 <= 2 := Eq.mp (congrArg (fun x => x <= 2) heq) hle
            exact Nat.not_succ_le_self 2 (Nat.le_trans (Nat.le_add_left 3 k) h32)
          rw [hemp]
          exact Or.inl rfl

/-- `[ChistikovV19-E3]` negative control: without `DepthNotCrossedAt` across the entire
depth band `[t1, t2]`, `lemma4_raise2left` fails. On `ncE3Tree` (`i = 1, p = 3, q = 4, t1 = t2 = 1`),
`sliceWord` emits `[false]` at `[3, 4)`, `edgeSetWidth (sliceEdges ncE3Tree 1 3) <= 1`, and
`Not (DepthNotCrossedAt ncE3Tree ncE3Deriv 1 1)`, while every sub-slice of `[1, 3)` has
`wordDelta = 0 < 1`. -/
theorem nc_e3_crossing_depth_isolation :
    sliceWord ncE3Tree ncE3Deriv 3 4 = [false] /\
    edgeSetWidth (sliceEdges ncE3Tree 1 3) <= 1 /\
    Not (DepthNotCrossedAt ncE3Tree ncE3Deriv 1 1) /\
    (forall uStart uEnd : Nat, 1 <= uStart -> uStart < uEnd -> uEnd <= 3 ->
      Not ((1 : Int) <= (6 : Int) * wordDelta (sliceWord ncE3Tree ncE3Deriv uStart uEnd))) := by
  refine And.intro (by decide) (And.intro ?_ (And.intro (fun h => by
    unfold DepthNotCrossedAt at h
    rcases h with h | h <;> exact absurd h (by decide)) ?_))
  . refine edgeSetWidth_le_of_forall (fun t => ?_)
    have hcard : (sliceEdges ncE3Tree 1 3).card <= 1 := by decide
    exact le_trans (Finset.card_filter_le _ _) hcard
  . intro uStart uEnd h1 hlt h3
    cases uStart with
    | zero => exact absurd h1 (by decide)
    | succ u' =>
      cases u' with
      | zero =>
        cases uEnd with
        | zero => exact absurd hlt (by decide)
        | succ v1 =>
          cases v1 with
          | zero => exact absurd hlt (by decide)
          | succ v2 =>
            cases v2 with
            | zero => decide
            | succ v3 =>
              cases v3 with
              | zero => decide
              | succ _ => exact absurd h3 (by linarith)
      | succ u'' =>
        cases u'' with
        | zero =>
          cases uEnd with
          | zero => exact absurd hlt (by decide)
          | succ v1 =>
            cases v1 with
            | zero => exact absurd hlt (by decide)
            | succ v2 =>
              cases v2 with
              | zero => exact absurd hlt (by decide)
              | succ v3 =>
                cases v3 with
                | zero => decide
                | succ _ => exact absurd h3 (by linarith)
        | succ _ => linarith

/-- `[ChistikovV19-E4]` negative control: on `BinTree.two BinTree.leaf (BinTree.one BinTree.leaf)`,
the prefix `sliceList T 0 4` has traversal depths `[1, 1, 1, 2]`, so no entry of depth `> 1`
precedes indices `0..2` (`b_0` has no subbranch reaching a deeper `t_max^(0)`), and on
`BinTree.two (BinTree.one BinTree.leaf) (BinTree.one (BinTree.one BinTree.leaf))` the prefix
`sliceList T' 0 7` has depths `[1, 2, 2, 1, 1, 2, 3]` (trunk tail at depth `1` after the
depth-`2` subtree ends), showing why `lemma5_overlap_dist_le` uses ancestor-trunk equality
rather than `t_max^(0)`. -/
theorem nc_e4_lemma5_branch0_and_trunk_tail :
    (sliceList (BinTree.two BinTree.leaf (BinTree.one BinTree.leaf)) 0 4).map
      (fun p => p.1.length) = [1, 1, 1, 2] /\
    (sliceList
      (BinTree.two (BinTree.one BinTree.leaf) (BinTree.one (BinTree.one BinTree.leaf))) 0 7).map
      (fun p => p.1.length) = [1, 2, 2, 1, 1, 2, 3] := by
  decide

/-- `[ChistikovV19-E5]` negative control: the guards `1 <= m`, `2 <= ell`, and `ell < x` in
`claim26_wordY_length_bounds` and `claim30_psiY` are essential: at `m = 0` (`s = 0` when
`x <= ell`), `(wordY 0 2).length = 0 < 2 ^ (0 * 2)`; at `ell = 1, m = 1`,
`(wordY 1 1).length - 1 = 1 < 2 ^ (1 * 1)` (the `- 1` from `Definition 3` breaks the `2 ^ (m * ell)`
bound); and at `m = 1, ell = 2, x = 1`, `minRiseDist (wordY 1 2) 1 <= 1`. -/
theorem nc_e5_claim30_guards_essential :
    ((wordY 0 2).length = 0 /\ Not (2 ^ (0 * 2) <= (wordY 0 2).length)) /\
    ((wordY 1 1).length - 1 = 1 /\ Not (2 ^ (1 * 1) <= (wordY 1 1).length - 1)) /\
    2 ^ (1 * 2) <= (wordY 1 2).length - 1 /\
    minRiseDist (wordY 1 2) 1 <= 1 := by
  refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide) ?_))
  have hfac : IsFactor ([true] ++ [] ++ List.replicate 1 false) (wordY 1 2) := by
    refine Exists.intro [true] (Exists.intro [true, false, false] ?_)
    decide
  have hlt := minRiseDist_lt_of_factor (W := wordY 1 2) (u := [true]) (v := [])
    (x := 1) (by decide) hfac (by decide)
  exact Nat.le_of_lt_succ (by simpa using hlt)

private def ncE6NFA : RS59NFA (Fin 4) (Fin (ocaAlphaCard 4)) where
  start q := decide (q.val = 0)
  accept q := decide (q.val = 3)
  step q a q' :=
    let a0 := ocaSymToFin 4 (OCASym.aSym (Fin.mk 0 (by decide)))
    let c03 := ocaSymToFin 4 (OCASym.cSym (Fin.mk 0 (by decide)) (Fin.mk 3 (by decide)) (by decide))
    let a3 := ocaSymToFin 4 (OCASym.aSym (Fin.mk 3 (by decide)))
    decide ((q.val = 0 /\ q'.val = 1 /\ a = a0) \/
            (q.val = 1 /\ q'.val = 2 /\ a = c03) \/
            (q.val = 2 /\ q'.val = 3 /\ a = a3))

private theorem ncE6_reaches_lt {q1 q2 : Fin 4} {w : List (Fin (ocaAlphaCard 4))}
    (hr : ncE6NFA.reaches q1 w q2) :
    (w = [] /\ q1 = q2) \/ q1.val < q2.val := by
  induction w generalizing q1 with
  | nil => cases hr; exact Or.inl (And.intro rfl rfl)
  | cons sym rest ih =>
    cases hr with | intro qm hm =>
    have hstep : q1.val < qm.val := by
      have hs := hm.1
      simp only [ncE6NFA, decide_eq_true_eq] at hs
      rcases hs with h1 | h2 | h3
      . linarith [h1.1, h1.2.1]
      . linarith [h2.1, h2.2.1]
      . linarith [h3.1, h3.2.1]
    rcases ih hm.2 with heq | hlt
    . cases heq with | intro _ hmeq => subst hmeq; exact Or.inr hstep
    . exact Or.inr (Nat.lt_trans hstep hlt)

/-- `[ChistikovV19-E6]` negative control: taking `lam = 1` instead of `lam = Fintype.card Q + 1`
in `Claim 42` permits a `4`-state acyclic DAG `ncE6NFA` over `n = 4` (`F = Finset.univ : Finset (Fin 2)`,
`sigma = [true, false]`) to accept a word with Parikh vector `vecF ... 1`, while every live SCC
`v` has `sccS ncE6NFA v = EmptyCollection.emptyCollection` (zero intra-SCC `a_i` edges). -/
theorem nc_e6_claim42_small_lambda_insufficient :
    let F : Finset (Fin 2) := Finset.univ
    let sigma : List Bool := [true, false]
    have hF : F.card = sigma.length := by decide
    Exists (fun w : List (Fin (ocaAlphaCard 4)) =>
      ncE6NFA.accepts w /\ parikhVec w = vecF (n := 4) rfl F sigma hF 1) /\
    (forall v : SCC ncE6NFA, sccS ncE6NFA v = EmptyCollection.emptyCollection) := by
  let F : Finset (Fin 2) := Finset.univ
  let sigma : List Bool := [true, false]
  have hF : F.card = sigma.length := by decide
  let a0 := ocaSymToFin 4 (OCASym.aSym (Fin.mk 0 (by decide)))
  let c03 := ocaSymToFin 4 (OCASym.cSym (Fin.mk 0 (by decide)) (Fin.mk 3 (by decide)) (by decide))
  let a3 := ocaSymToFin 4 (OCASym.aSym (Fin.mk 3 (by decide)))
  let w : List (Fin (ocaAlphaCard 4)) := [a0, c03, a3]
  refine And.intro (Exists.intro w (And.intro ?_ ?_)) ?_
  . refine Exists.intro (Fin.mk 0 (by decide)) (Exists.intro (Fin.mk 3 (by decide))
      (And.intro rfl (And.intro ?_ rfl)))
    refine Exists.intro (Fin.mk 1 (by decide)) (And.intro (by simp [ncE6NFA, a0])
      (Exists.intro (Fin.mk 2 (by decide)) (And.intro (by simp [ncE6NFA, c03])
        (Exists.intro (Fin.mk 3 (by decide)) (And.intro (by simp [ncE6NFA, a3]) rfl)))))
  . ext k
    have hall : (List.finRange 10).all (fun j => decide (parikhVec
        [ocaSymToFin 4 (OCASym.aSym (Fin.mk 0 (by decide))),
         ocaSymToFin 4 (OCASym.cSym (Fin.mk 0 (by decide)) (Fin.mk 3 (by decide)) (by decide)),
         ocaSymToFin 4 (OCASym.aSym (Fin.mk 3 (by decide)))] j =
        vecF (n := 4) rfl (Finset.univ : Finset (Fin 2)) [true, false] rfl 1 j)) = true := by
      decide
    exact of_decide_eq_true (List.all_eq_true.mp hall k (List.mem_finRange k))
  . intro v
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    unfold sccS at hi
    simp only [Finset.mem_filter] at hi
    cases hi.2 with | intro q1 h1 =>
    cases h1 with | intro q2 h1 =>
    cases (Quotient.exact (h1.1.trans h1.2.1.symm)).2 with | intro wback hback =>
    have hstep1 : q1.val.val < q2.val.val := by
      have hs := h1.2.2
      simp only [ncE6NFA, decide_eq_true_eq] at hs
      rcases hs with h | h | h <;> linarith [h.1, h.2.1]
    rcases ncE6_reaches_lt hback with hnil | hlt2
    . rw [hnil.2] at hstep1; exact lt_irrefl _ hstep1
    . exact lt_irrefl _ (Nat.lt_trans hstep1 hlt2)

/-- `[ChistikovV19-E7]` negative control (audit note on excluded `Claim 21`): for the explicit
sequence `z i = 15 * 2 ^ (i * (i + 3) / 2)`, the flipped direction `z 1 <= z 0` is false
(`60 > 15`), while the repaired doubling recurrence `2 * z i <= z (i + 1)` holds for all `i`
and `min 15 44 != max 15 44`. -/
theorem nc_e7_claim21_sign_and_min :
    let z : Nat -> Nat := fun i => 15 * 2 ^ (i * (i + 3) / 2)
    Not (z 1 <= z 0) /\ (forall i : Nat, 2 * z i <= z (i + 1)) /\ min 15 44 != max 15 44 := by
  refine And.intro (by decide) (And.intro (fun i => ?_) (by decide))
  have hexp : i * (i + 3) / 2 + 1 <= (i + 1) * ((i + 1) + 3) / 2 := by
    have h2 : i * (i + 3) + 2 <= (i + 1) * ((i + 1) + 3) := by linarith
    have hdiv : (i * (i + 3) + 2) / 2 = i * (i + 3) / 2 + 1 :=
      Nat.add_div_right (i * (i + 3)) (by decide : 0 < 2)
    rw [<- hdiv]
    exact Nat.div_le_div_right h2
  have hpow : 2 * 2 ^ (i * (i + 3) / 2) <= 2 ^ ((i + 1) * ((i + 1) + 3) / 2) := by
    rw [Nat.mul_comm 2, <- Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) hexp
  have hmul := Nat.mul_le_mul_left 15 hpow
  exact le_trans (by dsimp only; linarith) hmul

/-- `[ChistikovV19-P2-1]` negative control: cone subtraction in `K_n` is literally false!
Both `x = (1, 1, 1, 1)` and `c = (1, 0, 0, 1)` lie in `InBalancedCone 4`, yet
`x - c = (0, 1, 1, 0)` violates `InBalancedCone 4` because `prefixBalance (fun i => x i - c i) 2 = -1`. -/
theorem nc_p2_1_cone_subtraction_false :
    let x : Fin 4 -> Nat := fun _ => 1
    let c : Fin 4 -> Nat := fun i => if i.val = 0 \/ i.val = 3 then 1 else 0
    InBalancedCone 4 x /\ InBalancedCone 4 c /\
    prefixBalance (fun i => x i - c i) 2 = -1 /\
    Not (InBalancedCone 4 (fun i => x i - c i)) := by
  let x : Fin 4 -> Nat := fun _ => 1
  let c : Fin 4 -> Nat := fun i => if i.val = 0 \/ i.val = 3 then 1 else 0
  have hx : InBalancedCone 4 x := And.intro (by decide) (fun m hm => by
    cases m with
    | zero => decide
    | succ m1 => cases m1 with
      | zero => decide
      | succ m2 => cases m2 with
        | zero => decide
        | succ m3 => cases m3 with
          | zero => decide
          | succ m4 => cases m4 with | zero => decide | succ _ => linarith)
  have hc : InBalancedCone 4 c := And.intro (by decide) (fun m hm => by
    cases m with
    | zero => decide
    | succ m1 => cases m1 with
      | zero => decide
      | succ m2 => cases m2 with
        | zero => decide
        | succ m3 => cases m3 with
          | zero => decide
          | succ m4 => cases m4 with | zero => decide | succ _ => linarith)
  have hpb : prefixBalance (fun i => x i - c i) 2 = -1 := by decide
  refine And.intro hx (And.intro hc (And.intro hpb (fun hbal => ?_)))
  have h2 := hbal.2 2 (by decide)
  rw [hpb] at h2
  linarith

/-- `[ChistikovV19-P2-2]` negative control: over `GaloisField 2 r` (`r >= 1`), selecting a
domain `D` of cardinality `2 ^ r - 1` produces `|F| = |D| + 2 = 2 ^ r + 1`, which is odd and
therefore can never equal `sigma.length` for any Dyck word `sigma`. -/
theorem nc_p2_2_gf2r_odd_domain_parity_obstruction (r : Nat) (sigma : List Bool)
    (hr : 1 <= r) (hdyck : IsDyck sigma) :
    Not (2 ^ r + 1 = sigma.length) := by
  have hsub : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [<- hsub, Nat.pow_succ, Nat.mul_comm]
  cases isDyck_even_length hdyck with | intro k hk =>
  intro heq
  have hmod := congrArg (fun t => t % 2) heq
  rw [hpow, hk, <- Nat.two_mul] at hmod
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mul_mod_right] at hmod
  cases hmod

/-- `[ChistikovV19-P2-3]` negative control: on `universalOCA 2`, the word `[a_0, c_{01}]`
reaches an accepting control state `(universalOCA 2).accept 1 = true` with counter `1` (and
upward counter monotonicity `reaches {0, delta} w {1, 1 + delta}` holds for all `delta : Nat`),
yet `(universalOCA 2).accepts [a_0, c_{01}]` is false because `OneWayOCA.accepts` enforces
`c_end.cnt = 0` (`prefixBalance` at `2` is `1 != 0`). -/
theorem nc_p2_3_zero_test_free_accepts_non_balanced :
    let hn : 2 <= 2 := le_rfl
    let w : List (Fin (ocaAlphaCard 2)) :=
      [ocaSymToFin 2 (OCASym.aSym (Fin.mk 0 (by decide))),
       ocaSymToFin 2 (OCASym.cSym (Fin.mk 0 (by decide)) (Fin.mk 1 (by decide)) (by decide))]
    (forall delta : Nat,
      (universalOCA 2 hn).reaches { state := Fin.mk 0 (by decide), cnt := delta } w
        { state := Fin.mk 1 (by decide), cnt := 1 + delta }) /\
    (universalOCA 2 hn).accept (Fin.mk 1 (by decide)) = true /\
    Not ((universalOCA 2 hn).accepts w) /\
    Not (InUniversalOCASet 2 (parikhVec w)) := by
  let hn : 2 <= 2 := le_rfl
  let a0 := ocaSymToFin 2 (OCASym.aSym (Fin.mk 0 (by decide)))
  let c01 := ocaSymToFin 2 (OCASym.cSym (Fin.mk 0 (by decide)) (Fin.mk 1 (by decide)) (by decide))
  let w : List (Fin (ocaAlphaCard 2)) := [a0, c01]
  have hreach : forall delta : Nat,
      (universalOCA 2 hn).reaches { state := Fin.mk 0 (by decide), cnt := delta } w
        { state := Fin.mk 1 (by decide), cnt := 1 + delta } := by
    intro delta
    refine Exists.intro CounterDelta.inc (Exists.intro
      { state := Fin.mk 0 (by decide), cnt := 1 + delta }
      (And.intro (by simp [universalOCA, a0]) (And.intro (by simp [CounterDelta.toInt]; linarith) ?_)))
    refine Exists.intro CounterDelta.zero (Exists.intro
      { state := Fin.mk 1 (by decide), cnt := 1 + delta }
      (And.intro (by simp [universalOCA, c01]) (And.intro (by simp [CounterDelta.toInt]) rfl)))
  have hnot_u : Not (InUniversalOCASet 2 (parikhVec w)) := by
    intro huv
    have hpb : prefixBalance (vecX (parikhVec w)) 2 = 1 := by decide
    have hz := huv.2.2.1.1
    rw [hpb] at hz
    cases hz
  have hnot_acc : Not ((universalOCA 2 hn).accepts w) := fun hacc =>
    hnot_u ((universalOCA_parikh_image 2 hn (parikhVec w)).mpr (Exists.intro w (And.intro hacc rfl)))
  exact And.intro hreach (And.intro (by decide) (And.intro hnot_acc hnot_u))

end PNP.ChistikovV19RepairingBracketsAtlas
