/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25BoundednessAndPSPACECore

/-!
# Daviaud, Purser, and Tcheng (2025) PSPACE-Hardness and PSPACE-Completeness Core

Zero-Mathlib formalization (`import PNP.*` only, strictly `{propext, Classical.choice,
Quot.sound}`) of the `PSPACE`-hardness and `PSPACE`-completeness half of:
- Laure Daviaud, David Purser, and Marie Tcheng, *"The Big-O Problem for Max-Plus Automata is
  Decidable (PSPACE-Complete)"*, *Logical Methods in Computer Science* **21**(3):3:1-3:35 (2025),
  `doi:10.46298/lmcs-21(3:3)2025` (extended version `arXiv:2304.05229v4`).

## Main Components

1. **Lemma 3.5 Universality-to-Cofiniteness Reduction and `[SM73]` History NFA (`Section 1`):**
   - `NFA.IsUniversal`, `NFA.univToCof`, `lem3_5_univ_iff_cofinite`, `invalidHistNFA`,
     `invalidHistNFA_universal_iff`, `hardSpace`, `hardAutA`, `hardAutB`, `hardPairBits`, and
     `hardPairBits_iff`.
2. **Polynomial-Time Many-One Reducibility Definitions (`Section 2`):**
   - Defines genuine Karp polynomial-time many-one reducibility (`PolyTimeComputable`,
     `PolyTimeReducible`, `IsPSPACEHard`, `IsPSPACEComplete`) directly over concrete single-tape
     deterministic Turing machines `DetTM`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

private theorem dite_left {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hp : p) :
    (if h' : p then a h' else b h') = a hp := by
  cases h with | isTrue _ => rfl | isFalse hnp => exact absurd hp hnp

private theorem dite_right {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hnp : Not p) :
    (if h' : p then a h' else b h') = b hnp := by
  cases h with | isTrue hp => exact absurd hp hnp | isFalse _ => rfl


/-! ## Section 1: Lemma 3.5 Universality-to-Cofiniteness Reduction and `[SM73]` History NFA -/

/-- Universality of an NFA: `N` accepts every word over `Fin sigmaSize`. -/
def NFA.IsUniversal {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize) : Prop :=
  forall w : List (Fin sigmaSize), N.accepts w = true

/-- Paper Lemma 3.5 construction: augments `N` over `Fin sigmaSize` with a fresh delimiter letter
    `# = Fin.last sigmaSize` and an accepting sink state at index `0` reachable on `#` from every
    accepting state of `N`. -/
def NFA.univToCof {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize) :
    NFA (sigmaSize + 1) (qSize + 1) where
  init q :=
    if h : q.val = 0 then false
    else N.init (Fin.mk (q.val - 1) (by omega))
  trans a p q :=
    if hp : p.val = 0 then
      decide (q.val = 0)
    else if ha : a.val < sigmaSize then
      if hq : q.val = 0 then false
      else N.trans (Fin.mk a.val ha) (Fin.mk (p.val - 1) (by omega)) (Fin.mk (q.val - 1) (by omega))
    else
      decide (q.val = 0) && N.final (Fin.mk (p.val - 1) (by omega))
  final q :=
    if h : q.val = 0 then true
    else N.final (Fin.mk (q.val - 1) (by omega))

private theorem nfa_any_allFin_iff {n : Nat} (P : Fin n -> Bool) :
    (allFin n).any P = true <-> exists i : Fin n, P i = true := by
  simp only [List.any_eq_true]
  exact Iff.intro
    (fun h => match h with | Exists.intro i (And.intro _ hi) => Exists.intro i hi)
    (fun h => match h with | Exists.intro i hi => Exists.intro i (And.intro (mem_allFin i) hi))

private theorem nfa_run_univToCof_lift {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize)
    (w : List (Fin sigmaSize)) :
    let w' : List (Fin (sigmaSize + 1)) := w.map (fun a => Fin.mk a.val (Nat.lt_succ_of_lt a.isLt))
    (N.univToCof.run w' (Fin.mk 0 (Nat.zero_lt_succ qSize)) = false) /\
    (forall q : Fin qSize, N.univToCof.run w' (Fin.mk (q.val + 1) (Nat.succ_lt_succ q.isLt)) = N.run w q) := by
  have hstep : forall (S : Fin (qSize + 1) -> Bool) (SN : Fin qSize -> Bool) (a : Fin sigmaSize),
      S (Fin.mk 0 (Nat.zero_lt_succ qSize)) = false ->
      (forall q : Fin qSize, S (Fin.mk (q.val + 1) (Nat.succ_lt_succ q.isLt)) = SN q) ->
      N.univToCof.step S (Fin.mk a.val (Nat.lt_succ_of_lt a.isLt)) (Fin.mk 0 (Nat.zero_lt_succ qSize)) = false /\
      (forall q : Fin qSize,
        N.univToCof.step S (Fin.mk a.val (Nat.lt_succ_of_lt a.isLt))
          (Fin.mk (q.val + 1) (Nat.succ_lt_succ q.isLt)) = N.step SN a q) := by
    intro S SN a hS0 hSsucc
    refine And.intro ?_ (fun q => ?_)
    . cases h0 : N.univToCof.step S (Fin.mk a.val (Nat.lt_succ_of_lt a.isLt)) (Fin.mk 0 (Nat.zero_lt_succ qSize)) with
      | false => rfl
      | true =>
        dsimp only [NFA.step] at h0
        cases (nfa_any_allFin_iff _).mp h0 with | intro p hp =>
        have hand := (Bool.and_eq_true _ _).mp hp
        by_cases hp0 : p.val = 0
        . have hpEq : p = Fin.mk 0 (Nat.zero_lt_succ qSize) := Fin.ext hp0
          rw [hpEq, hS0] at hand; cases hand.1
        . have htr := hand.2; dsimp only [NFA.univToCof] at htr
          rw [dite_right hp0, dite_left a.isLt, dite_left rfl] at htr; cases htr
    . apply Bool.eq_iff_iff.mpr; dsimp only [NFA.step]
      rw [nfa_any_allFin_iff, nfa_any_allFin_iff]
      constructor
      . intro h; cases h with | intro p hp =>
        have hand := (Bool.and_eq_true _ _).mp hp
        by_cases hp0 : p.val = 0
        . have hpEq : p = Fin.mk 0 (Nat.zero_lt_succ qSize) := Fin.ext hp0
          rw [hpEq, hS0] at hand; cases hand.1
        . let p' : Fin qSize := Fin.mk (p.val - 1) (by omega)
          have hpEq : p = Fin.mk (p'.val + 1) (Nat.succ_lt_succ p'.isLt) := by
            apply Fin.ext; dsimp only [p']; omega
          have htr := hand.2; dsimp only [NFA.univToCof] at htr
          rw [dite_right hp0, dite_left a.isLt, dite_right (Nat.succ_ne_zero q.val)] at htr
          have hq' : Fin.mk (q.val + 1 - 1) (by have := q.isLt; omega) = q := Fin.ext (by dsimp only []; omega)
          rw [hq'] at htr
          refine Exists.intro p' ((Bool.and_eq_true _ _).mpr (And.intro ?_ htr))
          rw [<- hSsucc p', <- hpEq]; exact hand.1
      . intro h; cases h with | intro p' hp' =>
        have hand := (Bool.and_eq_true _ _).mp hp'
        let p : Fin (qSize + 1) := Fin.mk (p'.val + 1) (Nat.succ_lt_succ p'.isLt)
        refine Exists.intro p ((Bool.and_eq_true _ _).mpr (And.intro ?_ ?_))
        . rw [hSsucc p']; exact hand.1
        . dsimp only [NFA.univToCof, p]
          rw [dite_right (Nat.succ_ne_zero p'.val), dite_left a.isLt, dite_right (Nat.succ_ne_zero q.val)]
          have hp1 : Fin.mk (p'.val + 1 - 1) (by have := p'.isLt; omega) = p' := Fin.ext (by dsimp only []; omega)
          have hq1 : Fin.mk (q.val + 1 - 1) (by have := q.isLt; omega) = q := Fin.ext (by dsimp only []; omega)
          rw [hp1, hq1]; exact hand.2
  have hfold : forall (u : List (Fin sigmaSize)) (S : Fin (qSize + 1) -> Bool) (SN : Fin qSize -> Bool),
      S (Fin.mk 0 (Nat.zero_lt_succ qSize)) = false ->
      (forall q : Fin qSize, S (Fin.mk (q.val + 1) (Nat.succ_lt_succ q.isLt)) = SN q) ->
      (u.map (fun a => Fin.mk a.val (Nat.lt_succ_of_lt a.isLt))).foldl N.univToCof.step S
          (Fin.mk 0 (Nat.zero_lt_succ qSize)) = false /\
      (forall q : Fin qSize,
        (u.map (fun a => Fin.mk a.val (Nat.lt_succ_of_lt a.isLt))).foldl N.univToCof.step S
          (Fin.mk (q.val + 1) (Nat.succ_lt_succ q.isLt)) = u.foldl N.step SN q) := by
    intro u; induction u with
    | nil => intro S SN h0 hs; exact And.intro h0 hs
    | cons a us ih =>
      intro S SN h0 hs
      dsimp only [List.map, List.foldl]
      have h1 := hstep S SN a h0 hs
      exact ih _ _ h1.1 h1.2
  refine hfold w N.univToCof.init N.init (by dsimp only [NFA.univToCof]; exact dite_left rfl) (fun q => ?_)
  dsimp only [NFA.univToCof]; rw [dite_right (Nat.succ_ne_zero q.val)]
  exact congrArg N.init (Fin.ext (by dsimp only []; omega))

private theorem nfa_univToCof_sink_persist {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize)
    (u : List (Fin (sigmaSize + 1))) (S : Fin (qSize + 1) -> Bool)
    (h0 : S (Fin.mk 0 (Nat.zero_lt_succ qSize)) = true) :
    (u.foldl N.univToCof.step S) (Fin.mk 0 (Nat.zero_lt_succ qSize)) = true := by
  induction u generalizing S with
  | nil => exact h0
  | cons a us ih =>
    dsimp only [List.foldl]
    apply ih
    dsimp only [NFA.step]
    rw [nfa_any_allFin_iff]
    refine Exists.intro (Fin.mk 0 (Nat.zero_lt_succ qSize)) ((Bool.and_eq_true _ _).mpr (And.intro h0 ?_))
    dsimp only [NFA.univToCof]; rw [dite_left rfl]; rfl

private theorem nfa_univToCof_empty_persist {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize)
    (u : List (Fin (sigmaSize + 1))) (S : Fin (qSize + 1) -> Bool)
    (hE : forall q, S q = false) :
    forall q, (u.foldl N.univToCof.step S) q = false := by
  induction u generalizing S with
  | nil => exact hE
  | cons a us ih =>
    dsimp only [List.foldl]
    apply ih
    intro q
    cases hq : N.univToCof.step S a q with
    | false => rfl
    | true =>
      dsimp only [NFA.step] at hq
      cases (nfa_any_allFin_iff _).mp hq with | intro p hp =>
      have hand := (Bool.and_eq_true _ _).mp hp
      rw [hE p] at hand; cases hand.1

private theorem split_first_delim {sigmaSize : Nat} (z : List (Fin (sigmaSize + 1))) :
    (exists w : List (Fin sigmaSize), z = w.map (fun a => Fin.mk a.val (Nat.lt_succ_of_lt a.isLt))) \/
    (exists (w : List (Fin sigmaSize)) (u : List (Fin (sigmaSize + 1))),
      z = w.map (fun a => Fin.mk a.val (Nat.lt_succ_of_lt a.isLt)) ++
          (Fin.mk sigmaSize (Nat.lt_succ_self sigmaSize) :: u)) := by
  induction z with
  | nil => exact Or.inl (Exists.intro [] rfl)
  | cons a rest ih =>
    by_cases ha : a.val < sigmaSize
    . cases ih with
      | inl h1 =>
        cases h1 with | intro w hw =>
        left; refine Exists.intro (Fin.mk a.val ha :: w) ?_
        rw [hw]; rfl
      | inr h2 =>
        cases h2 with | intro w hw => cases hw with | intro u hu =>
        right; refine Exists.intro (Fin.mk a.val ha :: w) (Exists.intro u ?_)
        rw [hu]; rfl
    . have haEq : a = Fin.mk sigmaSize (Nat.lt_succ_self sigmaSize) := by
        apply Fin.ext; dsimp only []; have := a.isLt; omega
      right; refine Exists.intro [] (Exists.intro rest ?_)
      rw [haEq]; rfl

/-- Paper Lemma 3.5 (universality-to-cofiniteness reduction): an NFA `N` is universal iff
    `N.univToCof` is cofinite. -/
theorem lem3_5_univ_iff_cofinite {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize) :
    N.IsUniversal <-> N.univToCof.IsCofinite := by
  let delim : Fin (sigmaSize + 1) := Fin.mk sigmaSize (Nat.lt_succ_self sigmaSize)
  let q0 : Fin (qSize + 1) := Fin.mk 0 (Nat.zero_lt_succ qSize)
  constructor
  . intro huniv
    refine Exists.intro 0 (fun z hrej => ?_)
    exfalso
    have hacc : N.univToCof.accepts z = true := by
      cases split_first_delim z with
      | inl hno =>
        cases hno with | intro w hw =>
        rw [hw]
        have hrun := nfa_run_univToCof_lift N w
        have hnw := huniv w
        dsimp only [NFA.accepts] at hnw |-
        rw [nfa_any_allFin_iff] at hnw |-
        cases hnw with | intro q hq =>
        have hand := (Bool.and_eq_true _ _).mp hq
        refine Exists.intro (Fin.mk (q.val + 1) (Nat.succ_lt_succ q.isLt)) ((Bool.and_eq_true _ _).mpr ?_)
        refine And.intro (by rw [hrun.2 q]; exact hand.1) ?_
        dsimp only [NFA.univToCof]; rw [dite_right (Nat.succ_ne_zero q.val)]
        have hqEq : Fin.mk (q.val + 1 - 1) (by have := q.isLt; omega) = q := Fin.ext (by dsimp only []; omega)
        rw [hqEq]; exact hand.2
      | inr hhas =>
        cases hhas with | intro w hw => cases hw with | intro u hu =>
        rw [hu]
        have hrun := nfa_run_univToCof_lift N w
        have hnw := huniv w
        dsimp only [NFA.accepts] at hnw
        cases (nfa_any_allFin_iff _).mp hnw with | intro q hq =>
        have hand := (Bool.and_eq_true _ _).mp hq
        have hstepD : N.univToCof.step
            (N.univToCof.run (w.map (fun a => Fin.mk a.val (Nat.lt_succ_of_lt a.isLt)))) delim q0 = true := by
          dsimp only [NFA.step]; rw [nfa_any_allFin_iff]
          refine Exists.intro (Fin.mk (q.val + 1) (Nat.succ_lt_succ q.isLt)) ((Bool.and_eq_true _ _).mpr ?_)
          refine And.intro (by rw [hrun.2 q]; exact hand.1) ?_
          dsimp only [NFA.univToCof, delim, q0]
          rw [dite_right (Nat.succ_ne_zero q.val), dite_right (Nat.lt_irrefl sigmaSize)]
          have hqEq : Fin.mk (q.val + 1 - 1) (by have := q.isLt; omega) = q := Fin.ext (by dsimp only []; omega)
          rw [hqEq]; exact (Bool.and_eq_true _ _).mpr (And.intro rfl hand.2)
        have hrunAll : N.univToCof.run
            (w.map (fun a => Fin.mk a.val (Nat.lt_succ_of_lt a.isLt)) ++ (delim :: u)) q0 = true := by
          dsimp only [NFA.run]; rw [List.foldl_append]; dsimp only [List.foldl]
          exact nfa_univToCof_sink_persist N u _ hstepD
        dsimp only [NFA.accepts]; rw [nfa_any_allFin_iff]
        refine Exists.intro q0 ((Bool.and_eq_true _ _).mpr (And.intro hrunAll ?_))
        dsimp only [NFA.univToCof, q0]; rw [dite_left rfl]
    rw [hacc] at hrej; cases hrej
  . intro hcof
    cases hcof with | intro L hL =>
    intro w
    cases hnw : N.accepts w with
    | true => rfl
    | false =>
      exfalso
      let u : List (Fin (sigmaSize + 1)) := List.replicate (L + 1) delim
      let z : List (Fin (sigmaSize + 1)) :=
        w.map (fun a => Fin.mk a.val (Nat.lt_succ_of_lt a.isLt)) ++ (delim :: u)
      have hrun := nfa_run_univToCof_lift N w
      have hzero : forall q : Fin (qSize + 1),
          N.univToCof.step (N.univToCof.run
            (w.map (fun a => Fin.mk a.val (Nat.lt_succ_of_lt a.isLt)))) delim q = false := by
        intro q
        cases hst : N.univToCof.step (N.univToCof.run
            (w.map (fun a => Fin.mk a.val (Nat.lt_succ_of_lt a.isLt)))) delim q with
        | false => rfl
        | true =>
          dsimp only [NFA.step] at hst
          cases (nfa_any_allFin_iff _).mp hst with | intro p hp =>
          have hand := (Bool.and_eq_true _ _).mp hp
          by_cases hp0 : p.val = 0
          . have hpEq : p = q0 := Fin.ext hp0
            rw [hpEq, hrun.1] at hand; cases hand.1
          . have htr := hand.2; dsimp only [NFA.univToCof, delim] at htr
            rw [dite_right hp0, dite_right (Nat.lt_irrefl sigmaSize)] at htr
            have htrA := (Bool.and_eq_true _ _).mp htr
            let p' : Fin qSize := Fin.mk (p.val - 1) (by omega)
            have hpEq : p = Fin.mk (p'.val + 1) (Nat.succ_lt_succ p'.isLt) := by
              apply Fin.ext; dsimp only [p']; omega
            have hmem : N.run w p' = true := by rw [<- hrun.2 p', <- hpEq]; exact hand.1
            have hacc : N.accepts w = true := by
              dsimp only [NFA.accepts]; rw [nfa_any_allFin_iff]
              exact Exists.intro p' ((Bool.and_eq_true _ _).mpr (And.intro hmem htrA.2))
            rw [hacc] at hnw; cases hnw
      have hrunZ : forall q : Fin (qSize + 1), N.univToCof.run z q = false := by
        intro q; dsimp only [NFA.run, z]; rw [List.foldl_append]; dsimp only [List.foldl]
        exact nfa_univToCof_empty_persist N u _ hzero q
      have hrejZ : N.univToCof.accepts z = false := by
        cases hacc : N.univToCof.accepts z with
        | false => rfl
        | true =>
          dsimp only [NFA.accepts] at hacc
          cases (nfa_any_allFin_iff _).mp hacc with | intro q hq =>
          have hand := (Bool.and_eq_true _ _).mp hq
          rw [hrunZ q] at hand; cases hand.1
      have hlen := hL z hrejZ
      dsimp only [z, u] at hlen
      simp only [List.length_append, List.length_cons, List.length_replicate] at hlen
      omega


/-! ### Generic NFA Combinators (`NFA.ofDFA`, `NFA.union`) and `[SM73]` History NFA -/

/-- Embeds a deterministic finite automaton (`init`, `step`, `final`) as an `NFA`. -/
def NFA.ofDFA {sigmaSize qSize : Nat} (init : Fin qSize)
    (step : Fin qSize -> Fin sigmaSize -> Fin qSize) (final : Fin qSize -> Bool) :
    NFA sigmaSize qSize where
  init q := decide (q = init)
  trans a p q := decide (q = step p a)
  final := final

private theorem nfa_ofDFA_run {sigmaSize qSize : Nat} (init : Fin qSize)
    (step : Fin qSize -> Fin sigmaSize -> Fin qSize) (final : Fin qSize -> Bool)
    (u : List (Fin sigmaSize)) (q : Fin qSize) :
    (NFA.ofDFA init step final).run u q = decide (q = u.foldl step init) := by
  have hfold : forall (v : List (Fin sigmaSize)) (cur : Fin qSize) (q : Fin qSize),
      (v.foldl (NFA.ofDFA init step final).step (fun p => decide (p = cur))) q =
        decide (q = v.foldl step cur) := by
    intro v; induction v with
    | nil => intro _ _; rfl
    | cons a vs ih =>
      intro cur q; dsimp only [List.foldl]
      have hst : (NFA.ofDFA init step final).step (fun p => decide (p = cur)) a =
          (fun p => decide (p = step cur a)) := by
        funext r; apply Bool.eq_iff_iff.mpr; dsimp only [NFA.step]
        rw [nfa_any_allFin_iff]; constructor
        . intro h; cases h with | intro p hp =>
          have hand := (Bool.and_eq_true _ _).mp hp
          have hpEq : p = cur := of_decide_eq_true hand.1
          have hrEq : r = step p a := of_decide_eq_true hand.2
          rw [hrEq, hpEq]; exact decide_eq_true rfl
        . intro hr; have hrEq : r = step cur a := of_decide_eq_true hr
          refine Exists.intro cur ((Bool.and_eq_true _ _).mpr (And.intro (decide_eq_true rfl) ?_))
          dsimp only [NFA.ofDFA]; exact decide_eq_true hrEq
      rw [hst]; exact ih (step cur a) q
  exact hfold u init q

/-- Exact acceptance of `NFA.ofDFA`: evaluates `final` on `u.foldl step init`. -/
theorem NFA.ofDFA_accepts {sigmaSize qSize : Nat} (init : Fin qSize)
    (step : Fin qSize -> Fin sigmaSize -> Fin qSize) (final : Fin qSize -> Bool)
    (u : List (Fin sigmaSize)) :
    (NFA.ofDFA init step final).accepts u = final (u.foldl step init) := by
  apply Bool.eq_iff_iff.mpr; dsimp only [NFA.accepts]
  rw [nfa_any_allFin_iff]; constructor
  . intro h; cases h with | intro q hq =>
    have hand := (Bool.and_eq_true _ _).mp hq
    rw [nfa_ofDFA_run] at hand
    have hqEq : q = u.foldl step init := of_decide_eq_true hand.1
    rw [<- hqEq]; exact hand.2
  . intro hf
    refine Exists.intro (u.foldl step init) ((Bool.and_eq_true _ _).mpr (And.intro ?_ hf))
    rw [nfa_ofDFA_run]; exact decide_eq_true rfl

/-- Disjoint union of two same-alphabet NFAs over `Fin (q1 + q2)`. -/
def NFA.union {sigmaSize q1 q2 : Nat} (N1 : NFA sigmaSize q1) (N2 : NFA sigmaSize q2) :
    NFA sigmaSize (q1 + q2) where
  init q :=
    if h : q.val < q1 then N1.init (Fin.mk q.val h)
    else N2.init (Fin.mk (q.val - q1) (by omega))
  trans a p q :=
    if hp : p.val < q1 then
      if hq : q.val < q1 then N1.trans a (Fin.mk p.val hp) (Fin.mk q.val hq) else false
    else
      if hq : q.val < q1 then false
      else N2.trans a (Fin.mk (p.val - q1) (by omega)) (Fin.mk (q.val - q1) (by omega))
  final q :=
    if h : q.val < q1 then N1.final (Fin.mk q.val h)
    else N2.final (Fin.mk (q.val - q1) (by omega))

private theorem nfa_union_run {sigmaSize q1 q2 : Nat} (N1 : NFA sigmaSize q1) (N2 : NFA sigmaSize q2)
    (u : List (Fin sigmaSize)) :
    forall q : Fin (q1 + q2),
      (N1.union N2).run u q =
        if h : q.val < q1 then N1.run u (Fin.mk q.val h)
        else N2.run u (Fin.mk (q.val - q1) (by omega)) := by
  have hfold : forall (v : List (Fin sigmaSize)) (S1 : Fin q1 -> Bool) (S2 : Fin q2 -> Bool),
      v.foldl (N1.union N2).step
          (fun q => if h : q.val < q1 then S1 (Fin.mk q.val h) else S2 (Fin.mk (q.val - q1) (by omega))) =
        (fun q => if h : q.val < q1 then v.foldl N1.step S1 (Fin.mk q.val h)
          else v.foldl N2.step S2 (Fin.mk (q.val - q1) (by omega))) := by
    intro v; induction v with
    | nil => intro _ _; rfl
    | cons a vs ih =>
      intro S1 S2; dsimp only [List.foldl]
      have hst : (N1.union N2).step
            (fun q => if h : q.val < q1 then S1 (Fin.mk q.val h) else S2 (Fin.mk (q.val - q1) (by omega))) a =
          (fun q => if h : q.val < q1 then N1.step S1 a (Fin.mk q.val h)
            else N2.step S2 a (Fin.mk (q.val - q1) (by omega))) := by
        funext q; apply Bool.eq_iff_iff.mpr; dsimp only [NFA.step]
        by_cases hq : q.val < q1
        . rw [dite_left hq, nfa_any_allFin_iff, nfa_any_allFin_iff]; constructor
          . intro h; cases h with | intro p hp =>
            have hand := (Bool.and_eq_true _ _).mp hp
            by_cases hp1 : p.val < q1
            . rw [dite_left hp1] at hand; dsimp only [NFA.union] at hand
              rw [dite_left hp1, dite_left hq] at hand
              exact Exists.intro (Fin.mk p.val hp1) ((Bool.and_eq_true _ _).mpr hand)
            . have h2 := hand.2; dsimp only [NFA.union] at h2; rw [dite_right hp1, dite_left hq] at h2; cases h2
          . intro h; cases h with | intro p hp =>
            have hand := (Bool.and_eq_true _ _).mp hp
            let p' : Fin (q1 + q2) := Fin.mk p.val (by omega)
            refine Exists.intro p' ((Bool.and_eq_true _ _).mpr (And.intro ?_ ?_))
            . rw [dite_left p.isLt]; exact hand.1
            . dsimp only [NFA.union, p']; rw [dite_left p.isLt, dite_left hq]; exact hand.2
        . rw [dite_right hq, nfa_any_allFin_iff, nfa_any_allFin_iff]; constructor
          . intro h; cases h with | intro p hp =>
            have hand := (Bool.and_eq_true _ _).mp hp
            by_cases hp1 : p.val < q1
            . have h2 := hand.2; dsimp only [NFA.union] at h2; rw [dite_left hp1, dite_right hq] at h2; cases h2
            . rw [dite_right hp1] at hand; dsimp only [NFA.union] at hand
              rw [dite_right hp1, dite_right hq] at hand
              exact Exists.intro (Fin.mk (p.val - q1) (by omega)) ((Bool.and_eq_true _ _).mpr hand)
          . intro h; cases h with | intro p hp =>
            have hand := (Bool.and_eq_true _ _).mp hp
            let p' : Fin (q1 + q2) := Fin.mk (q1 + p.val) (by omega)
            refine Exists.intro p' ((Bool.and_eq_true _ _).mpr (And.intro ?_ ?_))
            . rw [dite_right (by dsimp only [p']; omega)]
              have hpEq : Fin.mk (q1 + p.val - q1) (by omega) = p := Fin.ext (by dsimp only []; omega)
              rw [hpEq]; exact hand.1
            . dsimp only [NFA.union, p']; rw [dite_right (by omega), dite_right hq]
              have hpEq : Fin.mk (q1 + p.val - q1) (by omega) = p := Fin.ext (by dsimp only []; omega)
              rw [hpEq]; exact hand.2
      rw [hst]; exact ih (N1.step S1 a) (N2.step S2 a)
  exact congrFun (hfold u N1.init N2.init)

/-- Exact acceptance of `NFA.union`: accepts `u` iff either component accepts `u`. -/
theorem NFA.union_accepts {sigmaSize q1 q2 : Nat} (N1 : NFA sigmaSize q1) (N2 : NFA sigmaSize q2)
    (u : List (Fin sigmaSize)) :
    (N1.union N2).accepts u = (N1.accepts u || N2.accepts u) := by
  apply Bool.eq_iff_iff.mpr; dsimp only [NFA.accepts]
  rw [Bool.or_eq_true, nfa_any_allFin_iff, nfa_any_allFin_iff, nfa_any_allFin_iff]
  constructor
  . intro h; cases h with | intro q hq =>
    have hand := (Bool.and_eq_true _ _).mp hq
    rw [nfa_union_run] at hand; dsimp only [NFA.union] at hand
    by_cases hq1 : q.val < q1
    . have h1 := hand.1; have h2 := hand.2; rw [dite_left hq1] at h1 h2
      exact Or.inl (Exists.intro (Fin.mk q.val hq1) ((Bool.and_eq_true _ _).mpr (And.intro h1 h2)))
    . have h1 := hand.1; have h2 := hand.2; rw [dite_right hq1] at h1 h2
      exact Or.inr (Exists.intro (Fin.mk (q.val - q1) (by omega)) ((Bool.and_eq_true _ _).mpr (And.intro h1 h2)))
  . intro h; cases h with
    | inl h1 =>
      cases h1 with | intro q hq =>
      let q' : Fin (q1 + q2) := Fin.mk q.val (by omega)
      refine Exists.intro q' ?_
      rw [nfa_union_run]; dsimp only [NFA.union, q']; rw [dite_left q.isLt, dite_left q.isLt]; exact hq
    | inr h2 =>
      cases h2 with | intro q hq =>
      let q' : Fin (q1 + q2) := Fin.mk (q1 + q.val) (by omega)
      refine Exists.intro q' ?_
      rw [nfa_union_run]; dsimp only [NFA.union, q']; rw [dite_right (by omega), dite_right (by omega)]
      have hqEq : Fin.mk (q1 + q.val - q1) (by omega) = q := Fin.ext (by dsimp only []; omega)
      rw [hqEq]; exact hq

/-- Separator letter `#` (`cfgAlpha M.numStates M.alphaSize`) in the history alphabet. -/
def histHash (M : DetTM) : Fin (cfgAlpha M.numStates M.alphaSize + 1) :=
  Fin.mk (cfgAlpha M.numStates M.alphaSize) (Nat.lt_succ_self _)

/-- Embeds a `CfgSym` into the history alphabet `Fin (cfgAlpha + 1)`. -/
def histSymOfCfg {M : DetTM} (c : CfgSym M.numStates M.alphaSize) :
    Fin (cfgAlpha M.numStates M.alphaSize + 1) :=
  Fin.mk c.toFin.val (Nat.lt_succ_of_lt c.toFin.isLt)

/-- Decodes a history letter to `some c` for configuration symbols and `none` for `#`. -/
def optCfgOfHist (M : DetTM) (a : Fin (cfgAlpha M.numStates M.alphaSize + 1)) :
    Option (CfgSym M.numStates M.alphaSize) :=
  if h : a.val < cfgAlpha M.numStates M.alphaSize then
    some (CfgSym.ofFin (by have := M.hAlpha; omega) (Fin.mk a.val h))
  else none

private theorem optCfgOfHist_hash (M : DetTM) : optCfgOfHist M (histHash M) = none := by
  dsimp only [optCfgOfHist, histHash]; exact dite_right (Nat.lt_irrefl _)

private theorem optCfgOfHist_sym {M : DetTM} (c : CfgSym M.numStates M.alphaSize) :
    optCfgOfHist M (histSymOfCfg c) = some c := by
  dsimp only [optCfgOfHist, histSymOfCfg]
  rw [dite_left c.toFin.isLt]
  exact congrArg some (CfgSym.ofFin_toFin (by have := M.hAlpha; omega) c)

private theorem list_snoc_ind {A : Type} (P : List A -> Prop)
    (hnil : P []) (hsnoc : forall (v : List A) (a : A), P v -> P (v ++ [a])) :
    forall u : List A, P u := by
  have hrev : forall (xs : List A), P xs.reverse := by
    intro xs; induction xs with
    | nil => exact hnil
    | cons a xs ih => rw [List.reverse_cons]; exact hsnoc xs.reverse a ih
  intro u; rw [<- List.reverse_reverse u]; exact hrev u.reverse

/-- Well-formed `#`-delimited block-sequence shape of length `(m + 1) * (S + 1) + 1` with every
    block of length `S` containing non-`#` configuration symbols. -/
def ValidHistShape (M : DetTM) (S : Nat) (u : List (Fin (cfgAlpha M.numStates M.alphaSize + 1))) : Prop :=
  exists (m : Nat) (W : Fin (m + 1) -> Fin S -> CfgSym M.numStates M.alphaSize),
    u.length = (m + 1) * (S + 1) + 1 /\
    forall (idx : Nat) (hidx : idx < u.length),
      if idx % (S + 1) = 0 then u[idx]'hidx = histHash M
      else
        exists (hb : idx / (S + 1) < m + 1) (hc : idx % (S + 1) - 1 < S),
          u[idx]'hidx = histSymOfCfg (W (Fin.mk (idx / (S + 1)) hb) (Fin.mk (idx % (S + 1) - 1) hc))

private def encHistBlocks (M : DetTM) (S : Nat) :
    (m : Nat) -> (Fin (m + 1) -> Fin S -> CfgSym M.numStates M.alphaSize) ->
    List (Fin (cfgAlpha M.numStates M.alphaSize + 1)) := fun m W =>
  List.ofFn (fun p : Fin ((m + 1) * (S + 1) + 1) =>
    if h0 : p.val % (S + 1) = 0 then histHash M
    else
      have hmodLt : p.val % (S + 1) < S + 1 := Nat.mod_lt _ (by omega : 0 < S + 1)
      have hb : p.val / (S + 1) < m + 1 := by
        have hlt : p.val < (m + 1) * (S + 1) := by
          by_cases heq : p.val = (m + 1) * (S + 1)
          . rw [heq, Nat.mul_mod_left] at h0; exact absurd rfl h0
          . have := p.isLt; omega
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < S + 1)).mpr hlt
      histSymOfCfg (W (Fin.mk (p.val / (S + 1)) hb) (Fin.mk (p.val % (S + 1) - 1) (by omega))))

private theorem encHistBlocks_valid (M : DetTM) (S : Nat) (m : Nat)
    (W : Fin (m + 1) -> Fin S -> CfgSym M.numStates M.alphaSize) :
    (encHistBlocks M S m W).length = (m + 1) * (S + 1) + 1 /\
    forall (idx : Nat) (hidx : idx < (encHistBlocks M S m W).length),
      if idx % (S + 1) = 0 then (encHistBlocks M S m W)[idx]'hidx = histHash M
      else exists (hb : idx / (S + 1) < m + 1) (hc : idx % (S + 1) - 1 < S),
        (encHistBlocks M S m W)[idx]'hidx =
          histSymOfCfg (W (Fin.mk (idx / (S + 1)) hb) (Fin.mk (idx % (S + 1) - 1) hc)) := by
  refine And.intro (List.length_ofFn) (fun idx hidx => ?_)
  have hltLen : idx < (m + 1) * (S + 1) + 1 := by rwa [encHistBlocks, List.length_ofFn] at hidx
  have hget : (encHistBlocks M S m W)[idx]'hidx =
      if h0 : idx % (S + 1) = 0 then histHash M
      else
        have hmodLt : idx % (S + 1) < S + 1 := Nat.mod_lt _ (by omega : 0 < S + 1)
        have hb : idx / (S + 1) < m + 1 := by
          have hlt : idx < (m + 1) * (S + 1) := by
            by_cases heq : idx = (m + 1) * (S + 1)
            . rw [heq, Nat.mul_mod_left] at h0; exact absurd rfl h0
            . omega
          exact (Nat.div_lt_iff_lt_mul (by omega : 0 < S + 1)).mpr hlt
        histSymOfCfg (W (Fin.mk (idx / (S + 1)) hb) (Fin.mk (idx % (S + 1) - 1) (by omega))) := by
    simp only [encHistBlocks, List.getElem_ofFn]
  by_cases h0 : idx % (S + 1) = 0
  . rw [ite_eq_left h0, hget, dite_left h0]
  . rw [ite_eq_right h0, hget, dite_right h0]
    have hmodLt : idx % (S + 1) < S + 1 := Nat.mod_lt _ (by omega : 0 < S + 1)
    have hlt : idx < (m + 1) * (S + 1) := by
      by_cases heq : idx = (m + 1) * (S + 1)
      . rw [heq, Nat.mul_mod_left] at h0; exact absurd rfl h0
      . omega
    exact Exists.intro ((Nat.div_lt_iff_lt_mul (by omega : 0 < S + 1)).mpr hlt) (Exists.intro (by omega) rfl)

/-- Component 1 (`4 + S` states): deterministic automaton accepting all words lacking `ValidHistShape`. -/
def badShapeNFA (M : DetTM) (S : Nat) (hS : 2 <= S) :
    NFA (cfgAlpha M.numStates M.alphaSize + 1) (4 + S) :=
  NFA.ofDFA (Fin.mk 0 (by omega))
    (fun q a =>
      if q.val = 0 then
        if a = histHash M then Fin.mk 4 (by omega) else Fin.mk 2 (by omega)
      else if q.val = 1 then
        if a = histHash M then Fin.mk 2 (by omega) else Fin.mk 5 (by omega)
      else if q.val = 2 then Fin.mk 2 (by omega)
      else if q.val = 3 then
        if a = histHash M then Fin.mk 1 (by omega) else Fin.mk 2 (by omega)
      else
        if a = histHash M then Fin.mk 2 (by omega)
        else if hlt : q.val - 4 + 1 < S then Fin.mk (q.val + 1) (by omega)
        else Fin.mk 3 (by omega))
    (fun q => decide (Not (q.val = 1)))

private def shapeStateOfLen (S : Nat) (hS : 2 <= S) (len : Nat) : Fin (4 + S) :=
  if len = 0 then Fin.mk 0 (by omega)
  else if len = 1 then Fin.mk 4 (by omega)
  else if len % (S + 1) = 1 then Fin.mk 1 (by omega)
  else if len % (S + 1) = 0 then Fin.mk 3 (by omega)
  else Fin.mk (4 + (len % (S + 1) - 1)) (by have := Nat.mod_lt len (by omega : 0 < S + 1); omega)

private theorem badShapeNFA_accepts_iff (M : DetTM) {S : Nat} (hS : 2 <= S)
    (u : List (Fin (cfgAlpha M.numStates M.alphaSize + 1))) :
    (badShapeNFA M S hS).accepts u = true <-> Not (ValidHistShape M S u) := by
  let stStep : Fin (4 + S) -> Fin (cfgAlpha M.numStates M.alphaSize + 1) -> Fin (4 + S) :=
    fun q a =>
      if q.val = 0 then
        if a = histHash M then Fin.mk 4 (by omega) else Fin.mk 2 (by omega)
      else if q.val = 1 then
        if a = histHash M then Fin.mk 2 (by omega) else Fin.mk 5 (by omega)
      else if q.val = 2 then Fin.mk 2 (by omega)
      else if q.val = 3 then
        if a = histHash M then Fin.mk 1 (by omega) else Fin.mk 2 (by omega)
      else
        if a = histHash M then Fin.mk 2 (by omega)
        else if hlt : q.val - 4 + 1 < S then Fin.mk (q.val + 1) (by omega)
        else Fin.mk 3 (by omega)
  let Good (v : List (Fin (cfgAlpha M.numStates M.alphaSize + 1))) : Prop :=
    forall idx (hidx : idx < v.length), (v[idx]'hidx = histHash M) <-> idx % (S + 1) = 0
  have hModLt : forall n : Nat, n % (S + 1) < S + 1 := fun n => Nat.mod_lt n (by omega : 0 < S + 1)
  have hcl : forall v,
      (Good v -> v.foldl stStep (Fin.mk 0 (by omega)) = shapeStateOfLen S hS v.length) /\
      (Not (Good v) -> v.foldl stStep (Fin.mk 0 (by omega)) = Fin.mk 2 (by omega)) := by
    refine list_snoc_ind (fun v =>
      (Good v -> v.foldl stStep (Fin.mk 0 (by omega)) = shapeStateOfLen S hS v.length) /\
      (Not (Good v) -> v.foldl stStep (Fin.mk 0 (by omega)) = Fin.mk 2 (by omega))) ?_ ?_
    . exact And.intro (fun _ => rfl) (fun h => False.elim (h (fun _ hi => by simp at hi)))
    . intro v a ih
      rw [List.foldl_append]; dsimp only [List.foldl]
      have hlen : (v ++ [a]).length = v.length + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
      have hgoodIff : Good (v ++ [a]) <-> Good v /\ ((a = histHash M) <-> v.length % (S + 1) = 0) := by
        constructor
        . intro hg; refine And.intro (fun idx hi => ?_) ?_
          . have h := hg idx (by rw [hlen]; omega); rw [List.getElem_append_left hi] at h; exact h
          . have h := hg v.length (by rw [hlen]; omega)
            rw [List.getElem_append_right (Nat.le_refl _)] at h
            have h0 : v.length - v.length = 0 := Nat.sub_self _; simp only [h0, List.getElem_cons_zero] at h; exact h
        . intro h idx hi
          by_cases hlt : idx < v.length
          . rw [List.getElem_append_left hlt]; exact h.1 idx hlt
          . have heq : idx = v.length := by omega
            subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
            have h0 : v.length - v.length = 0 := Nat.sub_self _; simp only [h0, List.getElem_cons_zero]; exact h.2
      have hstepG : stStep (shapeStateOfLen S hS v.length) a =
          if (a = histHash M) <-> v.length % (S + 1) = 0 then shapeStateOfLen S hS (v.length + 1)
          else Fin.mk 2 (by omega) := by
        dsimp only [shapeStateOfLen]
        by_cases h0 : v.length = 0
        . rw [ite_eq_left h0, h0]; dsimp only [stStep]; rw [ite_eq_left rfl]
          by_cases ha : a = histHash M
          . rw [ite_eq_left ha, ite_eq_left (Iff.intro (fun _ => Nat.zero_mod _) (fun _ => ha))]; rfl
          . rw [ite_eq_right ha, ite_eq_right (fun h => ha (h.mpr (Nat.zero_mod _)))]
        . rw [ite_eq_right h0]
          by_cases h1 : v.length = 1
          . rw [ite_eq_left h1, h1]; dsimp only [stStep]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            have hm1 : 1 % (S + 1) = 1 := Nat.mod_eq_of_lt (by omega)
            by_cases ha : a = histHash M
            . rw [ite_eq_left ha, ite_eq_right (fun h => by have := h.mp ha; omega)]
            . rw [ite_eq_right ha, ite_eq_left (Iff.intro (fun h => absurd h ha) (fun h => by omega))]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_left (by omega : 4 - 4 + 1 < S)]
              have hm2 : (1 + 1) % (S + 1) = 2 := Nat.mod_eq_of_lt (by omega)
              rw [ite_eq_right (by omega), ite_eq_right (by omega)]; apply Fin.ext; dsimp only []; omega
          . rw [ite_eq_right h1]
            have hmLt := hModLt v.length
            have hmodSucc : (v.length + 1) % (S + 1) =
                if v.length % (S + 1) = S then 0 else v.length % (S + 1) + 1 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < S + 1)]
              by_cases hS' : v.length % (S + 1) = S
              . rw [ite_eq_left hS', hS', Nat.mod_self]
              . rw [ite_eq_right hS', Nat.mod_eq_of_lt (by omega)]
            by_cases hm1 : v.length % (S + 1) = 1
            . rw [ite_eq_left hm1]; dsimp only [stStep]
              rw [ite_eq_right (by omega), ite_eq_left rfl]
              by_cases ha : a = histHash M
              . rw [ite_eq_left ha, ite_eq_right (fun h => by have := h.mp ha; omega)]
              . rw [ite_eq_right ha, ite_eq_left (Iff.intro (fun h => absurd h ha) (fun h => by omega))]
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                have hm2 : (v.length + 1) % (S + 1) = 2 := by rw [hmodSucc, ite_eq_right (by omega)]; omega
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                apply Fin.ext; dsimp only []; omega
            . rw [ite_eq_right hm1]
              by_cases hm0 : v.length % (S + 1) = 0
              . rw [ite_eq_left hm0]; dsimp only [stStep]
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
                by_cases ha : a = histHash M
                . have hm1' : (v.length + 1) % (S + 1) = 1 := by rw [hmodSucc, ite_eq_right (by omega)]; omega
                  rw [ite_eq_left ha, ite_eq_left (Iff.intro (fun _ => hm0) (fun _ => ha)),
                      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hm1']
                . rw [ite_eq_right ha, ite_eq_right (fun h => ha (h.mpr hm0))]
              . rw [ite_eq_right hm0]; dsimp only [stStep]
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
                by_cases ha : a = histHash M
                . rw [ite_eq_left ha, ite_eq_right (fun h => hm0 (h.mp ha))]
                . rw [ite_eq_right ha, ite_eq_left (Iff.intro (fun h => absurd h ha) (fun h => absurd h hm0))]
                  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                  by_cases hS' : v.length % (S + 1) = S
                  . have hm0' : (v.length + 1) % (S + 1) = 0 := by rw [hmodSucc, ite_eq_left hS']
                    rw [dite_right (by omega), ite_eq_right (by omega), ite_eq_left hm0']
                  . have hmN : (v.length + 1) % (S + 1) = v.length % (S + 1) + 1 := by rw [hmodSucc, ite_eq_right hS']
                    rw [dite_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
                    apply Fin.ext; dsimp only []; omega
      constructor
      . intro hg; have hsp := hgoodIff.mp hg; rw [ih.1 hsp.1, hstepG, ite_eq_left hsp.2, hlen]
      . intro hng
        by_cases hgv : Good v
        . rw [ih.1 hgv, hstepG, ite_eq_right (fun ha => hng (hgoodIff.mpr (And.intro hgv ha)))]
        . rw [ih.2 hgv]; rfl
  have hacc : (badShapeNFA M S hS).accepts u = true <-> Not ((u.foldl stStep (Fin.mk 0 (by omega))).val = 1) := by
    dsimp only [badShapeNFA]; rw [NFA.ofDFA_accepts]; rw [decide_eq_true_eq]
  rw [hacc]
  have hEq1 : (u.foldl stStep (Fin.mk 0 (by omega))).val = 1 <-> ValidHistShape M S u := by
    constructor
    . intro h1
      have hg : Good u := Classical.byContradiction fun hng => by
        rw [(hcl u).2 hng] at h1; dsimp only [] at h1; omega
      rw [(hcl u).1 hg] at h1; dsimp only [shapeStateOfLen] at h1
      have hne0 : Not (u.length = 0) := fun h => by rw [ite_eq_left h] at h1; dsimp only [] at h1; omega
      have hne1 : Not (u.length = 1) := fun h => by
        rw [ite_eq_right hne0, ite_eq_left h] at h1; dsimp only [] at h1; omega
      rw [ite_eq_right hne0, ite_eq_right hne1] at h1
      have hm1 : u.length % (S + 1) = 1 := Classical.byContradiction fun hne => by
        rw [ite_eq_right hne] at h1
        by_cases h0 : u.length % (S + 1) = 0
        . rw [ite_eq_left h0] at h1; dsimp only [] at h1; omega
        . rw [ite_eq_right h0] at h1; dsimp only [] at h1; omega
      have hdm := Nat.div_add_mod u.length (S + 1)
      have hqPos : 0 < u.length / (S + 1) := by
        by_cases hq : u.length / (S + 1) = 0
        . rw [hq, Nat.mul_zero, hm1] at hdm; omega
        . exact Nat.zero_lt_of_ne_zero hq
      let m := u.length / (S + 1) - 1
      have hlen : u.length = (m + 1) * (S + 1) + 1 := by
        dsimp only [m]; rw [Nat.sub_add_cancel hqPos, Nat.mul_comm]; omega
      have hApos : 0 < M.alphaSize := by have := M.hAlpha; omega
      let W : Fin (m + 1) -> Fin S -> CfgSym M.numStates M.alphaSize := fun k i =>
        let idx := k.val * (S + 1) + 1 + i.val
        have hidx : idx < u.length := by
          have hk : (k.val + 1) * (S + 1) <= (m + 1) * (S + 1) := Nat.mul_le_mul_right _ k.isLt
          rw [Nat.add_mul, Nat.one_mul] at hk; have := i.isLt; dsimp only [idx]; omega
        have hltA : (u[idx]'hidx).val < cfgAlpha M.numStates M.alphaSize := by
          have hneH : Not (u[idx]'hidx = histHash M) := by
            intro hh; have hz := (hg idx hidx).mp hh
            have hidxEq : idx = (i.val + 1) + (S + 1) * k.val := by
              rw [Nat.mul_comm (S + 1) k.val]; dsimp only [idx]; omega
            rw [hidxEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := i.isLt; omega)] at hz; omega
          have := (u[idx]'hidx).isLt
          by_cases hlt : (u[idx]'hidx).val < cfgAlpha M.numStates M.alphaSize
          . exact hlt
          . exact False.elim (hneH (Fin.ext (by dsimp only [histHash]; omega)))
        CfgSym.ofFin hApos (Fin.mk (u[idx]'hidx).val hltA)
      refine Exists.intro m (Exists.intro W (And.intro hlen (fun idx hidx => ?_)))
      by_cases hz : idx % (S + 1) = 0
      . rw [ite_eq_left hz]; exact (hg idx hidx).mpr hz
      . rw [ite_eq_right hz]
        have hdmI := Nat.div_add_mod idx (S + 1); have hmodLt := hModLt idx
        have hb : idx / (S + 1) < m + 1 := by
          have hlt : idx < (m + 1) * (S + 1) := by
            by_cases heq : idx = (m + 1) * (S + 1)
            . rw [heq, Nat.mul_mod_left] at hz; exact absurd rfl hz
            . omega
          exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos S)).mpr hlt
        refine Exists.intro hb (Exists.intro (by omega) ?_)
        have hidxEq : idx / (S + 1) * (S + 1) + 1 + (idx % (S + 1) - 1) = idx := by
          rw [Nat.mul_comm (idx / (S + 1)) (S + 1)]; omega
        dsimp only [W, histSymOfCfg]; apply Fin.ext; dsimp only []
        rw [CfgSym.toFin_ofFin hApos]
        exact congrArg Fin.val
          (show u[idx]'hidx =
              u[idx / (S + 1) * (S + 1) + 1 + (idx % (S + 1) - 1)]'(by rw [hidxEq]; exact hidx)
            from by congr 1; exact hidxEq.symm)
    . intro hv; cases hv with | intro m hm => cases hm with | intro W hW =>
      have hg : Good u := by
        intro idx hidx; have hc := hW.2 idx hidx
        by_cases hz : idx % (S + 1) = 0
        . rw [ite_eq_left hz] at hc; exact Iff.intro (fun _ => hz) (fun _ => hc)
        . rw [ite_eq_right hz] at hc; cases hc with | intro hb h1 => cases h1 with | intro hc2 hget =>
          refine Iff.intro (fun hh => ?_) (fun h => absurd h hz)
          rw [hget] at hh; have hval := congrArg Fin.val hh; dsimp only [histSymOfCfg, histHash] at hval
          have := (W (Fin.mk (idx / (S + 1)) hb) (Fin.mk (idx % (S + 1) - 1) hc2)).toFin.isLt
          omega
      rw [(hcl u).1 hg]; dsimp only [shapeStateOfLen]
      have hmul : 1 * (S + 1) <= (m + 1) * (S + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos m)
      rw [Nat.one_mul] at hmul
      have hm1 : u.length % (S + 1) = 1 := by
        rw [hW.1, Nat.mul_comm (m + 1) (S + 1), Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hm1]
  exact not_congr hEq1

/-- Component 2 (`3 + S` states): deterministic automaton accepting well-shaped words whose first
    block disagrees with `encCfg S (initCfg M.hAlpha M.start x)`. -/
def badInitNFA (M : DetTM) (S : Nat) (x : List Bool) :
    NFA (cfgAlpha M.numStates M.alphaSize + 1) (3 + S) :=
  NFA.ofDFA (Fin.mk 0 (by omega))
    (fun q a =>
      if q.val = 0 then
        if a = histHash M then
          if hS : 0 < S then Fin.mk 3 (by omega) else Fin.mk 1 (by omega)
        else Fin.mk 2 (by omega)
      else if q.val = 1 then Fin.mk 1 (by omega)
      else if q.val = 2 then Fin.mk 2 (by omega)
      else
        let r := q.val - 3
        let xSym := initTape 3 (Nat.le_refl 3) x r
        let xFin : Fin M.alphaSize := Fin.mk xSym.val (by have := M.hAlpha; have := xSym.isLt; omega)
        let expSym : CfgSym M.numStates M.alphaSize := if r = 0 then .head M.start xFin else .cell xFin
        if a = histSymOfCfg expSym then
          if hlt : r + 1 < S then Fin.mk (q.val + 1) (by omega) else Fin.mk 1 (by omega)
        else Fin.mk 2 (by omega))
    (fun q => decide (q.val = 2))

private theorem badInitNFA_accepts_iff (M : DetTM) {S : Nat} (hS : 1 <= S) (x : List Bool)
    (u : List (Fin (cfgAlpha M.numStates M.alphaSize + 1)))
    (m : Nat) (W : Fin (m + 1) -> Fin S -> CfgSym M.numStates M.alphaSize)
    (hLen : u.length = (m + 1) * (S + 1) + 1)
    (hGet : forall idx (hidx : idx < u.length),
      if idx % (S + 1) = 0 then u[idx]'hidx = histHash M
      else exists (hb : idx / (S + 1) < m + 1) (hc : idx % (S + 1) - 1 < S),
        u[idx]'hidx = histSymOfCfg (W (Fin.mk (idx / (S + 1)) hb) (Fin.mk (idx % (S + 1) - 1) hc))) :
    (badInitNFA M S x).accepts u = true <->
      exists i : Fin S, Not (W (Fin.mk 0 (Nat.succ_pos m)) i = encCfg S (initCfg M.hAlpha M.start x) i) := by
  let stStep : Fin (3 + S) -> Fin (cfgAlpha M.numStates M.alphaSize + 1) -> Fin (3 + S) :=
    fun q a =>
      if q.val = 0 then
        if a = histHash M then
          if hS' : 0 < S then Fin.mk 3 (by omega) else Fin.mk 1 (by omega)
        else Fin.mk 2 (by omega)
      else if q.val = 1 then Fin.mk 1 (by omega)
      else if q.val = 2 then Fin.mk 2 (by omega)
      else
        let r := q.val - 3
        let xSym := initTape 3 (Nat.le_refl 3) x r
        let xFin : Fin M.alphaSize := Fin.mk xSym.val (by have := M.hAlpha; have := xSym.isLt; omega)
        let expSym : CfgSym M.numStates M.alphaSize := if r = 0 then .head M.start xFin else .cell xFin
        if a = histSymOfCfg expSym then
          if hlt : r + 1 < S then Fin.mk (q.val + 1) (by omega) else Fin.mk 1 (by omega)
        else Fin.mk 2 (by omega)
  let initW := encCfg S (initCfg M.hAlpha M.start x)
  have h1 : S + 2 <= u.length := by
    have := Nat.mul_le_mul_right (S + 1) (by omega : 1 <= m + 1); rw [Nat.one_mul] at this; omega
  have hU0 : u[0]'(by omega) = histHash M := by
    have hc := hGet 0 (by omega); rw [ite_eq_left (Nat.zero_mod _)] at hc; exact hc
  have hUcell : forall i : Fin S, u[i.val + 1]'(by have := i.isLt; omega) =
      histSymOfCfg (W (Fin.mk 0 (Nat.succ_pos m)) i) := by
    intro i; have hlt : i.val + 1 < S + 1 := by have := i.isLt; omega
    have hc := hGet (i.val + 1) (by omega)
    rw [ite_eq_right (by rw [Nat.mod_eq_of_lt hlt]; omega)] at hc
    cases hc with | intro hb h2 => cases h2 with | intro hc2 hget =>
    rw [hget]; congr 1; congr 1
    . apply Fin.ext; exact Nat.div_eq_of_lt hlt
    . apply Fin.ext; dsimp only []; rw [Nat.mod_eq_of_lt hlt]; omega
  have hExp : forall i : Fin S,
      (if i.val = 0 then CfgSym.head M.start (Fin.mk (initTape 3 (Nat.le_refl 3) x i.val).val
            (by have := M.hAlpha; have := (initTape 3 (Nat.le_refl 3) x i.val).isLt; omega))
       else CfgSym.cell (Fin.mk (initTape 3 (Nat.le_refl 3) x i.val).val
            (by have := M.hAlpha; have := (initTape 3 (Nat.le_refl 3) x i.val).isLt; omega))) = initW i := by
    intro i; dsimp only [initW, encCfg, initCfg]
    have htv : Fin.mk (initTape 3 (Nat.le_refl 3) x i.val).val
        (by have := M.hAlpha; have := (initTape 3 (Nat.le_refl 3) x i.val).isLt; omega) =
        initTape M.alphaSize M.hAlpha x i.val := Fin.ext (initTape_val_eq (Nat.le_refl 3) M.hAlpha x i.val)
    rw [htv]
  have hPre : forall (k : Nat) (hk : k <= S),
      (u.take (k + 1)).foldl stStep (Fin.mk 0 (by omega)) =
        if (forall j : Fin S, j.val < k -> W (Fin.mk 0 (Nat.succ_pos m)) j = initW j) then
          if hlt : k < S then Fin.mk (3 + k) (by omega) else Fin.mk 1 (by omega)
        else Fin.mk 2 (by omega) := by
    intro k; induction k with
    | zero =>
      intro _
      have ht1 : u.take 1 = [u[0]'(by omega)] := by
        have := List.take_succ_eq_append_getElem (l := u) (i := 0) (by omega)
        simpa only [List.take_zero, List.nil_append] using this
      rw [ht1]; dsimp only [List.foldl, stStep]
      rw [ite_eq_left rfl, hU0, ite_eq_left rfl, dite_left (by omega : 0 < S),
          ite_eq_left (fun _ hj => by omega)]
    | succ k ih =>
      intro hk
      have htk : u.take (k + 2) = u.take (k + 1) ++ [u[k + 1]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htk, List.foldl_append]; dsimp only [List.foldl]
      rw [ih (by omega)]
      let iK : Fin S := Fin.mk k (by omega)
      by_cases hall : forall j : Fin S, j.val < k -> W (Fin.mk 0 (Nat.succ_pos m)) j = initW j
      . rw [ite_eq_left hall, dite_left (by omega : k < S)]
        dsimp only [stStep]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have hsub : 3 + k - 3 = k := by omega
        simp only [hsub]; rw [hExp iK, hUcell iK]
        by_cases hmk : W (Fin.mk 0 (Nat.succ_pos m)) iK = initW iK
        . rw [ite_eq_left (congrArg histSymOfCfg hmk)]
          have hall' : forall j : Fin S, j.val < k + 1 -> W (Fin.mk 0 (Nat.succ_pos m)) j = initW j := by
            intro j hj; by_cases hlt : j.val < k
            . exact hall j hlt
            . have hjEq : j = iK := Fin.ext (by dsimp only [iK]; omega)
              rw [hjEq]; exact hmk
          rw [ite_eq_left hall']
          by_cases hltS : k + 1 < S
          . rw [dite_left hltS, dite_left hltS]; apply Fin.ext; dsimp only []; omega
          . rw [dite_right hltS, dite_right hltS]
        . have hneSym : Not (histSymOfCfg (W (Fin.mk 0 (Nat.succ_pos m)) iK) = histSymOfCfg (initW iK)) := by
            intro h; apply hmk; have ho := congrArg (optCfgOfHist M) h
            rw [optCfgOfHist_sym, optCfgOfHist_sym] at ho; injection ho
          rw [ite_eq_right hneSym, ite_eq_right (fun hall' => hmk (hall' iK (Nat.lt_succ_self k)))]
      . rw [ite_eq_right hall, ite_eq_right (fun hall' => hall (fun j hj => hall' j (by omega)))]
        dsimp only [stStep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hfix : forall (q : Fin (3 + S)) (v : List (Fin (cfgAlpha M.numStates M.alphaSize + 1))),
      (q.val = 1 \/ q.val = 2) -> v.foldl stStep q = q := by
    intro q v hq; induction v with
    | nil => rfl
    | cons a vs ih =>
      dsimp only [List.foldl]
      have h1 : stStep q a = q := by
        cases hq with
        | inl hq1 =>
          dsimp only [stStep]; rw [ite_eq_right (by omega), ite_eq_left hq1]; exact Fin.ext hq1.symm
        | inr hq2 =>
          dsimp only [stStep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hq2]
          exact Fin.ext hq2.symm
      rw [h1]; exact ih
  have hsp : u = u.take (S + 1) ++ u.drop (S + 1) := (List.take_append_drop (S + 1) u).symm
  dsimp only [badInitNFA]; rw [NFA.ofDFA_accepts, hsp, List.foldl_append, hPre S (Nat.le_refl S)]
  rw [dite_right (Nat.lt_irrefl S)]
  by_cases hall : forall j : Fin S, j.val < S -> W (Fin.mk 0 (Nat.succ_pos m)) j = initW j
  . rw [ite_eq_left hall, hfix _ _ (Or.inl rfl)]
    exact Iff.intro (fun h => by cases h) (fun hex => by cases hex with | intro i hi => exact absurd (hall i i.isLt) hi)
  . rw [ite_eq_right hall, hfix _ _ (Or.inr rfl)]
    exact Iff.intro (fun _ => Classical.byContradiction fun hno =>
      hall (fun j _ => Classical.byContradiction fun hne => hno (Exists.intro j hne))) (fun _ => rfl)

/-- Predicate testing whether a history letter encodes a head in `M.accept`. -/
def isAcceptHistLetter (M : DetTM) (a : Fin (cfgAlpha M.numStates M.alphaSize + 1)) : Bool :=
  match optCfgOfHist M a with
  | some (.head q _) => decide (q = M.accept)
  | _ => false

/-- Component 3 (`2` states): deterministic automaton accepting words with no `M.accept` head symbol. -/
def noAccNFA (M : DetTM) : NFA (cfgAlpha M.numStates M.alphaSize + 1) 2 :=
  NFA.ofDFA (Fin.mk 0 (by omega))
    (fun q a => if q.val = 0 then (if isAcceptHistLetter M a then Fin.mk 1 (by omega) else Fin.mk 0 (by omega))
      else Fin.mk 1 (by omega))
    (fun q => decide (q.val = 0))

private theorem noAccNFA_accepts_iff (M : DetTM)
    (u : List (Fin (cfgAlpha M.numStates M.alphaSize + 1))) :
    (noAccNFA M).accepts u = true <->
      forall idx (hidx : idx < u.length) (a : Fin M.alphaSize),
        Not (optCfgOfHist M (u[idx]'hidx) = some (.head M.accept a)) := by
  let stStep : Fin 2 -> Fin (cfgAlpha M.numStates M.alphaSize + 1) -> Fin 2 :=
    fun q a => if q.val = 0 then (if isAcceptHistLetter M a then Fin.mk 1 (by omega) else Fin.mk 0 (by omega))
      else Fin.mk 1 (by omega)
  have haccL : forall a, isAcceptHistLetter M a = false <->
      forall sym : Fin M.alphaSize, Not (optCfgOfHist M a = some (.head M.accept sym)) := by
    intro a; dsimp only [isAcceptHistLetter]
    cases ho : optCfgOfHist M a with
    | none => exact Iff.intro (fun _ _ h => by cases h) (fun _ => rfl)
    | some c => cases c with
      | cell _ => exact Iff.intro (fun _ _ h => by cases h) (fun _ => rfl)
      | head q sym =>
        dsimp only []
        by_cases hq : q = M.accept
        . rw [decide_eq_true hq]; exact Iff.intro (fun h => by cases h) (fun h => False.elim (h sym (by rw [hq])))
        . rw [decide_eq_false hq]
          exact Iff.intro (fun _ s h => by injection h with hc; injection hc with hqq _; exact hq hqq) (fun _ => rfl)
  have hfold : forall v : List (Fin (cfgAlpha M.numStates M.alphaSize + 1)),
      (v.foldl stStep (Fin.mk 0 (by omega))).val = 0 <->
      forall idx (hidx : idx < v.length), isAcceptHistLetter M (v[idx]'hidx) = false := by
    refine list_snoc_ind (fun v => (v.foldl stStep (Fin.mk 0 (by omega))).val = 0 <->
        forall idx (hidx : idx < v.length), isAcceptHistLetter M (v[idx]'hidx) = false) ?_ ?_
    . exact Iff.intro (fun _ _ hi => by simp at hi) (fun _ => rfl)
    . intro v a ih; rw [List.foldl_append]; dsimp only [List.foldl, stStep]
      have hlen : (v ++ [a]).length = v.length + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
      constructor
      . intro h0 idx hi
        by_cases hv0 : (v.foldl stStep (Fin.mk 0 (by omega))).val = 0
        . rw [ite_eq_left hv0] at h0
          have haF : isAcceptHistLetter M a = false := by
            cases ha : isAcceptHistLetter M a
            . rfl
            . rw [ha, ite_eq_left rfl] at h0; dsimp only [] at h0; omega
          by_cases hlt : idx < v.length
          . rw [List.getElem_append_left hlt]; exact ih.mp hv0 idx hlt
          . have heq : idx = v.length := by omega
            subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
            have hz : v.length - v.length = 0 := Nat.sub_self _; simp only [hz, List.getElem_cons_zero]; exact haF
        . rw [ite_eq_right hv0] at h0; dsimp only [] at h0; omega
      . intro hall
        have hv0 : (v.foldl stStep (Fin.mk 0 (by omega))).val = 0 := ih.mpr (fun idx hi => by
          have h := hall idx (by rw [hlen]; omega); rw [List.getElem_append_left hi] at h; exact h)
        have haF : isAcceptHistLetter M a = false := by
          have h := hall v.length (by rw [hlen]; omega)
          rw [List.getElem_append_right (Nat.le_refl _)] at h
          have hz : v.length - v.length = 0 := Nat.sub_self _; simp only [hz, List.getElem_cons_zero] at h; exact h
        rw [ite_eq_left hv0, haF]; rfl
  dsimp only [noAccNFA]; rw [NFA.ofDFA_accepts, decide_eq_true_eq, hfold u]
  exact Iff.intro (fun h idx hi => (haccL _).mp (h idx hi)) (fun h idx hi => (haccL _).mpr (h idx hi))

/-- Constant prefix state count `2 + (A + 1) + (A + 1) * A` for `badStepNFA`. -/
def stepConst (M : DetTM) : Nat :=
  let A := cfgAlpha M.numStates M.alphaSize
  2 + (A + 1) + (A + 1) * A

/-- Encodes `Option (CfgSym)` to `Fin (cfgAlpha + 1)`. -/
def optCfgIdx (M : DetTM) : Option (CfgSym M.numStates M.alphaSize) -> Fin (cfgAlpha M.numStates M.alphaSize + 1)
  | none => histHash M
  | some c => histSymOfCfg c

private theorem optCfgOfHist_optCfgIdx (M : DetTM) (o : Option (CfgSym M.numStates M.alphaSize)) :
    optCfgOfHist M (optCfgIdx M o) = o := by
  cases o with | none => exact optCfgOfHist_hash M | some c => exact optCfgOfHist_sym c

private theorem optCfgIdx_optCfgOfHist (M : DetTM) (a : Fin (cfgAlpha M.numStates M.alphaSize + 1)) :
    optCfgIdx M (optCfgOfHist M a) = a := by
  dsimp only [optCfgOfHist]
  by_cases hlt : a.val < cfgAlpha M.numStates M.alphaSize
  . rw [dite_left hlt]; apply Fin.ext; dsimp only [optCfgIdx, histSymOfCfg]
    exact congrArg Fin.val (CfgSym.toFin_ofFin (by have := M.hAlpha; omega) (Fin.mk a.val hlt))
  . rw [dite_right hlt]; apply Fin.ext; dsimp only [optCfgIdx, histHash]; have := a.isLt; omega

/-- Component 4 (`stepConst M + S * (A + 1)` states): Stockmeyer-Meyer 3-symbol window NFA
    accepting words with a local `localNextCell` transition violation at distance `S + 1`. -/
def badStepNFA (M : DetTM) (S : Nat) :
    NFA (cfgAlpha M.numStates M.alphaSize + 1) (stepConst M + S * (cfgAlpha M.numStates M.alphaSize + 1)) :=
  let A := cfgAlpha M.numStates M.alphaSize
  let Ap1 := A + 1
  let C := stepConst M
  let hApos : 0 < M.alphaSize := by have := M.hAlpha; omega
  let hCfgPos : 0 < A := Nat.mul_pos (Nat.succ_pos _) hApos
  { init := fun q => decide (q.val = 0)
    trans := fun a p q =>
      if p.val = 0 then
        decide (q.val = 0) || decide (q.val = 2 + a.val)
      else if p.val = 1 then
        decide (q.val = 1)
      else if p.val < 2 + Ap1 then
        let idxL := p.val - 2
        if a.val < A then decide (q.val = 2 + Ap1 + idxL * A + a.val) else false
      else if p.val < C then
        let off := p.val - (2 + Ap1)
        let lVal := off / A
        let cVal := off % A
        let lOpt := if h : lVal < A then some (CfgSym.ofFin hApos (Fin.mk lVal h)) else none
        let cSym := CfgSym.ofFin hApos (Fin.mk cVal (Nat.mod_lt _ hCfgPos))
        let expIdx := (optCfgIdx M (localNextCell M lOpt cSym (optCfgOfHist M a))).val
        if 0 < S then decide (q.val = C + (S - 1) * Ap1 + expIdx) else false
      else
        let off := p.val - C
        let r := off / Ap1
        let expIdx := off % Ap1
        if r = 0 then decide (Not (expIdx = a.val)) && decide (q.val = 1)
        else decide (q.val = C + (r - 1) * Ap1 + expIdx)
    final := fun q => decide (q.val = 1) }

private theorem nfa_run_step_iff {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize)
    (u : List (Fin sigmaSize)) (a : Fin sigmaSize) (q : Fin qSize) :
    N.run (u ++ [a]) q = true <-> exists p : Fin qSize, N.run u p = true /\ N.trans a p q = true := by
  dsimp only [NFA.run]; rw [List.foldl_append]; dsimp only [List.foldl, NFA.step]
  rw [nfa_any_allFin_iff]
  exact Iff.intro
    (fun h => by cases h with | intro p hp => exact Exists.intro p ((Bool.and_eq_true _ _).mp hp))
    (fun h => by cases h with | intro p hp => exact Exists.intro p ((Bool.and_eq_true _ _).mpr hp))

private theorem badStepNFA_accepts_iff (M : DetTM) {S : Nat} (hS : 1 <= S)
    (u : List (Fin (cfgAlpha M.numStates M.alphaSize + 1))) :
    (badStepNFA M S).accepts u = true <->
      exists (p : Nat) (hp : p + S + 2 < u.length) (C : CfgSym M.numStates M.alphaSize),
        optCfgOfHist M (u[p + 1]'(by omega)) = some C /\
        Not (localNextCell M (optCfgOfHist M (u[p]'(by omega))) C (optCfgOfHist M (u[p + 2]'(by omega))) =
             optCfgOfHist M (u[p + S + 2]'hp)) := by
  let A := cfgAlpha M.numStates M.alphaSize
  let Ap1 := A + 1
  let Cs := stepConst M
  let N := badStepNFA M S
  have hApos : 0 < M.alphaSize := by have := M.hAlpha; omega
  have hCfgPos : 0 < A := Nat.mul_pos (Nat.succ_pos _) hApos
  have hAp1Pos : 0 < Ap1 := Nat.succ_pos A
  have hStep : forall (L : Nat) (hL : L <= u.length) (q : Fin (Cs + S * Ap1)),
      N.run (u.take L) q = true <->
        (q.val = 0) \/
        (q.val = 1 /\ exists (p : Nat) (hp : p + S + 2 < u.length), p + S + 3 <= L /\
          exists C, optCfgOfHist M (u[p + 1]'(by omega)) = some C /\
            Not (localNextCell M (optCfgOfHist M (u[p]'(by omega))) C (optCfgOfHist M (u[p + 2]'(by omega))) =
                 optCfgOfHist M (u[p + S + 2]'hp))) \/
        (2 <= q.val /\ q.val < 2 + Ap1 /\ exists (p : Nat) (hp : p < u.length),
          p + 1 = L /\ (u[p]'hp).val = q.val - 2) \/
        (2 + Ap1 <= q.val /\ q.val < Cs /\ exists (p : Nat) (hp : p + 1 < u.length),
          p + 2 = L /\ (u[p + 1]'hp).val < A /\
          q.val = 2 + Ap1 + (u[p]'(by omega)).val * A + (u[p + 1]'hp).val) \/
        (Cs <= q.val /\
          let r := (q.val - Cs) / Ap1
          let expIdx := (q.val - Cs) % Ap1
          exists (p : Nat) (hp : p + 2 < u.length), p + 3 + (S - 1 - r) = L /\
            exists C, optCfgOfHist M (u[p + 1]'(by omega)) = some C /\
              (optCfgIdx M (localNextCell M (optCfgOfHist M (u[p]'(by omega))) C
                (optCfgOfHist M (u[p + 2]'hp)))).val = expIdx) := by
    intro L; induction L with
    | zero =>
      intro _ q; dsimp only [List.take, N, NFA.run, List.foldl, badStepNFA]
      constructor
      . intro h0; exact Or.inl (of_decide_eq_true h0)
      . intro h; rcases h with h0 | h1 | h2 | h3 | h4
        . exact decide_eq_true h0
        . cases h1.2 with | intro _ hp => cases hp with | intro _ h => omega
        . cases h2.2.2 with | intro _ hp => cases hp with | intro _ h => omega
        . cases h3.2.2 with | intro _ hp => cases hp with | intro _ h => omega
        . cases h4.2 with | intro _ hp => cases hp with | intro _ h => omega
    | succ L ih =>
      intro hL q
      have htake : u.take (L + 1) = u.take L ++ [u[L]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
      rw [htake, nfa_run_step_iff]
      let a := u[L]'(by omega)
      have hCsDef : Cs = 2 + Ap1 + Ap1 * A := rfl
      have hDivModWait : forall (r e : Nat), r < S -> e < Ap1 ->
          Cs + r * Ap1 + e < Cs + S * Ap1 /\
          (Cs + r * Ap1 + e - Cs) / Ap1 = r /\
          (Cs + r * Ap1 + e - Cs) % Ap1 = e := by
        intro r e hr he
        have hmul : (r + 1) * Ap1 <= S * Ap1 := Nat.mul_le_mul_right Ap1 hr
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hsub : Cs + r * Ap1 + e - Cs = e + Ap1 * r := by rw [Nat.mul_comm Ap1 r]; omega
        refine And.intro (by omega) (And.intro ?_ ?_)
        . rw [hsub, Nat.add_mul_div_left _ _ hAp1Pos, Nat.div_eq_of_lt he, Nat.zero_add]
        . rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
      have hDivModLC : forall (l c : Nat), l < Ap1 -> c < A ->
          2 + Ap1 + l * A + c < Cs /\
          (2 + Ap1 + l * A + c - (2 + Ap1)) / A = l /\
          (2 + Ap1 + l * A + c - (2 + Ap1)) % A = c := by
        intro l c hl hc
        have hmul : (l + 1) * A <= Ap1 * A := Nat.mul_le_mul_right A hl
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hsub : 2 + Ap1 + l * A + c - (2 + Ap1) = c + A * l := by rw [Nat.mul_comm A l]; omega
        refine And.intro (by omega) (And.intro ?_ ?_)
        . rw [hsub, Nat.add_mul_div_left _ _ hCfgPos, Nat.div_eq_of_lt hc, Nat.zero_add]
        . rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      constructor
      . intro h; cases h with | intro p0 hp0 =>
        have hpre := (ih (by omega) p0).mp hp0.1
        have htr := hp0.2; dsimp only [N, badStepNFA] at htr
        rcases hpre with h0 | h1 | h2 | h3 | h4
        . rw [ite_eq_left h0] at htr; simp only [Bool.or_eq_true, decide_eq_true_eq] at htr
          cases htr with
          | inl hq0 => exact Or.inl hq0
          | inr hqL =>
            right; right; left
            refine And.intro (by omega) (And.intro (by have := a.isLt; dsimp only [Ap1]; omega)
              (Exists.intro L (Exists.intro (by omega) (And.intro rfl (by omega)))))
        . rw [ite_eq_right (by omega), ite_eq_left h1.1] at htr
          have hq1 : q.val = 1 := of_decide_eq_true htr
          cases h1.2 with | intro p hp => cases hp with | intro hpLt hpe =>
          right; left; exact And.intro hq1 (Exists.intro p (Exists.intro hpLt (And.intro (by omega) hpe.2)))
        . rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2.2.1] at htr
          by_cases haLt : a.val < A
          . rw [ite_eq_left haLt] at htr
            have hqEq : q.val = 2 + Ap1 + (p0.val - 2) * A + a.val := of_decide_eq_true htr
            cases h2.2.2 with | intro p hp => cases hp with | intro hpLt hpe =>
            have hL1 : p + 1 = L := hpe.1
            have hdm := hDivModLC (u[p]'hpLt).val a.val (u[p]'hpLt).isLt haLt
            right; right; right; left
            refine And.intro (by omega) (And.intro (by rw [hqEq, <- hpe.2]; exact hdm.1)
              (Exists.intro p (Exists.intro (by omega) (And.intro (by omega) (And.intro ?_ ?_)))))
            . have hget : u[p + 1]'(by omega) = a := by dsimp only [a]; congr 1
              rw [hget]; exact haLt
            . have hget : u[p + 1]'(by omega) = a := by dsimp only [a]; congr 1
              rw [hget, hqEq, hpe.2]
          . rw [ite_eq_right haLt] at htr; cases htr
        . rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3.2.1] at htr
          rw [ite_eq_left (by omega : 0 < S)] at htr
          have hqEq : q.val = Cs + (S - 1) * Ap1 +
              (optCfgIdx M (localNextCell M
                (if h : (p0.val - (2 + Ap1)) / A < A
                 then some (CfgSym.ofFin hApos (Fin.mk ((p0.val - (2 + Ap1)) / A) h)) else none)
                (CfgSym.ofFin hApos (Fin.mk ((p0.val - (2 + Ap1)) % A) (Nat.mod_lt _ hCfgPos)))
                (optCfgOfHist M a))).val := of_decide_eq_true htr
          cases h3.2.2 with | intro p hp => cases hp with | intro hpLt hpe =>
          have hL2 : p + 2 = L := hpe.1
          have hdm := hDivModLC (u[p]'(by omega)).val (u[p + 1]'hpLt).val (u[p]'(by omega)).isLt hpe.2.1
          rw [<- hpe.2.2] at hdm
          have hlOpt :
              (if h : (p0.val - (2 + Ap1)) / A < A
               then some (CfgSym.ofFin hApos (Fin.mk ((p0.val - (2 + Ap1)) / A) h)) else none) =
              optCfgOfHist M (u[p]'(by omega)) := by
            dsimp only [optCfgOfHist]; rw [hdm.2.1]
          let C0 := CfgSym.ofFin hApos (Fin.mk ((p0.val - (2 + Ap1)) % A) (Nat.mod_lt _ hCfgPos))
          have hC0 : optCfgOfHist M (u[p + 1]'hpLt) = some C0 := by
            dsimp only [optCfgOfHist, C0]; rw [dite_left hpe.2.1]; congr 1; congr 1; exact Fin.ext hdm.2.2.symm
          have hWait := hDivModWait (S - 1)
            (optCfgIdx M (localNextCell M (optCfgOfHist M (u[p]'(by omega))) C0
              (optCfgOfHist M a))).val
            (by omega) (optCfgIdx M _).isLt
          rw [hlOpt] at hqEq
          have hqW : (q.val - Cs) / Ap1 = S - 1 /\ (q.val - Cs) % Ap1 =
              (optCfgIdx M (localNextCell M (optCfgOfHist M (u[p]'(by omega))) C0 (optCfgOfHist M a))).val := by
            rw [hqEq]; exact hWait.2
          right; right; right; right
          refine And.intro (by omega) (Exists.intro p (Exists.intro (by omega)
            (And.intro (by rw [hqW.1]; omega) (Exists.intro C0 (And.intro hC0 ?_)))))
          have hget : u[p + 2]'(by omega) = a := by dsimp only [a]; congr 1
          rw [hget, hqW.2]
        . rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at htr
          cases h4.2 with | intro p hp => cases hp with | intro hpLt hpe =>
          cases hpe.2 with | intro C0 hC0 =>
          have hrLt : (p0.val - Cs) / Ap1 < S := (Nat.div_lt_iff_lt_mul hAp1Pos).mpr (by have := p0.isLt; omega)
          by_cases hr0 : (p0.val - Cs) / Ap1 = 0
          . rw [ite_eq_left hr0] at htr
            simp only [Bool.and_eq_true, decide_eq_true_eq] at htr
            have hLS : p + S + 2 = L := by rw [hr0] at hpe; omega
            right; left
            refine And.intro htr.2 (Exists.intro p (Exists.intro (by omega)
              (And.intro (by omega) (Exists.intro C0 (And.intro hC0.1 ?_)))))
            intro hEq; apply htr.1
            have hget : u[p + S + 2]'(by omega) = a := by dsimp only [a]; congr 1
            rw [hget] at hEq
            have hi := congrArg (fun o => (optCfgIdx M o).val) hEq
            rw [hC0.2, optCfgIdx_optCfgOfHist] at hi; exact hi
          . rw [ite_eq_right hr0] at htr
            have hrPos : 1 <= (p0.val - Cs) / Ap1 := Nat.zero_lt_of_ne_zero hr0
            have hqEq : q.val = Cs + ((p0.val - Cs) / Ap1 - 1) * Ap1 + (p0.val - Cs) % Ap1 := of_decide_eq_true htr
            have hWait := hDivModWait ((p0.val - Cs) / Ap1 - 1) ((p0.val - Cs) % Ap1) (by omega) (Nat.mod_lt _ hAp1Pos)
            right; right; right; right
            refine And.intro (by omega) (Exists.intro p (Exists.intro hpLt
              (And.intro (by
                have hpe1 : p + 3 + (S - 1 - (p0.val - Cs) / Ap1) = L := hpe.1
                rw [hqEq, hWait.2.1]; omega) (Exists.intro C0 (And.intro hC0.1 ?_)))))
            rw [hqEq, hWait.2.2]; exact hC0.2
      . intro h; rcases h with h0 | h1 | h2 | h3 | h4
        . refine Exists.intro (Fin.mk 0 (by omega)) (And.intro ((ih (by omega) _).mpr (Or.inl rfl)) ?_)
          dsimp only [N, badStepNFA]; rw [ite_eq_left rfl]; simp only [h0, decide_true, Bool.true_or]
        . cases h1.2 with | intro p hp => cases hp with | intro hpLt hpe =>
          cases hpe.2 with | intro C0 hC0 =>
          by_cases hprev : p + S + 3 <= L
          . refine Exists.intro (Fin.mk 1 (by omega)) (And.intro ((ih (by omega) _).mpr
              (Or.inr (Or.inl (And.intro rfl (Exists.intro p (Exists.intro hpLt
                (And.intro hprev (Exists.intro C0 hC0)))))))) ?_)
            dsimp only [N, badStepNFA]; rw [ite_eq_right (by omega), ite_eq_left rfl]; exact decide_eq_true h1.1
          . have hLS : p + S + 2 = L := by omega
            let expIdx := (optCfgIdx M (localNextCell M (optCfgOfHist M (u[p]'(by omega))) C0
              (optCfgOfHist M (u[p + 2]'(by omega))))).val
            have hW := hDivModWait 0 expIdx hS (optCfgIdx M _).isLt
            let pW : Fin (Cs + S * Ap1) := Fin.mk (Cs + 0 * Ap1 + expIdx) hW.1
            refine Exists.intro pW (And.intro ((ih (by omega) pW).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (And.intro (by dsimp only [pW]; omega)
                (Exists.intro p (Exists.intro (by omega) (And.intro (by dsimp only [pW]; rw [hW.2.1]; omega)
                  (Exists.intro C0 (And.intro hC0.1 (by dsimp only [pW]; rw [hW.2.2])))))))))))) ?_)
            dsimp only [N, badStepNFA, pW]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            rw [ite_eq_left (by change (Cs + 0 * Ap1 + expIdx - Cs) / Ap1 = 0; rw [hW.2.1])]
            have hne : Not ((Cs + 0 * Ap1 + expIdx - Cs) % Ap1 = a.val) := by
              rw [hW.2.2]
              intro hEq; apply hC0.2
              have hget : u[p + S + 2]'hpLt = a := by dsimp only [a]; congr 1
              rw [hget]
              have hfin : optCfgIdx M (localNextCell M (optCfgOfHist M (u[p]'(by omega))) C0
                  (optCfgOfHist M (u[p + 2]'(by omega)))) = a :=
                Fin.ext hEq
              have := congrArg (optCfgOfHist M) hfin
              rw [optCfgOfHist_optCfgIdx] at this; exact this
            dsimp only [Cs, Ap1, a] at hne
            rw [decide_eq_true hne, decide_eq_true h1.1]; rfl
        . cases h2.2.2 with | intro p hp => cases hp with | intro hpLt hpe =>
          have hpEq : p = L := by omega
          subst hpEq
          refine Exists.intro (Fin.mk 0 (by omega)) (And.intro ((ih (by omega) _).mpr (Or.inl rfl)) ?_)
          dsimp only [N, badStepNFA]; rw [ite_eq_left rfl]
          have hqEq : q.val = 2 + (u[p]'hpLt).val := by omega
          simp only [hqEq, decide_true, Bool.or_true]
        . cases h3.2.2 with | intro p hp => cases hp with | intro hpLt hpe =>
          have hL1 : p + 1 = L := by omega
          let pL : Fin (Cs + S * Ap1) :=
            Fin.mk (2 + (u[p]'(by omega)).val)
              (by have := (u[p]'(by omega)).isLt; dsimp only [Cs, stepConst]; omega)
          refine Exists.intro pL (And.intro ((ih (by omega) pL).mpr
            (Or.inr (Or.inr (Or.inl (And.intro (by dsimp only [pL]; omega)
              (And.intro (by dsimp only [pL, Ap1]; have := (u[p]'(by omega)).isLt; omega)
                (Exists.intro p (Exists.intro (by omega) (And.intro hL1 (by dsimp only [pL]; omega)))))))))) ?_)
          dsimp only [N, badStepNFA, pL]
          have hltL : 2 + (u[p]'(by omega)).val < 2 + Ap1 := by have := (u[p]'(by omega)).isLt; dsimp only [Ap1]; omega
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hltL]
          have hget : u[p + 1]'hpLt = a := by dsimp only [a]; congr 1
          rw [hget] at hpe
          rw [ite_eq_left hpe.2.1]; apply decide_eq_true; rw [hpe.2.2]
          have hsub2 : 2 + (u[p]'(by omega)).val - 2 = (u[p]'(by omega)).val := by omega
          rw [hsub2]
        . cases h4.2 with | intro p hp => cases hp with | intro hpLt hpe =>
          cases hpe.2 with | intro C0 hC0 =>
          let r := (q.val - Cs) / Ap1
          let expIdx := (q.val - Cs) % Ap1
          have hrLt : r < S := (Nat.div_lt_iff_lt_mul hAp1Pos).mpr (by have := q.isLt; omega)
          have hdmQ : Cs + r * Ap1 + expIdx = q.val := by
            have := Nat.div_add_mod (q.val - Cs) Ap1; rw [Nat.mul_comm] at this; dsimp only [r, expIdx]; omega
          by_cases hrS : r + 1 = S
          . have hL2 : p + 2 = L := by omega
            have hC0Val : (u[p + 1]'(by omega)).val < A := by
              have hc := hC0.1; dsimp only [optCfgOfHist] at hc
              by_cases hlt : (u[p + 1]'(by omega)).val < A
              . exact hlt
              . rw [dite_right hlt] at hc; cases hc
            have hdm := hDivModLC (u[p]'(by omega)).val (u[p + 1]'(by omega)).val (u[p]'(by omega)).isLt hC0Val
            let pLC : Fin (Cs + S * Ap1) :=
              Fin.mk (2 + Ap1 + (u[p]'(by omega)).val * A + (u[p + 1]'(by omega)).val) (by omega)
            refine Exists.intro pLC (And.intro ((ih (by omega) pLC).mpr
              (Or.inr (Or.inr (Or.inr (Or.inl (And.intro (by dsimp only [pLC]; omega)
                (And.intro hdm.1 (Exists.intro p (Exists.intro (by omega)
                  (And.intro hL2 (And.intro hC0Val rfl))))))))))) ?_)
            dsimp only [N, badStepNFA, pLC]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hdm.1,
                ite_eq_left (by omega : 0 < S)]
            apply decide_eq_true
            have hdivC : (2 + Ap1 + (u[p]'(by omega)).val * A + (u[p + 1]'(by omega)).val - (2 + Ap1)) / A =
                (u[p]'(by omega)).val := hdm.2.1
            have hmodC : (2 + Ap1 + (u[p]'(by omega)).val * A + (u[p + 1]'(by omega)).val - (2 + Ap1)) % A =
                (u[p + 1]'(by omega)).val := hdm.2.2
            have hlOpt : (if h : (2 + Ap1 + (u[p]'(by omega)).val * A + (u[p + 1]'(by omega)).val - (2 + Ap1)) / A < A
                then some (CfgSym.ofFin hApos
                  (Fin.mk ((2 + Ap1 + (u[p]'(by omega)).val * A + (u[p + 1]'(by omega)).val - (2 + Ap1)) / A) h))
                else none) = optCfgOfHist M (u[p]'(by omega)) := by
              dsimp only [optCfgOfHist]; rw [hdivC]
            have hcEq : CfgSym.ofFin hApos
                (Fin.mk ((2 + Ap1 + (u[p]'(by omega)).val * A + (u[p + 1]'(by omega)).val - (2 + Ap1)) % A)
                  (Nat.mod_lt _ hCfgPos)) = C0 := by
              have hfin : Fin.mk ((2 + Ap1 + (u[p]'(by omega)).val * A + (u[p + 1]'(by omega)).val - (2 + Ap1)) % A)
                  (Nat.mod_lt _ hCfgPos) =
                  Fin.mk (u[p + 1]'(by omega)).val hC0Val := Fin.ext hmodC
              rw [hfin]
              have hc := hC0.1; dsimp only [optCfgOfHist] at hc; rw [dite_left hC0Val] at hc; injection hc
            have hget : u[p + 2]'hpLt = a := by dsimp only [a]; congr 1
            change q.val = Cs + (S - 1) * Ap1 +
              (optCfgIdx M (localNextCell M
                (if h : (2 + Ap1 + (u[p]'(by omega)).val * A + (u[p + 1]'(by omega)).val - (2 + Ap1)) / A < A
                 then some (CfgSym.ofFin hApos
                   (Fin.mk ((2 + Ap1 + (u[p]'(by omega)).val * A + (u[p + 1]'(by omega)).val - (2 + Ap1)) / A) h))
                 else none)
                (CfgSym.ofFin hApos
                  (Fin.mk ((2 + Ap1 + (u[p]'(by omega)).val * A + (u[p + 1]'(by omega)).val - (2 + Ap1)) % A)
                    (Nat.mod_lt _ hCfgPos)))
                (optCfgOfHist M a))).val
            rw [hlOpt, hcEq, <- hget, hC0.2]
            have hrEq : S - 1 = r := by omega
            rw [hrEq]; exact hdmQ.symm
          . have hW := hDivModWait (r + 1) expIdx (by omega) (Nat.mod_lt _ hAp1Pos)
            let pW : Fin (Cs + S * Ap1) := Fin.mk (Cs + (r + 1) * Ap1 + expIdx) hW.1
            refine Exists.intro pW (And.intro ((ih (by omega) pW).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (And.intro (by dsimp only [pW]; omega)
                (Exists.intro p (Exists.intro hpLt (And.intro (by
                    have hreq : (pW.val - Cs) / Ap1 = r + 1 := hW.2.1
                    have hpe1 : p + 3 + (S - 1 - r) = L + 1 := hpe.1
                    rw [hreq]; omega)
                  (Exists.intro C0 (And.intro hC0.1 (by dsimp only [pW]; rw [hW.2.2]; exact hC0.2)))))))))))) ?_)
            dsimp only [N, badStepNFA, pW]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            rw [ite_eq_right (by
              change Not ((Cs + (r + 1) * Ap1 + expIdx - Cs) / Ap1 = 0)
              rw [hW.2.1]; exact Nat.succ_ne_zero r)]
            apply decide_eq_true
            change q.val = Cs + ((Cs + (r + 1) * Ap1 + expIdx - Cs) / Ap1 - 1) * Ap1 +
              (Cs + (r + 1) * Ap1 + expIdx - Cs) % Ap1
            rw [hW.2.1, hW.2.2]
            have hsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
            rw [hsub]; exact hdmQ.symm
  dsimp only [NFA.accepts]; rw [nfa_any_allFin_iff]
  constructor
  . intro h; cases h with | intro q hq =>
    have hand := (Bool.and_eq_true _ _).mp hq
    have hq1 : q.val = 1 := of_decide_eq_true hand.2
    have hrun := (hStep u.length (Nat.le_refl _) q).mp (by rw [List.take_length]; exact hand.1)
    rcases hrun with h0 | h1 | h2 | h3 | h4
    . omega
    . cases h1.2 with | intro p hp => cases hp with | intro hpLt hpe =>
      cases hpe.2 with | intro C hC => exact Exists.intro p (Exists.intro hpLt (Exists.intro C hC))
    . omega
    . omega
    . dsimp only [Cs, stepConst] at h4; omega
  . intro h; cases h with | intro p hp => cases hp with | intro hpLt hpe => cases hpe with | intro C hC =>
    refine Exists.intro (Fin.mk 1 (by dsimp only [Cs, stepConst]; omega))
      ((Bool.and_eq_true _ _).mpr (And.intro ?_ rfl))
    rw [<- List.take_length (l := u)]
    exact (hStep u.length (Nat.le_refl _) _).mpr (Or.inr (Or.inl (And.intro rfl
      (Exists.intro p (Exists.intro hpLt (And.intro (by omega) (Exists.intro C hC)))))))

/-- State count of the `[SM73]` invalid computation history NFA `invalidHistNFA M S hS x`. -/
def histNFASize (M : DetTM) (S : Nat) : Nat :=
  ((4 + S) + (3 + S)) + (2 + (stepConst M + S * (cfgAlpha M.numStates M.alphaSize + 1)))

/-- `[SM73]` polynomial-size NFA rejecting precisely valid space-`S` accepting computation
    histories of deterministic Turing machine `M` on input `x`. -/
def invalidHistNFA (M : DetTM) (S : Nat) (hS : 2 <= S) (x : List Bool) :
    NFA (cfgAlpha M.numStates M.alphaSize + 1) (histNFASize M S) :=
  ((badShapeNFA M S hS).union (badInitNFA M S x)).union ((noAccNFA M).union (badStepNFA M S))

/-- `[SM73]` exact characterization: `invalidHistNFA M S hS x` is universal iff `M` has no
    space-`S` accepting computation on input `x`. -/
theorem invalidHistNFA_universal_iff (M : DetTM) {S : Nat} (hS : 2 <= S) (x : List Bool) :
    (invalidHistNFA M S hS x).IsUniversal <->
      Not (exists t : Nat, M.RunsInSpace S x t /\
        (M.run t (initCfg M.hAlpha M.start x)).state = M.accept) := by
  have hAcc : forall u,
      (invalidHistNFA M S hS x).accepts u = true <->
        (badShapeNFA M S hS).accepts u = true \/ (badInitNFA M S x).accepts u = true \/
        (noAccNFA M).accepts u = true \/ (badStepNFA M S).accepts u = true := by
    intro u; dsimp only [invalidHistNFA, histNFASize]
    rw [NFA.union_accepts, NFA.union_accepts, NFA.union_accepts]
    simp only [Bool.or_eq_true, or_assoc]
  have hWinEq : forall (u : List (Fin (cfgAlpha M.numStates M.alphaSize + 1))) (m : Nat)
      (W : Fin (m + 1) -> Fin S -> CfgSym M.numStates M.alphaSize)
      (hLen : u.length = (m + 1) * (S + 1) + 1)
      (hGet : forall idx (hidx : idx < u.length),
        if idx % (S + 1) = 0 then u[idx]'hidx = histHash M
        else exists (hb : idx / (S + 1) < m + 1) (hc : idx % (S + 1) - 1 < S),
          u[idx]'hidx = histSymOfCfg (W (Fin.mk (idx / (S + 1)) hb) (Fin.mk (idx % (S + 1) - 1) hc))),
      (exists (p : Nat) (hp : p + S + 2 < u.length) (C : CfgSym M.numStates M.alphaSize),
          optCfgOfHist M (u[p + 1]'(by omega)) = some C /\
          Not (localNextCell M (optCfgOfHist M (u[p]'(by omega))) C (optCfgOfHist M (u[p + 2]'(by omega))) =
               optCfgOfHist M (u[p + S + 2]'hp))) <->
        exists (k : Nat) (hk : k < m) (i : Fin S),
          Not (localNextCell M (winLeft (W (Fin.mk k (by omega))) i) (W (Fin.mk k (by omega)) i)
                 (winRight (W (Fin.mk k (by omega))) i) = some (W (Fin.mk (k + 1) (by omega)) i)) := by
    intro u m W hLen hGet
    have hCell : forall (k : Fin (m + 1)) (i : Fin S) (hidx : k.val * (S + 1) + 1 + i.val < u.length),
        optCfgOfHist M (u[k.val * (S + 1) + 1 + i.val]'hidx) = some (W k i) := by
      intro k i hidx
      have hposEq : k.val * (S + 1) + 1 + i.val = (i.val + 1) + (S + 1) * k.val := by
        rw [Nat.mul_comm (S + 1) k.val]; omega
      have hlt : i.val + 1 < S + 1 := by have := i.isLt; omega
      have hmod : (k.val * (S + 1) + 1 + i.val) % (S + 1) = i.val + 1 := by
        rw [hposEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have hdiv : (k.val * (S + 1) + 1 + i.val) / (S + 1) = k.val := by
        rw [hposEq, Nat.add_mul_div_left _ _ (Nat.succ_pos S), Nat.div_eq_of_lt hlt, Nat.zero_add]
      have hc := hGet _ hidx; rw [ite_eq_right (by omega)] at hc
      cases hc with | intro hb h1 => cases h1 with | intro hc2 hget =>
      rw [hget, optCfgOfHist_sym]; congr 1; congr 1
      . exact Fin.ext hdiv
      . exact Fin.ext (by dsimp only []; omega)
    have hHash : forall (k : Nat) (hidx : k * (S + 1) < u.length),
        optCfgOfHist M (u[k * (S + 1)]'hidx) = none := by
      intro k hidx; have hc := hGet _ hidx
      rw [ite_eq_left (Nat.mul_mod_left k (S + 1))] at hc; rw [hc]; exact optCfgOfHist_hash M
    have hLwin : forall (k : Fin (m + 1)) (i : Fin S) (hidx : k.val * (S + 1) + i.val < u.length),
        optCfgOfHist M (u[k.val * (S + 1) + i.val]'hidx) = winLeft (W k) i := by
      intro k i hidx; dsimp only [winLeft]
      by_cases hi : 0 < i.val
      . rw [dite_left hi]
        have hget : u[k.val * (S + 1) + i.val]'hidx =
            u[k.val * (S + 1) + 1 + (i.val - 1)]'(by omega) := by congr 1; omega
        rw [hget]; exact hCell k (Fin.mk (i.val - 1) (by have := i.isLt; omega)) _
      . rw [dite_right hi]
        have hget : u[k.val * (S + 1) + i.val]'hidx = u[k.val * (S + 1)]'(by omega) := by congr 1; omega
        rw [hget]; exact hHash k.val _
    have hRwin : forall (k : Fin (m + 1)) (i : Fin S) (hidx : k.val * (S + 1) + 2 + i.val < u.length),
        optCfgOfHist M (u[k.val * (S + 1) + 2 + i.val]'hidx) = winRight (W k) i := by
      intro k i hidx; dsimp only [winRight]
      by_cases hi : i.val + 1 < S
      . rw [dite_left hi]
        have hget : u[k.val * (S + 1) + 2 + i.val]'hidx =
            u[k.val * (S + 1) + 1 + (i.val + 1)]'(by omega) := by congr 1; omega
        rw [hget]; exact hCell k (Fin.mk (i.val + 1) hi) _
      . rw [dite_right hi]
        have heq : k.val * (S + 1) + 2 + i.val = (k.val + 1) * (S + 1) := by
          have := i.isLt; rw [Nat.add_mul, Nat.one_mul]; omega
        have hget : u[k.val * (S + 1) + 2 + i.val]'hidx = u[(k.val + 1) * (S + 1)]'(by omega) := by congr 1
        rw [hget]; exact hHash (k.val + 1) _
    constructor
    . intro h; cases h with | intro p hp => cases hp with | intro hpLt hpe => cases hpe with | intro C hC =>
      have hmne : Not ((p + 1) % (S + 1) = 0) := by
        intro hz; have hc := hGet (p + 1) (by omega); rw [ite_eq_left hz] at hc
        rw [hc, optCfgOfHist_hash] at hC; cases hC.1
      let k := (p + 1) / (S + 1); let iVal := (p + 1) % (S + 1) - 1
      have hmodLt := Nat.mod_lt (p + 1) (by omega : 0 < S + 1); have hdm := Nat.div_add_mod (p + 1) (S + 1)
      have hpEq : p = k * (S + 1) + iVal := by
        dsimp only [k, iVal]; rw [Nat.mul_comm ((p + 1) / (S + 1)) (S + 1)]; omega
      have hkLt : k < m := by
        have hp2 : (k + 1) * (S + 1) + 1 + iVal = p + S + 2 := by rw [Nat.add_mul, Nat.one_mul]; omega
        by_cases hge : m <= k
        . have hmul : (m + 1) * (S + 1) <= (k + 1) * (S + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hge)
          omega
        . omega
      let iFin : Fin S := Fin.mk iVal (by dsimp only [iVal]; omega)
      have hiFin : iFin.val = iVal := rfl
      refine Exists.intro k (Exists.intro hkLt (Exists.intro iFin ?_))
      have h0 : u[p]'(by omega) = u[k * (S + 1) + iFin.val]'(by omega) := by congr 1
      have h1 : u[p + 1]'(by omega) = u[k * (S + 1) + 1 + iFin.val]'(by omega) := by congr 1; omega
      have h2 : u[p + 2]'(by omega) = u[k * (S + 1) + 2 + iFin.val]'(by omega) := by congr 1; omega
      have h3 : u[p + S + 2]'hpLt = u[(k + 1) * (S + 1) + 1 + iFin.val]'(by
          rw [Nat.add_mul, Nat.one_mul]; omega) := by congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
      have hCeq : C = W (Fin.mk k (by omega)) iFin := by
        have := hC.1; rw [h1, hCell (Fin.mk k (by omega)) iFin _] at this; injection this with heq; exact heq.symm
      rw [h0, hLwin (Fin.mk k (by omega)) iFin _, h2, hRwin (Fin.mk k (by omega)) iFin _,
          h3, hCell (Fin.mk (k + 1) (by omega)) iFin _, hCeq] at hC
      exact hC.2
    . intro h; cases h with | intro k hk => cases hk with | intro hkLt hi => cases hi with | intro i hne =>
      let p := k * (S + 1) + i.val
      have hpLt : p + S + 2 < u.length := by
        have hmul : (k + 2) * (S + 1) <= (m + 1) * (S + 1) := Nat.mul_le_mul_right _ (by omega)
        have hmul2 : (k + 2) * (S + 1) = k * (S + 1) + 2 * (S + 1) := Nat.add_mul k 2 (S + 1)
        have := i.isLt; dsimp only [p]; omega
      refine Exists.intro p (Exists.intro hpLt (Exists.intro (W (Fin.mk k (by omega)) i) (And.intro ?_ ?_)))
      . have h1 : u[p + 1]'(by omega) = u[k * (S + 1) + 1 + i.val]'(by omega) := by congr 1; dsimp only [p]; omega
        rw [h1]; exact hCell (Fin.mk k (by omega)) i _
      . have h0 : u[p]'(by omega) = u[k * (S + 1) + i.val]'(by omega) := rfl
        have h2 : u[p + 2]'(by omega) = u[k * (S + 1) + 2 + i.val]'(by omega) := by congr 1; dsimp only [p]; omega
        have h3eq : p + S + 2 = (k + 1) * (S + 1) + 1 + i.val := by
          dsimp only [p]; rw [Nat.add_mul, Nat.one_mul]; omega
        have h3 : u[p + S + 2]'hpLt = u[(k + 1) * (S + 1) + 1 + i.val]'(by omega) := by congr 1
        rw [h0, hLwin (Fin.mk k (by omega)) i _, h2, hRwin (Fin.mk k (by omega)) i _,
            h3, hCell (Fin.mk (k + 1) (by omega)) i _]
        exact hne
  constructor
  . intro huniv hacc; cases hacc with | intro t ht =>
    let W : Fin (t + 1) -> Fin S -> CfgSym M.numStates M.alphaSize :=
      fun k => encCfg S (M.run k.val (initCfg M.hAlpha M.start x))
    let u := encHistBlocks M S t W
    have hV := encHistBlocks_valid M S t W
    rcases (hAcc u).mp (huniv u) with h0 | h1 | h2 | h3
    . exact ((badShapeNFA_accepts_iff M hS u).mp h0) (Exists.intro t (Exists.intro W hV))
    . cases (badInitNFA_accepts_iff M (by omega : 1 <= S) x u t W hV.1 hV.2).mp h1 with | intro i hi => exact hi rfl
    . have hno := (noAccNFA_accepts_iff M u).mp h2
      let ct := M.run t (initCfg M.hAlpha M.start x)
      have hh : ct.head < S := ht.1 t (Nat.le_refl t)
      let idx := t * (S + 1) + 1 + ct.head
      have hidx : idx < u.length := by
        rw [hV.1]; have : (t + 1) * (S + 1) = t * (S + 1) + (S + 1) := by rw [Nat.add_mul, Nat.one_mul]
        dsimp only [idx]; omega
      have hposEq : idx = (ct.head + 1) + (S + 1) * t := by rw [Nat.mul_comm (S + 1) t]; dsimp only [idx]; omega
      have hmod : idx % (S + 1) = ct.head + 1 := by
        rw [hposEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : idx / (S + 1) = t := by
        rw [hposEq, Nat.add_mul_div_left _ _ (Nat.succ_pos S), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hget := hV.2 idx hidx; rw [ite_eq_right (by omega)] at hget
      cases hget with | intro hb h1' => cases h1' with | intro hc2 hget' =>
      have hfinK : Fin.mk (idx / (S + 1)) hb = Fin.mk t (Nat.lt_succ_self t) := Fin.ext hdiv
      have hfinI : Fin.mk (idx % (S + 1) - 1) hc2 = Fin.mk ct.head hh := Fin.ext (by dsimp only []; omega)
      rw [hfinK, hfinI] at hget'
      have hsym : W (Fin.mk t (Nat.lt_succ_self t)) (Fin.mk ct.head hh) = .head M.accept (ct.tape ct.head) := by
        dsimp only [W, encCfg, ct]; rw [ite_eq_left rfl, ht.2]
      rw [hsym] at hget'
      exact hno idx hidx (ct.tape ct.head) (by rw [hget', optCfgOfHist_sym])
    . cases (hWinEq u t W hV.1 hV.2).mp ((badStepNFA_accepts_iff M (by omega : 1 <= S) u).mp h3) with
      | intro k hk => cases hk with | intro hkLt hi => cases hi with | intro i hne =>
      have hr1 : M.step (M.run k (initCfg M.hAlpha M.start x)) = M.run (k + 1) (initCfg M.hAlpha M.start x) := by
        have := M.run_add k 1 (initCfg M.hAlpha M.start x); rw [this]; rfl
      have hstep := (detTM_step_iff_localWindow M (M.run k (initCfg M.hAlpha M.start x))
        (ht.1 k (by omega)) (W (Fin.mk (k + 1) (by omega)))).mp
        (And.intro (by rw [hr1]; exact ht.1 (k + 1) (by omega)) (by dsimp only [W]; rw [hr1])) i
      exact hne hstep
  . intro hno u
    exact Classical.byContradiction fun hrej => by
      have hnot : Not ((invalidHistNFA M S hS x).accepts u = true) := hrej
      have hValid : ValidHistShape M S u := Classical.byContradiction fun hnv =>
        hnot ((hAcc u).mpr (Or.inl ((badShapeNFA_accepts_iff M hS u).mpr hnv)))
      cases hValid with | intro m hm => cases hm with | intro W hW =>
      have hInit : W (Fin.mk 0 (Nat.succ_pos m)) = encCfg S (initCfg M.hAlpha M.start x) := by
        funext i; exact Classical.byContradiction fun hne =>
          hnot ((hAcc u).mpr (Or.inr (Or.inl
            ((badInitNFA_accepts_iff M (by omega : 1 <= S) x u m W hW.1 hW.2).mpr (Exists.intro i hne)))))
      have hWin : forall (k : Nat) (hk : k < m) (i : Fin S),
          localNextCell M (winLeft (W (Fin.mk k (by omega))) i) (W (Fin.mk k (by omega)) i)
            (winRight (W (Fin.mk k (by omega))) i) = some (W (Fin.mk (k + 1) (by omega)) i) := by
        intro k hk i; exact Classical.byContradiction fun hne =>
          hnot ((hAcc u).mpr (Or.inr (Or.inr (Or.inr ((badStepNFA_accepts_iff M (by omega : 1 <= S) u).mpr
            ((hWinEq u m W hW.1 hW.2).mpr (Exists.intro k (Exists.intro hk (Exists.intro i hne)))))))))
      have hRunW : forall (k : Nat) (hk : k <= m),
          M.RunsInSpace S x k /\ W (Fin.mk k (by omega)) = encCfg S (M.run k (initCfg M.hAlpha M.start x)) := by
        intro k; induction k with
        | zero =>
          intro _; refine And.intro (fun j hj => ?_) hInit
          have hj0 : j = 0 := by omega
          rw [hj0]; dsimp only [DetTM.run, initCfg]; omega
        | succ k ihk =>
          intro hk; have hprev := ihk (by omega)
          have hcw : (M.step (M.run k (initCfg M.hAlpha M.start x))).head < S /\
              W (Fin.mk (k + 1) (by omega)) = encCfg S (M.step (M.run k (initCfg M.hAlpha M.start x))) := by
            apply (detTM_step_iff_localWindow M (M.run k (initCfg M.hAlpha M.start x))
              (hprev.1 k (Nat.le_refl k)) (W (Fin.mk (k + 1) (by omega)))).mpr
            intro i; rw [<- hprev.2]; exact hWin k (by omega) i
          have hr1 : M.step (M.run k (initCfg M.hAlpha M.start x)) = M.run (k + 1) (initCfg M.hAlpha M.start x) := by
            have := M.run_add k 1 (initCfg M.hAlpha M.start x); rw [this]; rfl
          rw [hr1] at hcw
          refine And.intro (fun j hj => ?_) hcw.2
          by_cases hjk : j <= k
          . exact hprev.1 j hjk
          . have hje : j = k + 1 := by omega
            rw [hje]; exact hcw.1
      have hHasAcc : exists (idx : Nat) (hidx : idx < u.length) (a : Fin M.alphaSize),
          optCfgOfHist M (u[idx]'hidx) = some (.head M.accept a) :=
        Classical.byContradiction fun hnoA =>
          hnot ((hAcc u).mpr (Or.inr (Or.inr (Or.inl ((noAccNFA_accepts_iff M u).mpr
            (fun idx hi a hEq => hnoA (Exists.intro idx (Exists.intro hi (Exists.intro a hEq)))))))))
      cases hHasAcc with | intro idx hi => cases hi with | intro hidx ha => cases ha with | intro sym hsym =>
      have hc := hW.2 idx hidx
      by_cases hz : idx % (S + 1) = 0
      . rw [ite_eq_left hz] at hc; rw [hc, optCfgOfHist_hash] at hsym; cases hsym
      . rw [ite_eq_right hz] at hc; cases hc with | intro hb h1 => cases h1 with | intro hc2 hget =>
        rw [hget, optCfgOfHist_sym] at hsym; injection hsym with hEq
        have hkRun := hRunW (idx / (S + 1)) (by omega)
        have henc := congrFun hkRun.2 (Fin.mk (idx % (S + 1) - 1) hc2)
        rw [hEq] at henc; dsimp only [encCfg] at henc
        by_cases hhd : idx % (S + 1) - 1 = (M.run (idx / (S + 1)) (initCfg M.hAlpha M.start x)).head
        . rw [ite_eq_left hhd] at henc; injection henc with hst _
          exact hno (Exists.intro (idx / (S + 1)) (And.intro hkRun.1 hst.symm))
        . rw [ite_eq_right hhd] at henc; cases henc

/-- Monomial polynomial space bound `hardSpace c d n = (2 * c + 2) * (n + 1)^(max d 1)`. -/
def hardSpace (c d n : Nat) : Nat := (2 * c + 2) * (n + 1) ^ (Nat.max d 1)

/-- `hardSpace c d n` dominates `2`, `n + 1`, and `polyBound c d n`. -/
theorem hardSpace_ge (c d n : Nat) :
    2 <= hardSpace c d n /\ n + 1 <= hardSpace c d n /\ polyBound c d n <= hardSpace c d n := by
  dsimp only [hardSpace, polyBound]
  have h1 : n + 1 <= (n + 1) ^ (Nat.max d 1) := by
    have := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right d 1); rw [Nat.pow_one] at this; exact this
  have h2 : (n + 1) ^ d <= (n + 1) ^ (Nat.max d 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left d 1)
  have h3 : 1 <= (n + 1) ^ (Nat.max d 1) := by omega
  have h5 : c * (n + 1) ^ d <= c * (n + 1) ^ (Nat.max d 1) := Nat.mul_le_mul_left c h2
  have h6 : c <= c * (n + 1) ^ (Nat.max d 1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left c h3
  have hexp : (2 * c + 2) * (n + 1) ^ (Nat.max d 1) =
      c * (n + 1) ^ (Nat.max d 1) + c * (n + 1) ^ (Nat.max d 1) +
      (n + 1) ^ (Nat.max d 1) + (n + 1) ^ (Nat.max d 1) := by
    rw [Nat.add_mul, Nat.two_mul, Nat.add_mul, Nat.two_mul]; omega
  omega

/-- First automaton `A'` of the `[SM73]` -> `Lemma 3.5` -> `Proposition 3.4` reduction. -/
def hardAutA (M : DetTM) : MaxPlusAutomaton (cfgAlpha M.numStates M.alphaSize + 2) 1 :=
  NFA.lenAut (cfgAlpha M.numStates M.alphaSize + 2)

/-- Second automaton `B'` of the `[SM73]` -> `Lemma 3.5` -> `Proposition 3.4` reduction. -/
def hardAutB (M : DetTM) (c d : Nat) (x : List Bool) :
    MaxPlusAutomaton (cfgAlpha M.numStates M.alphaSize + 2) (histNFASize M (hardSpace c d x.length) + 1 + 1) :=
  NFA.countOrZeroAut (invalidHistNFA M (hardSpace c d x.length) (hardSpace_ge c d x.length).1 x).univToCof

/-- Binary bit-string encoding of `(hardAutA M, hardAutB M c d x)`. -/
def hardPairBits (M : DetTM) (c d : Nat) (x : List Bool) : List Bool :=
  encodeMaxPlusPair (hardAutA M) (hardAutB M c d x)

/-- Exact semantic correctness of `hardPairBits`: if `M` decides `Not L` in space `polyBound c d`,
    then `L x <-> SimplifiedBigOLang (hardPairBits M c d x)` and `L x <-> BigOLang (hardPairBits M c d x)`. -/
theorem hardPairBits_iff (M : DetTM) (c d : Nat) (L : Lang)
    (hDec : M.DecidesInSpace (polyBound c d) (fun x => Not (L x))) (x : List Bool) :
    (L x <-> SimplifiedBigOLang (hardPairBits M c d x)) /\
    (L x <-> BigOLang (hardPairBits M c d x)) := by
  let S := hardSpace c d x.length
  have hS := hardSpace_ge c d x.length
  have hDet : (hardAutA M).IsDeterministic := autAn_isDeterministic _
  have hTot : (hardAutB M c d x).IsTotal := MaxPlusAutomaton.totalizeZero_isTotal _
  have hLiff : L x <-> Not (exists t : Nat, M.RunsInSpace S x t /\
      (M.run t (initCfg M.hAlpha M.start x)).state = M.accept) := by
    cases hDec x with | intro t0 ht0 =>
    constructor
    . intro hLx hex
      cases ht0.2 with
      | inl ha => exact ha.2 hLx
      | inr hr =>
        cases hex with | intro t1 ht1 =>
        cases Nat.le_total t0 t1 with
        | inl hle =>
          have heq : M.run t1 (initCfg M.hAlpha M.start x) = M.run t0 (initCfg M.hAlpha M.start x) := by
            have hadd : t0 + (t1 - t0) = t1 := by omega
            rw [<- hadd, M.run_add, M.run_of_halted _ _ (Or.inr hr.1)]
          rw [heq, hr.1] at ht1; exact M.hAccRej ht1.2.symm
        | inr hle =>
          have heq : M.run t0 (initCfg M.hAlpha M.start x) = M.run t1 (initCfg M.hAlpha M.start x) := by
            have hadd : t1 + (t0 - t1) = t0 := by omega
            rw [<- hadd, M.run_add, M.run_of_halted _ _ (Or.inl ht1.2)]
          rw [heq, ht1.2] at hr; exact M.hAccRej hr.1
    . intro hno
      cases ht0.2 with
      | inl ha =>
        exfalso; apply hno
        refine Exists.intro t0 (And.intro (fun k hk => Nat.lt_of_lt_of_le (ht0.1 k hk) hS.2.2) ha.1)
      | inr hr => exact Classical.byContradiction hr.2
  have hEquiv : L x <-> MaxPlusAutomaton.BigO (hardAutA M) (hardAutB M c d x) :=
    hLiff.trans ((invalidHistNFA_universal_iff M hS.1 x).symm.trans
      ((lem3_5_univ_iff_cofinite _).trans (NFA.prop3_4_bigO _)))
  exact And.intro
    (hEquiv.trans (mem_simplifiedBigOLang_encode_iff hDet hTot).symm)
    (hEquiv.trans (mem_bigOLang_encode_iff (hardAutA M) (hardAutB M c d x)).symm)


/-! ## Section 2: Polynomial-Time Many-One Reducibility Definitions -/

/-- Deterministic polynomial-time computability of a string transformation `f : List Bool -> List Bool`
    by a single-tape deterministic Turing machine outputting `initTape R.alphaSize R.hAlpha (f x)`. -/
def PolyTimeComputable (f : List Bool -> List Bool) : Prop :=
  exists (R : DetTM) (c d : Nat), forall x : List Bool,
    exists t : Nat, t <= polyBound c d x.length /\
      (R.run t (initCfg R.hAlpha R.start x)).state = R.accept /\
      (R.run t (initCfg R.hAlpha R.start x)).tape = initTape R.alphaSize R.hAlpha (f x)

/-- Polynomial-time many-one reducibility `L1 <=_p L2`. -/
def PolyTimeReducible (L1 L2 : Lang) : Prop :=
  exists f : List Bool -> List Bool, PolyTimeComputable f /\ forall x, L1 x <-> L2 (f x)

/-- `PSPACE`-hardness under deterministic polynomial-time many-one reductions. -/
def IsPSPACEHard (L : Lang) : Prop :=
  forall L0 : Lang, InPSPACE L0 -> PolyTimeReducible L0 L

/-- `PSPACE`-completeness: membership in `PSPACE` together with `PSPACE`-hardness. -/
def IsPSPACEComplete (L : Lang) : Prop :=
  InPSPACE L /\ IsPSPACEHard L


/-- Paper Lemma 3.5 alias: NFA universality reduces to NFA cofiniteness via `NFA.univToCof`. -/
theorem lem3_5_cofinite {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize) :
    N.IsUniversal <-> N.univToCof.IsCofinite :=
  lem3_5_univ_iff_cofinite N

/-- Paper Proposition 3.4: NFA cofiniteness reduces to Big-O comparison of max-plus automata. -/
theorem prop3_4_bigO {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize) :
    N.IsCofinite <-> MaxPlusAutomaton.BigO (NFA.lenAut sigmaSize) (NFA.countOrZeroAut N) :=
  NFA.prop3_4_bigO N

/-! ## Section 3: Time-Bounded 5-Tape to Single-Tape `DetTM` Compiler -/


/-- Input tape index (`0`) of the 5-tape transducer machine. -/
abbrev tIn5 : Fin 5 := Fin.mk 0 (by omega)
/-- Space-parameter unary tape index (`1`) of the 5-tape transducer machine. -/
abbrev tS5 : Fin 5 := Fin.mk 1 (by omega)
/-- Loop-counter unary tape index (`2`) of the 5-tape transducer machine. -/
abbrev tCtr5 : Fin 5 := Fin.mk 2 (by omega)
/-- Temporary unary tape index (`3`) of the 5-tape transducer machine. -/
abbrev tTmp5 : Fin 5 := Fin.mk 3 (by omega)
/-- Output bitstring tape index (`4`) of the 5-tape transducer machine. -/
abbrev tOut5 : Fin 5 := Fin.mk 4 (by omega)
private abbrev p5Alpha : Nat := 64 * 243

private def b2n5 : Bool -> Nat | false => 0 | true => 1
private theorem b2n5_le (b : Bool) : b2n5 b <= 1 := by cases b <;> decide

private def pack5 (isS : Bool) (h : Fin 5 -> Bool) (s : Fin 5 -> Fin 3) : Fin p5Alpha :=
  let sym := (s tIn5).val + 3 * ((s tS5).val + 3 * ((s tCtr5).val +
    3 * ((s tTmp5).val + 3 * (s tOut5).val)))
  let msk := b2n5 (h tIn5) + 2 * (b2n5 (h tS5) + 2 * (b2n5 (h tCtr5) +
    2 * (b2n5 (h tTmp5) + 2 * (b2n5 (h tOut5) + 2 * b2n5 isS))))
  Fin.mk (sym + 243 * msk) (by
    have := (s tIn5).isLt; have := (s tS5).isLt; have := (s tCtr5).isLt
    have := (s tTmp5).isLt; have := (s tOut5).isLt
    have := b2n5_le isS; have := b2n5_le (h tIn5); have := b2n5_le (h tS5)
    have := b2n5_le (h tCtr5); have := b2n5_le (h tTmp5); have := b2n5_le (h tOut5)
    dsimp only [p5Alpha]; omega)

private def p5IsStart (a : Fin p5Alpha) : Bool := decide (a.val / 7776 % 2 = 1)

private def p5Head (a : Fin p5Alpha) (t : Fin 5) : Bool :=
  match t.val with
  | 0 => decide (a.val / 243 % 2 = 1) | 1 => decide (a.val / 486 % 2 = 1)
  | 2 => decide (a.val / 972 % 2 = 1) | 3 => decide (a.val / 1944 % 2 = 1)
  | _ => decide (a.val / 3888 % 2 = 1)

private def p5Sym (a : Fin p5Alpha) (t : Fin 5) : Fin 3 :=
  match t.val with
  | 0 => Fin.mk (a.val % 3) (Nat.mod_lt _ (by omega))
  | 1 => Fin.mk (a.val / 3 % 3) (Nat.mod_lt _ (by omega))
  | 2 => Fin.mk (a.val / 9 % 3) (Nat.mod_lt _ (by omega))
  | 3 => Fin.mk (a.val / 27 % 3) (Nat.mod_lt _ (by omega))
  | _ => Fin.mk (a.val / 81 % 3) (Nat.mod_lt _ (by omega))

private theorem b2n5_dec (b : Bool) (n : Nat) : decide ((b2n5 b + 2 * n) % 2 = 1) = b := by
  cases b <;> dsimp only [b2n5]
  . exact decide_eq_false (by omega)
  . exact decide_eq_true (by omega)

private theorem p5_unpack_pack (isS : Bool) (h : Fin 5 -> Bool) (s : Fin 5 -> Fin 3) :
    p5IsStart (pack5 isS h s) = isS /\
    (forall t : Fin 5, p5Head (pack5 isS h s) t = h t) /\
    (forall t : Fin 5, p5Sym (pack5 isS h s) t = s t) := by
  have hs0 := (s tIn5).isLt; have hs1 := (s tS5).isLt; have hs2 := (s tCtr5).isLt
  have hs3 := (s tTmp5).isLt; have hs4 := (s tOut5).isLt
  have hbS := b2n5_le isS; have hb0 := b2n5_le (h tIn5); have hb1 := b2n5_le (h tS5)
  have hb2 := b2n5_le (h tCtr5); have hb3 := b2n5_le (h tTmp5); have hb4 := b2n5_le (h tOut5)
  refine And.intro ?_ (And.intro ?_ ?_)
  . change decide ((pack5 isS h s).val / 7776 % 2 = 1) = isS
    have hq : (pack5 isS h s).val / 7776 % 2 = (b2n5 isS + 2 * 0) % 2 := by dsimp only [pack5]; omega
    rw [hq, b2n5_dec]
  . intro t; cases t with | mk tv htv =>
    have hfin : forall (k : Nat) (hk : k < 5), Fin.mk k hk = Fin.mk k (by omega) := fun _ _ => rfl
    match tv with
    | 0 => change decide ((pack5 isS h s).val / 243 % 2 = 1) = h tIn5
           have hq : (pack5 isS h s).val / 243 % 2 = (b2n5 (h tIn5) + 2 * 0) % 2 := by dsimp only [pack5]; omega
           rw [hq, b2n5_dec]
    | 1 => change decide ((pack5 isS h s).val / 486 % 2 = 1) = h tS5
           have hq : (pack5 isS h s).val / 486 % 2 = (b2n5 (h tS5) + 2 * 0) % 2 := by dsimp only [pack5]; omega
           rw [hq, b2n5_dec]
    | 2 => change decide ((pack5 isS h s).val / 972 % 2 = 1) = h tCtr5
           have hq : (pack5 isS h s).val / 972 % 2 = (b2n5 (h tCtr5) + 2 * 0) % 2 := by dsimp only [pack5]; omega
           rw [hq, b2n5_dec]
    | 3 => change decide ((pack5 isS h s).val / 1944 % 2 = 1) = h tTmp5
           have hq : (pack5 isS h s).val / 1944 % 2 = (b2n5 (h tTmp5) + 2 * 0) % 2 := by dsimp only [pack5]; omega
           rw [hq, b2n5_dec]
    | 4 => change decide ((pack5 isS h s).val / 3888 % 2 = 1) = h tOut5
           have hq : (pack5 isS h s).val / 3888 % 2 = (b2n5 (h tOut5) + 2 * 0) % 2 := by dsimp only [pack5]; omega
           rw [hq, b2n5_dec]
    | _ + 5 => omega
  . intro t; cases t with | mk tv htv =>
    match tv with
    | 0 => apply Fin.ext; change (pack5 isS h s).val % 3 = (s tIn5).val; dsimp only [pack5]; omega
    | 1 => apply Fin.ext; change (pack5 isS h s).val / 3 % 3 = (s tS5).val; dsimp only [pack5]; omega
    | 2 => apply Fin.ext; change (pack5 isS h s).val / 9 % 3 = (s tCtr5).val; dsimp only [pack5]; omega
    | 3 => apply Fin.ext; change (pack5 isS h s).val / 27 % 3 = (s tTmp5).val; dsimp only [pack5]; omega
    | 4 => apply Fin.ext; change (pack5 isS h s).val / 81 % 3 = (s tOut5).val; dsimp only [pack5]; omega
    | _ + 5 => omega

private def encode5 (st : MState 5 3) : Nat -> Fin p5Alpha :=
  fun i => pack5 (decide (i = 0)) (fun t => decide (st.heads t = i)) (fun t => st.tapes t i)

/-- Five-tape ternary-alphabet machine instruction for polynomial-time transducer compilation. -/
inductive Instr5 : Type where
  | act (t : Fin 5) (fn : Fin 3 -> Fin 3) (mv : Move) (next : Fin 3 -> Nat)
  | br0 (t : Fin 5) (nZ nP : Nat)
  | done

/-- Single space-`S` operational step of a compiled 5-tape `Instr5` program. -/
inductive Step5 (code : List Instr5) (S : Nat) : Nat -> MState 5 3 -> Nat -> MState 5 3 -> Prop where
  | act {pc : Nat} {t : Fin 5} {fn : Fin 3 -> Fin 3} {mv : Move} {next : Fin 3 -> Nat} {st : MState 5 3}
      (hc : code[pc]? = some (.act t fn mv next)) (hsp : st.InSpace S) (hmv : applyMove (st.heads t) mv < S) :
      Step5 code S pc st (next (st.read t)) (st.stepTape t (fn (st.read t)) mv)
  | br0 {pc nZ nP : Nat} {t : Fin 5} {st : MState 5 3}
      (hc : code[pc]? = some (.br0 t nZ nP)) (hsp : st.InSpace S) :
      Step5 code S pc st (if st.heads t = 0 then nZ else nP) st

/-- Multi-step space-`S` execution relation for a 5-tape `Instr5` program with exact step count. -/
inductive Exec5 (code : List Instr5) (S : Nat) : Nat -> Nat -> MState 5 3 -> Nat -> MState 5 3 -> Prop where
  | zero {pc : Nat} {st : MState 5 3} (hsp : st.InSpace S) : Exec5 code S 0 pc st pc st
  | succ {n pc1 pc2 pc3 : Nat} {st1 st2 st3 : MState 5 3}
      (h1 : Step5 code S pc1 st1 pc2 st2) (h2 : Exec5 code S n pc2 st2 pc3 st3) :
      Exec5 code S (n + 1) pc1 st1 pc3 st3

/-- Transitivity of multi-step `Exec5` execution, summing step counts. -/
theorem exec5_trans {code : List Instr5} {S n1 n2 pc1 pc2 pc3 : Nat} {st1 st2 st3 : MState 5 3}
    (h1 : Exec5 code S n1 pc1 st1 pc2 st2) (h2 : Exec5 code S n2 pc2 st2 pc3 st3) :
    Exec5 code S (n1 + n2) pc1 st1 pc3 st3 := by
  induction h1 with
  | zero _ => simpa only [Nat.zero_add] using h2
  | succ hs _ ih =>
    have h := Exec5.succ hs (ih h2); rwa [Nat.add_right_comm] at h

private def clamp5 (len pc : Nat) : Fin (len + 1) :=
  if h : pc < len then Fin.mk pc (Nat.lt_succ_of_lt h) else Fin.mk len (Nat.lt_succ_self len)

/-- Compiles a 5-tape `Instr5` program into a concrete single-tape `DetTM`. -/
def compile5 (code : List Instr5) : DetTM :=
  let N := code.length + 1
  let stInit : Fin (4 + 8 * N) := Fin.mk 0 (by omega)
  let stAcc : Fin (4 + 8 * N) := Fin.mk 1 (by omega)
  let stRej : Fin (4 + 8 * N) := Fin.mk 2 (by omega)
  let stUnp : Fin (4 + 8 * N) := Fin.mk 3 (by omega)
  let stEnter (pc : Fin N) : Fin (4 + 8 * N) := Fin.mk (4 + pc.val) (by have := pc.isLt; omega)
  let stSeek (pc : Fin N) : Fin (4 + 8 * N) := Fin.mk (4 + N + pc.val) (by have := pc.isLt; omega)
  let stRew (pc : Fin N) : Fin (4 + 8 * N) := Fin.mk (4 + 2 * N + pc.val) (by have := pc.isLt; omega)
  let stSet (t : Fin 5) (pc : Fin N) : Fin (4 + 8 * N) :=
    Fin.mk (4 + (3 + t.val) * N + pc.val) (by
      have := pc.isLt; have := t.isLt
      have hm : (3 + t.val) * N <= 7 * N := Nat.mul_le_mul_right N (by omega); omega)
  { numStates := 4 + 8 * N
    alphaSize := p5Alpha
    hAlpha := by dsimp only [p5Alpha]; omega
    start := stInit
    accept := stAcc
    reject := stRej
    hAccRej := fun h => by have := congrArg Fin.val h; dsimp only [stAcc, stRej] at this; omega
    delta := fun q a =>
      if q.val = 0 then
        let s0 : Fin 3 := Fin.mk (a.val % 3) (Nat.mod_lt _ (by omega))
        { nextState := stEnter (clamp5 code.length 0)
          writeSym := pack5 true (fun _ => true) (fun t => if t.val = 0 then s0 else Fin.mk 0 (by omega))
          move := .stay }
      else if q.val = 1 then { nextState := stAcc, writeSym := a, move := .stay }
      else if q.val = 2 then { nextState := stRej, writeSym := a, move := .stay }
      else if q.val = 3 then
        if a.val = 0 then { nextState := stAcc, writeSym := Fin.mk 0 (by dsimp only [p5Alpha]; omega), move := .stay }
        else
          { nextState := stUnp
            writeSym := Fin.mk (p5Sym a tOut5).val (by have := (p5Sym a tOut5).isLt; dsimp only [p5Alpha]; omega)
            move := .right }
      else
        let off := q.val - 4; let grp := off / N; let pcVal := off % N
        let pc : Fin N := Fin.mk pcVal (Nat.mod_lt _ (Nat.succ_pos _))
        if grp = 0 then
          match code[pcVal]? with
          | none => { nextState := stRej, writeSym := a, move := .stay }
          | some .done => { nextState := stUnp, writeSym := a, move := .stay }
          | some (.br0 t nZ nP) =>
            { nextState := stEnter (clamp5 code.length (if p5Head a t then nZ else nP)), writeSym := a, move := .stay }
          | some (.act _ _ _ _) => { nextState := stSeek pc, writeSym := a, move := .stay }
        else if grp = 1 then
          match code[pcVal]? with
          | some (.act t fn mv next) =>
            if p5Head a t then
              let v := p5Sym a t; let nxt := clamp5 code.length (next v)
              let ss' := fun t' => if t' = t then fn v else p5Sym a t'
              match (generalizing := false) mv with
              | .stay => { nextState := stRew nxt, writeSym := pack5 (p5IsStart a) (p5Head a) ss', move := .stay }
              | .left =>
                if p5IsStart a then { nextState := stRew nxt, writeSym := pack5 true (p5Head a) ss', move := .stay }
                else
                  { nextState := stSet t nxt
                    writeSym := pack5 false (fun t' => if t' = t then false else p5Head a t') ss'
                    move := .left }
              | .right =>
                { nextState := stSet t nxt
                  writeSym := pack5 (p5IsStart a) (fun t' => if t' = t then false else p5Head a t') ss'
                  move := .right }
            else { nextState := stSeek pc, writeSym := a, move := .right }
          | _ => { nextState := stRej, writeSym := a, move := .stay }
        else if grp = 2 then
          if p5IsStart a then { nextState := stEnter pc, writeSym := a, move := .stay }
          else { nextState := stRew pc, writeSym := a, move := .left }
        else
          let tVal := grp - 3
          if ht : tVal < 5 then
            let t : Fin 5 := Fin.mk tVal ht
            { nextState := stRew pc
              writeSym := pack5 (p5IsStart a) (fun t' => if t' = t then true else p5Head a t') (p5Sym a)
              move := .stay }
          else { nextState := stRej, writeSym := a, move := .stay } }

/-- Exact time-bounded soundness of `compile5`: every `n`-step space-`S` halting execution
    producing `y` on output tape `4` simulates on `compile5 code` in `<= 2 + n * (2 * S + 4) + (|y| + 1)` steps. -/
theorem compile5_sound (code : List Instr5) (S n pcEnd : Nat) (x y : List Bool)
    (stEnd : MState 5 3) (hS : 1 <= S) (hy : 1 <= y.length)
    (hExec : Exec5 code S n 0 (initMState (k := 5) (by omega) (by omega) x) pcEnd stEnd)
    (hDone : code[pcEnd]? = some .done)
    (hEndHeads : forall t : Fin 5, stEnd.heads t = 0)
    (hEndOut : stEnd.tapes (Fin.mk 4 (by omega)) = initTape 3 (Nat.le_refl 3) y)
    (hEndZero : forall (t : Fin 5) (i : Nat), y.length <= i -> (stEnd.tapes t i).val = 0) :
    exists t : Nat, t <= 2 + n * (2 * S + 4) + (y.length + 1) /\
      ((compile5 code).run t (initCfg (compile5 code).hAlpha (compile5 code).start x)).state = (compile5 code).accept /\
      ((compile5 code).run t (initCfg (compile5 code).hAlpha (compile5 code).start x)).tape =
        initTape (compile5 code).alphaSize (compile5 code).hAlpha y := by
  let R := compile5 code
  let N := code.length + 1
  have hNpos : 0 < N := Nat.succ_pos _
  let stEnter (pc : Fin N) : Fin R.numStates :=
    Fin.mk (4 + pc.val) (by have := pc.isLt; dsimp only [R, compile5, N]; omega)
  let stSeek (pc : Fin N) : Fin R.numStates :=
    Fin.mk (4 + N + pc.val) (by have := pc.isLt; dsimp only [R, compile5, N]; omega)
  let stRew (pc : Fin N) : Fin R.numStates :=
    Fin.mk (4 + 2 * N + pc.val) (by have := pc.isLt; dsimp only [R, compile5, N]; omega)
  let stSet (t : Fin 5) (pc : Fin N) : Fin R.numStates :=
    Fin.mk (4 + (3 + t.val) * N + pc.val) (by
      have := pc.isLt; have := t.isLt
      have hm : (3 + t.val) * (code.length + 1) <= 7 * (code.length + 1) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [R, compile5, N]; omega)
  let stUnp : Fin R.numStates := Fin.mk 3 (by dsimp only [R, compile5, N]; omega)
  have hStepNE : forall (c : TMCfg R.numStates R.alphaSize),
      Not (c.state.val = 1) -> Not (c.state.val = 2) ->
      R.step c = let tr := R.delta c.state (c.tape c.head)
        { state := tr.nextState, head := applyMove c.head tr.move, tape := writeTape c.tape c.head tr.writeSym } := by
    intro c h1 h2
    exact R.step_of_not_halted c (fun h => h1 (congrArg Fin.val h)) (fun h => h2 (congrArg Fin.val h))
  have hDivMod : forall (g : Nat) (pc : Fin N),
      (4 + g * N + pc.val - 4) / N = g /\ (4 + g * N + pc.val - 4) % N = pc.val := by
    intro g pc
    have hsub : 4 + g * N + pc.val - 4 = pc.val + N * g := by rw [Nat.mul_comm N g]; omega
    rw [hsub]
    exact And.intro (by rw [Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt pc.isLt, Nat.zero_add])
      (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt pc.isLt])
  have hInit1 : R.step (initCfg R.hAlpha R.start x) =
      { state := stEnter (clamp5 code.length 0), head := 0,
        tape := encode5 (initMState (k := 5) (by omega) (by omega) x) } := by
    rw [hStepNE _ (by dsimp only [R, compile5, initCfg]; omega) (by dsimp only [R, compile5, initCfg]; omega)]
    dsimp only [R, compile5, initCfg, applyMove, stEnter]
    rw [ite_eq_left rfl]; congr 1
    funext i; by_cases hi : i = 0
    . subst hi; rw [writeTape_self]; dsimp only [encode5, initMState]
      congr 1; funext t; by_cases ht : t.val = 0
      . rw [ite_eq_left ht, ite_eq_left ht]; apply Fin.ext; dsimp only []
        have hlt := initTape_lt_three (alpha := p5Alpha) (by dsimp only [p5Alpha]; omega) x 0
        rw [Nat.mod_eq_of_lt hlt, initTape_val_eq (by dsimp only [p5Alpha]; omega) (Nat.le_refl 3) x 0]
      . rw [ite_eq_right ht, ite_eq_right ht]
    . rw [writeTape_ne _ _ hi]; dsimp only [encode5, initMState, pack5]
      have h0 : decide (i = 0) = false := decide_eq_false hi
      have hhd : decide ((0 : Nat) = i) = false := decide_eq_false (fun h => hi h.symm)
      apply Fin.ext; dsimp only []
      rw [h0, hhd]; dsimp only [b2n5]
      rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide)]
      have hval : (initTape p5Alpha R.hAlpha x i).val = (initTape 3 (Nat.le_refl 3) x i).val :=
        initTape_val_eq R.hAlpha (Nat.le_refl 3) x i
      dsimp only [Fin.val_mk]; omega
  have hRew : forall (nxt : Fin N) (st : MState 5 3) (p : Nat),
      R.run (p + 1) { state := stRew nxt, head := p, tape := encode5 st } =
        { state := stEnter nxt, head := 0, tape := encode5 st } := by
    intro nxt st p; induction p with
    | zero =>
      dsimp only [DetTM.run]; rw [hStepNE _ (by dsimp only [stRew]; omega) (by dsimp only [stRew]; omega)]
      dsimp only [R, compile5, stRew]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hdm := hDivMod 2 nxt
      rw [ite_eq_right (by rw [hdm.1]; omega), ite_eq_right (by rw [hdm.1]; omega), ite_eq_left hdm.1]
      have his : p5IsStart (encode5 st 0) = true := (p5_unpack_pack _ _ _).1
      rw [his, ite_eq_left rfl, writeTape_same]
      congr 1; apply Fin.ext; dsimp only [stEnter]; rw [hdm.2]
    | succ p ih =>
      have hstep1 : R.step { state := stRew nxt, head := p + 1, tape := encode5 st } =
          { state := stRew nxt, head := p, tape := encode5 st } := by
        rw [hStepNE _ (by dsimp only [stRew]; omega) (by dsimp only [stRew]; omega)]
        dsimp only [R, compile5, stRew]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have hdm := hDivMod 2 nxt
        rw [ite_eq_right (by rw [hdm.1]; omega), ite_eq_right (by rw [hdm.1]; omega), ite_eq_left hdm.1]
        have his : p5IsStart (encode5 st (p + 1)) = false := by
          have := (p5_unpack_pack (decide (p + 1 = 0))
            (fun t => decide (st.heads t = p + 1)) (fun t => st.tapes t (p + 1))).1
          rw [decide_eq_false (Nat.succ_ne_zero p)] at this; exact this
        rw [his, ite_eq_right (by decide), writeTape_same]
        congr 1; apply Fin.ext; dsimp only [stRew]; rw [hdm.2]
      have hadd : 1 + (p + 1) = p + 1 + 1 := by omega
      rw [<- hadd, R.run_add]; change R.run (p + 1) (R.step _) = _; rw [hstep1]; exact ih
  have hSeek : forall (pc : Fin N) (t : Fin 5) (fn : Fin 3 -> Fin 3) (mv : Move) (next : Fin 3 -> Nat)
      (st : MState 5 3) (d p : Nat), code[pc.val]? = some (.act t fn mv next) -> p + d = st.heads t ->
      R.run d { state := stSeek pc, head := p, tape := encode5 st } =
        { state := stSeek pc, head := st.heads t, tape := encode5 st } := by
    intro pc t fn mv next st d; induction d with
    | zero => intro p _ hp; have hpeq : p = st.heads t := by omega
              subst hpeq; rfl
    | succ d ih =>
      intro p hc hp
      have hstep1 : R.step { state := stSeek pc, head := p, tape := encode5 st } =
          { state := stSeek pc, head := p + 1, tape := encode5 st } := by
        rw [hStepNE _ (by dsimp only [stSeek]; omega) (by dsimp only [stSeek]; omega)]
        dsimp only [R, compile5, stSeek]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have hdm := hDivMod 1 pc; have hdm1 : (4 + N + pc.val - 4) / N = 1 := by simpa only [Nat.one_mul] using hdm.1
        have hdm2 : (4 + N + pc.val - 4) % N = pc.val := by simpa only [Nat.one_mul] using hdm.2
        rw [ite_eq_right (by rw [hdm1]; omega), ite_eq_left hdm1]
        have hc2 : code[(4 + N + pc.val - 4) % N]? = some (.act t fn mv next) := by rw [hdm2]; exact hc
        rw [hc2]; dsimp only []
        have hhd : p5Head (encode5 st p) t = false := by
          dsimp only [encode5]; rw [(p5_unpack_pack _ _ _).2.1 t]; exact decide_eq_false (by omega)
        rw [hhd, ite_eq_right (by decide), writeTape_same]
        congr 1; apply Fin.ext; dsimp only [stSeek]; rw [hdm2]
      have hadd : 1 + d = d + 1 := by omega
      rw [<- hadd, R.run_add]; change R.run d (R.step _) = _; rw [hstep1]; exact ih (p + 1) hc (by omega)
  have hEncWrite : forall (st : MState 5 3) (t : Fin 5) (v : Fin 3),
      writeTape (encode5 st) (st.heads t)
        (pack5 (decide (st.heads t = 0)) (fun t' => decide (st.heads t' = st.heads t))
          (fun t' => if t' = t then v else st.tapes t' (st.heads t))) = encode5 (st.write t v) := by
    intro st t v; funext i; by_cases hi : i = st.heads t
    . subst hi; rw [writeTape_self]; dsimp only [encode5, MState.write]; congr 1; funext t'
      by_cases ht : t' = t
      . subst ht; rw [ite_eq_left rfl, ite_eq_left rfl, writeTape_self]
      . rw [ite_eq_right ht, ite_eq_right ht]
    . rw [writeTape_ne _ _ hi]; dsimp only [encode5, MState.write]; congr 1; funext t'
      by_cases ht : t' = t
      . subst ht; rw [ite_eq_left rfl, writeTape_ne _ _ hi]
      . rw [ite_eq_right ht]
  have hEncMove : forall (st : MState 5 3) (t : Fin 5) (v : Fin 3) (mv : Move),
      Not (applyMove (st.heads t) mv = st.heads t) ->
      let h0 := st.heads t; let h1 := applyMove h0 mv
      let t1 := writeTape (encode5 st) h0 (pack5 (decide (h0 = 0))
        (fun t' => if t' = t then false else decide (st.heads t' = h0))
        (fun t' => if t' = t then v else st.tapes t' h0))
      writeTape t1 h1 (pack5 (decide (h1 = 0))
        (fun t' => if t' = t then true else decide (st.heads t' = h1))
        (fun t' => st.tapes t' h1)) = encode5 (st.stepTape t v mv) := by
    intro st t v mv hne h0 h1 t1; funext i; dsimp only [encode5, MState.stepTape, MState.move, MState.write]
    by_cases hi1 : i = h1
    . subst hi1; rw [writeTape_self]; congr 1
      . funext t'; by_cases ht : t' = t
        . subst ht; simp only [ite_true]; exact (decide_eq_true rfl).symm
        . simp only [ht, ite_false]
      . funext t'; by_cases ht : t' = t
        . subst ht; simp only [ite_true]; exact (writeTape_ne _ _ hne).symm
        . simp only [ht, ite_false]
    . rw [writeTape_ne _ _ hi1]; dsimp only [t1]
      by_cases hi0 : i = h0
      . subst hi0; rw [writeTape_self]; congr 1
        . funext t'; by_cases ht : t' = t
          . subst ht; simp only [ite_true]; exact (decide_eq_false hne).symm
          . simp only [ht, ite_false]
        . funext t'; by_cases ht : t' = t
          . subst ht; simp only [ite_true]; dsimp only [h0]; exact (writeTape_self _ _ _).symm
          . simp only [ht, ite_false]
      . rw [writeTape_ne _ _ hi0]; dsimp only [encode5]; congr 1
        . funext t'; by_cases ht : t' = t
          . subst ht; simp only [ite_true]
            rw [decide_eq_false (fun h => hi0 h.symm), decide_eq_false (fun h => hi1 h.symm)]
          . simp only [ht, ite_false]
        . funext t'; by_cases ht : t' = t
          . subst ht; simp only [ite_true]; exact (writeTape_ne _ _ hi0).symm
          . simp only [ht, ite_false]
  have hSimStep : forall {pc1 pc2 : Nat} {st1 st2 : MState 5 3}, Step5 code S pc1 st1 pc2 st2 ->
      exists d : Nat, d <= 2 * S + 4 /\
        R.run d { state := stEnter (clamp5 code.length pc1), head := 0, tape := encode5 st1 } =
          { state := stEnter (clamp5 code.length pc2), head := 0, tape := encode5 st2 } := by
    intro pc1 pc2 st1 st2 hs; cases hs with
    | @br0 nZ nP t _ hc hsp =>
      have hpcLt : pc1 < code.length := by
        by_cases h : pc1 < code.length; exact h; rw [List.getElem?_eq_none (by omega)] at hc; cases hc
      refine Exists.intro 1 (And.intro (by omega) ?_)
      dsimp only [DetTM.run]; rw [hStepNE _ (by dsimp only [stEnter]; omega) (by dsimp only [stEnter]; omega)]
      dsimp only [R, compile5, stEnter]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hdm := hDivMod 0 (clamp5 code.length pc1)
      have hdm1 : (4 + (clamp5 code.length pc1).val - 4) / N = 0 := by
        simpa only [Nat.zero_mul, Nat.add_zero] using hdm.1
      have hdm2 : (4 + (clamp5 code.length pc1).val - 4) % N = (clamp5 code.length pc1).val := by
        simpa only [Nat.zero_mul, Nat.add_zero] using hdm.2
      have hcl : (clamp5 code.length pc1).val = pc1 := by dsimp only [clamp5]; rw [dite_left hpcLt]
      rw [ite_eq_left hdm1]
      have hc2 : code[(4 + (clamp5 code.length pc1).val - 4) % N]? = some (.br0 t nZ nP) := by rw [hdm2, hcl]; exact hc
      rw [hc2]; dsimp only []; rw [writeTape_same]
      have hhd : p5Head (encode5 st1 0) t = decide (st1.heads t = 0) := (p5_unpack_pack _ _ _).2.1 t
      rw [hhd]; by_cases hz : st1.heads t = 0
      . rw [decide_eq_true hz, ite_eq_left rfl, ite_eq_left hz]; rfl
      . rw [decide_eq_false hz, ite_eq_right (by decide), ite_eq_right hz]; rfl
    | @act t fn mv next _ hc hsp hmv =>
      have hpcLt : pc1 < code.length := by
        by_cases h : pc1 < code.length; exact h; rw [List.getElem?_eq_none (by omega)] at hc; cases hc
      have hcl : (clamp5 code.length pc1).val = pc1 := by dsimp only [clamp5]; rw [dite_left hpcLt]
      have hc' : code[(clamp5 code.length pc1).val]? = some (.act t fn mv next) := by rw [hcl]; exact hc
      have hEnter : R.run 1 { state := stEnter (clamp5 code.length pc1), head := 0, tape := encode5 st1 } =
          { state := stSeek (clamp5 code.length pc1), head := 0, tape := encode5 st1 } := by
        dsimp only [DetTM.run]; rw [hStepNE _ (by dsimp only [stEnter]; omega) (by dsimp only [stEnter]; omega)]
        dsimp only [R, compile5, stEnter]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have hdm := hDivMod 0 (clamp5 code.length pc1)
        have hdm1 : (4 + (clamp5 code.length pc1).val - 4) / N = 0 := by
          simpa only [Nat.zero_mul, Nat.add_zero] using hdm.1
        have hdm2 : (4 + (clamp5 code.length pc1).val - 4) % N = (clamp5 code.length pc1).val := by
          simpa only [Nat.zero_mul, Nat.add_zero] using hdm.2
        rw [ite_eq_left hdm1]
        have hc2 : code[(4 + (clamp5 code.length pc1).val - 4) % N]? = some (.act t fn mv next) := by
          rw [hdm2]; exact hc'
        rw [hc2]; dsimp only []; rw [writeTape_same]
        congr 1; apply Fin.ext; dsimp only [stSeek]; rw [hdm2]
      have hSk := hSeek (clamp5 code.length pc1) t fn mv next st1 (st1.heads t) 0 hc' (Nat.zero_add _)
      let nxt := clamp5 code.length (next (st1.read t))
      let st2 := st1.stepTape t (fn (st1.read t)) mv
      have hHitBase : R.step { state := stSeek (clamp5 code.length pc1), head := st1.heads t, tape := encode5 st1 } =
          let isS := decide (st1.heads t = 0)
          let hs := fun t' => decide (st1.heads t' = st1.heads t)
          let ss := fun t' => st1.tapes t' (st1.heads t)
          let ss' := fun t' => if t' = t then fn (st1.read t) else ss t'
          match (generalizing := false) mv with
          | .stay => { state := stRew nxt, head := st1.heads t,
                       tape := writeTape (encode5 st1) (st1.heads t) (pack5 isS hs ss') }
          | .left =>
            if isS then
              { state := stRew nxt, head := st1.heads t,
                tape := writeTape (encode5 st1) (st1.heads t) (pack5 true hs ss') }
            else
              { state := stSet t nxt, head := st1.heads t - 1,
                tape := writeTape (encode5 st1) (st1.heads t)
                  (pack5 false (fun t' => if t' = t then false else hs t') ss') }
          | .right =>
            { state := stSet t nxt, head := st1.heads t + 1,
              tape := writeTape (encode5 st1) (st1.heads t)
                (pack5 isS (fun t' => if t' = t then false else hs t') ss') } := by
        rw [hStepNE _ (by dsimp only [stSeek]; omega) (by dsimp only [stSeek]; omega)]
        dsimp only [R, compile5, stSeek]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have hdm := hDivMod 1 (clamp5 code.length pc1)
        have hdm1 : (4 + N + (clamp5 code.length pc1).val - 4) / N = 1 := by simpa only [Nat.one_mul] using hdm.1
        have hdm2 : (4 + N + (clamp5 code.length pc1).val - 4) % N = (clamp5 code.length pc1).val := by
          simpa only [Nat.one_mul] using hdm.2
        rw [ite_eq_right (by rw [hdm1]; omega), ite_eq_left hdm1]
        have hc2 : code[(4 + N + (clamp5 code.length pc1).val - 4) % N]? = some (.act t fn mv next) := by
          rw [hdm2]; exact hc'
        rw [hc2]; dsimp only []
        have hu := p5_unpack_pack (decide (st1.heads t = 0)) (fun t' => decide (st1.heads t' = st1.heads t))
          (fun t' => st1.tapes t' (st1.heads t))
        have his : p5IsStart (encode5 st1 (st1.heads t)) = decide (st1.heads t = 0) := hu.1
        have hhs : p5Head (encode5 st1 (st1.heads t)) = fun t' => decide (st1.heads t' = st1.heads t) := funext hu.2.1
        have hss : p5Sym (encode5 st1 (st1.heads t)) = fun t' => st1.tapes t' (st1.heads t) := funext hu.2.2
        rw [his, hhs, hss]; simp only [decide_true, ite_true]
        cases mv with
        | stay => rfl
        | right => rfl
        | left => cases decide (st1.heads t = 0) <;> rfl
      have hhdLt : st1.heads t < S := hsp.1 t
      by_cases hsame : applyMove (st1.heads t) mv = st1.heads t
      . have hst2Eq : st2 = st1.write t (fn (st1.read t)) := by
          dsimp only [st2, MState.stepTape, MState.move, MState.write]; congr 1; funext t'
          by_cases ht : t' = t
          . subst ht; rw [ite_eq_left rfl]; exact hsame
          . rw [ite_eq_right ht]
        have hHit : R.run 1 { state := stSeek (clamp5 code.length pc1), head := st1.heads t, tape := encode5 st1 } =
            { state := stRew nxt, head := st1.heads t, tape := encode5 st2 } := by
          dsimp only [DetTM.run]; rw [hHitBase, hst2Eq, <- hEncWrite]
          have hAux : forall (m : Move), applyMove (st1.heads t) m = st1.heads t ->
              let isS := decide (st1.heads t = 0)
              let hs := fun t' => decide (st1.heads t' = st1.heads t)
              let ss := fun t' => st1.tapes t' (st1.heads t)
              let ss' := fun t' => if t' = t then fn (st1.read t) else ss t'
              ((match m with
              | .stay => { state := stRew nxt, head := st1.heads t,
                           tape := writeTape (encode5 st1) (st1.heads t) (pack5 isS hs ss') }
              | .left =>
                if isS then
                  { state := stRew nxt, head := st1.heads t,
                    tape := writeTape (encode5 st1) (st1.heads t) (pack5 true hs ss') }
                else
                  { state := stSet t nxt, head := st1.heads t - 1,
                    tape := writeTape (encode5 st1) (st1.heads t)
                      (pack5 false (fun t' => if t' = t then false else hs t') ss') }
              | .right =>
                { state := stSet t nxt, head := st1.heads t + 1,
                  tape := writeTape (encode5 st1) (st1.heads t)
                    (pack5 isS (fun t' => if t' = t then false else hs t') ss') }) : TMCfg R.numStates R.alphaSize) =
              { state := stRew nxt, head := st1.heads t,
                tape := writeTape (encode5 st1) (st1.heads t) (pack5 isS hs ss') } := by
            intro m hm; cases m with
            | stay => rfl
            | right => dsimp only [applyMove] at hm; omega
            | left =>
              dsimp only [applyMove] at hm
              have hz : st1.heads t = 0 := by omega
              dsimp only []; rw [decide_eq_true hz, ite_eq_left rfl]
          exact hAux mv hsame
        refine Exists.intro (1 + st1.heads t + 1 + (st1.heads t + 1)) (And.intro (by omega) ?_)
        rw [R.run_add (1 + st1.heads t + 1) (st1.heads t + 1), R.run_add (1 + st1.heads t) 1, R.run_add 1 (st1.heads t),
            hEnter, hSk, hHit, hRew nxt st2 (st1.heads t)]
      . let h1 := applyMove (st1.heads t) mv
        have hHit2 : R.run 2 { state := stSeek (clamp5 code.length pc1), head := st1.heads t, tape := encode5 st1 } =
            { state := stRew nxt, head := h1, tape := encode5 st2 } := by
          have h11 : 1 + 1 = 2 := rfl
          rw [<- h11, R.run_add]; dsimp only [DetTM.run]; rw [hHitBase]
          have hMid : forall (isS0 : Bool) (hmid : Nat), hmid = h1 ->
              let t1 := writeTape (encode5 st1) (st1.heads t)
                (pack5 isS0 (fun t' => if t' = t then false else decide (st1.heads t' = st1.heads t))
                  (fun t' => if t' = t then fn (st1.read t) else st1.tapes t' (st1.heads t)))
              isS0 = decide (st1.heads t = 0) ->
              R.step { state := stSet t nxt, head := hmid, tape := t1 } =
                { state := stRew nxt, head := h1, tape := encode5 st2 } := by
            intro isS0 hmid hh t1 his0; subst hh; subst his0
            rw [hStepNE _
              (by dsimp only [stSet]; have := t.isLt
                  have := Nat.mul_le_mul_right N (by omega : 3 <= 3 + t.val); omega)
              (by dsimp only [stSet]; have := t.isLt
                  have := Nat.mul_le_mul_right N (by omega : 3 <= 3 + t.val); omega)]
            dsimp only [R, compile5, stSet]
            have h3N : 3 * N <= (3 + t.val) * N := Nat.mul_le_mul_right N (by omega)
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            have hdm := hDivMod (3 + t.val) nxt
            rw [ite_eq_right (by rw [hdm.1]; omega), ite_eq_right (by rw [hdm.1]; omega),
                ite_eq_right (by rw [hdm.1]; omega), dite_left (by rw [hdm.1]; have := t.isLt; omega)]
            have htEq : Fin.mk ((4 + (3 + t.val) * N + nxt.val - 4) / N - 3)
                (by rw [hdm.1]; have := t.isLt; omega) = t :=
              Fin.ext (by dsimp only []; rw [hdm.1]; omega)
            dsimp only [applyMove]; congr 1
            . apply Fin.ext; dsimp only [stRew]; rw [hdm.2]
            . rw [htEq]
              have ht1At : t1 h1 = encode5 st1 h1 := writeTape_ne _ _ hsame
              rw [ht1At]
              have hu := p5_unpack_pack (decide (h1 = 0))
                (fun t' => decide (st1.heads t' = h1)) (fun t' => st1.tapes t' h1)
              have his : p5IsStart (encode5 st1 h1) = decide (h1 = 0) := hu.1
              have hhs : p5Head (encode5 st1 h1) = fun t' => decide (st1.heads t' = h1) := funext hu.2.1
              have hss : p5Sym (encode5 st1 h1) = fun t' => st1.tapes t' h1 := funext hu.2.2
              rw [his, hhs, hss, hEncMove st1 t (fn (st1.read t)) mv hsame]
          have hAux2 : forall (m : Move), Not (applyMove (st1.heads t) m = st1.heads t) ->
              applyMove (st1.heads t) m = h1 ->
              R.step (let isS := decide (st1.heads t = 0)
                let hs := fun t' => decide (st1.heads t' = st1.heads t)
                let ss := fun t' => st1.tapes t' (st1.heads t)
                let ss' := fun t' => if t' = t then fn (st1.read t) else ss t'
                match m with
                | .stay => { state := stRew nxt, head := st1.heads t,
                             tape := writeTape (encode5 st1) (st1.heads t) (pack5 isS hs ss') }
                | .left =>
                  if isS then
                    { state := stRew nxt, head := st1.heads t,
                      tape := writeTape (encode5 st1) (st1.heads t) (pack5 true hs ss') }
                  else
                    { state := stSet t nxt, head := st1.heads t - 1,
                      tape := writeTape (encode5 st1) (st1.heads t)
                        (pack5 false (fun t' => if t' = t then false else hs t') ss') }
                | .right =>
                  { state := stSet t nxt, head := st1.heads t + 1,
                    tape := writeTape (encode5 st1) (st1.heads t)
                      (pack5 isS (fun t' => if t' = t then false else hs t') ss') }) =
              { state := stRew nxt, head := h1, tape := encode5 st2 } := by
            intro m hmne hmh1; cases m with
            | stay => exact absurd rfl hmne
            | right => exact hMid (decide (st1.heads t = 0)) (st1.heads t + 1) hmh1 rfl
            | left =>
              have hnz : Not (st1.heads t = 0) := by intro hz; apply hmne; rw [hz]; rfl
              dsimp only []; rw [decide_eq_false hnz, ite_eq_right (by decide)]
              exact hMid false (st1.heads t - 1) hmh1 (decide_eq_false hnz).symm
          exact hAux2 mv hsame rfl
        refine Exists.intro (1 + st1.heads t + 2 + (h1 + 1)) (And.intro (by omega) ?_)
        rw [R.run_add (1 + st1.heads t + 2) (h1 + 1), R.run_add (1 + st1.heads t) 2, R.run_add 1 (st1.heads t),
            hEnter, hSk, hHit2, hRew nxt st2 h1]
  have hSimExec : forall {n0 pc1 pc2 : Nat} {st1 st2 : MState 5 3}, Exec5 code S n0 pc1 st1 pc2 st2 ->
      exists t1 : Nat, t1 <= n0 * (2 * S + 4) /\
        R.run t1 { state := stEnter (clamp5 code.length pc1), head := 0, tape := encode5 st1 } =
          { state := stEnter (clamp5 code.length pc2), head := 0, tape := encode5 st2 } := by
    intro n0 pc1 pc2 st1 st2 he; induction he with
    | zero _ => exact Exists.intro 0 (And.intro (Nat.zero_le _) rfl)
    | succ hs _ ih =>
      cases hSimStep hs with | intro d hd => cases ih with | intro t1 ht1 =>
      refine Exists.intro (d + t1) (And.intro ?_ ?_)
      . rw [Nat.add_mul, Nat.one_mul]; omega
      . rw [R.run_add, hd.2, ht1.2]
  have hDoneStep : R.run 1 { state := stEnter (clamp5 code.length pcEnd), head := 0, tape := encode5 stEnd } =
      { state := stUnp, head := 0, tape := encode5 stEnd } := by
    have hpcLt : pcEnd < code.length := by
      by_cases h : pcEnd < code.length; exact h; rw [List.getElem?_eq_none (by omega)] at hDone; cases hDone
    dsimp only [DetTM.run]; rw [hStepNE _ (by dsimp only [stEnter]; omega) (by dsimp only [stEnter]; omega)]
    dsimp only [R, compile5, stEnter]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have hdm := hDivMod 0 (clamp5 code.length pcEnd)
    have hdm1 : (4 + (clamp5 code.length pcEnd).val - 4) / N = 0 := by
      simpa only [Nat.zero_mul, Nat.add_zero] using hdm.1
    have hdm2 : (4 + (clamp5 code.length pcEnd).val - 4) % N = (clamp5 code.length pcEnd).val := by
      simpa only [Nat.zero_mul, Nat.add_zero] using hdm.2
    have hcl : (clamp5 code.length pcEnd).val = pcEnd := by dsimp only [clamp5]; rw [dite_left hpcLt]
    rw [ite_eq_left hdm1]
    have hc2 : code[(4 + (clamp5 code.length pcEnd).val - 4) % N]? = some .done := by rw [hdm2, hcl]; exact hDone
    rw [hc2]; dsimp only []; rw [writeTape_same]; rfl
  have hUnp : forall (k : Nat) (hk : k <= y.length),
      R.run k { state := stUnp, head := 0, tape := encode5 stEnd } =
        { state := stUnp, head := k,
          tape := fun i => if i < k then initTape R.alphaSize R.hAlpha y i else encode5 stEnd i } := by
    intro k; induction k with
    | zero =>
      intro _; dsimp only [DetTM.run]; congr 1
    | succ k ih =>
      intro hk; rw [R.run_add, ih (by omega)]; dsimp only [DetTM.run]
      rw [hStepNE _ (by dsimp only [stUnp]; omega) (by dsimp only [stUnp]; omega)]
      dsimp only [R, compile5, stUnp]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      rw [ite_eq_right (Nat.lt_irrefl k)]
      have hnz : Not ((encode5 stEnd k).val = 0) := by
        dsimp only [encode5, pack5]
        have hout : Not ((stEnd.tapes tOut5 k).val = 0) := by
          rw [hEndOut]; exact initTape_ne_zero_of_lt (Nat.le_refl 3) y k hk
        omega
      rw [ite_eq_right hnz]; dsimp only [applyMove]; congr 1
      funext i; by_cases hik : i = k
      . subst hik; rw [writeTape_self, ite_eq_left (Nat.lt_succ_self i)]
        apply Fin.ext; dsimp only [encode5]; rw [(p5_unpack_pack _ _ _).2.2 tOut5, hEndOut]
        exact (initTape_val_eq (by dsimp only [p5Alpha]; omega : 3 <= p5Alpha) (Nat.le_refl 3) y i).symm
      . rw [writeTape_ne _ _ hik]
        by_cases hlt : i < k
        . rw [ite_eq_left hlt, ite_eq_left (by omega)]
        . rw [ite_eq_right hlt, ite_eq_right (by omega)]
  have hUnpEnd : R.run (y.length + 1) { state := stUnp, head := 0, tape := encode5 stEnd } =
      { state := R.accept, head := y.length, tape := initTape R.alphaSize R.hAlpha y } := by
    rw [R.run_add, hUnp y.length (Nat.le_refl _)]; dsimp only [DetTM.run]
    rw [hStepNE _ (by dsimp only [stUnp]; omega) (by dsimp only [stUnp]; omega)]
    dsimp only [R, compile5, stUnp]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    rw [ite_eq_right (Nat.lt_irrefl y.length)]
    have hz : (encode5 stEnd y.length).val = 0 := by
      dsimp only [encode5, pack5]
      have h0 : decide (y.length = 0) = false := decide_eq_false (by omega)
      have hh : forall t : Fin 5, decide (stEnd.heads t = y.length) = false := fun t => by
        rw [hEndHeads t]; exact decide_eq_false (by omega)
      rw [h0, hh tIn5, hh tS5, hh tCtr5, hh tTmp5, hh tOut5,
          hEndZero tIn5 y.length (Nat.le_refl _), hEndZero tS5 y.length (Nat.le_refl _),
          hEndZero tCtr5 y.length (Nat.le_refl _), hEndZero tTmp5 y.length (Nat.le_refl _),
          hEndZero tOut5 y.length (Nat.le_refl _)]; rfl
    rw [ite_eq_left hz]; dsimp only [applyMove]; congr 1
    funext i; by_cases hik : i = y.length
    . subst hik; rw [writeTape_self]; apply Fin.ext
      exact (initTape_of_ge (by dsimp only [p5Alpha]; omega : 3 <= p5Alpha) y y.length (Nat.le_refl _)).symm
    . rw [writeTape_ne _ _ hik]
      by_cases hlt : i < y.length
      . rw [ite_eq_left hlt]
      . rw [ite_eq_right hlt]; apply Fin.ext
        have hiGe : y.length <= i := by omega
        have hze : (encode5 stEnd i).val = 0 := by
          dsimp only [encode5, pack5]
          have h0 : decide (i = 0) = false := decide_eq_false (by omega)
          have hh : forall t : Fin 5, decide (stEnd.heads t = i) = false := fun t => by
            rw [hEndHeads t]; exact decide_eq_false (by omega)
          rw [h0, hh tIn5, hh tS5, hh tCtr5, hh tTmp5, hh tOut5,
              hEndZero tIn5 i hiGe, hEndZero tS5 i hiGe, hEndZero tCtr5 i hiGe,
              hEndZero tTmp5 i hiGe, hEndZero tOut5 i hiGe]; rfl
        rw [hze, initTape_of_ge (by dsimp only [p5Alpha]; omega : 3 <= p5Alpha) y i hiGe]
  cases hSimExec hExec with | intro t1 ht1 =>
  refine Exists.intro (1 + t1 + 1 + (y.length + 1)) (And.intro (by omega) ?_)
  rw [R.run_add (1 + t1 + 1) (y.length + 1), R.run_add (1 + t1) 1, R.run_add 1 t1]
  have h1 : R.run 1 (initCfg R.hAlpha R.start x) =
      { state := stEnter (clamp5 code.length 0), head := 0,
        tape := encode5 (initMState (k := 5) (by omega) (by omega) x) } := hInit1
  rw [h1, ht1.2, hDoneStep, hUnpEnd]; exact And.intro rfl rfl

/-! ## Section 4: Five-Tape `Instr5` Program Combinators -/

private def shiftInstr5 (off : Nat) : Instr5 -> Instr5
  | .act t fn mv next => .act t fn mv (fun s => next s + off)
  | .br0 t nZ nP => .br0 t (nZ + off) (nP + off)
  | .done => .done

private def shift5 (off : Nat) (P : List Instr5) : List Instr5 := P.map (shiftInstr5 off)

/-- Sequential composition of two 5-tape `Instr5` programs. -/
def seq5 (P Q : List Instr5) : List Instr5 := P ++ shift5 P.length Q

/-- Sequential composition of a list of 5-tape `Instr5` programs. -/
def seqList5 : List (List Instr5) -> List Instr5
  | [] => []
  | P :: Ps => seq5 P (seqList5 Ps)

/-- Sequential composition of a finite indexed family of 5-tape `Instr5` programs. -/
def seqFin5 : (n : Nat) -> (Fin n -> List Instr5) -> List Instr5
  | 0, _ => []
  | n + 1, f => seq5 (f 0) (seqFin5 n (fun i => f i.succ))

/-- Space-`Smax` and time-`T` execution specification from PC `0` to `P.length`. -/
def Runs5 (P : List Instr5) (Smax : Nat) (st1 st2 : MState 5 3) (T : Nat) : Prop :=
  exists n : Nat, n <= T /\ Exec5 P Smax n 0 st1 P.length st2

private theorem exec5_embed {code P : List Instr5} {Smax off n pc1 pc2 : Nat}
    {st1 st2 : MState 5 3}
    (hEmb : forall (i : Nat) (hi : i < P.length),
      code[off + i]? = some (shiftInstr5 off (P[i]'hi)))
    (hExec : Exec5 P Smax n pc1 st1 pc2 st2) :
    Exec5 code Smax n (off + pc1) st1 (off + pc2) st2 := by
  induction hExec with
  | zero hsp => exact Exec5.zero hsp
  | @succ n0 pcA pcB pcC stA stB stC h1 _ ih =>
    cases h1 with
    | @act t fn mv next _ hc hsp hmv =>
      have hlt : pcA < P.length := by
        by_cases h : pcA < P.length
        . exact h
        . rw [List.getElem?_eq_none (by omega)] at hc; cases hc
      have hpi : P[pcA]'hlt = .act t fn mv next := by
        rw [List.getElem?_eq_getElem hlt] at hc; injection hc
      have hcode := hEmb pcA hlt; rw [hpi] at hcode
      have hst : Step5 code Smax (off + pcA) stA (off + next (stA.read t))
          (stA.stepTape t (fn (stA.read t)) mv) := by
        rw [Nat.add_comm off (next (stA.read t))]; exact Step5.act hcode hsp hmv
      exact Exec5.succ hst ih
    | @br0 nZ nP t _ hc hsp =>
      have hlt : pcA < P.length := by
        by_cases h : pcA < P.length
        . exact h
        . rw [List.getElem?_eq_none (by omega)] at hc; cases hc
      have hpi : P[pcA]'hlt = .br0 t nZ nP := by
        rw [List.getElem?_eq_getElem hlt] at hc; injection hc
      have hcode := hEmb pcA hlt; rw [hpi] at hcode
      have hst : Step5 code Smax (off + pcA) stA
          (off + if stA.heads t = 0 then nZ else nP) stA := by
        have hite : off + (if stA.heads t = 0 then nZ else nP) =
            if stA.heads t = 0 then nZ + off else nP + off := by
          by_cases hz : stA.heads t = 0
          . rw [ite_eq_left hz, ite_eq_left hz]; omega
          . rw [ite_eq_right hz, ite_eq_right hz]; omega
        rw [hite]; exact Step5.br0 hcode hsp
      exact Exec5.succ hst ih

/-- Empty `Instr5` program executes in `0` steps preserving any in-space state. -/
theorem runs5_nil {Smax : Nat} {st : MState 5 3} (hsp : st.InSpace Smax) :
    Runs5 [] Smax st st 0 := Exists.intro 0 (And.intro (Nat.le_refl 0) (Exec5.zero hsp))

/-- Time-bound monotonicity for `Runs5`. -/
theorem runs5_mono {P : List Instr5} {Smax T1 T2 : Nat} {st1 st2 : MState 5 3}
    (hle : T1 <= T2) (h : Runs5 P Smax st1 st2 T1) : Runs5 P Smax st1 st2 T2 := by
  cases h with | intro n hn => exact Exists.intro n (And.intro (Nat.le_trans hn.1 hle) hn.2)

/-- Sequential composition rule for `Runs5`, summing time bounds. -/
theorem runs5_seq {P Q : List Instr5} {Smax T1 T2 : Nat} {st1 st2 st3 : MState 5 3}
    (h1 : Runs5 P Smax st1 st2 T1) (h2 : Runs5 Q Smax st2 st3 T2) :
    Runs5 (seq5 P Q) Smax st1 st3 (T1 + T2) := by
  cases h1 with | intro n1 hn1 => cases h2 with | intro n2 hn2 =>
  have he1 : Exec5 (seq5 P Q) Smax n1 0 st1 P.length st2 := by
    have h := exec5_embed (code := seq5 P Q) (P := P) (off := 0) (fun i hi => by
      dsimp only [seq5]
      rw [Nat.zero_add, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
      cases hpi : P[i]'hi with
      | act t fn mv next => dsimp only [shiftInstr5]; rfl
      | br0 t nZ nP => dsimp only [shiftInstr5]; rfl
      | done => rfl) hn1.2
    simpa only [Nat.zero_add] using h
  have he2 : Exec5 (seq5 P Q) Smax n2 P.length st2 (P.length + Q.length) st3 := by
    have h := exec5_embed (code := seq5 P Q) (P := Q) (off := P.length) (fun i hi => by
      dsimp only [seq5, shift5]
      rw [List.getElem?_append_right (Nat.le_add_right P.length i)]
      have hsub : P.length + i - P.length = i := by omega
      rw [hsub, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl) hn2.2
    simpa only [Nat.add_zero] using h
  refine Exists.intro (n1 + n2) (And.intro (by omega) ?_)
  have hlen : (seq5 P Q).length = P.length + Q.length := by
    dsimp only [seq5, shift5]; rw [List.length_append, List.length_map]
  rw [hlen]; exact exec5_trans he1 he2

/-- Appends a terminal `.done` instruction to a `Runs5` execution. -/
theorem exec5_append_done {P : List Instr5} {Smax T : Nat} {st1 st2 : MState 5 3}
    (h : Runs5 P Smax st1 st2 T) :
    exists n : Nat, n <= T /\ Exec5 (P ++ [.done]) Smax n 0 st1 P.length st2 /\
      (P ++ [.done])[P.length]? = some .done := by
  cases h with | intro n hn =>
  have he : Exec5 (P ++ [.done]) Smax n 0 st1 P.length st2 := by
    have h0 := exec5_embed (code := P ++ [.done]) (P := P) (off := 0) (fun i hi => by
      rw [Nat.zero_add, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
      cases P[i]'hi with
      | act t fn mv next => dsimp only [shiftInstr5]; rfl
      | br0 t nZ nP => dsimp only [shiftInstr5]; rfl
      | done => rfl) hn.2
    simpa only [Nat.zero_add] using h0
  have hd : (P ++ [.done])[P.length]? = some .done := by
    rw [List.getElem?_append_right (Nat.le_refl P.length), Nat.sub_self]; rfl
  exact Exists.intro n (And.intro hn.1 (And.intro he hd))

/-- Ternary tape carrying symbol `1` on `[p, k)` and blank `0` elsewhere. -/
def unaryFrom (p k : Nat) : Nat -> Fin 3 :=
  fun i => if p <= i /\ i < k then Fin.mk 1 (by omega) else Fin.mk 0 (by omega)

/-- Ternary unary counter tape carrying `k` ones starting at cell `0`. -/
def unaryTape (k : Nat) : Nat -> Fin 3 := unaryFrom 0 k

/-- Reading a unary tape inside `[0, k)` yields symbol `1`. -/
theorem unaryTape_lt {k i : Nat} (hi : i < k) : unaryTape k i = Fin.mk 1 (by omega) :=
  ite_eq_left (And.intro (Nat.zero_le i) hi)

/-- Reading a unary tape at or beyond `k` yields blank symbol `0`. -/
theorem unaryTape_ge {k i : Nat} (hi : k <= i) : unaryTape k i = Fin.mk 0 (by omega) :=
  ite_eq_right (fun h => by omega)

/-- Writing `1` at cell `k` increments `unaryTape k` to `unaryTape (k + 1)`. -/
theorem writeTape_unaryTape_succ (k : Nat) :
    writeTape (unaryTape k) k (Fin.mk 1 (by omega)) = unaryTape (k + 1) := by
  funext i; by_cases hik : i = k
  . subst hik; rw [writeTape_self, unaryTape_lt (Nat.lt_succ_self i)]
  . rw [writeTape_ne _ _ hik]; dsimp only [unaryTape, unaryFrom]
    by_cases hlt : i < k
    . rw [ite_eq_left (And.intro (Nat.zero_le i) hlt),
          ite_eq_left (And.intro (Nat.zero_le i) (by omega))]
    . rw [ite_eq_right (fun h => hlt h.2), ite_eq_right (fun h => by omega)]

/-- Writing `0` at cell `k` decrements `unaryTape (k + 1)` to `unaryTape k`. -/
theorem writeTape_unaryTape_pred (k : Nat) :
    writeTape (unaryTape (k + 1)) k (Fin.mk 0 (by omega)) = unaryTape k := by
  funext i; by_cases hik : i = k
  . subst hik; rw [writeTape_self, unaryTape_ge (Nat.le_refl i)]
  . rw [writeTape_ne _ _ hik]; dsimp only [unaryTape, unaryFrom]
    by_cases hlt : i < k
    . rw [ite_eq_left (And.intro (Nat.zero_le i) (by omega)),
          ite_eq_left (And.intro (Nat.zero_le i) hlt)]
    . rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => hlt h.2)]

/-- Erasing cell `p` advances the start of `unaryFrom p k` to `p + 1`. -/
theorem writeTape_unaryFrom_zero {p k : Nat} (hp : p < k) :
    writeTape (unaryFrom p k) p (Fin.mk 0 (by omega)) = unaryFrom (p + 1) k := by
  funext i; by_cases hip : i = p
  . subst hip; rw [writeTape_self]; dsimp only [unaryFrom]; rw [ite_eq_right (fun h => by omega)]
  . rw [writeTape_ne _ _ hip]; dsimp only [unaryFrom]
    by_cases h : p <= i /\ i < k
    . rw [ite_eq_left h, ite_eq_left (And.intro (by omega) h.2)]
    . rw [ite_eq_right h, ite_eq_right (fun h' => h (And.intro (by omega) h'.2))]

/-- An empty interval `unaryFrom k k` equals the blank `unaryTape 0`. -/
theorem unaryFrom_self (k : Nat) : unaryFrom k k = unaryTape 0 := by
  funext i; dsimp only [unaryTape, unaryFrom]
  rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega)]

private theorem writeTape_initTape_append (bs : List Bool) (b : Bool) :
    writeTape (initTape 3 (Nat.le_refl 3) bs) bs.length (boolSym (Nat.le_refl 3) b) =
      initTape 3 (Nat.le_refl 3) (bs ++ [b]) := by
  funext i; by_cases hi : i = bs.length
  . subst hi; rw [writeTape_self]
    induction bs with
    | nil => cases b <;> rfl
    | cons a tl ih => exact ih
  . rw [writeTape_ne _ _ hi]
    induction bs generalizing i with
    | nil =>
      cases i with
      | zero => exact absurd rfl hi
      | succ j => rfl
    | cons a tl ih =>
      cases i with
      | zero => rfl
      | succ j =>
        dsimp only [List.cons_append, initTape]
        exact ih j (fun hj => hi (by simp only [List.length_cons]; omega))

/-- Explicit 5-tape machine state constructor from five head positions and tape functions. -/
def mk5 (h0 h1 h2 h3 h4 : Nat) (tp0 tp1 tp2 tp3 tp4 : Nat -> Fin 3) : MState 5 3 where
  heads t := match t.val with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | _ => h4
  tapes t := match t.val with | 0 => tp0 | 1 => tp1 | 2 => tp2 | 3 => tp3 | _ => tp4

/-- Stepping tape `0` (`tIn5`) of a `mk5` state updates only head `0` and tape `0`. -/
theorem mk5_stepTape_0 (h0 h1 h2 h3 h4 : Nat) (tp0 tp1 tp2 tp3 tp4 : Nat -> Fin 3)
    (v : Fin 3) (mv : Move) :
    (mk5 h0 h1 h2 h3 h4 tp0 tp1 tp2 tp3 tp4).stepTape tIn5 v mv =
      mk5 (applyMove h0 mv) h1 h2 h3 h4 (writeTape tp0 h0 v) tp1 tp2 tp3 tp4 := by
  dsimp only [MState.stepTape, MState.move, MState.write, mk5]; congr 1
  . funext t; cases t with | mk tv htv => match tv with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  . funext t; cases t with | mk tv htv => match tv with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega

private theorem mk5_inSpace {Smax h0 h1 h2 h3 h4 : Nat} {tp0 tp1 tp2 tp3 tp4 : Nat -> Fin 3}
    (hh : h0 < Smax /\ h1 < Smax /\ h2 < Smax /\ h3 < Smax /\ h4 < Smax)
    (ht : forall i, Smax <= i ->
      (tp0 i).val = 0 /\ (tp1 i).val = 0 /\ (tp2 i).val = 0 /\
      (tp3 i).val = 0 /\ (tp4 i).val = 0) :
    (mk5 h0 h1 h2 h3 h4 tp0 tp1 tp2 tp3 tp4).InSpace Smax := by
  refine And.intro (fun t => ?_) (fun t i hi => ?_)
  . cases t with | mk tv htv => match tv with
    | 0 => exact hh.1 | 1 => exact hh.2.1 | 2 => exact hh.2.2.1 | 3 => exact hh.2.2.2.1
    | 4 => exact hh.2.2.2.2 | _ + 5 => omega
  . have hti := ht i hi; cases t with | mk tv htv => match tv with
    | 0 => exact hti.1 | 1 => exact hti.2.1 | 2 => exact hti.2.2.1 | 3 => exact hti.2.2.2.1
    | 4 => exact hti.2.2.2.2 | _ + 5 => omega

/-- Canonical 5-tape transducer state holding input `x` at `inH`, unary registers `(S, j, rem)`,
    and output bitstring `out` with output head at `out.length`. -/
def mkSt5 (x : List Bool) (inH S j rem : Nat) (out : List Bool) : MState 5 3 :=
  mk5 inH 0 0 0 out.length (initTape 3 (Nat.le_refl 3) x)
    (unaryTape S) (unaryTape j) (unaryTape rem) (initTape 3 (Nat.le_refl 3) out)

/-- Initial 5-tape state `initMState` equals `mkSt5 x 0 0 0 0 []`. -/
theorem initMState_eq_mkSt5 (x : List Bool) :
    initMState (k := 5) (by omega) (by omega) x = mkSt5 x 0 0 0 0 [] := by
  dsimp only [initMState, mkSt5, mk5]; congr 1
  . funext t; cases t with | mk tv htv => match tv with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  . funext t; cases t with | mk tv htv => match tv with
    | 0 => rfl
    | 1 => funext i; exact (unaryTape_ge (Nat.zero_le i)).symm
    | 2 => funext i; exact (unaryTape_ge (Nat.zero_le i)).symm
    | 3 => funext i; exact (unaryTape_ge (Nat.zero_le i)).symm
    | 4 => rfl
    | _ + 5 => omega

/-- Space-bound invariant for `mkSt5`. -/
theorem mkSt5_inSpace {Smax : Nat} {x out : List Bool} {inH S j rem : Nat}
    (h1 : inH < Smax) (h2 : x.length <= Smax) (h3 : S <= Smax) (h4 : j <= Smax)
    (h5 : rem <= Smax) (h6 : out.length < Smax) :
    (mkSt5 x inH S j rem out).InSpace Smax :=
  mk5_inSpace
    (And.intro h1 (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) h6))))
    (fun i hi => And.intro (initTape_of_ge (Nat.le_refl 3) x i (by omega))
      (And.intro (by rw [unaryTape_ge (by omega)])
        (And.intro (by rw [unaryTape_ge (by omega)])
          (And.intro (by rw [unaryTape_ge (by omega)])
            (initTape_of_ge (Nat.le_refl 3) out i (by omega))))))

/-- Single-instruction `Instr5` program acting on tape `t` and advancing to PC `1`. -/
def actOne5 (t : Fin 5) (fn : Fin 3 -> Fin 3) (mv : Move) : List Instr5 :=
  [.act t fn mv (fun _ => 1)]

/-- Execution lemma for `actOne5` in `1` step. -/
theorem runs5_actOne {t : Fin 5} {fn : Fin 3 -> Fin 3} {mv : Move} {Smax : Nat}
    {st : MState 5 3} (hsp : st.InSpace Smax) (hmv : applyMove (st.heads t) mv < Smax) :
    Runs5 (actOne5 t fn mv) Smax st (st.stepTape t (fn (st.read t)) mv) 1 :=
  Exists.intro 1 (And.intro (Nat.le_refl 1)
    (Exec5.succ (Step5.act rfl hsp hmv) (Exec5.zero (MState.inSpace_stepTape t _ mv hsp hmv))))

/-- Emits a single Boolean bit onto output tape `tOut5` and moves right. -/
def emitBit5 (b : Bool) : List Instr5 :=
  actOne5 tOut5 (fun _ => boolSym (Nat.le_refl 3) b) .right

/-- Emits a constant list of Boolean bits onto output tape `tOut5`. -/
def emitBits5 : List Bool -> List Instr5
  | [] => []
  | b :: bs => seq5 (emitBit5 b) (emitBits5 bs)

/-- Updates only head `t` of a 5-tape state to position `h`. -/
def setHead5 (st : MState 5 3) (t : Fin 5) (h : Nat) : MState 5 3 where
  heads t' := if t' = t then h else st.heads t'
  tapes := st.tapes

/-- Rewinds tape `t` left until head position `0`. -/
def rewind5 (t : Fin 5) : List Instr5 :=
  [.br0 t 2 1, .act t id .left (fun _ => 0)]

/-- Execution lemma for `rewind5` returning tape `t` from head `k` to `0` in `2 * k + 1` steps. -/
theorem runs5_rewind5 {t : Fin 5} {Smax : Nat} :
    forall (k : Nat) (st : MState 5 3), st.heads t = k -> st.InSpace Smax ->
    Runs5 (rewind5 t) Smax st (setHead5 st t 0) (2 * k + 1) := by
  intro k; induction k with
  | zero =>
    intro st hk hsp
    have hst : setHead5 st t 0 = st := by
      dsimp only [setHead5]; cases st; congr 1; funext t'; by_cases ht : t' = t
      . subst ht; rw [ite_eq_left rfl]; exact hk.symm
      . rw [ite_eq_right ht]
    rw [hst]; refine Exists.intro 1 (And.intro (by omega) ?_)
    have hb : Step5 (rewind5 t) Smax 0 st (if st.heads t = 0 then 2 else 1) st :=
      Step5.br0 rfl hsp
    rw [ite_eq_left hk] at hb; exact Exec5.succ hb (Exec5.zero hsp)
  | succ k ih =>
    intro st hk hsp
    have hlt : k < Smax := by have := hsp.1 t; omega
    have hb : Step5 (rewind5 t) Smax 0 st 1 st := by
      have h := Step5.br0 (code := rewind5 t) (pc := 0) (t := t) (nZ := 2) (nP := 1)
        (st := st) rfl hsp
      rw [ite_eq_right (by omega)] at h; exact h
    have hmv : applyMove (st.heads t) .left < Smax := by dsimp only [applyMove]; omega
    have ha : Step5 (rewind5 t) Smax 1 st 0 (st.stepTape t (id (st.read t)) .left) :=
      Step5.act (code := rewind5 t) (pc := 1) (t := t) (fn := id) (mv := .left)
        (next := fun _ => 0) rfl hsp hmv
    have hst' : st.stepTape t (id (st.read t)) .left = setHead5 st t k := by
      dsimp only [MState.stepTape, MState.move, MState.write, MState.read, setHead5, id]; congr 1
      . funext t'; by_cases ht : t' = t
        . subst ht; rw [ite_eq_left rfl, ite_eq_left rfl]; dsimp only [applyMove]; omega
        . rw [ite_eq_right ht, ite_eq_right ht]
      . funext t'; by_cases ht : t' = t
        . subst ht; rw [ite_eq_left rfl, writeTape_same]
        . rw [ite_eq_right ht]
    have hsp' : (setHead5 st t k).InSpace Smax := by
      rw [<- hst']; exact MState.inSpace_stepTape t _ .left hsp hmv
    have hhd' : (setHead5 st t k).heads t = k := by dsimp only [setHead5]; rw [ite_eq_left rfl]
    cases ih (setHead5 st t k) hhd' hsp' with | intro n hn =>
    have hmv0 : setHead5 (setHead5 st t k) t 0 = setHead5 st t 0 := by
      dsimp only [setHead5]; congr 1; funext t'; by_cases ht : t' = t
      . subst ht; rw [ite_eq_left rfl, ite_eq_left rfl]
      . rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht]
    rw [hmv0] at hn; rw [hst'] at ha
    exact Exists.intro (n + 2) (And.intro (by omega) (Exec5.succ hb (Exec5.succ ha hn.2)))

/-- While-nonzero loop on tape `t`, executing `body` then moving tape `t` by `mv`. -/
def while5 (t : Fin 5) (mv : Move) (body : List Instr5) : List Instr5 :=
  [.act t id .stay (fun s => if s.val = 0 then body.length + 2 else 1)] ++
  shift5 1 body ++ [.act t id mv (fun _ => 0)]

private theorem while5_len (t : Fin 5) (mv : Move) (body : List Instr5) :
    (while5 t mv body).length = body.length + 2 := by
  dsimp only [while5, shift5]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]; omega

private theorem while5_step0 (t : Fin 5) (mv : Move) (body : List Instr5) :
    (while5 t mv body)[0]? =
      some (.act t id .stay (fun s => if s.val = 0 then body.length + 2 else 1)) := rfl

private theorem while5_stepEnd (t : Fin 5) (mv : Move) (body : List Instr5) :
    (while5 t mv body)[body.length + 1]? = some (.act t id mv (fun _ => 0)) := by
  dsimp only [while5, shift5]
  rw [List.append_assoc,
      List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil]
  have hge : (body.map (shiftInstr5 1)).length <= body.length + 1 - 1 := by
    rw [List.length_map]; omega
  rw [List.getElem?_append_right hge]
  have hz : body.length + 1 - 1 - (body.map (shiftInstr5 1)).length = 0 := by
    rw [List.length_map]; omega
  rw [hz]; rfl

private theorem while5_embed_body (t : Fin 5) (mv : Move) (body : List Instr5)
    (i : Nat) (hi : i < body.length) :
    (while5 t mv body)[1 + i]? = some (shiftInstr5 1 (body[i]'hi)) := by
  dsimp only [while5, shift5]
  rw [List.append_assoc,
      List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil]
  have hsub : 1 + i - 1 = i := by omega
  rw [hsub, List.getElem?_append_left (by rw [List.length_map]; exact hi), List.getElem?_map,
      List.getElem?_eq_getElem hi]; rfl

private theorem stepTape_id_stay (st : MState 5 3) (t : Fin 5) :
    st.stepTape t (id (st.read t)) .stay = st := by
  dsimp only [MState.stepTape, MState.move, MState.write, MState.read, id]; congr 1
  . funext t'; by_cases ht : t' = t
    . subst ht; rw [ite_eq_left rfl]; rfl
    . rw [ite_eq_right ht]
  . funext t'; by_cases ht : t' = t
    . subst ht; rw [ite_eq_left rfl, writeTape_same]
    . rw [ite_eq_right ht]

/-- Execution lemma for `while5 t .right body` advancing `d` nonzero cells. -/
theorem runs5_whileRight {t : Fin 5} {body : List Instr5} {Smax B : Nat}
    (st st' : Nat -> MState 5 3) :
    forall (d p : Nat),
    (forall r, r < d -> (st (p + r)).InSpace Smax /\
      Not ((st (p + r)).read t = Fin.mk 0 (by omega)) /\
      Runs5 body Smax (st (p + r)) (st' (p + r)) B /\ (st' (p + r)).InSpace Smax /\
      (st' (p + r)).heads t + 1 < Smax /\
      (st' (p + r)).stepTape t ((st' (p + r)).read t) .right = st (p + r + 1)) ->
    (st (p + d)).InSpace Smax -> ((st (p + d)).read t).val = 0 ->
    Runs5 (while5 t .right body) Smax (st p) (st (p + d)) (d * (B + 2) + 1) := by
  intro d; induction d with
  | zero =>
    intro p _ hsp hz
    refine Exists.intro 1 (And.intro (by omega) ?_)
    have hs := Step5.act (while5_step0 t .right body) hsp (hsp.1 t)
    rw [ite_eq_left hz, stepTape_id_stay, <- while5_len t .right body] at hs
    exact Exec5.succ hs (Exec5.zero hsp)
  | succ d ih =>
    intro p hall hspEnd hzEnd
    have h0 := hall 0 (Nat.succ_pos d)
    simp only [Nat.add_zero] at h0
    have hne : Not (((st p).read t).val = 0) := fun hv => h0.2.1 (Fin.ext hv)
    have hs0 := Step5.act (while5_step0 t .right body) h0.1 (h0.1.1 t)
    rw [ite_eq_right hne, stepTape_id_stay] at hs0
    cases h0.2.2.1 with | intro nb hnb =>
    have hb := exec5_embed (while5_embed_body t .right body) hnb.2
    rw [Nat.add_zero, Nat.add_comm 1 body.length] at hb
    have hmv : applyMove ((st' p).heads t) .right < Smax := h0.2.2.2.2.1
    have hsBack := Step5.act (while5_stepEnd t .right body) h0.2.2.2.1 hmv
    dsimp only [id] at hsBack; rw [h0.2.2.2.2.2] at hsBack
    have hall' : forall r, r < d -> (st (p + 1 + r)).InSpace Smax /\
        Not ((st (p + 1 + r)).read t = Fin.mk 0 (by omega)) /\
        Runs5 body Smax (st (p + 1 + r)) (st' (p + 1 + r)) B /\
        (st' (p + 1 + r)).InSpace Smax /\
        (st' (p + 1 + r)).heads t + 1 < Smax /\
        (st' (p + 1 + r)).stepTape t ((st' (p + 1 + r)).read t) .right =
          st (p + 1 + r + 1) := by
      intro r hr; have hr' := hall (r + 1) (by omega)
      have heq1 : p + (r + 1) = p + 1 + r := by omega
      rw [heq1] at hr'; exact hr'
    have hadd : p + 1 + d = p + (d + 1) := by omega
    cases ih (p + 1) hall' (by rw [hadd]; exact hspEnd) (by rw [hadd]; exact hzEnd) with
    | intro nr hnr =>
    rw [hadd] at hnr
    refine Exists.intro (nb + (nr + 1) + 1) (And.intro ?_ ?_)
    . rw [Nat.add_mul, Nat.one_mul]; omega
    . exact Exec5.succ hs0 (exec5_trans hb (Exec5.succ hsBack hnr.2))

/-- Execution lemma for `while5 t .stay body` decrementing a variant from `m` to `0`. -/
theorem runs5_whileStay {t : Fin 5} {body : List Instr5} {Smax B : Nat}
    (st : Nat -> MState 5 3) :
    forall (m : Nat),
    (forall r, r < m -> (st (r + 1)).InSpace Smax /\ Not (((st (r + 1)).read t).val = 0) /\
      Runs5 body Smax (st (r + 1)) (st r) B /\ (st r).InSpace Smax) ->
    (st 0).InSpace Smax -> ((st 0).read t).val = 0 ->
    Runs5 (while5 t .stay body) Smax (st m) (st 0) (m * (B + 2) + 1) := by
  intro m; induction m with
  | zero =>
    intro _ hsp hz
    refine Exists.intro 1 (And.intro (by omega) ?_)
    have hs := Step5.act (while5_step0 t .stay body) hsp (hsp.1 t)
    rw [ite_eq_left hz, stepTape_id_stay, <- while5_len t .stay body] at hs
    exact Exec5.succ hs (Exec5.zero hsp)
  | succ m ih =>
    intro hall hsp0 hz0
    have hm := hall m (Nat.lt_succ_self m)
    have hs0 := Step5.act (while5_step0 t .stay body) hm.1 (hm.1.1 t)
    rw [ite_eq_right hm.2.1, stepTape_id_stay] at hs0
    cases hm.2.2.1 with | intro nb hnb =>
    have hb := exec5_embed (while5_embed_body t .stay body) hnb.2
    rw [Nat.add_zero, Nat.add_comm 1 body.length] at hb
    have hsBack := Step5.act (while5_stepEnd t .stay body) hm.2.2.2 (hm.2.2.2.1 t)
    rw [stepTape_id_stay] at hsBack
    cases ih (fun r hr => hall r (by omega)) hsp0 hz0 with | intro nr hnr =>
    refine Exists.intro (nb + (nr + 1) + 1) (And.intro ?_ ?_)
    . rw [Nat.add_mul, Nat.one_mul]; omega
    . exact Exec5.succ hs0 (exec5_trans hb (Exec5.succ hsBack hnr.2))

/-- Conditional branch executing `pZ` when tape `t` reads symbol value `v`, otherwise `pP`. -/
def ifSymEq5 (t : Fin 5) (v : Nat) (pZ pP : List Instr5) : List Instr5 :=
  [.act t id .stay (fun s => if s.val = v then 1 else 2 + pZ.length)] ++
  shift5 1 pZ ++
  [.act t id .stay (fun _ => 2 + pZ.length + pP.length)] ++
  shift5 (2 + pZ.length) pP

/-- Execution lemma for `ifSymEq5`. -/
theorem runs5_ifSymEq5 {t : Fin 5} {v : Nat} {pZ pP : List Instr5} {Smax TZ TP : Nat}
    {st stZ stP : MState 5 3} (hsp : st.InSpace Smax)
    (hZ : ((st.read t).val = v) -> Runs5 pZ Smax st stZ TZ /\ stZ.InSpace Smax)
    (hP : Not ((st.read t).val = v) -> Runs5 pP Smax st stP TP) :
    Runs5 (ifSymEq5 t v pZ pP) Smax st (if (st.read t).val = v then stZ else stP)
      (max TZ TP + 2) := by
  have hlen : (ifSymEq5 t v pZ pP).length = 2 + pZ.length + pP.length := by
    dsimp only [ifSymEq5, shift5]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]; omega
  by_cases hz : (st.read t).val = v
  . rw [ite_eq_left hz]
    have hs0 := Step5.act (code := ifSymEq5 t v pZ pP) (pc := 0) (t := t) (fn := id) (mv := .stay)
      (next := fun s => if s.val = v then 1 else 2 + pZ.length) (st := st) rfl hsp (hsp.1 t)
    rw [ite_eq_left hz, stepTape_id_stay] at hs0
    cases (hZ hz).1 with | intro nZ hnZ =>
    have hb := exec5_embed (code := ifSymEq5 t v pZ pP) (P := pZ) (off := 1) (fun i hi => by
      dsimp only [ifSymEq5, shift5]
      rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil]
      have hsub : 1 + i - 1 = i := by omega
      rw [hsub, List.getElem?_append_left (by rw [List.length_map]; exact hi), List.getElem?_map,
          List.getElem?_eq_getElem hi]; rfl) hnZ.2
    rw [Nat.add_zero] at hb
    have hpcEnd : (ifSymEq5 t v pZ pP)[1 + pZ.length]? =
        some (.act t id .stay (fun _ => 2 + pZ.length + pP.length)) := by
      dsimp only [ifSymEq5, shift5]
      rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil]
      have hsub : 1 + pZ.length - 1 = pZ.length := by omega
      rw [hsub, List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_refl _)]
      rw [List.length_map, Nat.sub_self]; rfl
    have hsJ := Step5.act hpcEnd (hZ hz).2 ((hZ hz).2.1 t)
    rw [stepTape_id_stay, <- hlen] at hsJ
    refine Exists.intro (nZ + 1 + 1) (And.intro (by have := Nat.le_max_left TZ TP; omega) ?_)
    exact Exec5.succ hs0 (exec5_trans hb (Exec5.succ hsJ (Exec5.zero (hZ hz).2)))
  . rw [ite_eq_right hz]
    have hs0 := Step5.act (code := ifSymEq5 t v pZ pP) (pc := 0) (t := t) (fn := id) (mv := .stay)
      (next := fun s => if s.val = v then 1 else 2 + pZ.length) (st := st) rfl hsp (hsp.1 t)
    rw [ite_eq_right hz, stepTape_id_stay] at hs0
    cases hP hz with | intro nP hnP =>
    have hb := exec5_embed (code := ifSymEq5 t v pZ pP) (P := pP) (off := 2 + pZ.length)
      (fun i hi => by
        dsimp only [ifSymEq5, shift5]
        have hl3 : ([Instr5.act t id .stay (fun s => if s.val = v then 1 else 2 + pZ.length)] ++
            pZ.map (shiftInstr5 1) ++
            [Instr5.act t id .stay (fun _ => 2 + pZ.length + pP.length)]).length =
              2 + pZ.length := by
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]; omega
        rw [List.getElem?_append_right (by omega)]
        have hsub : 2 + pZ.length + i - (2 + pZ.length) = i := by omega
        rw [hl3, hsub, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl) hnP.2
    rw [Nat.add_zero, <- hlen] at hb
    exact Exists.intro (nP + 1)
      (And.intro (by have := Nat.le_max_right TZ TP; omega) (Exec5.succ hs0 hb))

/-- Concatenates `n` copies of bit pattern `pat`. -/
def repBits : Nat -> List Bool -> List Bool
  | 0, _ => []
  | n + 1, pat => pat ++ repBits n pat

/-- Length of `repBits n pat` equals `n * pat.length`. -/
theorem repBits_len (n : Nat) (pat : List Bool) : (repBits n pat).length = n * pat.length := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    dsimp only [repBits]; rw [List.length_append, ih, Nat.succ_mul]; omega

/-- Additivity of `repBits` in its repetition count. -/
theorem repBits_add (a b : Nat) (pat : List Bool) :
    repBits (a + b) pat = repBits a pat ++ repBits b pat := by
  induction a with
  | zero => simp only [Nat.zero_add, repBits, List.nil_append]
  | succ a ih =>
    have h1 : a + 1 + b = a + b + 1 := by omega
    rw [h1]; dsimp only [repBits]; rw [ih, List.append_assoc]

/-- Multiplicativity of `repBits`. -/
theorem repBits_mul (a b : Nat) (pat : List Bool) :
    repBits (a * b) pat = repBits a (repBits b pat) := by
  induction a with
  | zero => rw [Nat.zero_mul]; rfl
  | succ a ih =>
    rw [Nat.succ_mul, Nat.add_comm, repBits_add, ih]; rfl

/-- Updates both head and tape contents on tape `t` of a 5-tape state. -/
def setTapeHead5 (st : MState 5 3) (t : Fin 5) (h : Nat) (tp : Nat -> Fin 3) : MState 5 3 where
  heads t' := if t' = t then h else st.heads t'
  tapes t' := if t' = t then tp else st.tapes t'

/-- Replacing tape `t` with its own head and contents leaves a state unchanged. -/
theorem setTapeHead5_self_id (st : MState 5 3) (t : Fin 5) :
    setTapeHead5 st t (st.heads t) (st.tapes t) = st := by
  cases st; dsimp only [setTapeHead5]; congr 1
  . funext t'; by_cases ht : t' = t; subst ht; exact ite_eq_left rfl; exact ite_eq_right ht
  . funext t'; by_cases ht : t' = t; subst ht; exact ite_eq_left rfl; exact ite_eq_right ht

/-- Consecutive `setTapeHead5` updates on the same tape overwrite the first. -/
theorem setTapeHead5_overwrite (st : MState 5 3) (t : Fin 5) (h1 h2 : Nat)
    (tp1 tp2 : Nat -> Fin 3) :
    setTapeHead5 (setTapeHead5 st t h1 tp1) t h2 tp2 = setTapeHead5 st t h2 tp2 := by
  dsimp only [setTapeHead5]; congr 1
  . funext t'; by_cases ht : t' = t; subst ht; simp only [ite_true]; simp only [ht, ite_false]
  . funext t'; by_cases ht : t' = t; subst ht; simp only [ite_true]; simp only [ht, ite_false]

/-- `setTapeHead5` updates on distinct tapes commute. -/
theorem setTapeHead5_comm (st : MState 5 3) {t1 t2 : Fin 5} (hne : Not (t1 = t2))
    (h1 h2 : Nat) (tp1 tp2 : Nat -> Fin 3) :
    setTapeHead5 (setTapeHead5 st t1 h1 tp1) t2 h2 tp2 =
      setTapeHead5 (setTapeHead5 st t2 h2 tp2) t1 h1 tp1 := by
  dsimp only [setTapeHead5]; congr 1
  . funext t'; by_cases h1' : t' = t1
    . subst h1'; rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl]
    . by_cases h2' : t' = t2
      . subst h2'; rw [ite_eq_left rfl, ite_eq_right h1', ite_eq_left rfl]
      . rw [ite_eq_right h2', ite_eq_right h1', ite_eq_right h1', ite_eq_right h2']
  . funext t'; by_cases h1' : t' = t1
    . subst h1'; rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl]
    . by_cases h2' : t' = t2
      . subst h2'; rw [ite_eq_left rfl, ite_eq_right h1', ite_eq_left rfl]
      . rw [ite_eq_right h2', ite_eq_right h1', ite_eq_right h1', ite_eq_right h2']

/-- Stepping tape `t` after `setTapeHead5` simplifies directly to an updated `setTapeHead5`. -/
theorem setTapeHead5_stepTape (st : MState 5 3) (t : Fin 5) (h : Nat) (tp : Nat -> Fin 3)
    (v : Fin 3) (mv : Move) :
    (setTapeHead5 st t h tp).stepTape t v mv =
      setTapeHead5 st t (applyMove h mv) (writeTape tp h v) := by
  dsimp only [MState.stepTape, MState.move, MState.write, setTapeHead5]; congr 1
  . funext t'; by_cases ht : t' = t; subst ht; simp only [ite_true]; simp only [ht, ite_false]
  . funext t'; by_cases ht : t' = t; subst ht; simp only [ite_true]; simp only [ht, ite_false]

/-- Space-bound preservation for `setTapeHead5`. -/
theorem setTapeHead5_inSpace {Smax h : Nat} {st : MState 5 3} {t : Fin 5} {tp : Nat -> Fin 3}
    (hsp : st.InSpace Smax) (hh : h < Smax) (htp : forall i, Smax <= i -> (tp i).val = 0) :
    (setTapeHead5 st t h tp).InSpace Smax := by
  refine And.intro (fun t' => ?_) (fun t' i hi => ?_)
  . dsimp only [setTapeHead5]; by_cases ht : t' = t
    . rw [ite_eq_left ht]; exact hh
    . rw [ite_eq_right ht]; exact hsp.1 t'
  . dsimp only [setTapeHead5]; by_cases ht : t' = t
    . rw [ite_eq_left ht]; exact htp i hi
    . rw [ite_eq_right ht]; exact hsp.2 t' i hi

/-- Generalized single-bit output emission lemma for `emitBit5`. -/
theorem runs5_emitBit5_gen {Smax : Nat} {st : MState 5 3} {out : List Bool} (b : Bool)
    (hsp : st.InSpace Smax) (hh : st.heads tOut5 = out.length)
    (htp : st.tapes tOut5 = initTape 3 (Nat.le_refl 3) out) (hout : out.length + 1 < Smax) :
    Runs5 (emitBit5 b) Smax st
      (setTapeHead5 st tOut5 (out ++ [b]).length (initTape 3 (Nat.le_refl 3) (out ++ [b]))) 1 := by
  have hmv : applyMove (st.heads tOut5) .right < Smax := by rw [hh]; exact hout
  have h := runs5_actOne (t := tOut5) (fn := fun _ => boolSym (Nat.le_refl 3) b)
    (mv := .right) hsp hmv
  have hst : st.stepTape tOut5 (boolSym (Nat.le_refl 3) b) .right =
      setTapeHead5 st tOut5 (out ++ [b]).length (initTape 3 (Nat.le_refl 3) (out ++ [b])) := by
    conv => lhs; rw [<- setTapeHead5_self_id st tOut5, hh, htp]
    rw [setTapeHead5_stepTape, writeTape_initTape_append]
    simp only [applyMove, List.length_append, List.length_cons, List.length_nil]
  dsimp only [emitBit5]; rw [<- hst]; exact h

/-- Generalized multi-bit output emission lemma for `emitBits5`. -/
theorem runs5_emitBits5_gen {Smax : Nat} (bs : List Bool) :
    forall (st : MState 5 3) (out : List Bool),
    st.InSpace Smax -> st.heads tOut5 = out.length ->
    st.tapes tOut5 = initTape 3 (Nat.le_refl 3) out -> out.length + bs.length < Smax ->
    Runs5 (emitBits5 bs) Smax st
      (setTapeHead5 st tOut5 (out ++ bs).length (initTape 3 (Nat.le_refl 3) (out ++ bs)))
      bs.length := by
  induction bs with
  | nil =>
    intro st out hsp hh htp _
    dsimp only [emitBits5]
    have heq : setTapeHead5 st tOut5 (out ++ []).length
        (initTape 3 (Nat.le_refl 3) (out ++ [])) = st := by
      rw [List.append_nil, <- hh, <- htp, setTapeHead5_self_id]
    rw [heq]; exact runs5_nil hsp
  | cons b tl ih =>
    intro st out hsp hh htp hlen
    have h1 := runs5_emitBit5_gen b hsp hh htp (by simp only [List.length_cons] at hlen; omega)
    let st1 := setTapeHead5 st tOut5 (out ++ [b]).length (initTape 3 (Nat.le_refl 3) (out ++ [b]))
    have hsp1 : st1.InSpace Smax := setTapeHead5_inSpace hsp
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen |-; omega)
      (fun i hi => initTape_of_ge (Nat.le_refl 3) (out ++ [b]) i
        (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen |-; omega))
    have h2 := ih st1 (out ++ [b]) hsp1 (by dsimp only [st1, setTapeHead5]; rw [ite_eq_left rfl])
      (by dsimp only [st1, setTapeHead5]; rw [ite_eq_left rfl])
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen |-; omega)
    have hseq := runs5_seq h1 h2
    have hcat : (out ++ [b]) ++ tl = out ++ (b :: tl) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hov : setTapeHead5 st1 tOut5 ((out ++ [b]) ++ tl).length
          (initTape 3 (Nat.le_refl 3) ((out ++ [b]) ++ tl)) =
        setTapeHead5 st tOut5 (out ++ (b :: tl)).length
          (initTape 3 (Nat.le_refl 3) (out ++ (b :: tl))) := by
      dsimp only [st1]; rw [setTapeHead5_overwrite, hcat]
    rw [hov] at hseq
    exact runs5_mono (by simp only [List.length_cons]; omega) hseq


end PNP.DaviaudPT25
