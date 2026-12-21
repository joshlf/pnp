/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EngelfrietH07TreeAndLogicCore
import PNP.EngelfrietH07StratificationCore

/-!
# From Nested-Pebble Automata to Transitive-Closure Logic (Engelfriet-Hoogeboom 2007, Lemma 5.2)

This module completes Section 5 (Lemma 5.2 and Theorem 5.5) of:
- Joost Engelfriet and Hendrik Jan Hoogeboom, *"Automata with Nested Pebbles Capture First-Order
  Logic with Transitive Closure"*, *Logical Methods in Computer Science* (LMCS), Vol. 3(2:3),
  pp. 1-27 (2007), `doi:10.2168/LMCS-3(2:3)2007`.

## Main Components

1. **Canonical Stack Invariants and Level-Bounded Runs (`canonStack`, `ReachGe`):**
   - Bottom-up canonical pebble stacks `canonStack` with `snocEnv` correspondence and suffix
     preservation along `ReachGe S t d` runs.
   - First-return decomposition `reachGe_split_first_return` isolating nested sub-computations
     between `drop` and `retrieve`.
2. **Bottom-Up Stratified Matrix Elimination (`levelStepMatrix`, `evalFormula_levelClosure`):**
   - Local NNF first-order instruction formulas `internalInstrFormula` and macro-step
     substitution `substDropVar` (`x_d := u[i]`).
   - Inductive correctness `evalFormula_levelClosure`, positive/local/NNF preservation
     `levelStepMatrix_pos_local`, and determinism/`IsDTC` preservation
     `levelStepMatrix_det_and_dtc` via `Lemma 5.1`.
3. **Lemma 5.2 & Theorem 5.5 Inclusions (`pp. 13-14`):**
   - `lemma5_2_dpwkA_subseteq_foPosDTC` (`DPW_k A <= FO+posDTC^k`) and
     `lemma5_2_dpwkA_subseteq_foDTC` (`DPW_k A <= FO+DTC^k`).
   - `lemma5_2_npwkA_subseteq_foPosTC` (`NPW_k A <= FO+posTC^k`) and
     `lemma5_2_npwkA_subseteq_foTC` (`NPW_k A <= FO+TC^k`).
4. **Guarded Deterministic Root-Accept Normalizer (`normalizeDet`):**
   - Determinism-preserving normalizer `PreStratifiedNPWA -> StratifiedNPWA` discharging assumption
     (1) (`acc_noOutgoing`) via deterministic `chno`/`lab` guards and a shared root-check chain
     to `q_acc_final`, plus positive witness `guardedNormalizeDet_fixes_CE` on `c(a, a)`.
-/

set_option autoImplicit false

open PNP.EngelfrietH07TreeAndLogicCore
open PNP.EngelfrietH07StratificationCore

namespace PNP.EngelfrietH07PebbleToLogicCore

/-! ## Section 1: Canonical Stack Invariants and Level-Bounded Runs -/

/-- Canonical bottom-up pebble stack storing `env 0` at bottom and `env (d - 1)` at top. -/
def canonStack {A : RankedAlphabet} {t : RankedTree A} {P : Nat} :
    forall {d : Nat}, d <= P -> (Fin d -> Node t) -> PebStack t P
  | 0, _, _ => []
  | d + 1, hd, env =>
    Prod.mk (Fin.mk d hd) (env (Fin.mk d (Nat.lt_succ_self d))) ::
      canonStack (Nat.le_of_succ_le hd) (fun i => env (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)))

/-- Pushing onto `canonStack` corresponds to extending `env` with `snocEnv`. -/
theorem canonStack_snoc {A : RankedAlphabet} {t : RankedTree A} {P d : Nat}
    (hd1 : d + 1 <= P) (env : Fin d -> Node t) (w : Node t) :
    canonStack hd1 (snocEnv env w) =
      Prod.mk (Fin.mk d hd1) w :: canonStack (Nat.le_of_succ_le hd1) env := by
  dsimp only [canonStack]
  have htop : snocEnv env w (Fin.mk d (Nat.lt_succ_self d)) = w := by unfold snocEnv; simp
  have hpre : (fun i : Fin d => snocEnv env w (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))) = env := by
    funext i; unfold snocEnv; simp [i.isLt]
  rw [htop, hpre]

/-- Exact membership characterization for `canonStack`. -/
theorem mem_canonStack_iff {A : RankedAlphabet} {t : RankedTree A} {P : Nat} :
    forall {d : Nat} (hd : d <= P) (env : Fin d -> Node t) (x : Fin P) (w : Node t),
      Membership.mem (canonStack hd env) (Prod.mk x w) <->
        Exists fun hx : x.val < d => w = env (Fin.mk x.val hx)
  | 0, _, _, _, _ => by
    simp only [canonStack, List.not_mem_nil, false_iff]
    intro h; cases h with | intro hx _ => exact Nat.not_lt_zero _ hx
  | d + 1, hd, env, x, w => by
    simp only [canonStack, List.mem_cons, Prod.mk.injEq]
    rw [mem_canonStack_iff (Nat.le_of_succ_le hd)]
    constructor
    . intro h
      cases h with
      | inl he =>
        have hxd : x.val = d := congrArg Fin.val he.1
        have hw : w = env (Fin.mk d (Nat.lt_succ_self d)) := he.2
        exact Exists.intro (by omega : x.val < d + 1)
          (hw.trans (congrArg env (Fin.ext (by dsimp only; exact hxd.symm))))
      | inr hr =>
        cases hr with | intro hx hw => exact Exists.intro (Nat.lt_succ_of_lt hx) hw
    . intro h
      cases h with | intro hx hw =>
        by_cases hlt : x.val < d
        . exact Or.inr (Exists.intro hlt hw)
        . have hxd : x.val = d := by omega
          refine Or.inl (And.intro (Fin.ext hxd) ?_)
          rw [hw]; congr 1; apply Fin.ext; dsimp only; exact hxd

/-- Pebble slots `>= d` do not occur in `canonStack` of depth `d`. -/
theorem not_mem_fst_canonStack {A : RankedAlphabet} {t : RankedTree A} {P d : Nat}
    (hd : d <= P) (env : Fin d -> Node t) {x : Fin P} (hge : d <= x.val) :
    Not (Membership.mem ((canonStack hd env).map Prod.fst) x) := fun hm => by
  cases List.mem_map.mp hm with | intro pw hpw =>
    cases pw with | mk p w =>
      dsimp only at hpw
      have hp : p = x := hpw.2
      subst hp
      cases (mem_canonStack_iff hd env p w).mp hpw.1 with | intro hx _ => omega

/-- `n`-step run in a `PreStratifiedNPWA` staying at stack depth `>= d`. -/
inductive ReachGe {A : RankedAlphabet} {k : Nat} (S : PreStratifiedNPWA A k) (t : RankedTree A)
    (d : Nat) : Nat -> Config S.M t -> Config S.M t -> Prop where
  -- Zero steps at depth `>= d`.
  | zero (c : Config S.M t) (hc : d <= S.depth c.state) : ReachGe S t d 0 c c
  -- One step from depth `>= d` followed by `n` steps at depth `>= d`.
  | succ {n : Nat} {c1 c2 c3 : Config S.M t}
      (h1 : d <= S.depth c1.state) (hst : Step S.M t c1 c2) (hr : ReachGe S t d n c2 c3) :
      ReachGe S t d (n + 1) c1 c3

/-- Concatenation of `ReachGe` runs. -/
theorem reachGe_trans {A : RankedAlphabet} {k : Nat} {S : PreStratifiedNPWA A k} {t : RankedTree A}
    {d n1 n2 : Nat} {c1 c2 c3 : Config S.M t}
    (h1 : ReachGe S t d n1 c1 c2) (h2 : ReachGe S t d n2 c2 c3) :
    ReachGe S t d (n1 + n2) c1 c3 := by
  induction h1 with
  | zero _ _ => rw [Nat.zero_add]; exact h2
  | succ hd hst _ ih => rw [Nat.succ_add]; exact ReachGe.succ hd hst (ih h2)

/-- Monotonicity of `ReachGe` when lowering the minimum depth floor. -/
theorem reachGe_mono {A : RankedAlphabet} {k : Nat} {S : PreStratifiedNPWA A k} {t : RankedTree A}
    {d1 d2 n : Nat} (hle : d1 <= d2) {c1 c2 : Config S.M t}
    (h : ReachGe S t d2 n c1 c2) : ReachGe S t d1 n c1 c2 := by
  induction h with
  | zero c hc => exact ReachGe.zero c (Nat.le_trans hle hc)
  | succ hd hst _ ih => exact ReachGe.succ (Nat.le_trans hle hd) hst ih

/-- At depth floor `0`, `ReachGe` coincides with `ReachN`. -/
theorem reachGe_zero_iff_reachN {A : RankedAlphabet} {k : Nat} {S : PreStratifiedNPWA A k}
    {t : RankedTree A} {n : Nat} {c1 c2 : Config S.M t} :
    ReachGe S t 0 n c1 c2 <-> ReachN S.M t n c1 c2 := by
  constructor
  . intro h; induction h with
    | zero c _ => exact ReachN.zero c
    | succ _ hst _ ih => exact ReachN.succ hst ih
  . intro h; induction h with
    | zero c => exact ReachGe.zero c (Nat.zero_le _)
    | succ hst _ ih => exact ReachGe.succ (Nat.zero_le _) hst ih

/-- Depth-`0` end-state helper: `ReachGe S t d n c1 c2` ensures `d <= S.depth c2.state`. -/
theorem reachGe_end_depth {A : RankedAlphabet} {k : Nat} {S : PreStratifiedNPWA A k}
    {t : RankedTree A} {d n : Nat} {c1 c2 : Config S.M t}
    (h : ReachGe S t d n c1 c2) : d <= S.depth c2.state := by
  induction h with
  | zero _ hc => exact hc
  | succ _ _ _ ih => exact ih

/-- Stack suffix preservation along any `ReachGe S t d` run: the bottom stack `base` at depth `d`
is never popped, and the top prefix length equals `S.depth c.state - d`. -/
theorem reachGe_stack_suffix {A : RankedAlphabet} {k : Nat} {S : PreStratifiedNPWA A k}
    {t : RankedTree A} {d n : Nat} {c1 c2 : Config S.M t}
    (h : ReachGe S t d n c1 c2) (base : PebStack t S.M.numPebbles) :
    forall extra1 : PebStack t S.M.numPebbles,
      c1.stack = extra1 ++ base -> extra1.length + d = S.depth c1.state ->
      Exists fun extra2 : PebStack t S.M.numPebbles =>
        c2.stack = extra2 ++ base /\ extra2.length + d = S.depth c2.state := by
  induction h with
  | zero _ _ => intro extra1 h1 hlen; exact Exists.intro extra1 (And.intro h1 hlen)
  | @succ n' ca cb cc _ hst hrest ih =>
    intro extra1 h1 hlen
    cases hst with | intro ins hins =>
      have hstSpec := S.instr_strat ins hins.1
      have hsrc : ca.state = ins.src := hins.2.1
      have hdst : cb.state = ins.dst := hins.2.2.1
      have hsb := hins.2.2.2
      cases hl : ins.lbl with
      | op o =>
        rw [hl] at hstSpec hsb
        cases o with
        | up i =>
          dsimp only at hstSpec hsb
          exact ih extra1 (hsb.2.2.trans h1) (by rw [hdst, hstSpec, <- hsrc, hlen])
        | down i j =>
          dsimp only at hstSpec hsb
          exact ih extra1 (hsb.2.2.trans h1) (by rw [hdst, hstSpec, <- hsrc, hlen])
        | drop i x =>
          dsimp only at hstSpec hsb
          exact ih (Prod.mk x (ca.heads i) :: extra1) (by rw [hsb.2.2, h1]; rfl)
            (by rw [hdst, hstSpec.2.2.1, <- hsrc, <- hlen]; simp only [List.length_cons]; omega)
        | retrieve x =>
          dsimp only at hstSpec hsb
          cases extra1 with
          | nil =>
            have hcbGe : d <= S.depth cb.state := by
              cases hrest with | zero _ hc => exact hc | succ hc _ _ => exact hc
            rw [hsrc, hstSpec.1] at hlen; rw [hdst] at hcbGe; simp at hlen; omega
          | cons hdE tlE =>
            cases hsb.2 with | intro w hw =>
              rw [h1] at hw
              have hcbSt : cb.stack = tlE ++ base := (List.cons.inj hw).2.symm
              exact ih tlE hcbSt
                (by rw [hsrc, hstSpec.1] at hlen; rw [hdst]; simp only [List.length_cons] at hlen; omega)
      | posTest _ =>
        rw [hl] at hstSpec hsb; dsimp only at hstSpec hsb
        exact ih extra1 (hsb.2.2.trans h1) (by rw [hdst, hstSpec, <- hsrc, hlen])
      | negTest _ =>
        rw [hl] at hstSpec hsb; dsimp only at hstSpec hsb
        exact ih extra1 (hsb.2.2.trans h1) (by rw [hdst, hstSpec, <- hsrc, hlen])

/-- Any `ReachGe S t d` run starting and ending at depth `d` preserves the pebble stack identically. -/
theorem reachGe_stack_eq {A : RankedAlphabet} {k : Nat} {S : PreStratifiedNPWA A k}
    {t : RankedTree A} {d n : Nat} {c1 c2 : Config S.M t}
    (h : ReachGe S t d n c1 c2) (h1 : S.depth c1.state = d) (h2 : S.depth c2.state = d) :
    c2.stack = c1.stack := by
  cases reachGe_stack_suffix h c1.stack [] rfl (by simp [h1]) with
  | intro extra2 he2 =>
    have hnil : extra2 = [] := List.eq_nil_of_length_eq_zero (by have := he2.2; rw [h2] at this; omega)
    rw [he2.1, hnil]; rfl

/-- First-return decomposition: any `ReachGe S t d` run from depth `>= d + 1` to depth `d` splits
uniquely at its first `retrieve` step back down to depth `d`. -/
theorem reachGe_split_first_return {A : RankedAlphabet} {k : Nat} {S : PreStratifiedNPWA A k}
    {t : RankedTree A} {d n : Nat} {c1 c2 : Config S.M t}
    (h : ReachGe S t d n c1 c2) (h1 : d + 1 <= S.depth c1.state) (h2 : S.depth c2.state = d) :
    Exists fun n1 : Nat => Exists fun n2 : Nat => Exists fun cMid1 : Config S.M t =>
      Exists fun cMid2 : Config S.M t => Exists fun insR : PebInstr A k S.M.numStates S.M.numPebbles =>
        n1 + 1 + n2 = n /\
        ReachGe S t (d + 1) n1 c1 cMid1 /\
        S.depth cMid1.state = d + 1 /\
        Membership.mem S.M.instrs insR /\
        StepInstr S.M t insR cMid1 cMid2 /\
        (Exists fun x : Fin S.M.numPebbles => insR.lbl = .op (.retrieve x) /\ x.val = d) /\
        S.depth cMid2.state = d /\
        ReachGe S t d n2 cMid2 c2 := by
  induction h with
  | zero _ _ => omega
  | @succ n' ca cb cc _ hst hrest ih =>
    by_cases hcb : d + 1 <= S.depth cb.state
    . cases ih hcb h2 with
      | intro n1 h1' => cases h1' with | intro n2 h1' => cases h1' with | intro cM1 h1' =>
        cases h1' with | intro cM2 h1' => cases h1' with | intro insR h1' =>
          exact Exists.intro (n1 + 1) (Exists.intro n2 (Exists.intro cM1 (Exists.intro cM2
            (Exists.intro insR (And.intro (by omega) (And.intro (ReachGe.succ h1 hst h1'.2.1) h1'.2.2))))))
    . have hcbGe : d <= S.depth cb.state := by
        cases hrest with | zero _ hc => exact hc | succ hc _ _ => exact hc
      have hcbEq : S.depth cb.state = d := by omega
      cases hst with | intro ins hins =>
        have hstSpec := S.instr_strat ins hins.1
        have hsrc : ca.state = ins.src := hins.2.1
        have hdst : cb.state = ins.dst := hins.2.2.1
        cases hl : ins.lbl with
        | op o =>
          rw [hl] at hstSpec
          cases o with
          | up _ => rw [<- hsrc, <- hdst, hcbEq] at hstSpec; omega
          | down _ _ => rw [<- hsrc, <- hdst, hcbEq] at hstSpec; omega
          | drop _ _ => rw [<- hsrc, <- hdst, hcbEq] at hstSpec; omega
          | retrieve x =>
            have hcaEq : S.depth ca.state = d + 1 := by rw [hsrc, hstSpec.1, <- hdst, hcbEq]
            have hxEq : x.val = d := by rw [hstSpec.2, <- hdst, hcbEq]
            exact Exists.intro 0 (Exists.intro n' (Exists.intro ca (Exists.intro cb (Exists.intro ins
              (And.intro (by omega) (And.intro (ReachGe.zero ca (by omega)) (And.intro hcaEq
                (And.intro hins.1 (And.intro hins.2 (And.intro (Exists.intro x (And.intro hl hxEq))
                  (And.intro hcbEq hrest)))))))))))
        | posTest _ => rw [hl] at hstSpec; rw [<- hsrc, <- hdst, hcbEq] at hstSpec; omega
        | negTest _ => rw [hl] at hstSpec; rw [<- hsrc, <- hdst, hcbEq] at hstSpec; omega

/-- Formula asserting all heads `h != i` keep the same node (`u[h] = v[h]`). -/
def eqOtherHeads (A : RankedAlphabet) (k d : Nat) (i : Fin k) : Formula A k (d + 2 * k) :=
  conjList (((List.finRange k).filter fun h => decide (Not (h = i))).map fun h =>
    .eq (Fin.mk (d + h.val) (by have := h.isLt; omega))
        (Fin.mk (d + k + h.val) (by have := h.isLt; omega)))

/-- Formula asserting all `k` heads remain fixed (`u[h] = v[h]`). -/
def eqAllHeads (A : RankedAlphabet) (k d : Nat) : Formula A k (d + 2 * k) :=
  conjList ((List.finRange k).map fun h =>
    .eq (Fin.mk (d + h.val) (by have := h.isLt; omega))
        (Fin.mk (d + k + h.val) (by have := h.isLt; omega)))

/-- Exact evaluation of `append2k` at head variable `d + i.val`. -/
theorem append2k_uVar {alpha : Type} {d k : Nat} (env : Fin d -> alpha) (u v : Fin k -> alpha)
    (i : Fin k) :
    append2k env u v (Fin.mk (d + i.val) (by have := i.isLt; omega)) = u i := by
  unfold append2k
  have h1 : Not (d + i.val < d) := by omega
  have h2 : d + i.val < d + k := by have := i.isLt; omega
  simp only [h1, h2, dite_false, dite_true]
  congr 1; apply Fin.ext; dsimp only; omega

/-- Exact evaluation of `append2k` at target head variable `d + k + i.val`. -/
theorem append2k_vVar {alpha : Type} {d k : Nat} (env : Fin d -> alpha) (u v : Fin k -> alpha)
    (i : Fin k) :
    append2k env u v (Fin.mk (d + k + i.val) (by have := i.isLt; omega)) = v i := by
  unfold append2k
  have h1 : Not (d + k + i.val < d) := by omega
  have h2 : Not (d + k + i.val < d + k) := by omega
  simp only [h1, h2, dite_false]
  congr 1; apply Fin.ext; dsimp only; omega

/-- Exact semantics of `eqOtherHeads`. -/
theorem evalFormula_eqOtherHeads {A : RankedAlphabet} (t : RankedTree A) {k d : Nat}
    (env : Fin d -> Node t) (u v : Fin k -> Node t) (i : Fin k) :
    evalFormula t (eqOtherHeads A k d i) (append2k env u v) <->
      forall h : Fin k, Not (h = i) -> v h = u h := by
  unfold eqOtherHeads
  rw [evalFormula_conjList]
  constructor
  . intro hall h hne
    have hf := hall (.eq (Fin.mk (d + h.val) (by have := h.isLt; omega))
      (Fin.mk (d + k + h.val) (by have := h.isLt; omega)))
      (List.mem_map.mpr (Exists.intro h (And.intro
        (List.mem_filter.mpr (And.intro (List.mem_finRange h) (decide_eq_true hne))) rfl)))
    simp only [evalFormula, append2k_uVar, append2k_vVar] at hf
    exact hf.symm
  . intro hall f hf
    cases List.mem_map.mp hf with | intro h hh =>
      rw [<- hh.2]
      have hne : Not (h = i) := of_decide_eq_true (List.mem_filter.mp hh.1).2
      simp only [evalFormula, append2k_uVar, append2k_vVar]
      exact (hall h hne).symm

/-- Exact semantics of `eqAllHeads`. -/
theorem evalFormula_eqAllHeads {A : RankedAlphabet} (t : RankedTree A) {k d : Nat}
    (env : Fin d -> Node t) (u v : Fin k -> Node t) :
    evalFormula t (eqAllHeads A k d) (append2k env u v) <-> v = u := by
  unfold eqAllHeads
  rw [evalFormula_conjList]
  constructor
  . intro hall; funext h
    have hf := hall (.eq (Fin.mk (d + h.val) (by have := h.isLt; omega))
      (Fin.mk (d + k + h.val) (by have := h.isLt; omega)))
      (List.mem_map.mpr (Exists.intro h (And.intro (List.mem_finRange h) rfl)))
    simp only [evalFormula, append2k_uVar, append2k_vVar] at hf
    exact hf.symm
  . intro heq f hf
    cases List.mem_map.mp hf with | intro h hh =>
      rw [<- hh.2]
      simp only [evalFormula, append2k_uVar, append2k_vVar, heq]

/-- First-order translation of a single internal instruction at stack depth `d` (Lemma 5.2, p. 13). -/
def internalInstrFormula (A : RankedAlphabet) {k P d : Nat} (lbl : PebLabel A k P) :
    Formula A k (d + 2 * k) :=
  match lbl with
  | .op (.up i) =>
    .conj (disjList ((List.finRange A.maxRank).map fun j =>
      .edg j (Fin.mk (d + k + i.val) (by have := i.isLt; omega))
             (Fin.mk (d + i.val) (by have := i.isLt; omega))))
      (eqOtherHeads A k d i)
  | .op (.down i j) =>
    .conj (.edg j (Fin.mk (d + i.val) (by have := i.isLt; omega))
                  (Fin.mk (d + k + i.val) (by have := i.isLt; omega)))
      (eqOtherHeads A k d i)
  | .op (.drop _ _) => .ff
  | .op (.retrieve _) => .ff
  | .posTest (.lab i sigma) =>
    .conj (.lab sigma (Fin.mk (d + i.val) (by have := i.isLt; omega))) (eqAllHeads A k d)
  | .negTest (.lab i sigma) =>
    .conj (.neg (.lab sigma (Fin.mk (d + i.val) (by have := i.isLt; omega)))) (eqAllHeads A k d)
  | .posTest (.peb i x) =>
    if hx : x.val < d then
      .conj (.eq (Fin.mk (d + i.val) (by have := i.isLt; omega)) (Fin.mk x.val (by omega)))
        (eqAllHeads A k d)
    else .ff
  | .negTest (.peb i x) =>
    if hx : x.val < d then
      .conj (.neg (.eq (Fin.mk (d + i.val) (by have := i.isLt; omega)) (Fin.mk x.val (by omega))))
        (eqAllHeads A k d)
    else eqAllHeads A k d
  | .posTest (.chno i j) =>
    .conj (.ex (.edg j (Fin.mk (d + 2 * k) (Nat.lt_succ_self _))
                       (Fin.mk (d + i.val) (by have := i.isLt; omega))))
      (eqAllHeads A k d)
  | .negTest (.chno i j) =>
    .conj (.all (.neg (.edg j (Fin.mk (d + 2 * k) (Nat.lt_succ_self _))
                              (Fin.mk (d + i.val) (by have := i.isLt; omega)))))
      (eqAllHeads A k d)

/-- `internalInstrFormula` always belongs to `IsDTC /\ IsPosTC true /\ IsNNFPosTC /\ IsLocal`. -/
theorem internalInstrFormula_fragments (A : RankedAlphabet) {k P d : Nat} (lbl : PebLabel A k P) :
    IsDTC (internalInstrFormula A (d := d) lbl) /\
    IsPosTC true (internalInstrFormula A (d := d) lbl) /\
    IsNNFPosTC (internalInstrFormula A (d := d) lbl) /\
    IsLocal (internalInstrFormula A (d := d) lbl) := by
  have hEqO : forall i : Fin k,
      IsDTC (eqOtherHeads A k d i) /\ IsPosTC true (eqOtherHeads A k d i) /\
      IsNNFPosTC (eqOtherHeads A k d i) /\ IsLocal (eqOtherHeads A k d i) := fun i => by
    have hc := conjList_preserves (((List.finRange k).filter fun h => decide (Not (h = i))).map fun h =>
      Formula.eq (A := A) (k := k) (n := d + 2 * k)
        (Fin.mk (d + h.val) (by have := h.isLt; omega))
        (Fin.mk (d + k + h.val) (by have := h.isLt; omega)))
    refine And.intro (hc.1 ?_) (And.intro (hc.2.1 true ?_) (And.intro (hc.2.2.1 ?_) (hc.2.2.2 ?_))) <;>
      (intro f hf; cases List.mem_map.mp hf with | intro _ hh => rw [<- hh.2]; trivial)
  have hEqA : IsDTC (eqAllHeads A k d) /\ IsPosTC true (eqAllHeads A k d) /\
      IsNNFPosTC (eqAllHeads A k d) /\ IsLocal (eqAllHeads A k d) := by
    have hc := conjList_preserves ((List.finRange k).map fun h =>
      Formula.eq (A := A) (k := k) (n := d + 2 * k)
        (Fin.mk (d + h.val) (by have := h.isLt; omega))
        (Fin.mk (d + k + h.val) (by have := h.isLt; omega)))
    refine And.intro (hc.1 ?_) (And.intro (hc.2.1 true ?_) (And.intro (hc.2.2.1 ?_) (hc.2.2.2 ?_))) <;>
      (intro f hf; cases List.mem_map.mp hf with | intro _ hh => rw [<- hh.2]; trivial)
  unfold internalInstrFormula
  cases lbl with
  | op o =>
    cases o with
    | up i =>
      have hd := disjList_preserves ((List.finRange A.maxRank).map fun j =>
        Formula.edg (A := A) (k := k) (n := d + 2 * k) j
          (Fin.mk (d + k + i.val) (by have := i.isLt; omega))
          (Fin.mk (d + i.val) (by have := i.isLt; omega)))
      have ho := hEqO i
      refine And.intro (And.intro (hd.1 ?_) ho.1) (And.intro (And.intro (hd.2.1 true ?_) ho.2.1)
        (And.intro (And.intro (hd.2.2.1 ?_) ho.2.2.1) (And.intro (hd.2.2.2 ?_) ho.2.2.2))) <;>
        (intro f hf; cases List.mem_map.mp hf with | intro _ hh => rw [<- hh.2]; trivial)
    | down i j =>
      have ho := hEqO i
      exact And.intro (And.intro trivial ho.1) (And.intro (And.intro trivial ho.2.1)
        (And.intro (And.intro trivial ho.2.2.1) (And.intro trivial ho.2.2.2)))
    | drop _ _ | retrieve _ => exact And.intro trivial (And.intro trivial (And.intro trivial trivial))
  | posTest tst =>
    cases tst with
    | lab _ _ | chno _ _ =>
      exact And.intro (And.intro trivial hEqA.1) (And.intro (And.intro trivial hEqA.2.1)
        (And.intro (And.intro trivial hEqA.2.2.1) (And.intro trivial hEqA.2.2.2)))
    | peb _ x =>
      by_cases hx : x.val < d
      . simp only [hx, dite_true]
        exact And.intro (And.intro trivial hEqA.1) (And.intro (And.intro trivial hEqA.2.1)
          (And.intro (And.intro trivial hEqA.2.2.1) (And.intro trivial hEqA.2.2.2)))
      . simp only [hx, dite_false]; exact And.intro trivial (And.intro trivial (And.intro trivial trivial))
  | negTest tst =>
    cases tst with
    | lab _ _ | chno _ _ =>
      exact And.intro (And.intro trivial hEqA.1) (And.intro (And.intro trivial hEqA.2.1)
        (And.intro (And.intro trivial hEqA.2.2.1) (And.intro trivial hEqA.2.2.2)))
    | peb _ x =>
      by_cases hx : x.val < d
      . simp only [hx, dite_true]
        exact And.intro (And.intro trivial hEqA.1) (And.intro (And.intro trivial hEqA.2.1)
          (And.intro (And.intro trivial hEqA.2.2.1) (And.intro trivial hEqA.2.2.2)))
      . simp only [hx, dite_false]; exact hEqA

/-- Predicate stating that an instruction label is internal (neither `drop` nor `retrieve`). -/
def isInternalLabel {A : RankedAlphabet} {k P : Nat} : PebLabel A k P -> Prop
  | .op (.drop _ _) => False
  | .op (.retrieve _) => False
  | _ => True

/-- Exact semantics of `internalInstrFormula` for every non-pebble-op instruction at depth `d`. -/
theorem evalFormula_internalInstrFormula {A : RankedAlphabet} {k : Nat} (M : NPWA A k)
    (t : RankedTree A) {d : Nat} (hd : d <= M.numPebbles) (env : Fin d -> Node t)
    (u v : Fin k -> Node t) (ins : PebInstr A k M.numStates M.numPebbles)
    (hNotDrop : isInternalLabel ins.lbl) :
    evalFormula t (internalInstrFormula A (d := d) ins.lbl) (append2k env u v) <->
      StepInstr M t ins (Config.mk ins.src u (canonStack hd env))
        (Config.mk ins.dst v (canonStack hd env)) := by
  unfold StepInstr internalInstrFormula
  simp only [true_and]
  cases hl : ins.lbl with
  | op o =>
    rw [hl] at hNotDrop
    cases o with
    | up i =>
      simp only [evalFormula, evalFormula_disjList, evalFormula_eqOtherHeads, List.mem_map,
        and_true]
      apply and_congr _ Iff.rfl
      rw [parentNode?_eq_some_iff]
      constructor
      . intro h; cases h with | intro f hf => cases hf.1 with | intro j hj =>
          rw [<- hj.2] at hf; simp only [evalFormula, append2k_uVar, append2k_vVar] at hf
          exact Exists.intro j hf.2
      . intro h; cases h with | intro j hj =>
          refine Exists.intro _ (And.intro (Exists.intro j (And.intro (List.mem_finRange j) rfl)) ?_)
          simp only [evalFormula, append2k_uVar, append2k_vVar]; exact hj
    | down i j =>
      simp only [evalFormula, evalFormula_eqOtherHeads, append2k_uVar, append2k_vVar, and_true,
        childNode?_eq_some_iff]
    | drop _ _ => exact False.elim hNotDrop
    | retrieve _ => exact False.elim hNotDrop
  | posTest tst =>
    cases tst with
    | lab i sigma =>
      simp only [evalFormula, evalFormula_eqAllHeads, append2k_uVar, evalTest, and_true]
    | peb i x =>
      simp only [evalTest]
      by_cases hx : x.val < d
      . simp only [hx, dite_true, evalFormula, evalFormula_eqAllHeads, append2k_uVar, and_true]
        rw [mem_canonStack_iff]
        have henv : append2k env u v (Fin.mk x.val (by omega)) = env (Fin.mk x.val hx) := by
          unfold append2k; simp [hx]
        rw [henv]
        apply and_congr _ Iff.rfl
        exact Iff.intro (fun h => Exists.intro hx h) (fun h => by cases h with | intro _ hw => exact hw)
      . simp only [hx, dite_false, evalFormula, false_iff]
        rw [mem_canonStack_iff]
        intro h; cases h.1 with | intro hlt _ => exact hx hlt
    | chno i j =>
      simp only [evalFormula, evalFormula_eqAllHeads, evalTest, childNo_eq_succ_iff, and_true]
      apply and_congr _ Iff.rfl
      have hsn1 : forall w : Node t,
          snocEnv (append2k env u v) w (Fin.mk (d + 2 * k) (Nat.lt_succ_self _)) = w :=
        fun w => by unfold snocEnv; simp
      have hsn2 : forall w : Node t,
          snocEnv (append2k env u v) w (Fin.mk (d + i.val) (by have := i.isLt; omega)) = u i :=
        fun w => by
          unfold snocEnv
          have hlt : d + i.val < d + 2 * k := by have := i.isLt; omega
          simp only [hlt, dite_true]; exact append2k_uVar env u v i
      simp only [hsn1, hsn2]
  | negTest tst =>
    cases tst with
    | lab i sigma =>
      simp only [evalFormula, evalFormula_eqAllHeads, append2k_uVar, evalTest, and_true]
    | peb i x =>
      simp only [evalTest]
      by_cases hx : x.val < d
      . simp only [hx, dite_true, evalFormula, evalFormula_eqAllHeads, append2k_uVar, and_true]
        rw [mem_canonStack_iff]
        have henv : append2k env u v (Fin.mk x.val (by omega)) = env (Fin.mk x.val hx) := by
          unfold append2k; simp [hx]
        rw [henv]
        apply and_congr _ Iff.rfl
        exact Iff.intro (fun hne hex => by cases hex with | intro _ hw => exact hne hw)
          (fun hnot heq => hnot (Exists.intro hx heq))
      . simp only [hx, dite_false, evalFormula_eqAllHeads, and_true]
        rw [mem_canonStack_iff]
        exact Iff.intro (fun hv => And.intro (fun hex => by cases hex with | intro hlt _ => exact hx hlt) hv)
          (fun h => h.2)
    | chno i j =>
      simp only [evalFormula, evalFormula_eqAllHeads, evalTest, childNo_eq_succ_iff, and_true]
      apply and_congr _ Iff.rfl
      have hsn1 : forall w : Node t,
          snocEnv (append2k env u v) w (Fin.mk (d + 2 * k) (Nat.lt_succ_self _)) = w :=
        fun w => by unfold snocEnv; simp
      have hsn2 : forall w : Node t,
          snocEnv (append2k env u v) w (Fin.mk (d + i.val) (by have := i.isLt; omega)) = u i :=
        fun w => by
          unfold snocEnv
          have hlt : d + i.val < d + 2 * k := by have := i.isLt; omega
          simp only [hlt, dite_true]; exact append2k_uVar env u v i
      simp only [hsn1, hsn2]
      exact Iff.intro (fun hall hex => by cases hex with | intro w hw => exact hall w hw)
        (fun hnot w hw => hnot (Exists.intro w hw))

/-- Variable substitution replacing newly dropped pebble variable `d` with head `u[i]`
(Lemma 5.2 macro-step substitution, p. 14). -/
def substDropVar (d k : Nat) (i : Fin k) : Fin ((d + 1) + 2 * k) -> Fin (d + 2 * k) :=
  fun m =>
    if h1 : m.val < d then Fin.mk m.val (by omega)
    else if h2 : m.val = d then Fin.mk (d + i.val) (by have := i.isLt; omega)
    else Fin.mk (m.val - 1) (by have := m.isLt; omega)

/-- Environment composition for `substDropVar`. -/
theorem append2k_comp_substDropVar {alpha : Type} {d k : Nat} (i : Fin k)
    (env : Fin d -> alpha) (u v : Fin k -> alpha) :
    (fun m => append2k env u v (substDropVar d k i m)) = append2k (snocEnv env (u i)) u v := by
  funext m
  unfold substDropVar append2k snocEnv
  by_cases h1 : m.val < d
  . have h1a : m.val < d + 1 := by omega
    simp only [h1, h1a, dite_true]
  . by_cases h2 : m.val = d
    . have h2a : d < d + 1 := Nat.lt_succ_self d
      have h2b : Not (d + i.val < d) := by omega
      have h2c : d + i.val < d + k := by have := i.isLt; omega
      have hdd : Not (d < d) := Nat.lt_irrefl d
      simp only [h2, h2a, h2b, h2c, hdd, dite_false, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
    . have h3a : Not (m.val < d + 1) := by omega
      have h3b : Not (m.val - 1 < d) := by omega
      simp only [h1, h2, h3a, h3b, dite_false]
      by_cases h4 : m.val - 1 < d + k
      . have h4a : m.val < (d + 1) + k := by omega
        simp only [h4, h4a, dite_true]
        congr 1; apply Fin.ext; dsimp only; omega
      . have h4a : Not (m.val < (d + 1) + k) := by omega
        simp only [h4, h4a, dite_false]
        congr 1; apply Fin.ext; dsimp only; omega

/-- Internal step disjunction between `p` and `q` at depth `d`. -/
def internalStepDisj {A : RankedAlphabet} {k : Nat} (S : PreStratifiedNPWA A k)
    (d : Nat) (p q : Fin S.M.numStates) : Formula A k (d + 2 * k) :=
  disjList ((S.M.instrs.filter fun ins => decide (ins.src = p /\ ins.dst = q)).map
    fun ins => internalInstrFormula A (d := d) ins.lbl)

/-- Macro-step formula list (`drop_i` -> `sub` -> `retrieve`) from `p` to `q` at depth `d`. -/
def macroStepList {A : RankedAlphabet} {k : Nat} (S : PreStratifiedNPWA A k) {d : Nat}
    (sub : MatrixPhi A k (d + 1) S.M.numStates) (p q : Fin S.M.numStates) :
    List (Formula A k (d + 2 * k)) :=
  (S.M.instrs.filter fun insD => decide (insD.src = p)).flatMap fun insD =>
    match insD.lbl with
    | .op (.drop i _) =>
      (S.M.instrs.filter fun insR => decide (insR.dst = q)).flatMap fun insR =>
        match insR.lbl with
        | .op (.retrieve _) => [renameVars (substDropVar d k i) (sub insD.dst insR.src)]
        | _ => []
    | _ => []

/-- Bottom-up stratified step matrix `Phi^(d)` indexed by remaining available pebbles `rem = P - d`
(Lemma 5.2, pp. 13-14). -/
def levelStepMatrix {A : RankedAlphabet} {k : Nat} (S : PreStratifiedNPWA A k) :
    (rem : Nat) -> (d : Nat) -> d + rem = S.M.numPebbles -> MatrixPhi A k d S.M.numStates
  | 0, d, _ =>
    fun p q =>
      if S.depth p = d /\ S.depth q = d then internalStepDisj S d p q else .ff
  | rem + 1, d, hd =>
    let sub := compClosure (levelStepMatrix S rem (d + 1) (by omega))
    fun p q =>
      if S.depth p = d /\ S.depth q = d then
        .disj (internalStepDisj S d p q) (disjList (macroStepList S sub p q))
      else .ff

/-- Exact semantics of `internalStepDisj` for `S.depth p = d /\ S.depth q = d`. -/
theorem evalFormula_internalStepDisj {A : RankedAlphabet} {k : Nat} (S : PreStratifiedNPWA A k)
    (t : RankedTree A) {d : Nat} (hd : d <= S.M.numPebbles) (env : Fin d -> Node t)
    (p q : Fin S.M.numStates) (hp : S.depth p = d) (hq : S.depth q = d)
    (u v : Fin k -> Node t) :
    evalFormula t (internalStepDisj S d p q) (append2k env u v) <->
      Step S.M t (Config.mk p u (canonStack hd env)) (Config.mk q v (canonStack hd env)) := by
  unfold internalStepDisj
  rw [evalFormula_disjList]
  constructor
  . intro h
    cases h with | intro f hf =>
      cases List.mem_map.mp hf.1 with | intro ins hins =>
        have hflt := List.mem_filter.mp hins.1
        have hsd := of_decide_eq_true hflt.2
        have hnotDR : isInternalLabel ins.lbl := by
          have hst := S.instr_strat ins hflt.1
          cases hl : ins.lbl with
          | op o =>
            rw [hl] at hst
            cases o with
            | up _ | down _ _ => trivial
            | drop _ _ => rw [hsd.1, hsd.2, hp, hq] at hst; omega
            | retrieve _ => rw [hsd.1, hsd.2, hp, hq] at hst; omega
          | posTest _ | negTest _ => trivial
        rw [<- hins.2] at hf
        have hst := (evalFormula_internalInstrFormula S.M t hd env u v ins hnotDR).mp hf.2
        rw [hsd.1, hsd.2] at hst
        exact Exists.intro ins (And.intro hflt.1 hst)
  . intro h
    cases h with | intro ins hins =>
      have hsrc : ins.src = p := hins.2.1.symm
      have hdst : ins.dst = q := hins.2.2.1.symm
      have hnotDR : isInternalLabel ins.lbl := by
        have hst := S.instr_strat ins hins.1
        cases hl : ins.lbl with
        | op o =>
          rw [hl] at hst
          cases o with
          | up _ | down _ _ => trivial
          | drop _ _ => rw [hsrc, hdst, hp, hq] at hst; omega
          | retrieve _ => rw [hsrc, hdst, hp, hq] at hst; omega
        | posTest _ | negTest _ => trivial
      have hev := (evalFormula_internalInstrFormula S.M t hd env u v ins hnotDR).mpr
        (by rw [hsrc, hdst]; exact hins.2)
      exact Exists.intro (internalInstrFormula A (d := d) ins.lbl) (And.intro
        (List.mem_map.mpr (Exists.intro ins (And.intro
          (List.mem_filter.mpr (And.intro hins.1 (decide_eq_true (And.intro hsrc hdst)))) rfl)))
        hev)

/-- Exact semantics of `disjList (macroStepList S sub p q)`. -/
theorem evalFormula_macroStepList {A : RankedAlphabet} {k : Nat} (S : PreStratifiedNPWA A k)
    (t : RankedTree A) {d : Nat} (sub : MatrixPhi A k (d + 1) S.M.numStates)
    (env : Fin d -> Node t) (p q : Fin S.M.numStates) (u v : Fin k -> Node t) :
    evalFormula t (disjList (macroStepList S sub p q)) (append2k env u v) <->
      Exists fun insD : PebInstr A k S.M.numStates S.M.numPebbles =>
        Exists fun insR : PebInstr A k S.M.numStates S.M.numPebbles =>
          Exists fun i : Fin k => Exists fun x : Fin S.M.numPebbles => Exists fun y : Fin S.M.numPebbles =>
            Membership.mem S.M.instrs insD /\ insD.src = p /\ insD.lbl = .op (.drop i x) /\
            Membership.mem S.M.instrs insR /\ insR.dst = q /\ insR.lbl = .op (.retrieve y) /\
            evalFormula t (sub insD.dst insR.src) (append2k (snocEnv env (u i)) u v) := by
  unfold macroStepList
  rw [evalFormula_disjList]
  constructor
  . intro h
    cases h with | intro f hf =>
      cases List.mem_flatMap.mp hf.1 with | intro insD hD =>
        have hfltD := List.mem_filter.mp hD.1
        cases hlD : insD.lbl with
        | posTest _ | negTest _ => rw [hlD] at hD; cases hD.2
        | op oD =>
          rw [hlD] at hD
          cases oD with
          | up _ | down _ _ | retrieve _ => cases hD.2
          | drop i x =>
            cases List.mem_flatMap.mp hD.2 with | intro insR hR =>
              have hfltR := List.mem_filter.mp hR.1
              cases hlR : insR.lbl with
              | posTest _ | negTest _ => rw [hlR] at hR; cases hR.2
              | op oR =>
                rw [hlR] at hR
                cases oR with
                | up _ | down _ _ | drop _ _ => cases hR.2
                | retrieve y =>
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
                  have hev := hf.2
                  rw [hR.2, evalFormula_renameVars, append2k_comp_substDropVar] at hev
                  exact Exists.intro insD (Exists.intro insR (Exists.intro i (Exists.intro x
                    (Exists.intro y (And.intro hfltD.1 (And.intro (of_decide_eq_true hfltD.2)
                      (And.intro hlD (And.intro hfltR.1 (And.intro (of_decide_eq_true hfltR.2)
                        (And.intro hlR hev))))))))))
  . intro h
    cases h with | intro insD h => cases h with | intro insR h => cases h with | intro i h =>
      cases h with | intro x h => cases h with | intro y h =>
        refine Exists.intro (renameVars (substDropVar d k i) (sub insD.dst insR.src)) (And.intro ?_ ?_)
        . refine List.mem_flatMap.mpr (Exists.intro insD (And.intro
            (List.mem_filter.mpr (And.intro h.1 (decide_eq_true h.2.1))) ?_))
          rw [h.2.2.1]
          refine List.mem_flatMap.mpr (Exists.intro insR (And.intro
            (List.mem_filter.mpr (And.intro h.2.2.2.1 (decide_eq_true h.2.2.2.2.1))) ?_))
          rw [h.2.2.2.2.2.1]; exact List.mem_cons_self ..
        . rw [evalFormula_renameVars, append2k_comp_substDropVar]; exact h.2.2.2.2.2.2

/-- Main semantic invariant of `levelStepMatrix` / `compClosure`: at level `d` (`d + rem = P`),
`compClosure (levelStepMatrix S rem d hd)` characterizes nonempty `ReachGe S t d` runs between
depth-`d` configurations with stack `canonStack`. -/
theorem evalFormula_levelClosure {A : RankedAlphabet} {k : Nat} (S : PreStratifiedNPWA A k)
    (t : RankedTree A) :
    forall (rem d : Nat) (hd : d + rem = S.M.numPebbles)
      (env : Fin d -> Node t) (p q : Fin S.M.numStates) (u v : Fin k -> Node t),
      evalFormula t (compClosure (levelStepMatrix S rem d hd) p q) (append2k env u v) <->
        S.depth p = d /\ S.depth q = d /\
        Exists fun n : Nat =>
          ReachGe S t d (n + 1)
            (Config.mk p u (canonStack (by omega) env))
            (Config.mk q v (canonStack (by omega) env))
  | 0, d, hd, env, p, q, u, v => by
    rw [evalFormula_compClosure]
    constructor
    . intro hp
      induction hp with
      | @single p1 q1 u1 v1 hs =>
        unfold levelStepMatrix at hs
        by_cases hdp : S.depth p1 = d /\ S.depth q1 = d
        . simp only [hdp] at hs
          have hst := (evalFormula_internalStepDisj S t (by omega) env p1 q1 hdp.1 hdp.2 u1 v1).mp hs
          exact And.intro hdp.1 (And.intro hdp.2 (Exists.intro 0
            (ReachGe.succ (by dsimp only; omega) hst (ReachGe.zero _ (by dsimp only; omega)))))
        . simp only [hdp, ite_false, evalFormula] at hs
      | @step p1 r1 q1 u1 w1 v1 _ hs _ ih =>
        unfold levelStepMatrix at hs
        by_cases hdp : S.depth p1 = d /\ S.depth r1 = d
        . simp only [hdp] at hs
          have hst := (evalFormula_internalStepDisj S t (by omega) env p1 r1 hdp.1 hdp.2 u1 w1).mp hs
          cases ih.2.2 with | intro n hn =>
            exact And.intro hdp.1 (And.intro ih.2.1 (Exists.intro (n + 1)
              (ReachGe.succ (by dsimp only; omega) hst hn)))
        . simp only [hdp, ite_false, evalFormula] at hs
    . intro h
      cases h.2.2 with | intro n hn =>
        suffices forall (n0 : Nat) (p1 : Fin S.M.numStates) (u1 : Fin k -> Node t),
            S.depth p1 = d ->
            ReachGe S t d (n0 + 1) (Config.mk p1 u1 (canonStack (by omega) env))
              (Config.mk q v (canonStack (by omega) env)) ->
            MatrixPath (levelStepMatrix S 0 d hd) t env p1 u1 q v by
          exact this n p u h.1 hn
        intro n0; induction n0 with
        | zero =>
          intro p1 u1 hp1 hr
          cases hr with
          | succ _ hst hrest =>
            cases hrest with
            | zero _ =>
              refine MatrixPathBounded.single ?_
              unfold levelStepMatrix; simp only [hp1, h.2.1, and_self, ite_true]
              exact (evalFormula_internalStepDisj S t (by omega) env p1 q hp1 h.2.1 u1 v).mpr hst
        | succ n' ih =>
          intro p1 u1 hp1 hr
          cases hr with
          | @succ _ _ cMid _ _ hst hrest =>
            have hmidDepth : S.depth cMid.state = d := by
              have hle := S.depth_le cMid.state
              have hge : d <= S.depth cMid.state := by cases hrest with | succ hc _ _ => exact hc
              omega
            have hmidSt : cMid.stack = canonStack (by omega) env :=
              reachGe_stack_eq (ReachGe.succ (by dsimp only; omega) hst (ReachGe.zero cMid (by omega))) hp1 hmidDepth
            have hcMidEq : cMid = Config.mk cMid.state cMid.heads (canonStack (by omega) env) :=
              config_ext rfl rfl hmidSt
            have hst' : Step S.M t (Config.mk p1 u1 (canonStack (by omega) env))
                (Config.mk cMid.state cMid.heads (canonStack (by omega) env)) := by
              rw [<- hcMidEq]; exact hst
            have hs : evalFormula t (levelStepMatrix S 0 d hd p1 cMid.state) (append2k env u1 cMid.heads) := by
              unfold levelStepMatrix; simp only [hp1, hmidDepth, and_self, ite_true]
              exact (evalFormula_internalStepDisj S t (by omega) env p1 cMid.state hp1 hmidDepth u1 cMid.heads).mpr hst'
            have hrest' : ReachGe S t d (n' + 1) (Config.mk cMid.state cMid.heads (canonStack (by omega) env))
                (Config.mk q v (canonStack (by omega) env)) := by
              rw [<- hcMidEq]; exact hrest
            exact MatrixPathBounded.step cMid.state.isLt hs (ih cMid.state cMid.heads hmidDepth hrest')
  | rem + 1, d, hd, env, p, q, u, v => by
    rw [evalFormula_compClosure]
    have hStepToReach : forall (p1 q1 : Fin S.M.numStates) (u1 v1 : Fin k -> Node t),
        evalFormula t (levelStepMatrix S (rem + 1) d hd p1 q1) (append2k env u1 v1) ->
        S.depth p1 = d /\ S.depth q1 = d /\
        Exists fun n : Nat =>
          ReachGe S t d (n + 1)
            (Config.mk p1 u1 (canonStack (by omega) env))
            (Config.mk q1 v1 (canonStack (by omega) env)) := by
      intro p1 q1 u1 v1 hs
      unfold levelStepMatrix at hs
      by_cases hdp : S.depth p1 = d /\ S.depth q1 = d
      . simp only [hdp] at hs
        cases hs with
        | inl hint =>
          have hst := (evalFormula_internalStepDisj S t (by omega) env p1 q1 hdp.1 hdp.2 u1 v1).mp hint
          exact And.intro hdp.1 (And.intro hdp.2 (Exists.intro 0
            (ReachGe.succ (by dsimp only; omega) hst (ReachGe.zero _ (by dsimp only; omega)))))
        | inr hmac =>
          cases (evalFormula_macroStepList S t _ env p1 q1 u1 v1).mp hmac with
          | intro insD hD => cases hD with | intro insR hR => cases hR with | intro i hi =>
            cases hi with | intro x hx => cases hx with | intro y hy =>
              have hsub := (evalFormula_levelClosure S t rem (d + 1) (by omega)
                (snocEnv env (u1 i)) insD.dst insR.src u1 v1).mp hy.2.2.2.2.2.2
              have hstD := S.instr_strat insD hy.1
              rw [hy.2.2.1, hy.2.1, hdp.1] at hstD
              have hstR := S.instr_strat insR hy.2.2.2.1
              rw [hy.2.2.2.2.2.1, hy.2.2.2.2.1, hdp.2] at hstR
              have hxEq : x = Fin.mk d (by omega) := Fin.ext hstD.2.1
              have hyEq : y = Fin.mk d (by omega) := Fin.ext hstR.2
              have hstepD : Step S.M t
                  (Config.mk p1 u1 (canonStack (by omega) env))
                  (Config.mk insD.dst u1 (canonStack (by omega) (snocEnv env (u1 i)))) := by
                refine Exists.intro insD (And.intro hy.1 (And.intro hy.2.1.symm (And.intro rfl ?_)))
                rw [hy.2.2.1]; dsimp only
                refine And.intro (not_mem_fst_canonStack (by omega) env (by rw [hstD.2.1]; exact Nat.le_refl d))
                  (And.intro rfl (by rw [canonStack_snoc]; congr 2; exact hxEq.symm))
              have hstepR : Step S.M t
                  (Config.mk insR.src v1 (canonStack (by omega) (snocEnv env (u1 i))))
                  (Config.mk q1 v1 (canonStack (by omega) env)) := by
                refine Exists.intro insR (And.intro hy.2.2.2.1 (And.intro rfl (And.intro hy.2.2.2.2.1.symm ?_)))
                rw [hy.2.2.2.2.2.1]; dsimp only
                exact And.intro rfl (Exists.intro (u1 i) (by rw [canonStack_snoc]; congr 2; exact hyEq.symm))
              cases hsub.2.2 with | intro nSub hnSub =>
                have hrSub : ReachGe S t d (nSub + 1)
                    (Config.mk insD.dst u1 (canonStack (by omega) (snocEnv env (u1 i))))
                    (Config.mk insR.src v1 (canonStack (by omega) (snocEnv env (u1 i)))) :=
                  reachGe_mono (Nat.le_succ d) hnSub
                have hrEnd : ReachGe S t d 1
                    (Config.mk insR.src v1 (canonStack (by omega) (snocEnv env (u1 i))))
                    (Config.mk q1 v1 (canonStack (by omega) env)) :=
                  ReachGe.succ (by dsimp only; omega) hstepR (ReachGe.zero _ (by dsimp only; omega))
                exact And.intro hdp.1 (And.intro hdp.2 (Exists.intro (nSub + 2)
                  (ReachGe.succ (by dsimp only; omega) hstepD (by
                    have ht := reachGe_trans hrSub hrEnd
                    rw [show (nSub + 1) + 1 = nSub + 2 by omega] at ht; exact ht))))
      . simp only [hdp, ite_false, evalFormula] at hs
    constructor
    . intro hp
      induction hp with
      | single hs => exact hStepToReach _ _ _ _ hs
      | step _ hs _ ih =>
        have h1 := hStepToReach _ _ _ _ hs
        cases h1.2.2 with | intro n1 hn1 => cases ih.2.2 with | intro n2 hn2 =>
          refine And.intro h1.1 (And.intro ih.2.1 (Exists.intro (n1 + 1 + n2) ?_))
          have ht := reachGe_trans hn1 hn2
          rw [show (n1 + 1) + (n2 + 1) = (n1 + 1 + n2) + 1 by omega] at ht
          exact ht
    . intro h
      cases h.2.2 with | intro n hn =>
        suffices forall (bound : Nat) (n0 : Nat), n0 <= bound ->
            forall (p1 : Fin S.M.numStates) (u1 : Fin k -> Node t),
              S.depth p1 = d ->
              ReachGe S t d (n0 + 1) (Config.mk p1 u1 (canonStack (by omega) env))
                (Config.mk q v (canonStack (by omega) env)) ->
              MatrixPath (levelStepMatrix S (rem + 1) d hd) t env p1 u1 q v by
          exact this n n (Nat.le_refl n) p u h.1 hn
        intro bound
        induction bound with
        | zero =>
          intro n0 hle p1 u1 hp1 hr
          have hn0 : n0 = 0 := Nat.eq_zero_of_le_zero hle
          subst hn0
          cases hr with
          | succ _ hst hrest =>
            cases hrest with
            | zero _ =>
              refine MatrixPathBounded.single ?_
              unfold levelStepMatrix; simp only [hp1, h.2.1, and_self, ite_true, evalFormula]
              exact Or.inl ((evalFormula_internalStepDisj S t (by omega) env p1 q hp1 h.2.1 u1 v).mpr hst)
        | succ b' ih =>
          intro n0 hle p1 u1 hp1 hr
          cases hr with
          | @succ n' _ c1 _ _ hst hrest =>
            by_cases hc1d : S.depth c1.state = d
            . have hc1St : c1.stack = canonStack (by omega) env :=
                reachGe_stack_eq (ReachGe.succ (by dsimp only; omega) hst (ReachGe.zero c1 (by omega))) hp1 hc1d
              have hc1Eq : c1 = Config.mk c1.state c1.heads (canonStack (by omega) env) :=
                config_ext rfl rfl hc1St
              have hst' : Step S.M t (Config.mk p1 u1 (canonStack (by omega) env))
                  (Config.mk c1.state c1.heads (canonStack (by omega) env)) := by
                rw [<- hc1Eq]; exact hst
              have hs1 : evalFormula t (levelStepMatrix S (rem + 1) d hd p1 c1.state)
                  (append2k env u1 c1.heads) := by
                unfold levelStepMatrix; simp only [hp1, hc1d, and_self, ite_true, evalFormula]
                exact Or.inl ((evalFormula_internalStepDisj S t (by omega) env p1 c1.state
                  hp1 hc1d u1 c1.heads).mpr hst')
              cases hrest with
              | zero _ => exact MatrixPathBounded.single hs1
              | @succ n2' _ _ _ _ hst2 hrest2 =>
                have hr2 : ReachGe S t d (n2' + 1) (Config.mk c1.state c1.heads (canonStack (by omega) env))
                    (Config.mk q v (canonStack (by omega) env)) := by
                  rw [<- hc1Eq]; exact ReachGe.succ (by omega) hst2 hrest2
                exact MatrixPathBounded.step c1.state.isLt hs1 (ih n2' (by omega) c1.state c1.heads hc1d hr2)
            . have hc1Ge : d + 1 <= S.depth c1.state := by
                have hge : d <= S.depth c1.state := by
                  cases hrest with | zero _ hc => exact hc | succ hc _ _ => exact hc
                omega
              cases hst with | intro insD hinsD =>
                have hspecD := S.instr_strat insD hinsD.1
                have hsrcD : insD.src = p1 := hinsD.2.1.symm
                have hdstD : c1.state = insD.dst := hinsD.2.2.1
                cases hlD : insD.lbl with
                | posTest _ => rw [hlD] at hspecD; rw [hdstD, hspecD, hsrcD, hp1] at hc1d; exact absurd rfl hc1d
                | negTest _ => rw [hlD] at hspecD; rw [hdstD, hspecD, hsrcD, hp1] at hc1d; exact absurd rfl hc1d
                | op oD =>
                  rw [hlD] at hspecD
                  cases oD with
                  | up _ => rw [hdstD, hspecD, hsrcD, hp1] at hc1d; exact absurd rfl hc1d
                  | down _ _ => rw [hdstD, hspecD, hsrcD, hp1] at hc1d; exact absurd rfl hc1d
                  | retrieve _ =>
                    dsimp only at hspecD; rw [hsrcD, hp1] at hspecD
                    have hdstD' : S.depth insD.dst = S.depth c1.state := by rw [hdstD]
                    omega
                  | drop i x =>
                    have hsbD := hinsD.2.2.2; rw [hlD] at hsbD; dsimp only at hsbD
                    have hxEq : x = Fin.mk d (by omega) := Fin.ext (by rw [hspecD.2.1, hsrcD, hp1])
                    have hc1Eq : c1 = Config.mk insD.dst u1 (canonStack (by omega) (snocEnv env (u1 i))) :=
                      config_ext hdstD hsbD.2.1 (by rw [hsbD.2.2, hxEq, canonStack_snoc])
                    rw [hc1Eq] at hrest
                    cases reachGe_split_first_return hrest
                        (by dsimp only; rw [hspecD.2.2.1, hsrcD, hp1]; exact Nat.le_refl _) h.2.1 with
                    | intro n1 hsp => cases hsp with | intro n2 hsp => cases hsp with | intro cM1 hsp =>
                      cases hsp with | intro cM2 hsp => cases hsp with | intro insR hsp =>
                        have hsubLenPos : 0 < n1 := by
                          cases n1 with
                          | succ _ => exact Nat.succ_pos _
                          | zero =>
                            cases hsp.2.1 with
                            | zero _ =>
                              have hnotRet := hspecD.2.2.2 insR hsp.2.2.2.1 hsp.2.2.2.2.1.1.symm
                              cases hsp.2.2.2.2.2.1 with | intro y hy =>
                                rw [hy.1] at hnotRet; exact False.elim hnotRet
                        have hcM1St : cM1.stack = canonStack (by omega) (snocEnv env (u1 i)) :=
                          reachGe_stack_eq hsp.2.1 (by dsimp only; rw [hspecD.2.2.1, hsrcD, hp1]) hsp.2.2.1
                        have hsubReach : ReachGe S t (d + 1) ((n1 - 1) + 1)
                            (Config.mk insD.dst u1 (canonStack (by omega) (snocEnv env (u1 i))))
                            (Config.mk insR.src cM1.heads (canonStack (by omega) (snocEnv env (u1 i)))) := by
                          have h1' : (n1 - 1) + 1 = n1 := by omega
                          have hcM1Eq : cM1 = Config.mk insR.src cM1.heads
                              (canonStack (by omega) (snocEnv env (u1 i))) :=
                            config_ext hsp.2.2.2.2.1.1 rfl hcM1St
                          rw [h1', <- hcM1Eq]; exact hsp.2.1
                        have hsubEval : evalFormula t
                            (compClosure (levelStepMatrix S rem (d + 1) (by omega)) insD.dst insR.src)
                            (append2k (snocEnv env (u1 i)) u1 cM1.heads) :=
                          (evalFormula_levelClosure S t rem (d + 1) (by omega)
                            (snocEnv env (u1 i)) insD.dst insR.src u1 cM1.heads).mpr
                            (And.intro (by rw [hspecD.2.2.1, hsrcD, hp1])
                              (And.intro (by rw [<- hsp.2.2.2.2.1.1]; exact hsp.2.2.1)
                                (Exists.intro (n1 - 1) hsubReach)))
                        cases hsp.2.2.2.2.2.1 with | intro y hy =>
                          have hsbR := hsp.2.2.2.2.1.2.2; rw [hy.1] at hsbR; dsimp only at hsbR
                          have hcM2Hd : cM2.heads = cM1.heads := hsbR.1
                          have hcM2St : cM2.stack = canonStack (by omega) env := by
                            cases hsbR.2 with | intro w hw =>
                              rw [hcM1St, canonStack_snoc] at hw
                              exact (List.cons.inj hw).2.symm
                          have hmacEval : evalFormula t (levelStepMatrix S (rem + 1) d hd p1 insR.dst)
                              (append2k env u1 cM1.heads) := by
                            unfold levelStepMatrix
                            have hdstDepth : S.depth insR.dst = d := by
                              rw [<- hsp.2.2.2.2.1.2.1]; exact hsp.2.2.2.2.2.2.1
                            simp only [hp1, hdstDepth, and_self, ite_true, evalFormula]
                            exact Or.inr ((evalFormula_macroStepList S t _ env p1 insR.dst u1 cM1.heads).mpr
                              (Exists.intro insD (Exists.intro insR (Exists.intro i (Exists.intro x
                                (Exists.intro y (And.intro hinsD.1 (And.intro hsrcD (And.intro hlD
                                  (And.intro hsp.2.2.2.1 (And.intro rfl (And.intro hy.1 hsubEval))))))))))))
                          have hcM2Eq : cM2 = Config.mk insR.dst cM1.heads (canonStack (by omega) env) :=
                            config_ext hsp.2.2.2.2.1.2.1 hcM2Hd hcM2St
                          have hrest2 := hsp.2.2.2.2.2.2.2
                          rw [hcM2Eq] at hrest2
                          cases hrest2 with
                          | zero _ => exact MatrixPathBounded.single hmacEval
                          | succ _ hstTail hrTail =>
                            have hdstDepth : S.depth insR.dst = d := by
                              rw [<- hsp.2.2.2.2.1.2.1]; exact hsp.2.2.2.2.2.2.1
                            exact MatrixPathBounded.step insR.dst.isLt hmacEval
                              (ih _ (by omega) insR.dst cM1.heads hdstDepth
                                (ReachGe.succ (by dsimp only; omega) hstTail hrTail))

/-- Positive, NNF, and local fragment preservation across all levels of `levelStepMatrix`. -/
theorem levelStepMatrix_pos_local {A : RankedAlphabet} {k : Nat} (S : PreStratifiedNPWA A k) :
    forall (rem d : Nat) (hd : d + rem = S.M.numPebbles) (p q : Fin S.M.numStates),
      IsPosTC true (levelStepMatrix S rem d hd p q) /\
      IsNNFPosTC (levelStepMatrix S rem d hd p q) /\
      IsLocal (levelStepMatrix S rem d hd p q) := by
  have hInt : forall (d : Nat) (p q : Fin S.M.numStates),
      IsDTC (internalStepDisj S d p q) /\ IsPosTC true (internalStepDisj S d p q) /\
      IsNNFPosTC (internalStepDisj S d p q) /\ IsLocal (internalStepDisj S d p q) := fun d p q => by
    have hd := disjList_preserves ((S.M.instrs.filter fun ins => decide (ins.src = p /\ ins.dst = q)).map
      fun ins => internalInstrFormula A (d := d) ins.lbl)
    refine And.intro (hd.1 ?_) (And.intro (hd.2.1 true ?_) (And.intro (hd.2.2.1 ?_) (hd.2.2.2 ?_)))
    . intro f hf; cases List.mem_map.mp hf with | intro ins hins =>
        rw [<- hins.2]; exact (internalInstrFormula_fragments A ins.lbl).1
    . intro f hf; cases List.mem_map.mp hf with | intro ins hins =>
        rw [<- hins.2]; exact (internalInstrFormula_fragments A ins.lbl).2.1
    . intro f hf; cases List.mem_map.mp hf with | intro ins hins =>
        rw [<- hins.2]; exact (internalInstrFormula_fragments A ins.lbl).2.2.1
    . intro f hf; cases List.mem_map.mp hf with | intro ins hins =>
        rw [<- hins.2]; exact (internalInstrFormula_fragments A ins.lbl).2.2.2
  intro rem
  induction rem with
  | zero =>
    intro d hd p q; unfold levelStepMatrix
    by_cases hdp : S.depth p = d /\ S.depth q = d
    . simp only [hdp]; exact And.intro (hInt d p q).2.1 (And.intro (hInt d p q).2.2.1 (hInt d p q).2.2.2)
    . simp only [hdp, ite_false]; exact And.intro trivial (And.intro trivial trivial)
  | succ rem' ih =>
    intro d hd p q; unfold levelStepMatrix
    by_cases hdp : S.depth p = d /\ S.depth q = d
    . simp only [hdp]
      have hsub := lemma5_1_part2_foTC (levelStepMatrix S rem' (d + 1) (by omega))
      have hsubPos := hsub.2.1 (fun a b => (ih (d + 1) (by omega) a b).1)
      have hsubNNF := hsub.2.2.1 (fun a b => (ih (d + 1) (by omega) a b).2.1)
      have hsubLoc := hsub.2.2.2 (fun a b => (ih (d + 1) (by omega) a b).2.2)
      have hMacMem : forall f,
          Membership.mem (macroStepList S (compClosure (levelStepMatrix S rem' (d + 1) (by omega))) p q) f ->
          IsPosTC true f /\ IsNNFPosTC f /\ IsLocal f := by
        intro f hf
        unfold macroStepList at hf
        cases List.mem_flatMap.mp hf with | intro insD hD =>
          cases hlD : insD.lbl with
          | posTest _ | negTest _ => rw [hlD] at hD; cases hD.2
          | op oD =>
            rw [hlD] at hD; cases oD with
            | up _ | down _ _ | retrieve _ => cases hD.2
            | drop i _ =>
              cases List.mem_flatMap.mp hD.2 with | intro insR hR =>
                cases hlR : insR.lbl with
                | posTest _ | negTest _ => rw [hlR] at hR; cases hR.2
                | op oR =>
                  rw [hlR] at hR; cases oR with
                  | up _ | down _ _ | drop _ _ => cases hR.2
                  | retrieve _ =>
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
                    rw [hR.2]
                    exact And.intro (isPosTC_renameVars true _ _ (hsubPos _ _))
                      (And.intro (isNNFPosTC_renameVars _ _ (hsubNNF _ _))
                        (isLocal_renameVars _ _ (hsubLoc _ _)))
      have hdm := disjList_preserves (macroStepList S (compClosure (levelStepMatrix S rem' (d + 1) (by omega))) p q)
      exact And.intro (And.intro (hInt d p q).2.1 (hdm.2.1 true (fun f hf => (hMacMem f hf).1)))
        (And.intro (And.intro (hInt d p q).2.2.1 (hdm.2.2.1 (fun f hf => (hMacMem f hf).2.1)))
          (And.intro (hInt d p q).2.2.2 (hdm.2.2.2 (fun f hf => (hMacMem f hf).2.2))))
    . simp only [hdp, ite_false]; exact And.intro trivial (And.intro trivial trivial)

/-- Determinism and `IsDTC` preservation across all levels of `levelStepMatrix` whenever `S.M.IsDet`. -/
theorem levelStepMatrix_det_and_dtc {A : RankedAlphabet} {k : Nat} {S : PreStratifiedNPWA A k}
    (hdet : S.M.IsDet) :
    forall (rem d : Nat) (hd : d + rem = S.M.numPebbles),
      IsDetMatrix (levelStepMatrix S rem d hd) /\
      (forall p q, IsDTC (levelStepMatrix S rem d hd p q)) := by
  have hIntDTC : forall (d : Nat) (p q : Fin S.M.numStates), IsDTC (internalStepDisj S d p q) := fun d p q => by
    have hd := disjList_preserves ((S.M.instrs.filter fun ins => decide (ins.src = p /\ ins.dst = q)).map
      fun ins => internalInstrFormula A (d := d) ins.lbl)
    exact hd.1 (fun f hf => by cases List.mem_map.mp hf with | intro ins hins =>
      rw [<- hins.2]; exact (internalInstrFormula_fragments A ins.lbl).1)
  have hOpUnique : forall i1 i2 : PebInstr A k S.M.numStates S.M.numPebbles,
      Membership.mem S.M.instrs i1 -> Membership.mem S.M.instrs i2 ->
      i1.src = i2.src -> (match i1.lbl with | .op _ => True | _ => False) -> i1 = i2 := by
    intro i1 i2 hm1 hm2 hsrc hop
    by_cases he : i1 = i2
    . exact he
    . have hc := hdet i1 i2 hm1 hm2 hsrc he
      cases hl1 : i1.lbl <;> cases hl2 : i2.lbl <;> simp [hl1, hl2, PebLabel.IsComplement] at hop hc
  intro rem
  induction rem with
  | zero =>
    intro d hd
    refine And.intro ?_ (fun p q => by
      unfold levelStepMatrix; by_cases hdp : S.depth p = d /\ S.depth q = d
      . simp only [hdp]; exact hIntDTC d p q
      . simp only [hdp, ite_false]; trivial)
    intro t env p q1 q2 u v1 v2 h1 h2
    unfold levelStepMatrix at h1 h2
    by_cases hp1 : S.depth p = d /\ S.depth q1 = d
    . by_cases hp2 : S.depth p = d /\ S.depth q2 = d
      . simp only [hp1] at h1; simp only [hp2] at h2
        have hs1 := (evalFormula_internalStepDisj S t (by omega) env p q1 hp1.1 hp1.2 u v1).mp h1
        have hs2 := (evalFormula_internalStepDisj S t (by omega) env p q2 hp2.1 hp2.2 u v2).mp h2
        have heq := step_deterministic hdet t hs1 hs2
        exact And.intro (congrArg Config.state heq) (congrArg Config.heads heq)
      . simp only [hp2, ite_false, evalFormula] at h2
    . simp only [hp1, ite_false, evalFormula] at h1
  | succ rem' ih =>
    intro d hd
    have ihSub := ih (d + 1) (by omega)
    have hSubSemi := lemma5_1_part1_semiDet ihSub.1
    have hSubDTC := lemma5_1_part3_foDTC ihSub.1 ihSub.2
    have hFinalOfRetrieve : forall (insR : PebInstr A k S.M.numStates S.M.numPebbles) (y : Fin S.M.numPebbles),
        Membership.mem S.M.instrs insR -> insR.lbl = .op (.retrieve y) ->
        IsFinalState (compClosure (levelStepMatrix S rem' (d + 1) (by omega))) insR.src := by
      intro insR y hmR hlR
      rw [isFinalState_compClosure_iff]
      intro t env r u v hstep
      have hreach := (evalFormula_levelClosure S t rem' (d + 1) (by omega) env insR.src r u v).mp
        ((evalFormula_compClosure t _ env insR.src r u v).mpr (MatrixPathBounded.single hstep))
      cases hreach.2.2 with | intro n hn =>
        cases hn with
        | @succ _ _ cNext _ _ hst hrest =>
          cases hst with | intro ins2 hins2 =>
            have heq := hOpUnique insR ins2 hmR hins2.1 hins2.2.1 (by rw [hlR]; trivial)
            rw [<- heq] at hins2
            have hstR := S.instr_strat insR hmR; rw [hlR] at hstR
            have hnextGe : d + 1 <= S.depth cNext.state := by
              cases hrest with | zero _ hc => exact hc | succ hc _ _ => exact hc
            have hdstEq := hins2.2.2.1
            rw [hdstEq] at hnextGe; rw [hreach.1] at hstR; omega
    refine And.intro ?_ (fun p q => by
      unfold levelStepMatrix; by_cases hdp : S.depth p = d /\ S.depth q = d
      . simp only [hdp]
        have hdm := disjList_preserves (macroStepList S (compClosure (levelStepMatrix S rem' (d + 1) (by omega))) p q)
        refine And.intro (hIntDTC d p q) (hdm.1 fun f hf => ?_)
        unfold macroStepList at hf
        cases List.mem_flatMap.mp hf with | intro insD hD =>
          cases hlD : insD.lbl with
          | posTest _ | negTest _ => rw [hlD] at hD; cases hD.2
          | op oD =>
            rw [hlD] at hD; cases oD with
            | up _ | down _ _ | retrieve _ => cases hD.2
            | drop i _ =>
              cases List.mem_flatMap.mp hD.2 with | intro insR hR =>
                cases hlR : insR.lbl with
                | posTest _ | negTest _ => rw [hlR] at hR; cases hR.2
                | op oR =>
                  rw [hlR] at hR; cases oR with
                  | up _ | down _ _ | drop _ _ => cases hR.2
                  | retrieve _ =>
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
                    rw [hR.2]; exact isDTC_renameVars _ _ (hSubDTC _ _)
      . simp only [hdp, ite_false]; trivial)
    intro t env p q1 q2 u v1 v2 h1 h2
    unfold levelStepMatrix at h1 h2
    dsimp only at h1 h2
    by_cases hp1 : S.depth p = d /\ S.depth q1 = d
    . by_cases hp2 : S.depth p = d /\ S.depth q2 = d
      . simp only [hp1] at h1; simp only [hp2] at h2
        cases h1 with
        | inl hi1 =>
          have hs1 := (evalFormula_internalStepDisj S t (by omega) env p q1 hp1.1 hp1.2 u v1).mp hi1
          cases h2 with
          | inl hi2 =>
            have hs2 := (evalFormula_internalStepDisj S t (by omega) env p q2 hp2.1 hp2.2 u v2).mp hi2
            have heq := step_deterministic hdet t hs1 hs2
            exact And.intro (congrArg Config.state heq) (congrArg Config.heads heq)
          | inr hm2 =>
            cases hs1 with | intro ins1 hins1 =>
              cases (evalFormula_macroStepList S t _ env p q2 u v2).mp hm2 with
              | intro insD hD => cases hD with | intro _ hD => cases hD with | intro i hD =>
                cases hD with | intro x hD => cases hD with | intro _ hD =>
                  have heq := hOpUnique insD ins1 hD.1 hins1.1 (hD.2.1.trans hins1.2.1) (by rw [hD.2.2.1]; trivial)
                  have hstD := S.instr_strat ins1 hins1.1
                  rw [<- heq, hD.2.2.1, hD.2.1, hp1.1] at hstD
                  have hdst : ins1.dst = q1 := hins1.2.2.1.symm
                  rw [<- heq] at hdst; rw [hdst, hp1.2] at hstD; omega
        | inr hm1 =>
          cases (evalFormula_macroStepList S t _ env p q1 u v1).mp hm1 with
          | intro insD1 hD1 => cases hD1 with | intro insR1 hD1 => cases hD1 with | intro i1 hD1 =>
            cases hD1 with | intro x1 hD1 => cases hD1 with | intro y1 hD1 =>
              cases h2 with
              | inl hi2 =>
                have hs2 := (evalFormula_internalStepDisj S t (by omega) env p q2 hp2.1 hp2.2 u v2).mp hi2
                cases hs2 with | intro ins2 hins2 =>
                  have heq := hOpUnique insD1 ins2 hD1.1 hins2.1 (hD1.2.1.trans hins2.2.1) (by rw [hD1.2.2.1]; trivial)
                  have hstD := S.instr_strat ins2 hins2.1
                  rw [<- heq, hD1.2.2.1, hD1.2.1, hp1.1] at hstD
                  have hdst : ins2.dst = q2 := hins2.2.2.1.symm
                  rw [<- heq] at hdst; rw [hdst, hp2.2] at hstD; omega
              | inr hm2 =>
                cases (evalFormula_macroStepList S t _ env p q2 u v2).mp hm2 with
                | intro insD2 hD2 => cases hD2 with | intro insR2 hD2 => cases hD2 with | intro i2 hD2 =>
                  cases hD2 with | intro x2 hD2 => cases hD2 with | intro y2 hD2 =>
                    have heqD := hOpUnique insD1 insD2 hD1.1 hD2.1 (hD1.2.1.trans hD2.2.1.symm)
                      (by rw [hD1.2.2.1]; trivial)
                    have hiEq : i1 = i2 := (PebOp.drop.inj (PebLabel.op.inj
                      (hD1.2.2.1.symm.trans ((congrArg PebInstr.lbl heqD).trans hD2.2.2.1)))).1
                    subst hiEq
                    have hsub2 := hD2.2.2.2.2.2.2
                    rw [<- heqD] at hsub2
                    have hsemi := hSubSemi t (snocEnv env (u i1)) insD1.dst insR1.src insR2.src u v1 v2
                      (hFinalOfRetrieve insR1 y1 hD1.2.2.2.1 hD1.2.2.2.2.2.1)
                      (hFinalOfRetrieve insR2 y2 hD2.2.2.2.1 hD2.2.2.2.2.2.1)
                      hD1.2.2.2.2.2.2 hsub2
                    have heqR := hOpUnique insR1 insR2 hD1.2.2.2.1 hD2.2.2.2.1 hsemi.1
                      (by rw [hD1.2.2.2.2.2.1]; trivial)
                    exact And.intro (hD1.2.2.2.2.1.symm.trans ((congrArg PebInstr.dst heqR).trans hD2.2.2.2.2.1))
                      hsemi.2
      . simp only [hp2, ite_false, evalFormula] at h2
    . simp only [hp1, ite_false, evalFormula] at h1

/-- Local NNF formula asserting variable `x` denotes the root node of the tree (`childNo x = 0`). -/
def isRootFormula (A : RankedAlphabet) {k n : Nat} (x : Fin n) : Formula A k n :=
  conjList ((List.finRange A.maxRank).map fun j =>
    .all (.neg (.edg j (Fin.mk n (Nat.lt_succ_self n)) (Fin.mk x.val (Nat.lt_succ_of_lt x.isLt)))))

/-- Exact semantics of `isRootFormula`. -/
theorem evalFormula_isRootFormula {A : RankedAlphabet} (t : RankedTree A) {k n : Nat}
    (x : Fin n) (env : Fin n -> Node t) :
    evalFormula t (isRootFormula A (k := k) x) env <-> env x = rootNode t := by
  unfold isRootFormula
  rw [evalFormula_conjList, <- childNo_eq_zero_iff]
  have hsn : forall w : Node t,
      snocEnv env w (Fin.mk n (Nat.lt_succ_self n)) = w /\
      snocEnv env w (Fin.mk x.val (Nat.lt_succ_of_lt x.isLt)) = env x := fun w => by
    unfold snocEnv; simp [x.isLt]
  constructor
  . intro hall
    cases hc : childNo (env x) with
    | zero => rfl
    | succ m =>
      have hmLt : m < A.maxRank := by
        have := childNo_le_maxRank t (env x); omega
      let j : Fin A.maxRank := Fin.mk m hmLt
      have hex := (childNo_eq_succ_iff j (env x)).mp hc
      have hf := hall _ (List.mem_map.mpr (Exists.intro j (And.intro (List.mem_finRange j) rfl)))
      cases hex with | intro p hp =>
        have h1 := hf p; simp only [evalFormula, (hsn p).1, (hsn p).2] at h1
        exact absurd hp h1
  . intro hc0 f hf
    cases List.mem_map.mp hf with | intro j hj =>
      rw [<- hj.2]; intro w
      simp only [evalFormula, (hsn w).1, (hsn w).2]
      intro hch
      have := isChild_childNo hch; omega

/-- `isRootFormula` belongs to `IsDTC /\ IsPosTC true /\ IsNNFPosTC /\ IsLocal`. -/
theorem isRootFormula_fragments (A : RankedAlphabet) {k n : Nat} (x : Fin n) :
    IsDTC (isRootFormula A (k := k) x) /\ IsPosTC true (isRootFormula A (k := k) x) /\
    IsNNFPosTC (isRootFormula A (k := k) x) /\ IsLocal (isRootFormula A (k := k) x) := by
  have hc := conjList_preserves ((List.finRange A.maxRank).map fun j =>
    Formula.all (A := A) (k := k) (n := n)
      (.neg (.edg j (Fin.mk n (Nat.lt_succ_self n)) (Fin.mk x.val (Nat.lt_succ_of_lt x.isLt)))))
  refine And.intro (hc.1 ?_) (And.intro (hc.2.1 true ?_) (And.intro (hc.2.2.1 ?_) (hc.2.2.2 ?_))) <;>
    (intro f hf; cases List.mem_map.mp hf with | intro _ hh => rw [<- hh.2]; trivial)

/-- Closed acceptance sentence `acceptSentence S : Formula A k 0` for any `PreStratifiedNPWA S`. -/
def acceptSentence {A : RankedAlphabet} {k : Nat} (S : PreStratifiedNPWA A k) : Formula A k 0 :=
  let cl0 := compClosure (levelStepMatrix S S.M.numPebbles 0 (Nat.zero_add S.M.numPebbles))
  let r0 : Fin 1 := Fin.mk 0 (by decide)
  .ex (.conj (isRootFormula A r0)
    (disjList (((List.finRange S.M.numStates).filter fun q => S.M.acc q).map fun q =>
      .conj
        (disjList (((List.finRange A.numSyms).filter fun sigma => haltingAtRootOnLabel S.M q sigma).map
          fun sigma => Formula.lab sigma r0))
        (renameVars (fun _ : Fin (0 + 2 * k) => r0) (cl0 S.M.init q)))))

/-- Exact language equivalence `FormulaLang (acceptSentence S) t <-> Accepts S.M t`. -/
theorem acceptSentence_equiv {A : RankedAlphabet} {k : Nat} (S : PreStratifiedNPWA A k)
    (t : RankedTree A) :
    FormulaLang (acceptSentence S) t <-> Accepts S.M t := by
  unfold FormulaLang acceptSentence
  simp only [evalFormula, evalFormula_isRootFormula, evalFormula_disjList]
  have hsn0 : forall w : Node t, snocEnv emptyEnv w (Fin.mk 0 (by decide)) = w :=
    fun w => by unfold snocEnv; simp
  have happRoot : (fun _ : Fin (0 + 2 * k) => rootNode t) =
      append2k (emptyEnv (alpha := Node t)) (rootTuple t k) (rootTuple t k) := by
    funext i; unfold append2k rootTuple
    have h1 : Not (i.val < 0) := Nat.not_lt_zero _
    simp only [h1, dite_false]
    by_cases h2 : i.val < 0 + k
    . simp only [h2, dite_true]
    . simp only [h2, dite_false]
  constructor
  . intro h
    cases h with | intro w hw =>
      have hwRoot : w = rootNode t := by rw [hsn0] at hw; exact hw.1
      subst hwRoot
      cases hw.2 with | intro f hf =>
        cases List.mem_map.mp hf.1 with | intro q hq =>
          have haccQ : S.M.acc q = true := (List.mem_filter.mp hq.1).2
          rw [<- hq.2] at hf
          simp only [evalFormula, evalFormula_disjList, evalFormula_renameVars, hsn0] at hf
          have hhaltQ : IsHalting S.M t (Config.mk q (rootTuple t k) []) := by
            rw [isHalting_at_root_iff]
            cases hf.2.1 with | intro fl hfl =>
              cases List.mem_map.mp hfl.1 with | intro sigma hsig =>
                rw [<- hsig.2] at hfl
                simp only [evalFormula, hsn0] at hfl
                have hrl : nodeLabel t (rootNode t) = t.rootLabel := by
                  unfold nodeLabel rootNode; cases t; rfl
                rw [hrl] at hfl
                rw [hfl.2]; exact (List.mem_filter.mp hsig.1).2
          have hev := hf.2.2
          rw [happRoot, evalFormula_levelClosure] at hev
          cases hev.2.2 with | intro n hn =>
            exact Exists.intro (Config.mk q (rootTuple t k) [])
              (And.intro (reach_of_reachN (reachGe_zero_iff_reachN.mp hn))
                (And.intro hhaltQ (And.intro rfl (And.intro rfl haccQ))))
  . intro hacc
    cases hacc with | intro c hc =>
      cases c with | mk cq ch cst =>
        have hhEq : ch = rootTuple t k := hc.2.2.1
        have hstEq : cst = [] := hc.2.2.2.1
        subst hhEq; subst hstEq
        have hhaltB : haltingAtRootOnLabel S.M cq t.rootLabel = true :=
          (isHalting_at_root_iff S.M t cq).mp hc.2.1
        have hrl : nodeLabel t (rootNode t) = t.rootLabel := by
          unfold nodeLabel rootNode; cases t; rfl
        cases reachN_of_reach hc.1 with | intro n hn =>
          cases hn with
          | zero _ =>
            have ha := hc.2.2.2.2; dsimp only [initConfig] at ha
            rw [S.init_not_acc] at ha; cases ha
          | succ hst0 hrest0 =>
            refine Exists.intro (rootNode t) (And.intro (by rw [hsn0]) ?_)
            refine Exists.intro _ (And.intro (List.mem_map.mpr (Exists.intro cq (And.intro
              (List.mem_filter.mpr (And.intro (List.mem_finRange cq) hc.2.2.2.2)) rfl))) ?_)
            simp only [evalFormula, evalFormula_disjList, evalFormula_renameVars, hsn0]
            refine And.intro ?_ ?_
            . refine Exists.intro (Formula.lab t.rootLabel (Fin.mk 0 (by decide)))
                (And.intro (List.mem_map.mpr (Exists.intro t.rootLabel (And.intro
                  (List.mem_filter.mpr (And.intro (List.mem_finRange t.rootLabel) hhaltB)) rfl))) ?_)
              simp only [evalFormula, hsn0, hrl]
            . rw [happRoot, evalFormula_levelClosure]
              exact And.intro S.init_depth (And.intro (S.acc_depth cq hc.2.2.2.2)
                (Exists.intro _ (reachGe_zero_iff_reachN.mpr (ReachN.succ hst0 hrest0))))

/-- `acceptSentence S` always satisfies `IsPosTC true /\ IsNNFPosTC /\ IsLocal`, and also
satisfies `IsDTC` whenever `S.M.IsDet`. -/
theorem acceptSentence_fragments {A : RankedAlphabet} {k : Nat} (S : PreStratifiedNPWA A k) :
    IsPosTC true (acceptSentence S) /\
    IsNNFPosTC (acceptSentence S) /\
    IsLocal (acceptSentence S) /\
    (S.M.IsDet -> IsDTC (acceptSentence S)) := by
  have hrt := isRootFormula_fragments A (k := k) (Fin.mk (n := 1) 0 (by decide))
  have hlp := levelStepMatrix_pos_local S S.M.numPebbles 0 (Nat.zero_add S.M.numPebbles)
  have hcl := lemma5_1_part2_foTC (levelStepMatrix S S.M.numPebbles 0 (Nat.zero_add S.M.numPebbles))
  have hLabFrag : forall q : Fin S.M.numStates,
      let fl := disjList (((List.finRange A.numSyms).filter fun sigma => haltingAtRootOnLabel S.M q sigma).map
        fun sigma => Formula.lab (A := A) (k := k) sigma (Fin.mk (n := 1) 0 (by decide)))
      IsDTC fl /\ IsPosTC true fl /\ IsNNFPosTC fl /\ IsLocal fl := fun q => by
    have hd := disjList_preserves
      (((List.finRange A.numSyms).filter fun sigma => haltingAtRootOnLabel S.M q sigma).map
        fun sigma => Formula.lab (A := A) (k := k) sigma (Fin.mk (n := 1) 0 (by decide)))
    refine And.intro (hd.1 ?_) (And.intro (hd.2.1 true ?_) (And.intro (hd.2.2.1 ?_) (hd.2.2.2 ?_))) <;>
      (intro f hf; cases List.mem_map.mp hf with | intro _ hh => rw [<- hh.2]; trivial)
  unfold acceptSentence
  have hd := disjList_preserves
    (((List.finRange S.M.numStates).filter fun q => S.M.acc q).map fun q =>
      Formula.conj
        (disjList (((List.finRange A.numSyms).filter fun sigma => haltingAtRootOnLabel S.M q sigma).map
          fun sigma => Formula.lab sigma (Fin.mk (n := 1) 0 (by decide))))
        (renameVars (fun _ : Fin (0 + 2 * k) => Fin.mk (n := 1) 0 (by decide))
          (compClosure (levelStepMatrix S S.M.numPebbles 0 (Nat.zero_add S.M.numPebbles)) S.M.init q)))
  refine And.intro (And.intro hrt.2.1 (hd.2.1 true ?_))
    (And.intro (And.intro hrt.2.2.1 (hd.2.2.1 ?_))
      (And.intro (And.intro hrt.2.2.2 (hd.2.2.2 ?_)) (fun hdet => And.intro hrt.1 (hd.1 ?_))))
  . intro f hf; cases List.mem_map.mp hf with | intro q hq =>
      rw [<- hq.2]; exact And.intro (hLabFrag q).2.1
        (isPosTC_renameVars true _ _ (hcl.2.1 (fun a b => (hlp a b).1) S.M.init q))
  . intro f hf; cases List.mem_map.mp hf with | intro q hq =>
      rw [<- hq.2]; exact And.intro (hLabFrag q).2.2.1
        (isNNFPosTC_renameVars _ _ (hcl.2.2.1 (fun a b => (hlp a b).2.1) S.M.init q))
  . intro f hf; cases List.mem_map.mp hf with | intro q hq =>
      rw [<- hq.2]; exact And.intro (hLabFrag q).2.2.2
        (isLocal_renameVars _ _ (hcl.2.2.2 (fun a b => (hlp a b).2.2) S.M.init q))
  . intro f hf; cases List.mem_map.mp hf with | intro q hq =>
      have hdd := levelStepMatrix_det_and_dtc hdet S.M.numPebbles 0 (Nat.zero_add S.M.numPebbles)
      rw [<- hq.2]; exact And.intro (hLabFrag q).1
        (isDTC_renameVars _ _ (lemma5_1_part3_foDTC hdd.1 hdd.2 S.M.init q))

/-- Strong positive local Lemma 5.2 for deterministic automata: every `DPW_k A` language (`k >= 1`)
is definable by a local, positive, NNF, deterministic-TC sentence. -/
theorem lemma5_2_dpwkA_subseteq_foPosDTC_local {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    {L : RankedTree A -> Prop} (hL : InDPWkA A k L) :
    Exists fun phi : Formula A k 0 =>
      IsLocal phi /\ IsPosDTC phi /\ IsNNFPosTC phi /\ forall t, FormulaLang phi t <-> L t := by
  by_cases hA : 0 < A.numSyms
  . cases hL with | intro M hM =>
      let S := stratifyNPWA hA hk M
      have hfrag := acceptSentence_fragments S
      refine Exists.intro (acceptSentence S)
        (And.intro hfrag.2.2.1 (And.intro (And.intro (hfrag.2.2.2 (stratifyNPWA_isDet hA hk hM.1)) hfrag.1)
          (And.intro hfrag.2.1 (fun t =>
            (acceptSentence_equiv S t).trans ((stratifyNPWA_accepts_iff hA hk M t).trans (hM.2 t))))))
  . refine Exists.intro .ff (And.intro trivial (And.intro (And.intro trivial trivial) (And.intro trivial ?_)))
    intro t; exact Fin.elim0 (Fin.mk t.rootLabel.val (by have := t.rootLabel.isLt; omega))

/-- Lemma 5.2 (positive deterministic form, p. 14): `DPW_k A <= FO+posDTC^k` for `k >= 1`. -/
theorem lemma5_2_dpwkA_subseteq_foPosDTC {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    {L : RankedTree A -> Prop} (hL : InDPWkA A k L) : InFOposDTC A k L := by
  cases lemma5_2_dpwkA_subseteq_foPosDTC_local hk hL with
  | intro phi hphi => exact Exists.intro phi (And.intro hphi.2.1 hphi.2.2.2)

/-- Lemma 5.2 (p. 13): `DPW_k A <= FO+DTC^k` for `k >= 1`. -/
theorem lemma5_2_dpwkA_subseteq_foDTC {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    {L : RankedTree A -> Prop} (hL : InDPWkA A k L) : InFODTC A k L := by
  cases lemma5_2_dpwkA_subseteq_foPosDTC hk hL with
  | intro phi hphi => exact Exists.intro phi (And.intro hphi.1.1 hphi.2)

/-- Strong positive local Lemma 5.2 for nondeterministic automata: every `NPW_k A` language
(`k >= 1`) is definable by a local, positive, NNF transitive-closure sentence. -/
theorem lemma5_2_npwkA_subseteq_foPosTC_local {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    {L : RankedTree A -> Prop} (hL : InNPWkA A k L) :
    Exists fun phi : Formula A k 0 =>
      IsLocal phi /\ IsPosTC true phi /\ IsNNFPosTC phi /\ forall t, FormulaLang phi t <-> L t := by
  by_cases hA : 0 < A.numSyms
  . cases hL with | intro M hM =>
      let S := stratifyNPWA hA hk M
      have hfrag := acceptSentence_fragments S
      refine Exists.intro (acceptSentence S)
        (And.intro hfrag.2.2.1 (And.intro hfrag.1 (And.intro hfrag.2.1 (fun t =>
          (acceptSentence_equiv S t).trans ((stratifyNPWA_accepts_iff hA hk M t).trans (hM t))))))
  . refine Exists.intro .ff (And.intro trivial (And.intro trivial (And.intro trivial ?_)))
    intro t; exact Fin.elim0 (Fin.mk t.rootLabel.val (by have := t.rootLabel.isLt; omega))

/-- Positive nondeterministic inclusion (p. 14): `NPW_k A <= FO+posTC^k` for `k >= 1`. -/
theorem lemma5_2_npwkA_subseteq_foPosTC {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    {L : RankedTree A -> Prop} (hL : InNPWkA A k L) : InFOposTC A k L := by
  cases lemma5_2_npwkA_subseteq_foPosTC_local hk hL with
  | intro phi hphi => exact Exists.intro phi (And.intro hphi.2.1 hphi.2.2.2)

/-- Theorem 5.5 inclusion (p. 14): `NPW_k A <= FO+TC^k` for `k >= 1`. -/
theorem lemma5_2_npwkA_subseteq_foTC {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    {L : RankedTree A -> Prop} (hL : InNPWkA A k L) : InFOTC A k L := by
  cases lemma5_2_npwkA_subseteq_foPosTC hk hL with
  | intro phi hphi => exact Exists.intro phi hphi.2

/-! ## Section 4: Guarded Deterministic Root-Accept Normalization (`normalizeDet`) -/

/-- Total state count for guarded deterministic root-accept normalization `normalizeDet`. -/
def ndNumStates (A : RankedAlphabet) (k NS : Nat) : Nat :=
  NS + NS * (A.maxRank + A.numSyms + 1) + k * A.maxRank + 2

/-- Original state `q` inside `normalizeDet`. -/
def ndOrig (A : RankedAlphabet) (k NS : Nat) (q : Fin NS) : Fin (ndNumStates A k NS) :=
  Fin.mk q.val (by unfold ndNumStates; have := q.isLt; omega)

/-- Helper bound: `q * G + r < NS * G` whenever `q < NS` and `r < G`. -/
theorem mul_add_lt_mul {q NS r G : Nat} (hq : q < NS) (hr : r < G) : q * G + r < NS * G := by
  have h1 : q + 1 <= NS := hq
  have h2 : (q + 1) * G <= NS * G := Nat.mul_le_mul_right G h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- Guard state testing `chno_{i, j}` for `up`-headed accepting state `q`. -/
def ndUp (A : RankedAlphabet) (k NS : Nat) (q : Fin NS) (j : Fin A.maxRank) :
    Fin (ndNumStates A k NS) :=
  Fin.mk (NS + q.val * (A.maxRank + A.numSyms + 1) + j.val) (by
    unfold ndNumStates
    have := mul_add_lt_mul q.isLt (by have := j.isLt; omega : j.val < A.maxRank + A.numSyms + 1)
    omega)

/-- Guard state testing `lab_{i, s}` for `down`-headed accepting state `q`. -/
def ndDown (A : RankedAlphabet) (k NS : Nat) (q : Fin NS) (s : Fin A.numSyms) :
    Fin (ndNumStates A k NS) :=
  Fin.mk (NS + q.val * (A.maxRank + A.numSyms + 1) + A.maxRank + s.val) (by
    unfold ndNumStates
    have := mul_add_lt_mul q.isLt
      (by have := s.isLt; omega : A.maxRank + s.val < A.maxRank + A.numSyms + 1)
    omega)

/-- Execution state for deferred `up`/`down` operation of accepting state `q`. -/
def ndExec (A : RankedAlphabet) (k NS : Nat) (q : Fin NS) : Fin (ndNumStates A k NS) :=
  Fin.mk (NS + q.val * (A.maxRank + A.numSyms + 1) + A.maxRank + A.numSyms) (by
    unfold ndNumStates
    have := mul_add_lt_mul q.isLt (by omega : A.maxRank + A.numSyms < A.maxRank + A.numSyms + 1)
    omega)

/-- Shared root-check state `idx <= k * A.maxRank` in `normalizeDet`. -/
def ndRoot (A : RankedAlphabet) (k NS : Nat) (idx : Fin (k * A.maxRank + 1)) :
    Fin (ndNumStates A k NS) :=
  Fin.mk (NS + NS * (A.maxRank + A.numSyms + 1) + idx.val) (by
    unfold ndNumStates; have := idx.isLt; omega)

/-- Unique halting accepting state `q_acc_final` in `normalizeDet`. -/
def ndAcc (A : RankedAlphabet) (k NS : Nat) : Fin (ndNumStates A k NS) :=
  Fin.mk (NS + NS * (A.maxRank + A.numSyms + 1) + k * A.maxRank + 1) (by
    unfold ndNumStates; omega)

/-- Complementary 1-step `nop` pair (`lab_{h0, s0}` / `~lab_{h0, s0}`). -/
def ndNop {A : RankedAlphabet} {k N P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (src dst : Fin N) : List (PebInstr A k N P) :=
  [ PebInstr.mk src (.posTest (.lab (Fin.mk 0 hk) (Fin.mk 0 hA))) dst,
    PebInstr.mk src (.negTest (.lab (Fin.mk 0 hk) (Fin.mk 0 hA))) dst ]

/-- Deterministic `up`-guard chain for accepting state `q` with single outgoing `(q, up i, dst)`. -/
def ndUpChain {A : RankedAlphabet} {k NS P : Nat} (q : Fin NS) (i : Fin k) (dst : Fin NS) :
    List (PebInstr A k (ndNumStates A k NS) P) :=
  ((List.finRange A.maxRank).flatMap fun j =>
    let next := if hj : j.val + 1 < A.maxRank then ndUp A k NS q (Fin.mk (j.val + 1) hj)
                else ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _))
    [ PebInstr.mk (ndUp A k NS q j) (.posTest (.chno i j)) (ndExec A k NS q),
      PebInstr.mk (ndUp A k NS q j) (.negTest (.chno i j)) next ]) ++
  [PebInstr.mk (ndExec A k NS q) (.op (.up i)) (ndOrig A k NS dst)]

/-- Deterministic `down`-guard chain for accepting state `q` with single outgoing `(q, down i j, dst)`. -/
def ndDownChain {A : RankedAlphabet} {k NS P : Nat} (q : Fin NS) (i : Fin k) (j : Fin A.maxRank)
    (dst : Fin NS) : List (PebInstr A k (ndNumStates A k NS) P) :=
  ((List.finRange A.numSyms).flatMap fun s =>
    let yes := if j.val < A.rank s then ndExec A k NS q
               else ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _))
    let next := if hs : s.val + 1 < A.numSyms then ndDown A k NS q (Fin.mk (s.val + 1) hs)
                else ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _))
    [ PebInstr.mk (ndDown A k NS q s) (.posTest (.lab i s)) yes,
      PebInstr.mk (ndDown A k NS q s) (.negTest (.lab i s)) next ]) ++
  [PebInstr.mk (ndExec A k NS q) (.op (.down i j)) (ndOrig A k NS dst)]

/-- Per-state guarded deterministic instructions for state `q` of `S`. -/
def ndForState {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (S : PreStratifiedNPWA A k) (q : Fin S.M.numStates) :
    List (PebInstr A k (ndNumStates A k S.M.numStates) S.M.numPebbles) :=
  let NS := S.M.numStates
  let outs := (dedupList S.M.instrs).filter fun ins => decide (ins.src = q)
  let root0 := ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _))
  match S.M.acc q with
  | false =>
    outs.map fun ins => PebInstr.mk (ndOrig A k NS ins.src) ins.lbl (ndOrig A k NS ins.dst)
  | true =>
    match outs with
    | [] => ndNop hA hk (ndOrig A k NS q) root0
    | [ins] =>
      match ins.lbl with
      | .op (.up i) =>
        if hmr : 0 < A.maxRank then
          ndNop hA hk (ndOrig A k NS q) (ndUp A k NS q (Fin.mk 0 hmr)) ++ ndUpChain q i ins.dst
        else ndNop hA hk (ndOrig A k NS q) root0
      | .op (.down i j) =>
        ndNop hA hk (ndOrig A k NS q) (ndDown A k NS q (Fin.mk 0 hA)) ++ ndDownChain q i j ins.dst
      | .op (.drop i x) =>
        [PebInstr.mk (ndOrig A k NS q) (.op (.drop i x)) (ndOrig A k NS ins.dst)]
      | .op (.retrieve _) => ndNop hA hk (ndOrig A k NS q) root0
      | .posTest tst =>
        [ PebInstr.mk (ndOrig A k NS q) (.posTest tst) (ndOrig A k NS ins.dst),
          PebInstr.mk (ndOrig A k NS q) (.negTest tst) root0 ]
      | .negTest tst =>
        [ PebInstr.mk (ndOrig A k NS q) (.negTest tst) (ndOrig A k NS ins.dst),
          PebInstr.mk (ndOrig A k NS q) (.posTest tst) root0 ]
    | _ :: _ :: _ =>
      outs.map fun ins => PebInstr.mk (ndOrig A k NS ins.src) ins.lbl (ndOrig A k NS ins.dst)

/-- Shared deterministic root-check chain instructions for `normalizeDet`. -/
def ndRootInstrs {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (NS P : Nat) :
    List (PebInstr A k (ndNumStates A k NS) P) :=
  let R := k * A.maxRank
  let chain :=
    if hmr : 0 < A.maxRank then
      (List.finRange R).map fun idx =>
        let h : Fin k := Fin.mk (idx.val / A.maxRank)
          (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm k A.maxRank)))
        let j : Fin A.maxRank := Fin.mk (idx.val % A.maxRank) (Nat.mod_lt _ hmr)
        PebInstr.mk (ndRoot A k NS (Fin.mk idx.val (Nat.lt_succ_of_lt idx.isLt)))
          (.negTest (.chno h j))
          (ndRoot A k NS (Fin.mk (idx.val + 1) (Nat.succ_lt_succ idx.isLt)))
    else []
  chain ++ ndNop hA hk (ndRoot A k NS (Fin.mk R (Nat.lt_succ_self R))) (ndAcc A k NS)

/-- Full instruction list of `normalizeDet`. -/
def normalizeDetInstrs {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (S : PreStratifiedNPWA A k) :
    List (PebInstr A k (ndNumStates A k S.M.numStates) S.M.numPebbles) :=
  ((List.finRange S.M.numStates).flatMap fun q => ndForState hA hk S q) ++
    ndRootInstrs hA hk S.M.numStates S.M.numPebbles

/-- Underlying `NPWA` of guarded deterministic root-accept normalizer `normalizeDet`. -/
def normalizeDetRaw {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (S : PreStratifiedNPWA A k) : NPWA A k where
  numStates := ndNumStates A k S.M.numStates
  numPebbles := S.M.numPebbles
  init := ndOrig A k S.M.numStates S.M.init
  acc := fun st => decide (st.val = S.M.numStates + S.M.numStates * (A.maxRank + A.numSyms + 1) + k * A.maxRank + 1)
  instrs := normalizeDetInstrs hA hk S

/-- Depth assignment for `normalizeDetRaw`: original states keep `S.depth`, new guard/root/acc
states all reside at depth `0`. -/
def normalizeDetDepth {A : RankedAlphabet} {k : Nat} (S : PreStratifiedNPWA A k)
    (st : Fin (ndNumStates A k S.M.numStates)) : Nat :=
  if h : st.val < S.M.numStates then S.depth (Fin.mk st.val h) else 0

/-- Source ownership lemma for `ndForState`: every instruction emitted for `q` has source either
`ndOrig q`, or in `q`'s guard slice `[NS + q*G, NS + (q+1)*G)`. -/
theorem mem_ndForState_src_owner {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (S : PreStratifiedNPWA A k) (q : Fin S.M.numStates)
    (ins : PebInstr A k (ndNumStates A k S.M.numStates) S.M.numPebbles)
    (hm : Membership.mem (ndForState hA hk S q) ins) :
    let NS := S.M.numStates
    let G := A.maxRank + A.numSyms + 1
    ins.src.val = q.val \/ (NS + q.val * G <= ins.src.val /\ ins.src.val < NS + (q.val + 1) * G) := by
  let NS := S.M.numStates
  let G := A.maxRank + A.numSyms + 1
  have hMapOrig : forall (xs : List (PebInstr A k NS S.M.numPebbles)),
      (forall o, Membership.mem xs o -> o.src = q) ->
      Membership.mem (xs.map fun o => PebInstr.mk (ndOrig A k NS o.src) o.lbl (ndOrig A k NS o.dst)) ins ->
      ins.src.val = q.val := fun xs hq hmx => by
    cases List.mem_map.mp hmx with | intro o ho =>
      rw [<- ho.2]; dsimp only [ndOrig]; exact congrArg Fin.val (hq o ho.1)
  have hNopSrc : forall (dst : Fin (ndNumStates A k NS)),
      Membership.mem (ndNop (P := S.M.numPebbles) hA hk (ndOrig A k NS q) dst) ins ->
      ins.src.val = q.val := fun dst hn => by
    unfold ndNop at hn
    cases List.mem_cons.mp hn with
    | inl h1 => rw [h1]; rfl
    | inr h2 => rw [List.mem_singleton.mp h2]; rfl
  have hUpSrc : forall (i : Fin k) (dst : Fin NS),
      Membership.mem (ndUpChain (P := S.M.numPebbles) q i dst) ins ->
      NS + q.val * G <= ins.src.val /\ ins.src.val < NS + (q.val + 1) * G := fun i dst hu => by
    unfold ndUpChain at hu
    cases List.mem_append.mp hu with
    | inl h1 =>
      cases List.mem_flatMap.mp h1 with | intro j hj =>
        cases List.mem_cons.mp hj.2 with
        | inl ha =>
          rw [ha]; dsimp only [ndUp, NS, G]
          rw [Nat.add_mul, Nat.one_mul]; have := j.isLt; omega
        | inr hb =>
          rw [List.mem_singleton.mp hb]; dsimp only [ndUp, NS, G]
          rw [Nat.add_mul, Nat.one_mul]; have := j.isLt; omega
    | inr h2 =>
      rw [List.mem_singleton.mp h2]; dsimp only [ndExec, NS, G]
      rw [Nat.add_mul, Nat.one_mul]; omega
  have hDownSrc : forall (i : Fin k) (j : Fin A.maxRank) (dst : Fin NS),
      Membership.mem (ndDownChain (P := S.M.numPebbles) q i j dst) ins ->
      NS + q.val * G <= ins.src.val /\ ins.src.val < NS + (q.val + 1) * G := fun i j dst hd => by
    unfold ndDownChain at hd
    cases List.mem_append.mp hd with
    | inl h1 =>
      cases List.mem_flatMap.mp h1 with | intro s hs =>
        cases List.mem_cons.mp hs.2 with
        | inl ha =>
          rw [ha]; dsimp only [ndDown, NS, G]
          rw [Nat.add_mul, Nat.one_mul]; have := s.isLt; omega
        | inr hb =>
          rw [List.mem_singleton.mp hb]; dsimp only [ndDown, NS, G]
          rw [Nat.add_mul, Nat.one_mul]; have := s.isLt; omega
    | inr h2 =>
      rw [List.mem_singleton.mp h2]; dsimp only [ndExec, NS, G]
      rw [Nat.add_mul, Nat.one_mul]; omega
  unfold ndForState at hm
  dsimp only at hm
  cases hacc : S.M.acc q with
  | false =>
    rw [hacc] at hm; dsimp only at hm
    exact Or.inl (hMapOrig _ (fun o ho => of_decide_eq_true (List.mem_filter.mp ho).2) hm)
  | true =>
    rw [hacc] at hm; dsimp only at hm
    generalize houts : ((dedupList S.M.instrs).filter fun ins => decide (ins.src = q)) = outs at hm
    cases outs with
    | nil => exact Or.inl (hNopSrc _ hm)
    | cons o1 tl =>
      cases tl with
      | nil =>
        dsimp only at hm
        cases hl : o1.lbl with
        | op op1 =>
          rw [hl] at hm
          cases op1 with
          | up i =>
            dsimp only at hm
            by_cases hmr : 0 < A.maxRank
            . simp only [hmr, dite_true] at hm
              cases List.mem_append.mp hm with
              | inl h1 => exact Or.inl (hNopSrc _ h1)
              | inr h2 => exact Or.inr (hUpSrc i o1.dst h2)
            . simp only [hmr, dite_false] at hm; exact Or.inl (hNopSrc _ hm)
          | down i j =>
            dsimp only at hm
            cases List.mem_append.mp hm with
            | inl h1 => exact Or.inl (hNopSrc _ h1)
            | inr h2 => exact Or.inr (hDownSrc i j o1.dst h2)
          | drop i x =>
            dsimp only at hm; rw [List.mem_singleton.mp hm]; exact Or.inl rfl
          | retrieve _ =>
            dsimp only at hm; exact Or.inl (hNopSrc _ hm)
        | posTest tst =>
          rw [hl] at hm; dsimp only at hm
          cases List.mem_cons.mp hm with
          | inl h1 => rw [h1]; exact Or.inl rfl
          | inr h2 => rw [List.mem_singleton.mp h2]; exact Or.inl rfl
        | negTest tst =>
          rw [hl] at hm; dsimp only at hm
          cases List.mem_cons.mp hm with
          | inl h1 => rw [h1]; exact Or.inl rfl
          | inr h2 => rw [List.mem_singleton.mp h2]; exact Or.inl rfl
      | cons o2 rest =>
        refine Or.inl (hMapOrig _ (fun o ho => ?_) hm)
        rw [<- houts] at ho; exact of_decide_eq_true (List.mem_filter.mp ho).2

/-- Source ownership lemma for `ndRootInstrs`: every instruction has source in the root-check slice
`[NS + NS*G, NS + NS*G + k*maxRank]`. -/
theorem mem_ndRootInstrs_src_range {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (NS P : Nat) (ins : PebInstr A k (ndNumStates A k NS) P)
    (hm : Membership.mem (ndRootInstrs hA hk NS P) ins) :
    let base := NS + NS * (A.maxRank + A.numSyms + 1)
    base <= ins.src.val /\ ins.src.val <= base + k * A.maxRank := by
  unfold ndRootInstrs at hm
  cases List.mem_append.mp hm with
  | inl hc =>
    dsimp only at hc
    by_cases hmr : 0 < A.maxRank
    . simp only [hmr, dite_true] at hc
      cases List.mem_map.mp hc with | intro idx hidx =>
        rw [<- hidx.2]; dsimp only [ndRoot]; have := idx.isLt; omega
    . simp only [hmr, dite_false] at hc; cases hc
  | inr ht =>
    unfold ndNop at ht
    cases List.mem_cons.mp ht with
    | inl h1 => rw [h1]; dsimp only [ndRoot]; omega
    | inr h2 => rw [List.mem_singleton.mp h2]; dsimp only [ndRoot]; omega

/-- Determinism of `ndNop`: any two distinct instructions in `ndNop` are complementary. -/
theorem ndNop_det {A : RankedAlphabet} {k N P : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (src dst : Fin N) {i1 i2 : PebInstr A k N P}
    (h1 : Membership.mem (ndNop hA hk src dst) i1)
    (h2 : Membership.mem (ndNop hA hk src dst) i2) (hne : Not (i1 = i2)) :
    PebLabel.IsComplement i1.lbl i2.lbl := by
  unfold ndNop at h1 h2
  cases List.mem_cons.mp h1 with
  | inl ha1 =>
    cases List.mem_cons.mp h2 with
    | inl ha2 => exact absurd (ha1.trans ha2.symm) hne
    | inr hb2 => rw [ha1, List.mem_singleton.mp hb2]; exact rfl
  | inr hb1 =>
    cases List.mem_cons.mp h2 with
    | inl ha2 => rw [List.mem_singleton.mp hb1, ha2]; exact rfl
    | inr hb2 => exact absurd ((List.mem_singleton.mp hb1).trans (List.mem_singleton.mp hb2).symm) hne

/-- Determinism within `ndUpChain`. -/
theorem ndUpChain_det {A : RankedAlphabet} {k NS P : Nat} (q : Fin NS) (i : Fin k) (dst : Fin NS)
    {i1 i2 : PebInstr A k (ndNumStates A k NS) P}
    (h1 : Membership.mem (ndUpChain q i dst) i1) (h2 : Membership.mem (ndUpChain q i dst) i2)
    (hsrc : i1.src = i2.src) (hne : Not (i1 = i2)) : PebLabel.IsComplement i1.lbl i2.lbl := by
  unfold ndUpChain at h1 h2
  have hhv := congrArg Fin.val hsrc
  cases List.mem_append.mp h1 with
  | inl ha1 =>
    cases List.mem_flatMap.mp ha1 with | intro j1 hj1 =>
      cases List.mem_append.mp h2 with
      | inl ha2 =>
        cases List.mem_flatMap.mp ha2 with | intro j2 hj2 =>
          have hjEq : j1 = j2 := by
            have hs1 : i1.src = ndUp A k NS q j1 := by
              cases List.mem_cons.mp hj1.2 with
              | inl e => rw [e]
              | inr e => rw [List.mem_singleton.mp e]
            have hs2 : i2.src = ndUp A k NS q j2 := by
              cases List.mem_cons.mp hj2.2 with
              | inl e => rw [e]
              | inr e => rw [List.mem_singleton.mp e]
            rw [hs1, hs2] at hhv; dsimp only [ndUp] at hhv; exact Fin.ext (by omega)
          subst hjEq
          cases List.mem_cons.mp hj1.2 with
          | inl e1 =>
            cases List.mem_cons.mp hj2.2 with
            | inl e2 => exact absurd (e1.trans e2.symm) hne
            | inr e2 => rw [e1, List.mem_singleton.mp e2]; exact rfl
          | inr e1 =>
            cases List.mem_cons.mp hj2.2 with
            | inl e2 => rw [List.mem_singleton.mp e1, e2]; exact rfl
            | inr e2 => exact absurd ((List.mem_singleton.mp e1).trans (List.mem_singleton.mp e2).symm) hne
      | inr hb2 =>
        rw [List.mem_singleton.mp hb2] at hhv
        cases List.mem_cons.mp hj1.2 with
        | inl e1 => rw [e1] at hhv; dsimp only [ndUp, ndExec] at hhv; have := j1.isLt; omega
        | inr e1 => rw [List.mem_singleton.mp e1] at hhv; dsimp only [ndUp, ndExec] at hhv; have := j1.isLt; omega
  | inr hb1 =>
    cases List.mem_append.mp h2 with
    | inl ha2 =>
      rw [List.mem_singleton.mp hb1] at hhv
      cases List.mem_flatMap.mp ha2 with | intro j2 hj2 =>
        cases List.mem_cons.mp hj2.2 with
        | inl e2 => rw [e2] at hhv; dsimp only [ndUp, ndExec] at hhv; have := j2.isLt; omega
        | inr e2 => rw [List.mem_singleton.mp e2] at hhv; dsimp only [ndUp, ndExec] at hhv; have := j2.isLt; omega
    | inr hb2 => exact absurd ((List.mem_singleton.mp hb1).trans (List.mem_singleton.mp hb2).symm) hne

/-- Determinism within `ndDownChain`. -/
theorem ndDownChain_det {A : RankedAlphabet} {k NS P : Nat} (q : Fin NS) (i : Fin k)
    (j : Fin A.maxRank) (dst : Fin NS) {i1 i2 : PebInstr A k (ndNumStates A k NS) P}
    (h1 : Membership.mem (ndDownChain q i j dst) i1) (h2 : Membership.mem (ndDownChain q i j dst) i2)
    (hsrc : i1.src = i2.src) (hne : Not (i1 = i2)) : PebLabel.IsComplement i1.lbl i2.lbl := by
  unfold ndDownChain at h1 h2
  have hhv := congrArg Fin.val hsrc
  cases List.mem_append.mp h1 with
  | inl ha1 =>
    cases List.mem_flatMap.mp ha1 with | intro s1 hs1 =>
      cases List.mem_append.mp h2 with
      | inl ha2 =>
        cases List.mem_flatMap.mp ha2 with | intro s2 hs2 =>
          have hsEq : s1 = s2 := by
            have hq1 : i1.src = ndDown A k NS q s1 := by
              cases List.mem_cons.mp hs1.2 with
              | inl e => rw [e]
              | inr e => rw [List.mem_singleton.mp e]
            have hq2 : i2.src = ndDown A k NS q s2 := by
              cases List.mem_cons.mp hs2.2 with
              | inl e => rw [e]
              | inr e => rw [List.mem_singleton.mp e]
            rw [hq1, hq2] at hhv; dsimp only [ndDown] at hhv; exact Fin.ext (by omega)
          subst hsEq
          cases List.mem_cons.mp hs1.2 with
          | inl e1 =>
            cases List.mem_cons.mp hs2.2 with
            | inl e2 => exact absurd (e1.trans e2.symm) hne
            | inr e2 => rw [e1, List.mem_singleton.mp e2]; exact rfl
          | inr e1 =>
            cases List.mem_cons.mp hs2.2 with
            | inl e2 => rw [List.mem_singleton.mp e1, e2]; exact rfl
            | inr e2 => exact absurd ((List.mem_singleton.mp e1).trans (List.mem_singleton.mp e2).symm) hne
      | inr hb2 =>
        rw [List.mem_singleton.mp hb2] at hhv
        cases List.mem_cons.mp hs1.2 with
        | inl e1 => rw [e1] at hhv; dsimp only [ndDown, ndExec] at hhv; have := s1.isLt; omega
        | inr e1 => rw [List.mem_singleton.mp e1] at hhv; dsimp only [ndDown, ndExec] at hhv; have := s1.isLt; omega
  | inr hb1 =>
    cases List.mem_append.mp h2 with
    | inl ha2 =>
      rw [List.mem_singleton.mp hb1] at hhv
      cases List.mem_flatMap.mp ha2 with | intro s2 hs2 =>
        cases List.mem_cons.mp hs2.2 with
        | inl e2 => rw [e2] at hhv; dsimp only [ndDown, ndExec] at hhv; have := s2.isLt; omega
        | inr e2 => rw [List.mem_singleton.mp e2] at hhv; dsimp only [ndDown, ndExec] at hhv; have := s2.isLt; omega
    | inr hb2 => exact absurd ((List.mem_singleton.mp hb1).trans (List.mem_singleton.mp hb2).symm) hne

/-- Determinism of `normalizeDetRaw` whenever `S.M.IsDet`. -/
theorem normalizeDetRaw_isDet {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    {S : PreStratifiedNPWA A k} (hdet : S.M.IsDet) : (normalizeDetRaw hA hk S).IsDet := by
  let NS := S.M.numStates
  let G := A.maxRank + A.numSyms + 1
  have hMapDet : forall (q : Fin NS) (xs : List (PebInstr A k NS S.M.numPebbles)),
      (forall o, Membership.mem xs o -> Membership.mem S.M.instrs o) ->
      forall i1 i2,
        Membership.mem (xs.map fun o => PebInstr.mk (ndOrig A k NS o.src) o.lbl (ndOrig A k NS o.dst)) i1 ->
        Membership.mem (xs.map fun o => PebInstr.mk (ndOrig A k NS o.src) o.lbl (ndOrig A k NS o.dst)) i2 ->
        i1.src = i2.src -> Not (i1 = i2) -> PebLabel.IsComplement i1.lbl i2.lbl :=
    fun _ xs hsub i1 i2 hm1 hm2 hsrc hne => by
      cases List.mem_map.mp hm1 with | intro o1 ho1 =>
        cases List.mem_map.mp hm2 with | intro o2 ho2 =>
          rw [<- ho1.2, <- ho2.2] at hsrc hne |-
          have hsrcV := congrArg Fin.val hsrc
          dsimp only [ndOrig] at hsrcV
          have hsrc' : o1.src = o2.src := Fin.ext hsrcV
          have hne' : Not (o1 = o2) := fun he => hne (by rw [he])
          exact hdet o1 o2 (hsub o1 ho1.1) (hsub o2 ho2.1) hsrc' hne'
  intro i1 i2 hm1 hm2 hsrc hne
  change Membership.mem (normalizeDetInstrs hA hk S) i1 at hm1
  change Membership.mem (normalizeDetInstrs hA hk S) i2 at hm2
  unfold normalizeDetInstrs at hm1 hm2
  have hhv := congrArg Fin.val hsrc
  cases List.mem_append.mp hm1 with
  | inl hb1 =>
    cases List.mem_flatMap.mp hb1 with | intro q1 hq1 =>
      have ho1 := mem_ndForState_src_owner hA hk S q1 i1 hq1.2
      cases List.mem_append.mp hm2 with
      | inr hr2 =>
        have hrr2 := mem_ndRootInstrs_src_range hA hk NS S.M.numPebbles i2 hr2
        cases ho1 with
        | inl h1 => have := q1.isLt; omega
        | inr h1 =>
          have hle : (q1.val + 1) * G <= NS * G := Nat.mul_le_mul_right G q1.isLt
          dsimp only [NS, G] at h1 hle hrr2; omega
      | inl hb2 =>
        cases List.mem_flatMap.mp hb2 with | intro q2 hq2 =>
          have ho2 := mem_ndForState_src_owner hA hk S q2 i2 hq2.2
          have hqEq : q1 = q2 := by
            cases ho1 with
            | inl ha1 =>
              cases ho2 with
              | inl ha2 => exact Fin.ext (by omega)
              | inr ha2 => have := q1.isLt; omega
            | inr ha1 =>
              cases ho2 with
              | inl ha2 => have := q2.isLt; omega
              | inr ha2 =>
                have hlt1 : i1.src.val - NS < (q1.val + 1) * G := by dsimp only [NS, G]; omega
                have hge1 : q1.val * G <= i1.src.val - NS := by dsimp only [NS, G]; omega
                have hlt2 : i2.src.val - NS < (q2.val + 1) * G := by dsimp only [NS, G]; omega
                have hge2 : q2.val * G <= i2.src.val - NS := by dsimp only [NS, G]; omega
                have hGpos : 0 < G := by dsimp only [G]; omega
                have hd1 : (i1.src.val - NS) / G = q1.val := by
                  have h1 : i1.src.val - NS = q1.val * G + (i1.src.val - NS - q1.val * G) := by omega
                  have h2 : i1.src.val - NS - q1.val * G < G := by
                    rw [Nat.add_mul, Nat.one_mul] at hlt1; omega
                  rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hGpos, Nat.div_eq_of_lt h2, Nat.zero_add]
                have hd2 : (i2.src.val - NS) / G = q2.val := by
                  have h1 : i2.src.val - NS = q2.val * G + (i2.src.val - NS - q2.val * G) := by omega
                  have h2 : i2.src.val - NS - q2.val * G < G := by
                    rw [Nat.add_mul, Nat.one_mul] at hlt2; omega
                  rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hGpos, Nat.div_eq_of_lt h2, Nat.zero_add]
                exact Fin.ext (hd1.symm.trans ((by rw [hhv] : (i1.src.val - NS) / G = (i2.src.val - NS) / G).trans hd2))
          subst hqEq
          have hf1 := hq1.2; have hf2 := hq2.2
          unfold ndForState at hf1 hf2; dsimp only at hf1 hf2
          cases hacc : S.M.acc q1 with
          | false =>
            rw [hacc] at hf1 hf2; dsimp only at hf1 hf2
            exact hMapDet q1 _ (fun o ho => (mem_dedupList_iff o S.M.instrs).mp (List.mem_filter.mp ho).1)
              i1 i2 hf1 hf2 hsrc hne
          | true =>
            rw [hacc] at hf1 hf2; dsimp only at hf1 hf2
            generalize houts : ((dedupList S.M.instrs).filter fun ins => decide (ins.src = q1)) = outs at hf1 hf2
            cases outs with
            | nil => exact ndNop_det hA hk _ _ hf1 hf2 hne
            | cons o1 tl =>
              cases tl with
              | nil =>
                dsimp only at hf1 hf2
                cases hl : o1.lbl with
                | op op1 =>
                  rw [hl] at hf1 hf2
                  cases op1 with
                  | up i =>
                    dsimp only at hf1 hf2
                    by_cases hmr : 0 < A.maxRank
                    . simp only [hmr, dite_true] at hf1 hf2
                      cases List.mem_append.mp hf1 with
                      | inl hn1 =>
                        cases List.mem_append.mp hf2 with
                        | inl hn2 => exact ndNop_det hA hk _ _ hn1 hn2 hne
                        | inr hc2 =>
                          have h1s : i1.src.val = q1.val := by
                            unfold ndNop at hn1
                            cases List.mem_cons.mp hn1 with
                            | inl e => rw [e]; rfl
                            | inr e => rw [List.mem_singleton.mp e]; rfl
                          have h2s : NS <= i2.src.val := by
                            unfold ndUpChain at hc2
                            cases List.mem_append.mp hc2 with
                            | inl ha => cases List.mem_flatMap.mp ha with | intro j hj =>
                                cases List.mem_cons.mp hj.2 with
                                | inl e => rw [e]; dsimp only [ndUp]; omega
                                | inr e => rw [List.mem_singleton.mp e]; dsimp only [ndUp]; omega
                            | inr hb => rw [List.mem_singleton.mp hb]; dsimp only [ndExec]; omega
                          have := q1.isLt; omega
                      | inr hc1 =>
                        cases List.mem_append.mp hf2 with
                        | inl hn2 =>
                          have h2s : i2.src.val = q1.val := by
                            unfold ndNop at hn2
                            cases List.mem_cons.mp hn2 with
                            | inl e => rw [e]; rfl
                            | inr e => rw [List.mem_singleton.mp e]; rfl
                          have h1s : NS <= i1.src.val := by
                            unfold ndUpChain at hc1
                            cases List.mem_append.mp hc1 with
                            | inl ha => cases List.mem_flatMap.mp ha with | intro j hj =>
                                cases List.mem_cons.mp hj.2 with
                                | inl e => rw [e]; dsimp only [ndUp]; omega
                                | inr e => rw [List.mem_singleton.mp e]; dsimp only [ndUp]; omega
                            | inr hb => rw [List.mem_singleton.mp hb]; dsimp only [ndExec]; omega
                          have := q1.isLt; omega
                        | inr hc2 => exact ndUpChain_det q1 i o1.dst hc1 hc2 hsrc hne
                    . simp only [hmr, dite_false] at hf1 hf2; exact ndNop_det hA hk _ _ hf1 hf2 hne
                  | down i j =>
                    dsimp only at hf1 hf2
                    cases List.mem_append.mp hf1 with
                    | inl hn1 =>
                      cases List.mem_append.mp hf2 with
                      | inl hn2 => exact ndNop_det hA hk _ _ hn1 hn2 hne
                      | inr hc2 =>
                        have h1s : i1.src.val = q1.val := by
                          unfold ndNop at hn1
                          cases List.mem_cons.mp hn1 with
                          | inl e => rw [e]; rfl
                          | inr e => rw [List.mem_singleton.mp e]; rfl
                        have h2s : NS <= i2.src.val := by
                          unfold ndDownChain at hc2
                          cases List.mem_append.mp hc2 with
                          | inl ha => cases List.mem_flatMap.mp ha with | intro s hs =>
                              cases List.mem_cons.mp hs.2 with
                              | inl e => rw [e]; dsimp only [ndDown]; omega
                              | inr e => rw [List.mem_singleton.mp e]; dsimp only [ndDown]; omega
                          | inr hb => rw [List.mem_singleton.mp hb]; dsimp only [ndExec]; omega
                        have := q1.isLt; omega
                    | inr hc1 =>
                      cases List.mem_append.mp hf2 with
                      | inl hn2 =>
                        have h2s : i2.src.val = q1.val := by
                          unfold ndNop at hn2
                          cases List.mem_cons.mp hn2 with
                          | inl e => rw [e]; rfl
                          | inr e => rw [List.mem_singleton.mp e]; rfl
                        have h1s : NS <= i1.src.val := by
                          unfold ndDownChain at hc1
                          cases List.mem_append.mp hc1 with
                          | inl ha => cases List.mem_flatMap.mp ha with | intro s hs =>
                              cases List.mem_cons.mp hs.2 with
                              | inl e => rw [e]; dsimp only [ndDown]; omega
                              | inr e => rw [List.mem_singleton.mp e]; dsimp only [ndDown]; omega
                          | inr hb => rw [List.mem_singleton.mp hb]; dsimp only [ndExec]; omega
                        have := q1.isLt; omega
                      | inr hc2 => exact ndDownChain_det q1 i j o1.dst hc1 hc2 hsrc hne
                  | drop _ _ =>
                    dsimp only at hf1 hf2
                    exact absurd ((List.mem_singleton.mp hf1).trans (List.mem_singleton.mp hf2).symm) hne
                  | retrieve _ =>
                    dsimp only at hf1 hf2; exact ndNop_det hA hk _ _ hf1 hf2 hne
                | posTest tst =>
                  rw [hl] at hf1 hf2; dsimp only at hf1 hf2
                  cases List.mem_cons.mp hf1 with
                  | inl e1 =>
                    cases List.mem_cons.mp hf2 with
                    | inl e2 => exact absurd (e1.trans e2.symm) hne
                    | inr e2 => rw [e1, List.mem_singleton.mp e2]; exact rfl
                  | inr e1 =>
                    cases List.mem_cons.mp hf2 with
                    | inl e2 => rw [List.mem_singleton.mp e1, e2]; exact rfl
                    | inr e2 => exact absurd ((List.mem_singleton.mp e1).trans (List.mem_singleton.mp e2).symm) hne
                | negTest tst =>
                  rw [hl] at hf1 hf2; dsimp only at hf1 hf2
                  cases List.mem_cons.mp hf1 with
                  | inl e1 =>
                    cases List.mem_cons.mp hf2 with
                    | inl e2 => exact absurd (e1.trans e2.symm) hne
                    | inr e2 => rw [e1, List.mem_singleton.mp e2]; exact rfl
                  | inr e1 =>
                    cases List.mem_cons.mp hf2 with
                    | inl e2 => rw [List.mem_singleton.mp e1, e2]; exact rfl
                    | inr e2 => exact absurd ((List.mem_singleton.mp e1).trans (List.mem_singleton.mp e2).symm) hne
              | cons o2 rest =>
                exact hMapDet q1 _ (fun o ho => by
                  rw [<- houts] at ho; exact (mem_dedupList_iff o S.M.instrs).mp (List.mem_filter.mp ho).1)
                  i1 i2 hf1 hf2 hsrc hne
  | inr hr1 =>
    have hrr1 := mem_ndRootInstrs_src_range hA hk NS S.M.numPebbles i1 hr1
    cases List.mem_append.mp hm2 with
    | inl hb2 =>
      cases List.mem_flatMap.mp hb2 with | intro q2 hq2 =>
        have ho2 := mem_ndForState_src_owner hA hk S q2 i2 hq2.2
        cases ho2 with
        | inl h2 => have := q2.isLt; omega
        | inr h2 =>
          have hle : (q2.val + 1) * G <= NS * G := Nat.mul_le_mul_right G q2.isLt
          dsimp only [NS, G] at h2 hle hrr1; omega
    | inr hr2 =>
      unfold ndRootInstrs at hr1 hr2
      cases List.mem_append.mp hr1 with
      | inl hc1 =>
        dsimp only at hc1
        by_cases hmr : 0 < A.maxRank
        . simp only [hmr, dite_true] at hc1
          cases List.mem_map.mp hc1 with | intro idx1 hidx1 =>
            cases List.mem_append.mp hr2 with
            | inl hc2 =>
              dsimp only at hc2; simp only [hmr, dite_true] at hc2
              cases List.mem_map.mp hc2 with | intro idx2 hidx2 =>
                rw [<- hidx1.2, <- hidx2.2] at hhv hne
                dsimp only [ndRoot] at hhv
                have hEq : idx1 = idx2 := Fin.ext (by omega)
                exact absurd (by rw [hEq]) hne
            | inr ht2 =>
              rw [<- hidx1.2] at hhv; dsimp only [ndRoot] at hhv
              unfold ndNop at ht2
              cases List.mem_cons.mp ht2 with
              | inl e => rw [e] at hhv; dsimp only [ndRoot] at hhv; have := idx1.isLt; omega
              | inr e => rw [List.mem_singleton.mp e] at hhv; dsimp only [ndRoot] at hhv; have := idx1.isLt; omega
        . simp only [hmr, dite_false] at hc1; cases hc1
      | inr ht1 =>
        cases List.mem_append.mp hr2 with
        | inl hc2 =>
          dsimp only at hc2
          by_cases hmr : 0 < A.maxRank
          . simp only [hmr, dite_true] at hc2
            cases List.mem_map.mp hc2 with | intro idx2 hidx2 =>
              rw [<- hidx2.2] at hhv; dsimp only [ndRoot] at hhv
              unfold ndNop at ht1
              cases List.mem_cons.mp ht1 with
              | inl e => rw [e] at hhv; dsimp only [ndRoot] at hhv; have := idx2.isLt; omega
              | inr e => rw [List.mem_singleton.mp e] at hhv; dsimp only [ndRoot] at hhv; have := idx2.isLt; omega
          . simp only [hmr, dite_false] at hc2; cases hc2
        | inr ht2 => exact ndNop_det hA hk _ _ ht1 ht2 hne

/-- Guarded deterministic root-accept normalizer producing a full `StratifiedNPWA` satisfying
assumptions (1), (2), and (3). -/
def normalizeDet {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (S : PreStratifiedNPWA A k) : StratifiedNPWA A k where
  M := normalizeDetRaw hA hk S
  depth := normalizeDetDepth S
  depth_le := fun st => by
    unfold normalizeDetDepth
    by_cases h : st.val < S.M.numStates
    . simp only [h, dite_true]; exact S.depth_le _
    . simp only [h, dite_false]; exact Nat.zero_le _
  init_depth := by
    unfold normalizeDetDepth normalizeDetRaw ndOrig
    simp only [S.M.init.isLt, dite_true]; exact S.init_depth
  init_not_acc := by
    dsimp only [normalizeDetRaw, ndOrig]
    exact decide_eq_false (by have := S.M.init.isLt; omega)
  acc_depth := fun st hacc => by
    dsimp only [normalizeDetRaw] at hacc
    have heq : st.val = S.M.numStates + S.M.numStates * (A.maxRank + A.numSyms + 1) + k * A.maxRank + 1 :=
      of_decide_eq_true hacc
    unfold normalizeDetDepth
    have hnot : Not (st.val < S.M.numStates) := by omega
    simp only [hnot, dite_false]
  instr_strat := fun ins hm => by
    let NS := S.M.numStates
    have hDOrig : forall q : Fin NS, normalizeDetDepth S (ndOrig A k NS q) = S.depth q := fun q => by
      unfold normalizeDetDepth ndOrig
      have hlt : q.val < S.M.numStates := q.isLt
      simp only [hlt, dite_true]; rfl
    have hDNonOrig : forall st : Fin (ndNumStates A k NS), NS <= st.val -> normalizeDetDepth S st = 0 :=
      fun st hge => by
        unfold normalizeDetDepth
        have hnot : Not (st.val < S.M.numStates) := by dsimp only [NS] at hge; omega
        simp only [hnot, dite_false]
    have hNoRetNonOrig : forall (q : Fin NS) (ins2 : PebInstr A k (ndNumStates A k NS) S.M.numPebbles),
        Membership.mem (normalizeDetInstrs hA hk S) ins2 ->
        ins2.src = ndOrig A k NS q ->
        (forall o, Membership.mem S.M.instrs o -> o.src = q -> isNotRetrieve o.lbl) ->
        isNotRetrieve ins2.lbl := by
      intro q ins2 hm2 hsrc2 hno
      unfold normalizeDetInstrs at hm2
      have hhv := congrArg Fin.val hsrc2; dsimp only [ndOrig] at hhv
      cases List.mem_append.mp hm2 with
      | inr hr =>
        have hrr := mem_ndRootInstrs_src_range hA hk NS S.M.numPebbles ins2 hr
        have := q.isLt; omega
      | inl hb =>
        cases List.mem_flatMap.mp hb with | intro q' hq' =>
          have ho := mem_ndForState_src_owner hA hk S q' ins2 hq'.2
          have hqEq : q' = q := by
            cases ho with
            | inl h1 => exact Fin.ext (by omega)
            | inr h1 => have := q.isLt; omega
          subst hqEq
          have hf := hq'.2; unfold ndForState at hf; dsimp only at hf
          cases hacc : S.M.acc q' with
          | false =>
            rw [hacc] at hf; dsimp only at hf
            cases List.mem_map.mp hf with | intro o ho =>
              rw [<- ho.2]; have hflt := List.mem_filter.mp ho.1
              exact hno o ((mem_dedupList_iff o S.M.instrs).mp hflt.1) (of_decide_eq_true hflt.2)
          | true =>
            rw [hacc] at hf; dsimp only at hf
            generalize houts : ((dedupList S.M.instrs).filter fun o => decide (o.src = q')) = outs at hf
            cases outs with
            | nil =>
              unfold ndNop at hf
              cases List.mem_cons.mp hf with
              | inl e => rw [e]; trivial
              | inr e => rw [List.mem_singleton.mp e]; trivial
            | cons o1 tl =>
              cases tl with
              | nil =>
                dsimp only at hf
                cases hl : o1.lbl with
                | op op1 =>
                  rw [hl] at hf
                  cases op1 with
                  | up i =>
                    dsimp only at hf
                    by_cases hmr : 0 < A.maxRank
                    . simp only [hmr, dite_true] at hf
                      cases List.mem_append.mp hf with
                      | inl hn =>
                        unfold ndNop at hn
                        cases List.mem_cons.mp hn with
                        | inl e => rw [e]; trivial
                        | inr e => rw [List.mem_singleton.mp e]; trivial
                      | inr hc =>
                        unfold ndUpChain at hc
                        cases List.mem_append.mp hc with
                        | inl ha => cases List.mem_flatMap.mp ha with | intro _ hj =>
                            cases List.mem_cons.mp hj.2 with
                            | inl e => rw [e]; trivial
                            | inr e => rw [List.mem_singleton.mp e]; trivial
                        | inr hb => rw [List.mem_singleton.mp hb]; trivial
                    . simp only [hmr, dite_false] at hf
                      unfold ndNop at hf
                      cases List.mem_cons.mp hf with
                      | inl e => rw [e]; trivial
                      | inr e => rw [List.mem_singleton.mp e]; trivial
                  | down i j =>
                    dsimp only at hf
                    cases List.mem_append.mp hf with
                    | inl hn =>
                      unfold ndNop at hn
                      cases List.mem_cons.mp hn with
                      | inl e => rw [e]; trivial
                      | inr e => rw [List.mem_singleton.mp e]; trivial
                    | inr hc =>
                      unfold ndDownChain at hc
                      cases List.mem_append.mp hc with
                      | inl ha => cases List.mem_flatMap.mp ha with | intro _ hs =>
                          cases List.mem_cons.mp hs.2 with
                          | inl e => rw [e]; trivial
                          | inr e => rw [List.mem_singleton.mp e]; trivial
                      | inr hb => rw [List.mem_singleton.mp hb]; trivial
                  | drop _ _ => dsimp only at hf; rw [List.mem_singleton.mp hf]; trivial
                  | retrieve _ =>
                    dsimp only at hf; unfold ndNop at hf
                    cases List.mem_cons.mp hf with
                    | inl e => rw [e]; trivial
                    | inr e => rw [List.mem_singleton.mp e]; trivial
                | posTest _ =>
                  rw [hl] at hf; dsimp only at hf
                  cases List.mem_cons.mp hf with
                  | inl e => rw [e]; trivial
                  | inr e => rw [List.mem_singleton.mp e]; trivial
                | negTest _ =>
                  rw [hl] at hf; dsimp only at hf
                  cases List.mem_cons.mp hf with
                  | inl e => rw [e]; trivial
                  | inr e => rw [List.mem_singleton.mp e]; trivial
              | cons o2 rest =>
                cases List.mem_map.mp hf with | intro o ho =>
                  rw [<- ho.2]; have hmO := ho.1; rw [<- houts] at hmO
                  have hflt := List.mem_filter.mp hmO
                  exact hno o ((mem_dedupList_iff o S.M.instrs).mp hflt.1) (of_decide_eq_true hflt.2)
    change Membership.mem (normalizeDetInstrs hA hk S) ins at hm
    unfold normalizeDetInstrs at hm
    cases List.mem_append.mp hm with
    | inr hr =>
      unfold ndRootInstrs at hr
      cases List.mem_append.mp hr with
      | inl hc =>
        dsimp only at hc
        by_cases hmr : 0 < A.maxRank
        . simp only [hmr, dite_true] at hc
          cases List.mem_map.mp hc with | intro idx hidx =>
            rw [<- hidx.2]; dsimp only
            rw [hDNonOrig _ (by dsimp only [ndRoot]; omega), hDNonOrig _ (by dsimp only [ndRoot]; omega)]
        . simp only [hmr, dite_false] at hc; cases hc
      | inr ht =>
        unfold ndNop at ht
        cases List.mem_cons.mp ht with
        | inl e =>
          rw [e]; dsimp only
          rw [hDNonOrig _ (by dsimp only [ndAcc]; omega), hDNonOrig _ (by dsimp only [ndRoot]; omega)]
        | inr e =>
          rw [List.mem_singleton.mp e]; dsimp only
          rw [hDNonOrig _ (by dsimp only [ndAcc]; omega), hDNonOrig _ (by dsimp only [ndRoot]; omega)]
    | inl hb =>
      cases List.mem_flatMap.mp hb with | intro q hq =>
        have hf := hq.2; unfold ndForState at hf; dsimp only at hf
        cases hacc : S.M.acc q with
        | false =>
          rw [hacc] at hf; dsimp only at hf
          cases List.mem_map.mp hf with | intro o ho =>
            rw [<- ho.2]; dsimp only
            have hsp := S.instr_strat o ((mem_dedupList_iff o S.M.instrs).mp (List.mem_filter.mp ho.1).1)
            cases hl : o.lbl with
            | op op1 =>
              rw [hl] at hsp
              cases op1 with
              | up _ | down _ _ => rw [hDOrig, hDOrig]; exact hsp
              | drop _ _ =>
                rw [hDOrig, hDOrig]
                exact And.intro hsp.1 (And.intro hsp.2.1 (And.intro hsp.2.2.1
                  (fun ins2 hm2 hsrc2 => hNoRetNonOrig o.dst ins2 hm2 hsrc2 hsp.2.2.2)))
              | retrieve _ => rw [hDOrig, hDOrig]; exact hsp
            | posTest _ | negTest _ => rw [hl] at hsp; rw [hDOrig, hDOrig]; exact hsp
        | true =>
          have hDq0 : S.depth q = 0 := S.acc_depth q hacc
          rw [hacc] at hf; dsimp only at hf
          generalize houts : ((dedupList S.M.instrs).filter fun o => decide (o.src = q)) = outs at hf
          cases outs with
          | nil =>
            unfold ndNop at hf
            cases List.mem_cons.mp hf with
            | inl e => rw [e]; dsimp only; rw [hDNonOrig _ (by dsimp only [ndRoot]; omega), hDOrig, hDq0]
            | inr e =>
              rw [List.mem_singleton.mp e]; dsimp only
              rw [hDNonOrig _ (by dsimp only [ndRoot]; omega), hDOrig, hDq0]
          | cons o1 tl =>
            cases tl with
            | nil =>
              dsimp only at hf
              have ho1Mem : Membership.mem S.M.instrs o1 := by
                have : Membership.mem (o1 :: []) o1 := List.mem_cons_self ..
                rw [<- houts] at this; exact (mem_dedupList_iff o1 S.M.instrs).mp (List.mem_filter.mp this).1
              have ho1Src : o1.src = q := by
                have : Membership.mem (o1 :: []) o1 := List.mem_cons_self ..
                rw [<- houts] at this; exact of_decide_eq_true (List.mem_filter.mp this).2
              have hsp1 := S.instr_strat o1 ho1Mem
              cases hl : o1.lbl with
              | op op1 =>
                rw [hl] at hf hsp1
                cases op1 with
                | up i =>
                  have hDst0 : S.depth o1.dst = 0 := by rw [hsp1, ho1Src, hDq0]
                  dsimp only at hf
                  by_cases hmr : 0 < A.maxRank
                  . simp only [hmr, dite_true] at hf
                    cases List.mem_append.mp hf with
                    | inl hn =>
                      unfold ndNop at hn
                      cases List.mem_cons.mp hn with
                      | inl e => rw [e]; dsimp only; rw [hDNonOrig _ (by dsimp only [ndUp]; omega), hDOrig, hDq0]
                      | inr e =>
                        rw [List.mem_singleton.mp e]; dsimp only
                        rw [hDNonOrig _ (by dsimp only [ndUp]; omega), hDOrig, hDq0]
                    | inr hc =>
                      unfold ndUpChain at hc
                      cases List.mem_append.mp hc with
                      | inl ha =>
                        cases List.mem_flatMap.mp ha with | intro j hj =>
                          cases List.mem_cons.mp hj.2 with
                          | inl e =>
                            rw [e]; dsimp only
                            rw [hDNonOrig _ (by dsimp only [ndExec]; omega), hDNonOrig _ (by dsimp only [ndUp]; omega)]
                          | inr e =>
                            rw [List.mem_singleton.mp e]; dsimp only
                            by_cases hj' : j.val + 1 < A.maxRank
                            . simp only [hj', dite_true]
                              rw [hDNonOrig _ (by dsimp only [ndUp]; omega), hDNonOrig _ (by dsimp only [ndUp]; omega)]
                            . simp only [hj', dite_false]
                              rw [hDNonOrig _ (by dsimp only [ndRoot]; omega)]
                              rw [hDNonOrig _ (by dsimp only [ndUp]; omega)]
                      | inr hb =>
                        rw [List.mem_singleton.mp hb]; dsimp only
                        rw [hDOrig, hDst0, hDNonOrig _ (by dsimp only [ndExec]; omega)]
                  . simp only [hmr, dite_false] at hf; unfold ndNop at hf
                    cases List.mem_cons.mp hf with
                    | inl e => rw [e]; dsimp only; rw [hDNonOrig _ (by dsimp only [ndRoot]; omega), hDOrig, hDq0]
                    | inr e =>
                      rw [List.mem_singleton.mp e]; dsimp only
                      rw [hDNonOrig _ (by dsimp only [ndRoot]; omega), hDOrig, hDq0]
                | down i j =>
                  have hDst0 : S.depth o1.dst = 0 := by rw [hsp1, ho1Src, hDq0]
                  dsimp only at hf
                  cases List.mem_append.mp hf with
                  | inl hn =>
                    unfold ndNop at hn
                    cases List.mem_cons.mp hn with
                    | inl e => rw [e]; dsimp only; rw [hDNonOrig _ (by dsimp only [ndDown]; omega), hDOrig, hDq0]
                    | inr e =>
                      rw [List.mem_singleton.mp e]; dsimp only
                      rw [hDNonOrig _ (by dsimp only [ndDown]; omega), hDOrig, hDq0]
                  | inr hc =>
                    unfold ndDownChain at hc
                    cases List.mem_append.mp hc with
                    | inl ha =>
                      cases List.mem_flatMap.mp ha with | intro s hs =>
                        cases List.mem_cons.mp hs.2 with
                        | inl e =>
                          rw [e]; dsimp only
                          by_cases hrk : j.val < A.rank s
                          . simp only [hrk, ite_true]
                            rw [hDNonOrig _ (by dsimp only [ndExec]; omega)]
                            rw [hDNonOrig _ (by dsimp only [ndDown]; omega)]
                          . simp only [hrk, ite_false]
                            rw [hDNonOrig _ (by dsimp only [ndRoot]; omega)]
                            rw [hDNonOrig _ (by dsimp only [ndDown]; omega)]
                        | inr e =>
                          rw [List.mem_singleton.mp e]; dsimp only
                          by_cases hs' : s.val + 1 < A.numSyms
                          . simp only [hs', dite_true]
                            rw [hDNonOrig _ (by dsimp only [ndDown]; omega)]
                            rw [hDNonOrig _ (by dsimp only [ndDown]; omega)]
                          . simp only [hs', dite_false]
                            rw [hDNonOrig _ (by dsimp only [ndRoot]; omega)]
                            rw [hDNonOrig _ (by dsimp only [ndDown]; omega)]
                    | inr hb =>
                      rw [List.mem_singleton.mp hb]; dsimp only
                      rw [hDOrig, hDst0, hDNonOrig _ (by dsimp only [ndExec]; omega)]
                | drop i x =>
                  dsimp only at hf
                  rw [List.mem_singleton.mp hf]; dsimp only
                  rw [hDOrig, hDOrig]
                  rw [ho1Src] at hsp1
                  exact And.intro hsp1.1 (And.intro hsp1.2.1 (And.intro hsp1.2.2.1
                    (fun ins2 hm2 hsrc2 => hNoRetNonOrig o1.dst ins2 hm2 hsrc2 hsp1.2.2.2)))
                | retrieve _ =>
                  dsimp only at hf; unfold ndNop at hf
                  cases List.mem_cons.mp hf with
                  | inl e => rw [e]; dsimp only; rw [hDNonOrig _ (by dsimp only [ndRoot]; omega), hDOrig, hDq0]
                  | inr e =>
                    rw [List.mem_singleton.mp e]; dsimp only
                    rw [hDNonOrig _ (by dsimp only [ndRoot]; omega), hDOrig, hDq0]
              | posTest tst =>
                rw [hl] at hf hsp1; dsimp only at hf
                cases List.mem_cons.mp hf with
                | inl e => rw [e]; dsimp only; rw [hDOrig, hDOrig, hsp1, ho1Src]
                | inr e =>
                  rw [List.mem_singleton.mp e]; dsimp only
                  rw [hDNonOrig _ (by dsimp only [ndRoot]; omega), hDOrig, hDq0]
              | negTest tst =>
                rw [hl] at hf hsp1; dsimp only at hf
                cases List.mem_cons.mp hf with
                | inl e => rw [e]; dsimp only; rw [hDOrig, hDOrig, hsp1, ho1Src]
                | inr e =>
                  rw [List.mem_singleton.mp e]; dsimp only
                  rw [hDNonOrig _ (by dsimp only [ndRoot]; omega), hDOrig, hDq0]
            | cons o2 rest =>
              cases List.mem_map.mp hf with | intro o ho =>
                have hmO := ho.1; rw [<- houts] at hmO
                rw [<- ho.2]; dsimp only
                have hsp := S.instr_strat o ((mem_dedupList_iff o S.M.instrs).mp (List.mem_filter.mp hmO).1)
                cases hl : o.lbl with
                | op op1 =>
                  rw [hl] at hsp
                  cases op1 with
                  | up _ | down _ _ => rw [hDOrig, hDOrig]; exact hsp
                  | drop _ _ =>
                    rw [hDOrig, hDOrig]
                    exact And.intro hsp.1 (And.intro hsp.2.1 (And.intro hsp.2.2.1
                      (fun ins2 hm2 hsrc2 => hNoRetNonOrig o.dst ins2 hm2 hsrc2 hsp.2.2.2)))
                  | retrieve _ => rw [hDOrig, hDOrig]; exact hsp
                | posTest _ | negTest _ => rw [hl] at hsp; rw [hDOrig, hDOrig]; exact hsp
  acc_noOutgoing := fun q hacc ins hm hsrc => by
    dsimp only [normalizeDetRaw] at hacc
    have hqVal : q.val = S.M.numStates + S.M.numStates * (A.maxRank + A.numSyms + 1) + k * A.maxRank + 1 :=
      of_decide_eq_true hacc
    have hval := (congrArg Fin.val hsrc).trans hqVal
    change Membership.mem (normalizeDetInstrs hA hk S) ins at hm
    unfold normalizeDetInstrs at hm
    cases List.mem_append.mp hm with
    | inr hr =>
      have hrr := mem_ndRootInstrs_src_range hA hk S.M.numStates S.M.numPebbles ins hr
      omega
    | inl hb =>
      cases List.mem_flatMap.mp hb with | intro q' hq' =>
        have ho := mem_ndForState_src_owner hA hk S q' ins hq'.2
        cases ho with
        | inl h1 => have := q'.isLt; omega
        | inr h1 =>
          have hle : (q'.val + 1) * (A.maxRank + A.numSyms + 1) <= S.M.numStates * (A.maxRank + A.numSyms + 1) :=
            Nat.mul_le_mul_right _ q'.isLt
          omega

/-- Determinism of `normalizeDet` whenever `S.M.IsDet`. -/
theorem normalizeDet_isDet {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    {S : PreStratifiedNPWA A k} (hdet : S.M.IsDet) : (normalizeDet hA hk S).M.IsDet :=
  normalizeDetRaw_isDet hA hk hdet

/-- Exact language equivalence of guarded deterministic root-accept normalization:
`Accepts (normalizeDet hA hk S).M t <-> Accepts S.M t` whenever `S.M.IsDet`. -/
theorem normalizeDet_accepts_iff {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    {S : PreStratifiedNPWA A k} (hdet : S.M.IsDet) (t : RankedTree A) :
    Accepts (normalizeDet hA hk S).M t <-> Accepts S.M t := by
  let N := normalizeDet hA hk S
  let NS := S.M.numStates
  let R := k * A.maxRank
  have hNdet : N.M.IsDet := normalizeDet_isDet hA hk hdet
  have hEmitQ : forall (q : Fin NS) (ins : PebInstr A k (ndNumStates A k NS) S.M.numPebbles),
      Membership.mem (ndForState hA hk S q) ins -> Membership.mem N.M.instrs ins := fun q ins hm =>
    List.mem_append_left _ (List.mem_flatMap.mpr (Exists.intro q (And.intro (List.mem_finRange q) hm)))
  have hEmitR : forall (ins : PebInstr A k (ndNumStates A k NS) S.M.numPebbles),
      Membership.mem (ndRootInstrs hA hk NS S.M.numPebbles) ins -> Membership.mem N.M.instrs ins :=
    fun _ hm => List.mem_append_right _ hm
  have hNopStep : forall (src dst : Fin (ndNumStates A k NS)) (u : Fin k -> Node t)
      (alpha : PebStack t S.M.numPebbles),
      (forall ins, Membership.mem (ndNop (P := S.M.numPebbles) hA hk src dst) ins ->
        Membership.mem N.M.instrs ins) ->
      Step N.M t (Config.mk src u alpha) (Config.mk dst u alpha) := fun src dst u alpha hsub => by
    by_cases hlab : nodeLabel t (u (Fin.mk 0 hk)) = Fin.mk 0 hA
    . exact Exists.intro (PebInstr.mk src (.posTest (.lab (Fin.mk 0 hk) (Fin.mk 0 hA))) dst)
        (And.intro (hsub _ (List.mem_cons_self ..))
          (And.intro rfl (And.intro rfl (And.intro hlab (And.intro rfl rfl)))))
    . exact Exists.intro (PebInstr.mk src (.negTest (.lab (Fin.mk 0 hk) (Fin.mk 0 hA))) dst)
        (And.intro (hsub _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          (And.intro rfl (And.intro rfl (And.intro hlab (And.intro rfl rfl)))))
  have hAccHalt : forall (u : Fin k -> Node t) (alpha : PebStack t S.M.numPebbles),
      IsHalting N.M t (Config.mk (ndAcc A k NS) u alpha) := fun u alpha c' hst => by
    cases hst with | intro ins hins =>
      exact N.acc_noOutgoing (ndAcc A k NS)
        (by dsimp only [N, normalizeDet, normalizeDetRaw, ndAcc]; exact decide_eq_true rfl)
        ins hins.1 hins.2.1.symm
  have hRootFwd : forall (rem : Nat) (idx : Nat) (hidx : idx <= R), R - idx = rem ->
      Reach N.M t
        (Config.mk (ndRoot A k NS (Fin.mk idx (Nat.lt_succ_of_le hidx))) (rootTuple t k) [])
        (Config.mk (ndAcc A k NS) (rootTuple t k) []) := by
    intro rem; induction rem with
    | zero =>
      intro idx hidx hrem
      have hEq : idx = R := by omega
      subst hEq
      exact RTC.of_rel (hNopStep _ _ (rootTuple t k) []
        (fun ins hm => hEmitR ins (List.mem_append_right _ hm)))
    | succ rem' ih =>
      intro idx hidx hrem
      have hltR : idx < R := by omega
      have hmr : 0 < A.maxRank := by
        cases h0 : A.maxRank with
        | zero => dsimp only [R] at hltR; rw [h0, Nat.mul_zero] at hltR; exact absurd hltR (Nat.not_lt_zero _)
        | succ _ => exact Nat.succ_pos _
      let h : Fin k := Fin.mk (idx / A.maxRank)
        (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hltR (Nat.mul_comm k A.maxRank)))
      let j : Fin A.maxRank := Fin.mk (idx % A.maxRank) (Nat.mod_lt _ hmr)
      have hmemC : Membership.mem (ndRootInstrs hA hk NS S.M.numPebbles)
          (PebInstr.mk (ndRoot A k NS (Fin.mk idx (Nat.lt_succ_of_lt hltR)))
            (.negTest (.chno h j))
            (ndRoot A k NS (Fin.mk (idx + 1) (Nat.succ_lt_succ hltR)))) := by
        unfold ndRootInstrs; refine List.mem_append_left _ ?_
        simp only [hmr, dite_true]
        exact List.mem_map.mpr (Exists.intro (Fin.mk idx hltR) (And.intro (List.mem_finRange _) rfl))
      have hstep : Step N.M t
          (Config.mk (ndRoot A k NS (Fin.mk idx (Nat.lt_succ_of_le hidx))) (rootTuple t k) [])
          (Config.mk (ndRoot A k NS (Fin.mk (idx + 1) (Nat.succ_lt_succ hltR))) (rootTuple t k) []) :=
        Exists.intro _ (And.intro (hEmitR _ hmemC) (And.intro rfl (And.intro rfl
          (And.intro (by
            have hc0 : childNo (rootNode t) = 0 := (childNo_eq_zero_iff (rootNode t)).mpr rfl
            change Not (childNo (rootNode t) = j.val + 1)
            rw [hc0]; exact fun he => Nat.succ_ne_zero j.val he.symm)
            (And.intro rfl rfl)))))
      exact RTC.step hstep (ih (idx + 1) (by omega) (by omega))
  have hRootBwd : forall (n : Nat) (idx : Fin (R + 1)) (u u' : Fin k -> Node t)
      (a a' : PebStack t S.M.numPebbles),
      ReachN N.M t n (Config.mk (ndRoot A k NS idx) u a)
        (Config.mk (ndAcc A k NS) u' a') -> u' = u := by
    intro n; induction n with
    | zero =>
      intro idx u u' a a' hr
      generalize hc1 : Config.mk (M := N.M) (ndRoot A k NS idx) u a = c1 at hr
      generalize hc2 : Config.mk (M := N.M) (ndAcc A k NS) u' a' = c2 at hr
      cases hr with
      | zero _ =>
        have hv := congrArg Fin.val (congrArg Config.state (hc1.trans hc2.symm))
        dsimp only [ndRoot, ndAcc] at hv; have := idx.isLt; omega
    | succ n' ih =>
      intro idx u u' a a' hr
      cases hr with | @succ _ _ cMid _ hst hrest =>
        cases hst with | intro ins hins =>
          have hsrc : ins.src = ndRoot A k NS idx := hins.2.1.symm
          have hsrcV := congrArg Fin.val hsrc; dsimp only [ndRoot] at hsrcV
          have hmN : Membership.mem (normalizeDetInstrs hA hk S) ins := hins.1
          unfold normalizeDetInstrs at hmN
          cases List.mem_append.mp hmN with
          | inl hb =>
            cases List.mem_flatMap.mp hb with | intro q' hq' =>
              have ho := mem_ndForState_src_owner hA hk S q' ins hq'.2
              cases ho with
              | inl h1 => have := q'.isLt; omega
              | inr h1 =>
                have hle : (q'.val + 1) * (A.maxRank + A.numSyms + 1) <=
                    NS * (A.maxRank + A.numSyms + 1) := Nat.mul_le_mul_right _ q'.isLt
                omega
          | inr hrI =>
            unfold ndRootInstrs at hrI
            cases List.mem_append.mp hrI with
            | inl hc =>
              dsimp only at hc
              by_cases hmr : 0 < A.maxRank
              . simp only [hmr, dite_true] at hc
                cases List.mem_map.mp hc with | intro idx0 hidx0 =>
                  have hsb := hins.2.2.2
                  rw [<- hidx0.2] at hsb hins
                  have hcMid : cMid = Config.mk (M := N.M)
                      (ndRoot A k NS (Fin.mk (idx0.val + 1) (Nat.succ_lt_succ idx0.isLt))) u a :=
                    config_ext hins.2.2.1 hsb.2.1 hsb.2.2
                  rw [hcMid] at hrest
                  exact ih (Fin.mk (idx0.val + 1) (Nat.succ_lt_succ idx0.isLt)) u u' a a' hrest
              . simp only [hmr, dite_false] at hc; cases hc
            | inr ht =>
              have hcMid : cMid = Config.mk (M := N.M) (ndAcc A k NS) u a := by
                unfold ndNop at ht
                cases List.mem_cons.mp ht with
                | inl e =>
                  have hsb := hins.2.2.2; rw [e] at hsb hins
                  exact config_ext hins.2.2.1 hsb.2.1 hsb.2.2
                | inr e =>
                  have e' := List.mem_singleton.mp e
                  have hsb := hins.2.2.2; rw [e'] at hsb hins
                  exact config_ext hins.2.2.1 hsb.2.1 hsb.2.2
              rw [hcMid] at hrest
              cases hrest with
              | zero _ => rfl
              | succ hstBad _ => exact False.elim (hAccHalt u a _ hstBad)
  have hUpHit : forall (q : Fin NS) (i : Fin k) (dst : Fin NS) (u : Fin k -> Node t)
      (alpha : PebStack t S.M.numPebbles) (j0 : Fin A.maxRank),
      (forall ins, Membership.mem (ndUpChain (P := S.M.numPebbles) q i dst) ins ->
        Membership.mem N.M.instrs ins) ->
      childNo (u i) = j0.val + 1 ->
      forall (rem j : Nat) (hj : j <= j0.val), j0.val - j = rem ->
        Exists fun m : Nat =>
          ReachN N.M t m
            (Config.mk (ndUp A k NS q (Fin.mk j (Nat.lt_of_le_of_lt hj j0.isLt))) u alpha)
            (Config.mk (ndExec A k NS q) u alpha) := by
    intro q i dst u alpha j0 hsub hch rem
    induction rem with
    | zero =>
      intro j hj hrem
      have hEq : j = j0.val := by omega
      have hfin : Fin.mk j (Nat.lt_of_le_of_lt hj j0.isLt) = j0 := Fin.ext hEq
      have hmem : Membership.mem (ndUpChain (P := S.M.numPebbles) q i dst)
          (PebInstr.mk (ndUp A k NS q j0) (.posTest (.chno i j0)) (ndExec A k NS q)) := by
        unfold ndUpChain
        exact List.mem_append_left _ (List.mem_flatMap.mpr (Exists.intro j0
          (And.intro (List.mem_finRange j0) (List.mem_cons_self ..))))
      have hst : Step N.M t (Config.mk (ndUp A k NS q j0) u alpha) (Config.mk (ndExec A k NS q) u alpha) :=
        Exists.intro _ (And.intro (hsub _ hmem) (And.intro rfl (And.intro rfl (And.intro hch (And.intro rfl rfl)))))
      rw [hfin]; exact Exists.intro 1 (ReachN.succ hst (ReachN.zero _))
    | succ rem' ih =>
      intro j hj hrem
      have hjlt : j < j0.val := by omega
      have hsuccLt : j + 1 < A.maxRank := Nat.lt_of_le_of_lt hjlt j0.isLt
      let jF : Fin A.maxRank := Fin.mk j (Nat.lt_of_le_of_lt hj j0.isLt)
      have hmem : Membership.mem (ndUpChain (P := S.M.numPebbles) q i dst)
          (PebInstr.mk (ndUp A k NS q jF) (.negTest (.chno i jF))
            (ndUp A k NS q (Fin.mk (j + 1) hsuccLt))) := by
        unfold ndUpChain
        refine List.mem_append_left _ (List.mem_flatMap.mpr (Exists.intro jF (And.intro (List.mem_finRange jF) ?_)))
        dsimp only [jF]; simp only [hsuccLt, dite_true]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hst : Step N.M t (Config.mk (ndUp A k NS q jF) u alpha)
          (Config.mk (ndUp A k NS q (Fin.mk (j + 1) hsuccLt)) u alpha) :=
        Exists.intro _ (And.intro (hsub _ hmem) (And.intro rfl (And.intro rfl (And.intro
          (by change Not (childNo (u i) = j + 1); rw [hch]; omega) (And.intro rfl rfl)))))
      cases ih (j + 1) (by omega) (by omega) with | intro m hm =>
        exact Exists.intro (m + 1) (ReachN.succ hst hm)
  have hUpMiss : forall (q : Fin NS) (i : Fin k) (dst : Fin NS) (u : Fin k -> Node t)
      (alpha : PebStack t S.M.numPebbles) (hmr : 0 < A.maxRank),
      (forall ins, Membership.mem (ndUpChain (P := S.M.numPebbles) q i dst) ins ->
        Membership.mem N.M.instrs ins) ->
      childNo (u i) = 0 ->
      forall (rem j : Nat) (hj : j < A.maxRank), A.maxRank - 1 - j = rem ->
        Exists fun m : Nat =>
          ReachN N.M t m
            (Config.mk (ndUp A k NS q (Fin.mk j hj)) u alpha)
            (Config.mk (ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _))) u alpha) := by
    intro q i dst u alpha hmr hsub hch rem
    induction rem with
    | zero =>
      intro j hj hrem
      have hnot : Not (j + 1 < A.maxRank) := by omega
      let jF : Fin A.maxRank := Fin.mk j hj
      have hmem : Membership.mem (ndUpChain (P := S.M.numPebbles) q i dst)
          (PebInstr.mk (ndUp A k NS q jF) (.negTest (.chno i jF))
            (ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _)))) := by
        unfold ndUpChain
        refine List.mem_append_left _ (List.mem_flatMap.mpr (Exists.intro jF (And.intro (List.mem_finRange jF) ?_)))
        dsimp only [jF]; simp only [hnot, dite_false]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hst : Step N.M t (Config.mk (ndUp A k NS q jF) u alpha)
          (Config.mk (ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _))) u alpha) :=
        Exists.intro _ (And.intro (hsub _ hmem) (And.intro rfl (And.intro rfl (And.intro
          (by change Not (childNo (u i) = j + 1); rw [hch]; omega) (And.intro rfl rfl)))))
      exact Exists.intro 1 (ReachN.succ hst (ReachN.zero _))
    | succ rem' ih =>
      intro j hj hrem
      have hsuccLt : j + 1 < A.maxRank := by omega
      let jF : Fin A.maxRank := Fin.mk j hj
      have hmem : Membership.mem (ndUpChain (P := S.M.numPebbles) q i dst)
          (PebInstr.mk (ndUp A k NS q jF) (.negTest (.chno i jF))
            (ndUp A k NS q (Fin.mk (j + 1) hsuccLt))) := by
        unfold ndUpChain
        refine List.mem_append_left _ (List.mem_flatMap.mpr (Exists.intro jF (And.intro (List.mem_finRange jF) ?_)))
        dsimp only [jF]; simp only [hsuccLt, dite_true]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hst : Step N.M t (Config.mk (ndUp A k NS q jF) u alpha)
          (Config.mk (ndUp A k NS q (Fin.mk (j + 1) hsuccLt)) u alpha) :=
        Exists.intro _ (And.intro (hsub _ hmem) (And.intro rfl (And.intro rfl (And.intro
          (by change Not (childNo (u i) = j + 1); rw [hch]; omega) (And.intro rfl rfl)))))
      cases ih (j + 1) hsuccLt (by omega) with | intro m hm =>
        exact Exists.intro (m + 1) (ReachN.succ hst hm)
  have hDownScan : forall (q : Fin NS) (i : Fin k) (j : Fin A.maxRank) (dst : Fin NS)
      (u : Fin k -> Node t) (alpha : PebStack t S.M.numPebbles),
      (forall ins, Membership.mem (ndDownChain (P := S.M.numPebbles) q i j dst) ins ->
        Membership.mem N.M.instrs ins) ->
      let s0 := nodeLabel t (u i)
      let tgt := if j.val < A.rank s0 then ndExec A k NS q
                 else ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _))
      forall (rem s : Nat) (hs : s <= s0.val), s0.val - s = rem ->
        Exists fun m : Nat =>
          ReachN N.M t m
            (Config.mk (ndDown A k NS q (Fin.mk s (Nat.lt_of_le_of_lt hs s0.isLt))) u alpha)
            (Config.mk tgt u alpha) := by
    intro q i j dst u alpha hsub s0 tgt rem
    induction rem with
    | zero =>
      intro s hs hrem
      have hEq : s = s0.val := by omega
      have hfin : Fin.mk s (Nat.lt_of_le_of_lt hs s0.isLt) = s0 := Fin.ext hEq
      have hmem : Membership.mem (ndDownChain (P := S.M.numPebbles) q i j dst)
          (PebInstr.mk (ndDown A k NS q s0) (.posTest (.lab i s0)) tgt) := by
        unfold ndDownChain
        exact List.mem_append_left _ (List.mem_flatMap.mpr (Exists.intro s0
          (And.intro (List.mem_finRange s0) (List.mem_cons_self ..))))
      have hst : Step N.M t (Config.mk (ndDown A k NS q s0) u alpha) (Config.mk tgt u alpha) :=
        Exists.intro _ (And.intro (hsub _ hmem) (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))
      rw [hfin]; exact Exists.intro 1 (ReachN.succ hst (ReachN.zero _))
    | succ rem' ih =>
      intro s hs hrem
      have hslt : s < s0.val := by omega
      have hsuccLt : s + 1 < A.numSyms := Nat.lt_of_le_of_lt hslt s0.isLt
      let sF : Fin A.numSyms := Fin.mk s (Nat.lt_of_le_of_lt hs s0.isLt)
      have hmem : Membership.mem (ndDownChain (P := S.M.numPebbles) q i j dst)
          (PebInstr.mk (ndDown A k NS q sF) (.negTest (.lab i sF))
            (ndDown A k NS q (Fin.mk (s + 1) hsuccLt))) := by
        unfold ndDownChain
        refine List.mem_append_left _ (List.mem_flatMap.mpr (Exists.intro sF (And.intro (List.mem_finRange sF) ?_)))
        dsimp only [sF]; simp only [hsuccLt, dite_true]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hst : Step N.M t (Config.mk (ndDown A k NS q sF) u alpha)
          (Config.mk (ndDown A k NS q (Fin.mk (s + 1) hsuccLt)) u alpha) :=
        Exists.intro _ (And.intro (hsub _ hmem) (And.intro rfl (And.intro rfl (And.intro
          (by change Not (s0 = sF); intro he; have := congrArg Fin.val he; dsimp only [sF] at this; omega)
          (And.intro rfl rfl)))))
      cases ih (s + 1) (by omega) (by omega) with | intro m hm =>
        exact Exists.intro (m + 1) (ReachN.succ hst hm)
  have hStepFwd : forall (q q' : Fin NS) (u u' : Fin k -> Node t) (alpha alpha' : PebStack t S.M.numPebbles),
      alpha.length = S.depth q ->
      Step S.M t (Config.mk q u alpha) (Config.mk q' u' alpha') ->
      Exists fun m : Nat =>
        ReachN N.M t (m + 1) (Config.mk (ndOrig A k NS q) u alpha) (Config.mk (ndOrig A k NS q') u' alpha') := by
    intro q q' u u' alpha alpha' hstk hst
    cases hst with | intro ins hins =>
      have hsrc : ins.src = q := hins.2.1.symm
      have hdst : ins.dst = q' := hins.2.2.1.symm
      have hsb := hins.2.2.2
      have hLiftStep : Membership.mem N.M.instrs
          (PebInstr.mk (ndOrig A k NS ins.src) ins.lbl (ndOrig A k NS ins.dst)) ->
          Step N.M t (Config.mk (ndOrig A k NS q) u alpha) (Config.mk (ndOrig A k NS q') u' alpha') :=
        fun hmem => by
          refine Exists.intro _ (And.intro hmem (And.intro (congrArg (ndOrig A k NS) hins.2.1)
            (And.intro (congrArg (ndOrig A k NS) hins.2.2.1) ?_)))
          cases hl : ins.lbl with
          | op o => rw [hl] at hsb; cases o <;> exact hsb
          | posTest _ => rw [hl] at hsb; exact hsb
          | negTest _ => rw [hl] at hsb; exact hsb
      have hinsOut : Membership.mem ((dedupList S.M.instrs).filter fun o => decide (o.src = q)) ins :=
        List.mem_filter.mpr (And.intro ((mem_dedupList_iff ins S.M.instrs).mpr hins.1) (decide_eq_true hsrc))
      cases hacc : S.M.acc q with
      | false =>
        have hmem : Membership.mem (ndForState hA hk S q)
            (PebInstr.mk (ndOrig A k NS ins.src) ins.lbl (ndOrig A k NS ins.dst)) := by
          unfold ndForState; dsimp only; rw [hacc]; dsimp only
          exact List.mem_map.mpr (Exists.intro ins (And.intro hinsOut rfl))
        exact Exists.intro 0 (ReachN.succ (hLiftStep (hEmitQ q _ hmem)) (ReachN.zero _))
      | true =>
        have hDq0 : S.depth q = 0 := S.acc_depth q hacc
        have hNil : alpha = [] := by
          cases alpha with
          | nil => rfl
          | cons _ _ => rw [hDq0] at hstk; cases hstk
        subst hNil
        generalize houts : ((dedupList S.M.instrs).filter fun o => decide (o.src = q)) = outs at hinsOut
        cases outs with
        | nil => cases hinsOut
        | cons o1 tl =>
          cases tl with
          | cons o2 rest =>
            have hmem : Membership.mem (ndForState hA hk S q)
                (PebInstr.mk (ndOrig A k NS ins.src) ins.lbl (ndOrig A k NS ins.dst)) := by
              unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only
              exact List.mem_map.mpr (Exists.intro ins (And.intro hinsOut rfl))
            exact Exists.intro 0 (ReachN.succ (hLiftStep (hEmitQ q _ hmem)) (ReachN.zero _))
          | nil =>
            have hinsEq : ins = o1 := List.mem_singleton.mp hinsOut
            subst hinsEq
            cases hl : ins.lbl with
            | posTest tst =>
              have hmem : Membership.mem (ndForState hA hk S q)
                  (PebInstr.mk (ndOrig A k NS ins.src) ins.lbl (ndOrig A k NS ins.dst)) := by
                unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only; rw [hl, hsrc]
                exact List.mem_cons_self ..
              exact Exists.intro 0 (ReachN.succ (hLiftStep (hEmitQ q _ hmem)) (ReachN.zero _))
            | negTest tst =>
              have hmem : Membership.mem (ndForState hA hk S q)
                  (PebInstr.mk (ndOrig A k NS ins.src) ins.lbl (ndOrig A k NS ins.dst)) := by
                unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only; rw [hl, hsrc]
                exact List.mem_cons_self ..
              exact Exists.intro 0 (ReachN.succ (hLiftStep (hEmitQ q _ hmem)) (ReachN.zero _))
            | op op1 =>
              rw [hl] at hsb
              cases op1 with
              | drop i x =>
                have hmem : Membership.mem (ndForState hA hk S q)
                    (PebInstr.mk (ndOrig A k NS ins.src) ins.lbl (ndOrig A k NS ins.dst)) := by
                  unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only; rw [hl, hsrc]
                  exact List.mem_cons_self ..
                exact Exists.intro 0 (ReachN.succ (hLiftStep (hEmitQ q _ hmem)) (ReachN.zero _))
              | retrieve _ =>
                cases hsb.2 with | intro _ hw => cases hw
              | up i =>
                cases (parentNode?_eq_some_iff t (u i) (u' i)).mp hsb.1 with | intro j0 hj0 =>
                  have hmr : 0 < A.maxRank := Nat.lt_of_le_of_lt (Nat.zero_le j0.val) j0.isLt
                  have hch : childNo (u i) = j0.val + 1 := isChild_childNo hj0
                  have hNopSub : forall z,
                      Membership.mem (ndNop (P := S.M.numPebbles) hA hk (ndOrig A k NS q)
                        (ndUp A k NS q (Fin.mk 0 hmr))) z -> Membership.mem N.M.instrs z := fun z hz => by
                    apply hEmitQ q; unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only; rw [hl]
                    dsimp only; simp only [hmr, dite_true]; exact List.mem_append_left _ hz
                  have hUpSub : forall z,
                      Membership.mem (ndUpChain (P := S.M.numPebbles) q i ins.dst) z ->
                        Membership.mem N.M.instrs z := fun z hz => by
                    apply hEmitQ q; unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only; rw [hl]
                    dsimp only; simp only [hmr, dite_true]; exact List.mem_append_right _ hz
                  have hst1 := hNopStep _ _ u [] hNopSub
                  cases hUpHit q i ins.dst u [] j0 hUpSub hch j0.val 0 (Nat.zero_le j0.val) (Nat.sub_zero j0.val) with
                  | intro m hm =>
                    have hExecMem : Membership.mem N.M.instrs
                        (PebInstr.mk (ndExec A k NS q) (.op (.up i)) (ndOrig A k NS ins.dst)) :=
                      hUpSub _ (List.mem_append_right _ (List.mem_cons_self ..))
                    have hExecStep : Step N.M t (Config.mk (ndExec A k NS q) u [])
                        (Config.mk (ndOrig A k NS q') u' alpha') :=
                      Exists.intro _ (And.intro hExecMem
                        (And.intro rfl (And.intro (congrArg (ndOrig A k NS) hins.2.2.1) hsb)))
                    exact Exists.intro (m + 1)
                      (ReachN.succ hst1 (reachN_trans hm (ReachN.succ hExecStep (ReachN.zero _))))
              | down i j =>
                have hrk : j.val < A.rank (nodeLabel t (u i)) :=
                  (childNode?_isSome_iff t (u i) j).mp (Exists.intro (u' i) hsb.1)
                have hNopSub : forall z,
                    Membership.mem (ndNop (P := S.M.numPebbles) hA hk (ndOrig A k NS q)
                      (ndDown A k NS q (Fin.mk 0 hA))) z -> Membership.mem N.M.instrs z := fun z hz => by
                  apply hEmitQ q; unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only; rw [hl]
                  exact List.mem_append_left _ hz
                have hDnSub : forall z,
                    Membership.mem (ndDownChain (P := S.M.numPebbles) q i j ins.dst) z ->
                      Membership.mem N.M.instrs z := fun z hz => by
                  apply hEmitQ q; unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only; rw [hl]
                  exact List.mem_append_right _ hz
                have hst1 := hNopStep _ _ u [] hNopSub
                cases hDownScan q i j ins.dst u [] hDnSub (nodeLabel t (u i)).val 0
                    (Nat.zero_le _) (Nat.sub_zero _) with | intro m hm =>
                  simp only [hrk, ite_true] at hm
                  have hExecMem : Membership.mem N.M.instrs
                      (PebInstr.mk (ndExec A k NS q) (.op (.down i j)) (ndOrig A k NS ins.dst)) :=
                    hDnSub _ (List.mem_append_right _ (List.mem_cons_self ..))
                  have hExecStep : Step N.M t (Config.mk (ndExec A k NS q) u [])
                      (Config.mk (ndOrig A k NS q') u' alpha') :=
                    Exists.intro _ (And.intro hExecMem
                      (And.intro rfl (And.intro (congrArg (ndOrig A k NS) hins.2.2.1) hsb)))
                  exact Exists.intro (m + 1)
                    (ReachN.succ hst1 (reachN_trans hm (ReachN.succ hExecStep (ReachN.zero _))))
  have hHaltAccToRoot : forall (q : Fin NS) (u : Fin k -> Node t),
      S.M.acc q = true -> IsHalting S.M t (Config.mk q u []) ->
      Exists fun m : Nat =>
        ReachN N.M t m (Config.mk (ndOrig A k NS q) u [])
          (Config.mk (ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _))) u []) := by
    intro q u hacc hHalt
    have hndOut : ((dedupList S.M.instrs).filter fun o => decide (o.src = q)).Nodup :=
      (nodup_dedupList S.M.instrs).filter _
    generalize houts : ((dedupList S.M.instrs).filter fun o => decide (o.src = q)) = outs at hndOut
    cases outs with
    | nil =>
      have hNopSub : forall z,
          Membership.mem (ndNop (P := S.M.numPebbles) hA hk (ndOrig A k NS q)
            (ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _)))) z -> Membership.mem N.M.instrs z := fun z hz => by
        apply hEmitQ q; unfold ndForState; dsimp only; rw [hacc, houts]; exact hz
      exact Exists.intro 1 (ReachN.succ (hNopStep _ _ u [] hNopSub) (ReachN.zero _))
    | cons o1 tl =>
      have ho1Mem : Membership.mem S.M.instrs o1 := by
        have hm : Membership.mem (o1 :: tl) o1 := List.mem_cons_self ..
        rw [<- houts] at hm; exact (mem_dedupList_iff o1 S.M.instrs).mp (List.mem_filter.mp hm).1
      have ho1Src : o1.src = q := by
        have hm : Membership.mem (o1 :: tl) o1 := List.mem_cons_self ..
        rw [<- houts] at hm; exact of_decide_eq_true (List.mem_filter.mp hm).2
      cases tl with
      | cons o2 rest =>
        have ho2Mem : Membership.mem S.M.instrs o2 := by
          have hm : Membership.mem (o1 :: o2 :: rest) o2 := List.mem_cons_of_mem _ (List.mem_cons_self ..)
          rw [<- houts] at hm; exact (mem_dedupList_iff o2 S.M.instrs).mp (List.mem_filter.mp hm).1
        have ho2Src : o2.src = q := by
          have hm : Membership.mem (o1 :: o2 :: rest) o2 := List.mem_cons_of_mem _ (List.mem_cons_self ..)
          rw [<- houts] at hm; exact of_decide_eq_true (List.mem_filter.mp hm).2
        have hne12 : Not (o1 = o2) := fun he =>
          (List.nodup_cons.mp hndOut).1 (by rw [he]; exact List.mem_cons_self ..)
        have hcomp := hdet o1 o2 ho1Mem ho2Mem (ho1Src.trans ho2Src.symm) hne12
        cases hl1 : o1.lbl <;> cases hl2 : o2.lbl <;> simp only [hl1, hl2, PebLabel.IsComplement] at hcomp
        . subst hcomp
          cases Classical.em (evalTest t u [] _) with
          | inl ht =>
            exact False.elim (hHalt (Config.mk o1.dst u []) (Exists.intro o1
              (And.intro ho1Mem (And.intro ho1Src.symm
                (And.intro rfl (by rw [hl1]; exact And.intro ht (And.intro rfl rfl)))))))
          | inr hf =>
            exact False.elim (hHalt (Config.mk o2.dst u []) (Exists.intro o2
              (And.intro ho2Mem (And.intro ho2Src.symm
                (And.intro rfl (by rw [hl2]; exact And.intro hf (And.intro rfl rfl)))))))
        . subst hcomp
          cases Classical.em (evalTest t u [] _) with
          | inl ht =>
            exact False.elim (hHalt (Config.mk o2.dst u []) (Exists.intro o2
              (And.intro ho2Mem (And.intro ho2Src.symm
                (And.intro rfl (by rw [hl2]; exact And.intro ht (And.intro rfl rfl)))))))
          | inr hf =>
            exact False.elim (hHalt (Config.mk o1.dst u []) (Exists.intro o1
              (And.intro ho1Mem (And.intro ho1Src.symm
                (And.intro rfl (by rw [hl1]; exact And.intro hf (And.intro rfl rfl)))))))
      | nil =>
        cases hl : o1.lbl with
        | posTest tst =>
          have hfalse : Not (evalTest t u [] tst) := fun ht =>
            hHalt (Config.mk o1.dst u []) (Exists.intro o1
              (And.intro ho1Mem (And.intro ho1Src.symm
                (And.intro rfl (by rw [hl]; exact And.intro ht (And.intro rfl rfl))))))
          have hmem : Membership.mem N.M.instrs
              (PebInstr.mk (ndOrig A k NS q) (.negTest tst)
                (ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _)))) := by
            apply hEmitQ q; unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only; rw [hl]
            exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          have hst : Step N.M t (Config.mk (ndOrig A k NS q) u [])
              (Config.mk (ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _))) u []) :=
            Exists.intro _ (And.intro hmem (And.intro rfl (And.intro rfl (And.intro hfalse (And.intro rfl rfl)))))
          exact Exists.intro 1 (ReachN.succ hst (ReachN.zero _))
        | negTest tst =>
          have htrue : evalTest t u [] tst := Classical.byContradiction fun hf =>
            hHalt (Config.mk o1.dst u []) (Exists.intro o1
              (And.intro ho1Mem (And.intro ho1Src.symm
                (And.intro rfl (by rw [hl]; exact And.intro hf (And.intro rfl rfl))))))
          have hmem : Membership.mem N.M.instrs
              (PebInstr.mk (ndOrig A k NS q) (.posTest tst)
                (ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _)))) := by
            apply hEmitQ q; unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only; rw [hl]
            exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          have hst : Step N.M t (Config.mk (ndOrig A k NS q) u [])
              (Config.mk (ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _))) u []) :=
            Exists.intro _ (And.intro hmem (And.intro rfl (And.intro rfl (And.intro htrue (And.intro rfl rfl)))))
          exact Exists.intro 1 (ReachN.succ hst (ReachN.zero _))
        | op op1 =>
          cases op1 with
          | drop i x =>
            exact False.elim (hHalt (Config.mk o1.dst u [Prod.mk x (u i)])
              (Exists.intro o1 (And.intro ho1Mem (And.intro ho1Src.symm (And.intro rfl
                (by rw [hl]; exact And.intro List.not_mem_nil (And.intro rfl rfl)))))))
          | retrieve _ =>
            have hNopSub : forall z,
                Membership.mem (ndNop (P := S.M.numPebbles) hA hk (ndOrig A k NS q)
                  (ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _)))) z -> Membership.mem N.M.instrs z := fun z hz => by
              apply hEmitQ q; unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only; rw [hl]; exact hz
            exact Exists.intro 1 (ReachN.succ (hNopStep _ _ u [] hNopSub) (ReachN.zero _))
          | up i =>
            have hparNone : parentNode? t (u i) = none := by
              cases hp : parentNode? t (u i) with
              | none => rfl
              | some w =>
                let u' : Fin k -> Node t := fun h => if h = i then w else u h
                have hu'i : u' i = w := by dsimp only [u']; simp only [ite_true]
                have hu'o : forall h, Not (h = i) -> u' h = u h := fun h hne => by
                  dsimp only [u']; simp only [hne, ite_false]
                exact False.elim (hHalt (Config.mk o1.dst u' []) (Exists.intro o1
                  (And.intro ho1Mem (And.intro ho1Src.symm (And.intro rfl
                    (by rw [hl]; exact And.intro (by dsimp only; rw [hu'i]; exact hp) (And.intro hu'o rfl)))))))
            have hch0 : childNo (u i) = 0 :=
              (childNo_eq_zero_iff (u i)).mpr ((parentNode?_eq_none_iff t (u i)).mp hparNone)
            by_cases hmr : 0 < A.maxRank
            . have hNopSub : forall z,
                  Membership.mem (ndNop (P := S.M.numPebbles) hA hk (ndOrig A k NS q)
                    (ndUp A k NS q (Fin.mk 0 hmr))) z -> Membership.mem N.M.instrs z := fun z hz => by
                apply hEmitQ q; unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only; rw [hl]
                dsimp only; simp only [hmr, dite_true]; exact List.mem_append_left _ hz
              have hUpSub : forall z,
                  Membership.mem (ndUpChain (P := S.M.numPebbles) q i o1.dst) z ->
                    Membership.mem N.M.instrs z := fun z hz => by
                apply hEmitQ q; unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only; rw [hl]
                dsimp only; simp only [hmr, dite_true]; exact List.mem_append_right _ hz
              cases hUpMiss q i o1.dst u [] hmr hUpSub hch0 (A.maxRank - 1) 0 hmr (Nat.sub_zero _) with
              | intro m hm => exact Exists.intro (m + 1) (ReachN.succ (hNopStep _ _ u [] hNopSub) hm)
            . have hNopSub : forall z,
                  Membership.mem (ndNop (P := S.M.numPebbles) hA hk (ndOrig A k NS q)
                    (ndRoot A k NS (Fin.mk 0 (Nat.zero_lt_succ _)))) z -> Membership.mem N.M.instrs z := fun z hz => by
                apply hEmitQ q; unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only; rw [hl]
                dsimp only; simp only [hmr, dite_false]; exact hz
              exact Exists.intro 1 (ReachN.succ (hNopStep _ _ u [] hNopSub) (ReachN.zero _))
          | down i j =>
            have hnoChild : Not (j.val < A.rank (nodeLabel t (u i))) := fun hrk => by
              cases (childNode?_isSome_iff t (u i) j).mpr hrk with | intro w hw =>
                let u' : Fin k -> Node t := fun h => if h = i then w else u h
                have hu'i : u' i = w := by dsimp only [u']; simp only [ite_true]
                have hu'o : forall h, Not (h = i) -> u' h = u h := fun h hne => by
                  dsimp only [u']; simp only [hne, ite_false]
                exact hHalt (Config.mk o1.dst u' []) (Exists.intro o1
                  (And.intro ho1Mem (And.intro ho1Src.symm (And.intro rfl
                    (by rw [hl]; exact And.intro (by dsimp only; rw [hu'i]; exact hw) (And.intro hu'o rfl))))))
            have hNopSub : forall z,
                Membership.mem (ndNop (P := S.M.numPebbles) hA hk (ndOrig A k NS q)
                  (ndDown A k NS q (Fin.mk 0 hA))) z -> Membership.mem N.M.instrs z := fun z hz => by
              apply hEmitQ q; unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only; rw [hl]
              exact List.mem_append_left _ hz
            have hDnSub : forall z,
                Membership.mem (ndDownChain (P := S.M.numPebbles) q i j o1.dst) z ->
                  Membership.mem N.M.instrs z := fun z hz => by
              apply hEmitQ q; unfold ndForState; dsimp only; rw [hacc, houts]; dsimp only; rw [hl]
              exact List.mem_append_right _ hz
            cases hDownScan q i j o1.dst u [] hDnSub (nodeLabel t (u i)).val 0
                (Nat.zero_le _) (Nat.sub_zero _) with | intro m hm =>
              simp only [hnoChild, ite_false] at hm
              exact Exists.intro (m + 1) (ReachN.succ (hNopStep _ _ u [] hNopSub) hm)
  constructor
  . intro hacc
    cases hacc with | intro cFinal hcF =>
      have hstAcc : cFinal.state = ndAcc A k NS := Fin.ext (of_decide_eq_true hcF.2.2.2.2)
      have hcFinalEq : cFinal = Config.mk (M := N.M) (ndAcc A k NS) (rootTuple t k) [] :=
        config_ext hstAcc hcF.2.2.1 hcF.2.2.2.1
      rw [hcFinalEq] at hcF
      cases reachN_of_reach hcF.1 with | intro n0 hn0 =>
        suffices forall (bound n : Nat), n <= bound ->
            forall (q : Fin NS) (u : Fin k -> Node t) (alpha : PebStack t S.M.numPebbles),
              alpha.length = S.depth q ->
              ReachN N.M t n (Config.mk (ndOrig A k NS q) u alpha)
                (Config.mk (ndAcc A k NS) (rootTuple t k) []) ->
              Exists fun cS : Config S.M t => Reach S.M t (Config.mk q u alpha) cS /\ IsAcceptingConfig S.M t cS by
          exact this n0 n0 (Nat.le_refl n0) S.M.init (rootTuple t k) [] (by rw [S.init_depth]; rfl) hn0
        intro bound; induction bound with
        | zero =>
          intro n hle q u alpha hstk hr
          have hn0' : n = 0 := Nat.eq_zero_of_le_zero hle
          subst hn0'
          generalize hc1 : Config.mk (M := N.M) (ndOrig A k NS q) u alpha = c1 at hr
          generalize hc2 : Config.mk (M := N.M) (ndAcc A k NS) (rootTuple t k) [] = c2 at hr
          cases hr with
          | zero _ =>
            have hv := congrArg Fin.val (congrArg Config.state (hc1.trans hc2.symm))
            dsimp only [ndOrig, ndAcc] at hv; have := q.isLt; omega
        | succ bound' ih =>
          intro n hle q u alpha hstk hr
          cases Classical.em (IsHalting S.M t (Config.mk q u alpha)) with
          | inl hHalt =>
            cases haccQ : S.M.acc q with
            | false =>
              generalize hc1 : Config.mk (M := N.M) (ndOrig A k NS q) u alpha = c1 at hr
              generalize hc2 : Config.mk (M := N.M) (ndAcc A k NS) (rootTuple t k) [] = c2 at hr
              cases hr with
              | zero _ =>
                have hv := congrArg Fin.val (congrArg Config.state (hc1.trans hc2.symm))
                dsimp only [ndOrig, ndAcc] at hv; have := q.isLt; omega
              | @succ _ _ cMid _ hst _ =>
                rw [<- hc1] at hst
                cases hst with | intro ins hins =>
                  have hsrc : ins.src = ndOrig A k NS q := hins.2.1.symm
                  have hsrcV := congrArg Fin.val hsrc; dsimp only [ndOrig] at hsrcV
                  have hmN : Membership.mem (normalizeDetInstrs hA hk S) ins := hins.1
                  unfold normalizeDetInstrs at hmN
                  cases List.mem_append.mp hmN with
                  | inr hrI =>
                    have hrr := mem_ndRootInstrs_src_range hA hk NS S.M.numPebbles ins hrI
                    have := q.isLt; omega
                  | inl hb =>
                    cases List.mem_flatMap.mp hb with | intro q' hq' =>
                      have ho := mem_ndForState_src_owner hA hk S q' ins hq'.2
                      have hqEq : q' = q := by
                        cases ho with
                        | inl h1 => exact Fin.ext (by omega)
                        | inr h1 => have := q.isLt; omega
                      subst hqEq
                      have hf := hq'.2; unfold ndForState at hf; dsimp only at hf; rw [haccQ] at hf; dsimp only at hf
                      cases List.mem_map.mp hf with | intro o ho =>
                        have hsb := hins.2.2.2
                        rw [<- ho.2] at hsb hins
                        have hstepS : Step S.M t (Config.mk q' u alpha) (Config.mk o.dst cMid.heads cMid.stack) := by
                          refine Exists.intro o
                            (And.intro ((mem_dedupList_iff o S.M.instrs).mp (List.mem_filter.mp ho.1).1)
                              (And.intro (of_decide_eq_true (List.mem_filter.mp ho.1).2).symm (And.intro rfl ?_)))
                          cases hl : o.lbl with
                          | op o' => rw [hl] at hsb; cases o' <;> exact hsb
                          | posTest _ => rw [hl] at hsb; exact hsb
                          | negTest _ => rw [hl] at hsb; exact hsb
                        exact False.elim (hHalt _ hstepS)
            | true =>
              have hDq0 : S.depth q = 0 := S.acc_depth q haccQ
              have hNil : alpha = [] := by
                cases alpha with
                | nil => rfl
                | cons _ _ => rw [hDq0] at hstk; cases hstk
              subst hNil
              cases hHaltAccToRoot q u haccQ hHalt with | intro m hm =>
                have hpref := det_reachN_prefix hNdet t hm hr (hAccHalt (rootTuple t k) [])
                have huEq : rootTuple t k = u :=
                  hRootBwd (n - m) (Fin.mk 0 (Nat.zero_lt_succ _)) u (rootTuple t k) [] [] hpref.2
                exact Exists.intro (Config.mk q u []) (And.intro (RTC.refl _)
                  (And.intro hHalt (And.intro huEq.symm (And.intro rfl haccQ))))
          | inr hNotHalt =>
            have hExStep : Exists fun c' : Config S.M t => Step S.M t (Config.mk q u alpha) c' :=
              Classical.byContradiction fun hne => hNotHalt (fun c' hst => hne (Exists.intro c' hst))
            cases hExStep with | intro c' hc' =>
              cases c' with | mk q' u' alpha' =>
                have hstk' : alpha'.length = S.depth q' :=
                  preStrat_reach_stack_length S t (RTC.of_rel hc') hstk
                cases hStepFwd q q' u u' alpha alpha' hstk hc' with | intro m hm =>
                  have hpref := det_reachN_prefix hNdet t hm hr (hAccHalt (rootTuple t k) [])
                  cases ih (n - (m + 1)) (by omega) q' u' alpha' hstk' hpref.2 with | intro cS hcS =>
                    exact Exists.intro cS (And.intro (RTC.step hc' hcS.1) hcS.2)
  . intro hacc
    cases hacc with | intro cFinal hcF =>
      have hSimReach : forall c1 c2 : Config S.M t, Reach S.M t c1 c2 ->
          c1.stack.length = S.depth c1.state ->
          Reach N.M t (Config.mk (ndOrig A k NS c1.state) c1.heads c1.stack)
            (Config.mk (ndOrig A k NS c2.state) c2.heads c2.stack) := by
        intro c1 c2 hr
        induction hr with
        | refl _ => intro _; exact RTC.refl _
        | @step ca cb cc hst _ ih =>
          intro hstkA
          have hstkB := preStrat_reach_stack_length S t (RTC.of_rel hst) hstkA
          cases ca with | mk qa ua aa =>
            cases cb with | mk qb ub ab =>
              cases hStepFwd qa qb ua ub aa ab hstkA hst with | intro _ hm =>
                exact RTC.trans (reach_of_reachN hm) (ih hstkB)
      cases cFinal with | mk cq ch cst =>
        have hhEq : ch = rootTuple t k := hcF.2.2.1
        have hstEq : cst = [] := hcF.2.2.2.1
        subst hhEq; subst hstEq
        have hr1 : Reach N.M t (initConfig N.M t) (Config.mk (ndOrig A k NS cq) (rootTuple t k) []) :=
          hSimReach (initConfig S.M t) (Config.mk cq (rootTuple t k) []) hcF.1
            (by unfold initConfig; dsimp only; rw [S.init_depth]; rfl)
        cases hHaltAccToRoot cq (rootTuple t k) hcF.2.2.2.2 hcF.2.1 with | intro _ hm =>
          exact Exists.intro (Config.mk (ndAcc A k NS) (rootTuple t k) [])
            (And.intro (RTC.trans hr1 (RTC.trans (reach_of_reachN hm) (hRootFwd R 0 (Nat.zero_le R) (Nat.sub_zero R))))
              (And.intro (hAccHalt (rootTuple t k) []) (And.intro rfl (And.intro rfl
                (by dsimp only [N, normalizeDet, normalizeDetRaw, ndAcc]; exact decide_eq_true rfl)))))

/-- Deterministic positive companion to `naiveDeleteAccOutgoing_unsound`: guarded deterministic
root-accept normalization `normalizeDet` preserves determinism, produces a full `StratifiedNPWA`
(assumptions (1)-(3), zero outgoing instructions from accepting states), and preserves acceptance of
`c(a, a)` on `naiveDeleteCEAutomaton`. -/
theorem guardedNormalizeDet_fixes_CE :
    let N := normalizeDet (by decide : 0 < abcAlphabet.numSyms) (Nat.le_refl 1)
      (stratifyNPWA (by decide : 0 < abcAlphabet.numSyms) (Nat.le_refl 1) naiveDeleteCEAutomaton)
    N.M.IsDet /\
    (forall q, N.M.acc q = true -> forall ins, Membership.mem N.M.instrs ins -> Not (ins.src = q)) /\
    N.M.acc N.M.init = false /\
    Accepts N.M (treeC treeA treeA) := by
  let S := stratifyNPWA (by decide : 0 < abcAlphabet.numSyms) (Nat.le_refl 1) naiveDeleteCEAutomaton
  let N := normalizeDet (by decide : 0 < abcAlphabet.numSyms) (Nat.le_refl 1) S
  have hSdet : S.M.IsDet :=
    stratifyNPWA_isDet (by decide : 0 < abcAlphabet.numSyms) (Nat.le_refl 1) naiveDeleteCEAutomaton_isDet
  refine And.intro (normalizeDet_isDet _ _ hSdet)
    (And.intro N.acc_noOutgoing (And.intro N.init_not_acc ?_))
  rw [normalizeDet_accepts_iff _ _ hSdet, stratifyNPWA_accepts_iff]
  exact naiveDeleteAccOutgoing_unsound.2.1

end PNP.EngelfrietH07PebbleToLogicCore
