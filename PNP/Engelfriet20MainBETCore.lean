/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Engelfriet20GraphAcceptorsAndLogicCore

/-!
# NFA/DFA Closure and Inline `Prop 2.2` (`Engelfriet20MainBETCore`)

Self-contained zero-Mathlib, zero-black-box formalization of finite automata determinization, Boolean
and quotient closures, and Proposition 2.2 (classical Buechi-Elgot-Trakhtenbrot on edge-labeled
string graphs) of:
- Joost Engelfriet and Heiko Vogler, *"A Buechi-Elgot-Trakhtenbrot theorem for automata with MSO
  graph storage"*, *Discrete Mathematics and Theoretical Computer Science* (DMTCS) Vol. 22:4 No. 3
  (Aug 2020), `doi:10.23638/DMTCS-22-4-3` / `arXiv:1905.00559v4`.

## Contents

1. **Finite Automata and Subset Determinization (`FinNFA`, `FinDFA`, `subsetDFA`):**
   - Finite-state NFAs and DFAs over `FinAlpha` alphabets, `BoolVec` subset representation,
     determinization, complementation, intersection, union, and projection.
2. **Classical BET for String Graphs (Proposition 2.2):**
   - Constructive NFA-to-MSO (`nfaToMSO`) and MSO-to-DFA (`msoToEncDFA`) translations over
     edge-labeled string graphs `edGr w`, yielding `prop2_2_bet_strings` with zero black boxes.
-/

set_option autoImplicit false

namespace PNP.Engelfriet20

universe u v

private theorem ite_neg {alpha : Type u} {p : Prop} [d : Decidable p] {a b : alpha}
    (hp : Not p) : (if p then a else b) = b := by
  cases d with
  | isTrue h => exact False.elim (hp h)
  | isFalse _ => rfl

/-! ## Section 1: Finite Automata, `BoolVec`, and Subset Construction -/

/-- Fixed-length Boolean vector supporting computable `FinAlpha` and `DecidableEq`. -/
def BoolVec : Nat -> Type
  | 0 => Unit | n + 1 => Prod Bool (BoolVec n)

/-- `FinAlpha` instance for `BoolVec n`. -/
instance instFinAlphaBoolVec : forall n : Nat, FinAlpha (BoolVec n)
  | 0 => instFinAlphaUnit | n + 1 => letI := instFinAlphaBoolVec n; instFinAlphaProd

/-- `DecidableEq` instance for `BoolVec n`. -/
instance instDecEqBoolVec : forall n : Nat, DecidableEq (BoolVec n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => letI := instDecEqBoolVec n; inferInstanceAs (DecidableEq (Prod Bool (BoolVec n)))

/-- Read bit `i : Fin n` from a `BoolVec n`. -/
def bget : forall {n : Nat}, BoolVec n -> Fin n -> Bool
  | 0, _, i => nomatch i
  | _ + 1, (b, _), Fin.mk 0 _ => b
  | _ + 1, (_, r), Fin.mk (k + 1) hk => bget r (Fin.mk k (Nat.lt_of_succ_lt_succ hk))

/-- Update bit `i : Fin n` in a `BoolVec n`. -/
def bset : forall {n : Nat}, BoolVec n -> Fin n -> Bool -> BoolVec n
  | 0, _, i, _ => nomatch i
  | _ + 1, (_, r), Fin.mk 0 _, v => (v, r)
  | _ + 1, (b, r), Fin.mk (k + 1) hk, v => (b, bset r (Fin.mk k (Nat.lt_of_succ_lt_succ hk)) v)

/-- Build a `BoolVec n` from a Boolean predicate on `Fin n`. -/
def bOfPred : forall {n : Nat}, (Fin n -> Bool) -> BoolVec n
  | 0, _ => ()
  | _ + 1, f => (f (Fin.mk 0 (Nat.zero_lt_succ _)),
      bOfPred (fun i => f (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt))))

/-- Reading bit `i` of `bOfPred f` yields `f i`. -/
theorem bget_bOfPred : forall {n : Nat} (f : Fin n -> Bool) (i : Fin n), bget (bOfPred f) i = f i
  | 0, _, i => nomatch i
  | _ + 1, _, Fin.mk 0 _ => rfl
  | _ + 1, f, Fin.mk (k + 1) hk =>
      bget_bOfPred (fun j => f (Fin.mk (j.val + 1) (Nat.succ_lt_succ j.isLt))) (Fin.mk k (Nat.lt_of_succ_lt_succ hk))

/-- Reading bit `j` of `bset v i b` matches `i = j`. -/
theorem bget_bset : forall {n : Nat} (v : BoolVec n) (i j : Fin n) (b : Bool),
    bget (bset v i b) j = if i = j then b else bget v j
  | 0, _, i, _, _ => nomatch i
  | _ + 1, (_, _), Fin.mk 0 _, Fin.mk 0 _, _ => rfl
  | _ + 1, (_, _), Fin.mk 0 _, Fin.mk (_ + 1) _, _ => by
      dsimp only [bset, bget]; exact (ite_neg (fun h => by cases Fin.ext_iff.mp h)).symm
  | _ + 1, (_, _), Fin.mk (_ + 1) _, Fin.mk 0 _, _ => by
      dsimp only [bset, bget]; exact (ite_neg (fun h => by cases Fin.ext_iff.mp h)).symm
  | _ + 1, (_, r), Fin.mk (i + 1) hi, Fin.mk (j + 1) hj, b => by
      dsimp only [bset, bget]; rw [bget_bset r (Fin.mk i (Nat.lt_of_succ_lt_succ hi))
        (Fin.mk j (Nat.lt_of_succ_lt_succ hj)) b]
      by_cases hij : i = j
      . subst hij; simp
      . have h1 : Not (Fin.mk (i + 1) hi = Fin.mk (j + 1) hj) := fun h => hij (Nat.succ.inj (Fin.ext_iff.mp h))
        have h2 : Not (Fin.mk i (Nat.lt_of_succ_lt_succ hi) = Fin.mk j (Nat.lt_of_succ_lt_succ hj)) :=
          fun h => hij (Fin.ext_iff.mp h)
        rw [ite_neg h1, ite_neg h2]

/-- Extensionality for `BoolVec n` via bitwise equality. -/
theorem boolVec_ext : forall {n : Nat} (v1 v2 : BoolVec n), (forall i : Fin n, bget v1 i = bget v2 i) -> v1 = v2
  | 0, (), (), _ => rfl
  | n + 1, (_, r1), (_, r2), h => Prod.ext (h (Fin.mk 0 (Nat.zero_lt_succ n)))
      (boolVec_ext r1 r2 (fun j => h (Fin.mk (j.val + 1) (Nat.succ_lt_succ j.isLt))))

/-- Nondeterministic finite-state automaton over alphabet `B` and state space `Q`. -/
structure FinNFA (B Q : Type) where
  -- Initial state predicate.
  init : Q -> Prop
  -- Accepting state predicate.
  accept : Q -> Prop
  -- Transition relation `(q, b, q')`.
  trans : Q -> B -> Q -> Prop

/-- Execution path of `FinNFA` from `q` to `q'` reading word `w`. -/
def NFAPath {B Q : Type} (nfa : FinNFA B Q) : Q -> List B -> Q -> Prop
  | q, [], q' => q = q'
  | q, b :: rest, q' => exists qMid, nfa.trans q b qMid /\ NFAPath nfa qMid rest q'

/-- Equivalence between `NFAPath` and an explicit state sequence over `Fin (w.length + 1)`. -/
theorem nfaPath_iff_seq {B Q : Type} (nfa : FinNFA B Q) :
    forall (w : List B) (qa qb : Q),
      NFAPath nfa qa w qb <-> exists qs : Fin (w.length + 1) -> Q,
        qs (Fin.mk 0 (Nat.zero_lt_succ w.length)) = qa /\
        qs (Fin.mk w.length (Nat.lt_succ_self w.length)) = qb /\
        forall k : Fin w.length, nfa.trans (qs (Fin.mk k.val (Nat.lt_succ_of_lt k.isLt))) (w[k.val]'k.isLt)
          (qs (Fin.mk (k.val + 1) (Nat.succ_lt_succ k.isLt)))
  | [], qa, qb => Iff.intro
      (fun hp => by subst hp; exact Exists.intro (fun _ => qa) (And.intro rfl (And.intro rfl (fun k => nomatch k))))
      (fun h => by cases h with | intro _ hq => exact hq.1.symm.trans hq.2.1)
  | b :: rest, qa, qb => by
      constructor
      . intro hp; cases hp with | intro qMid hm =>
          cases (nfaPath_iff_seq nfa rest qMid qb).mp hm.2 with | intro qr hqr =>
            let qs : Fin ((b :: rest).length + 1) -> Q
              | Fin.mk 0 _ => qa
              | Fin.mk (k + 1) hk => qr (Fin.mk k (Nat.lt_of_succ_lt_succ hk))
            refine Exists.intro qs (And.intro rfl (And.intro hqr.2.1 (fun k => ?_)))
            cases k with | mk kv hklt => cases kv with
              | zero => dsimp only [qs]; simp only [List.getElem_cons_zero]; rw [hqr.1]; exact hm.1
              | succ j => dsimp only [qs]; simp only [List.getElem_cons_succ]
                          exact hqr.2.2 (Fin.mk j (Nat.lt_of_succ_lt_succ hklt))
      . intro h; cases h with | intro qs hqs =>
          have htr0 := hqs.2.2 (Fin.mk 0 (Nat.zero_lt_succ rest.length))
          simp only [List.getElem_cons_zero] at htr0; rw [hqs.1] at htr0
          let qMid := qs (Fin.mk 1 (Nat.succ_lt_succ (Nat.zero_lt_succ rest.length)))
          refine Exists.intro qMid (And.intro htr0 ((nfaPath_iff_seq nfa rest qMid qb).mpr ?_))
          refine Exists.intro (fun i => qs (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)))
            (And.intro rfl (And.intro hqs.2.1 (fun k => ?_)))
          simpa only [List.getElem_cons_succ] using hqs.2.2 (Fin.mk (k.val + 1) (Nat.succ_lt_succ k.isLt))

/-- Acceptance of word `w` by `FinNFA`. -/
def NFAAccepts {B Q : Type} (nfa : FinNFA B Q) (w : List B) : Prop :=
  exists q0 qF : Q, nfa.init q0 /\ nfa.accept qF /\ NFAPath nfa q0 w qF

/-- Regularity of a word language `L : List B -> Prop`. -/
def RegLang (B : Type) (L : List B -> Prop) : Prop :=
  exists (Q : Type) (_ : FinAlpha Q) (_ : DecidableEq Q) (nfa : FinNFA B Q), forall w, L w <-> NFAAccepts nfa w

/-- Deterministic finite-state automaton over alphabet `B` and state space `Q`. -/
structure FinDFA (B Q : Type) where
  -- Initial state.
  init : Q
  -- Transition function.
  step : Q -> B -> Q
  -- Accepting-state test.
  accept : Q -> Bool

/-- Run a `FinDFA` from state `q` along word `w`. -/
def DFARun {B Q : Type} (dfa : FinDFA B Q) : Q -> List B -> Q
  | q, [] => q
  | q, b :: rest => DFARun dfa (dfa.step q b) rest

/-- Acceptance of word `w` by `FinDFA`. -/
def DFAAccepts {B Q : Type} (dfa : FinDFA B Q) (w : List B) : Prop :=
  dfa.accept (DFARun dfa dfa.init w) = true

private theorem dfaRun_sink {B Q : Type} (dfa : FinDFA B Q) (q : Q) (h : forall s, dfa.step q s = q) :
    forall w : List B, DFARun dfa q w = q
  | [] => rfl
  | s :: rest => by rw [DFARun, h s]; exact dfaRun_sink dfa q h rest

/-- Appending words composes `DFARun`. -/
theorem dfaRun_append {B Q : Type} (dfa : FinDFA B Q) :
    forall (u v : List B) (q : Q), DFARun dfa q (u ++ v) = DFARun dfa (DFARun dfa q u) v
  | [], _, _ => rfl | _ :: r, v, q => dfaRun_append dfa r v (dfa.step q _)

/-- View a `FinDFA` as a `FinNFA` with identical language. -/
def dfaToNFA {B Q : Type} (dfa : FinDFA B Q) : FinNFA B Q where
  init q := q = dfa.init; accept q := dfa.accept q = true; trans q b q' := dfa.step q b = q'

private theorem nfaPath_dfaToNFA_iff {B Q : Type} (dfa : FinDFA B Q) :
    forall (w : List B) (q q' : Q), NFAPath (dfaToNFA dfa) q w q' <-> DFARun dfa q w = q'
  | [], _, _ => Iff.rfl
  | b :: rest, q, q' => by
      simp only [NFAPath, DFARun, dfaToNFA]; constructor
      . intro h; cases h with | intro _ hm => cases hm with | intro heq hrest =>
          subst heq; exact (nfaPath_dfaToNFA_iff dfa rest _ q').mp hrest
      . intro h; exact Exists.intro (dfa.step q b) (And.intro rfl ((nfaPath_dfaToNFA_iff dfa rest _ q').mpr h))

/-- `dfaToNFA` accepts the exact same words as `dfa`. -/
theorem nfaAccepts_dfaToNFA_iff {B Q : Type} (dfa : FinDFA B Q) (w : List B) :
    NFAAccepts (dfaToNFA dfa) w <-> DFAAccepts dfa w := by
  simp only [NFAAccepts, DFAAccepts]; constructor
  . intro h; cases h with | intro q0 h0 => cases h0 with | intro qF hf =>
      have h0' : q0 = dfa.init := hf.1; subst h0'
      rw [(nfaPath_dfaToNFA_iff dfa w dfa.init qF).mp hf.2.2]; exact hf.2.1
  . intro ha; exact Exists.intro dfa.init (Exists.intro (DFARun dfa dfa.init w)
      (And.intro rfl (And.intro ha ((nfaPath_dfaToNFA_iff dfa w dfa.init _).mpr rfl))))

/-- Convert a `FinDFA` witness into a `RegLang` witness. -/
theorem regLang_of_dfa {B Q : Type} [FinAlpha Q] [DecidableEq Q] {L : List B -> Prop} (dfa : FinDFA B Q)
    (hL : forall w, L w <-> DFAAccepts dfa w) : RegLang B L :=
  Exists.intro Q (Exists.intro inferInstance (Exists.intro inferInstance
    (Exists.intro (dfaToNFA dfa) (fun w => (hL w).trans (nfaAccepts_dfaToNFA_iff dfa w).symm))))

/-- Subset-construction determinization of a `FinNFA` over finite `Q`. -/
noncomputable def subsetDFA {B Q : Type} [FinAlpha Q] (nfa : FinNFA B Q) :
    FinDFA B (BoolVec (FinAlpha.univ : List Q).length) where
  init := bOfPred (fun i => open Classical in decide (nfa.init ((FinAlpha.univ : List Q)[i.val]'i.isLt)))
  step s b := bOfPred (fun j => let qs := (FinAlpha.univ : List Q); (List.finRange qs.length).any (fun i =>
    open Classical in bget s i && decide (nfa.trans (qs[i.val]'i.isLt) b (qs[j.val]'j.isLt))))
  accept s := let qs := (FinAlpha.univ : List Q); (List.finRange qs.length).any (fun i =>
    open Classical in bget s i && decide (nfa.accept (qs[i.val]'i.isLt)))

private theorem dfarun_subsetDFA_iff {B Q : Type} [FinAlpha Q] (nfa : FinNFA B Q) :
    forall (w : List B) (s : BoolVec (FinAlpha.univ : List Q).length) (j : Fin (FinAlpha.univ : List Q).length),
      bget (DFARun (subsetDFA nfa) s w) j = true <-> exists i : Fin (FinAlpha.univ : List Q).length,
        bget s i = true /\
          NFAPath nfa ((FinAlpha.univ : List Q)[i.val]'i.isLt) w ((FinAlpha.univ : List Q)[j.val]'j.isLt)
  | [], s, j => by
      simp only [DFARun, NFAPath]; constructor
      . intro hj; exact Exists.intro j (And.intro hj rfl)
      . intro h; cases h with | intro i hi =>
          have hij := nodup_getElem_inj (FinAlpha.nodup_univ : (FinAlpha.univ : List Q).Nodup) i j hi.2
          subst hij; exact hi.1
  | b :: rest, s, j => by
      classical
      simp only [DFARun, dfarun_subsetDFA_iff nfa rest, NFAPath]; constructor
      . intro h; cases h with | intro k hk =>
          have hk1 := hk.1; dsimp only [subsetDFA] at hk1; rw [bget_bOfPred, List.any_eq_true] at hk1
          cases hk1 with | intro i hi =>
            have hi2 := hi.2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hi2
            exact Exists.intro i (And.intro hi2.1 (Exists.intro _ (And.intro hi2.2 hk.2)))
      . intro h; cases h with | intro i hi => cases hi.2 with | intro qMid hm =>
          cases List.getElem_of_mem (FinAlpha.mem_univ qMid) with | intro kVal hk =>
            let k : Fin (FinAlpha.univ : List Q).length := Fin.mk kVal hk.1
            refine Exists.intro k (And.intro ?_ (by simpa only [k, hk.2] using hm.2))
            dsimp only [subsetDFA]; rw [bget_bOfPred, List.any_eq_true]
            refine Exists.intro i (And.intro (List.mem_finRange i) ?_)
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact And.intro hi.1 (by simpa only [k, hk.2] using hm.1)

/-- `subsetDFA nfa` accepts the exact same language as `nfa`. -/
theorem dfaAccepts_subsetDFA_iff {B Q : Type} [FinAlpha Q] (nfa : FinNFA B Q) (w : List B) :
    DFAAccepts (subsetDFA nfa) w <-> NFAAccepts nfa w := by
  classical
  simp only [DFAAccepts, subsetDFA, List.any_eq_true, NFAAccepts]; constructor
  . intro h; cases h with | intro j hj =>
      have hj2 := hj.2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hj2
      cases (dfarun_subsetDFA_iff nfa w _ j).mp hj2.1 with | intro i hi =>
        have hi1 := hi.1; rw [bget_bOfPred, decide_eq_true_eq] at hi1
        exact Exists.intro _ (Exists.intro _ (And.intro hi1 (And.intro hj2.2 hi.2)))
  . intro h; cases h with | intro q0 h0 => cases h0 with | intro qF hf =>
      cases List.getElem_of_mem (FinAlpha.mem_univ q0) with | intro iVal hi =>
        cases List.getElem_of_mem (FinAlpha.mem_univ qF) with | intro jVal hj =>
          let i : Fin (FinAlpha.univ : List Q).length := Fin.mk iVal hi.1
          let j : Fin (FinAlpha.univ : List Q).length := Fin.mk jVal hj.1
          refine Exists.intro j (And.intro (List.mem_finRange j) ?_)
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine And.intro ((dfarun_subsetDFA_iff nfa w _ j).mpr
            (Exists.intro i (And.intro ?_ (by simpa only [i, j, hi.2, hj.2] using hf.2.2))))
            (by simpa only [j, hj.2] using hf.2.1)
          rw [bget_bOfPred, decide_eq_true_eq, hi.2]; exact hf.1

/-- DFA complementation. -/
def dfaComplement {B Q : Type} (dfa : FinDFA B Q) : FinDFA B Q where
  init := dfa.init; step := dfa.step; accept q := !dfa.accept q

/-- `dfaComplement dfa` accepts `w` iff `dfa` rejects `w`. -/
theorem dfaAccepts_complement {B Q : Type} (dfa : FinDFA B Q) (w : List B) :
    DFAAccepts (dfaComplement dfa) w <-> Not (DFAAccepts dfa w) := by
  have hrun : forall q, DFARun (dfaComplement dfa) q w = DFARun dfa q w := by
    induction w with | nil => intro _; rfl | cons _ _ ih => intro q; exact ih _
  simp only [DFAAccepts]; rw [show (dfaComplement dfa).init = dfa.init from rfl, hrun dfa.init]
  dsimp only [dfaComplement]; cases dfa.accept (DFARun dfa dfa.init w) <;> simp

/-- Product intersection of two DFAs. -/
def dfaInter {B Q1 Q2 : Type} (d1 : FinDFA B Q1) (d2 : FinDFA B Q2) : FinDFA B (Prod Q1 Q2) where
  init := (d1.init, d2.init); step p b := (d1.step p.1 b, d2.step p.2 b); accept p := d1.accept p.1 && d2.accept p.2

private theorem dfaRun_inter {B Q1 Q2 : Type} (d1 : FinDFA B Q1) (d2 : FinDFA B Q2) :
    forall (w : List B) (q1 : Q1) (q2 : Q2), DFARun (dfaInter d1 d2) (q1, q2) w = (DFARun d1 q1 w, DFARun d2 q2 w)
  | [], _, _ => rfl | b :: rest, q1, q2 => dfaRun_inter d1 d2 rest (d1.step q1 b) (d2.step q2 b)

/-- `dfaInter d1 d2` accepts `w` iff both `d1` and `d2` accept `w`. -/
theorem dfaAccepts_inter {B Q1 Q2 : Type} (d1 : FinDFA B Q1) (d2 : FinDFA B Q2) (w : List B) :
    DFAAccepts (dfaInter d1 d2) w <-> DFAAccepts d1 w /\ DFAAccepts d2 w := by
  simp only [DFAAccepts]; rw [show (dfaInter d1 d2).init = (d1.init, d2.init) from rfl, dfaRun_inter]
  simp only [dfaInter, Bool.and_eq_true]

/-- Product union of two DFAs. -/
def dfaUnion {B Q1 Q2 : Type} (d1 : FinDFA B Q1) (d2 : FinDFA B Q2) : FinDFA B (Prod Q1 Q2) where
  init := (d1.init, d2.init); step p b := (d1.step p.1 b, d2.step p.2 b); accept p := d1.accept p.1 || d2.accept p.2

private theorem dfaRun_union {B Q1 Q2 : Type} (d1 : FinDFA B Q1) (d2 : FinDFA B Q2) :
    forall (w : List B) (q1 : Q1) (q2 : Q2), DFARun (dfaUnion d1 d2) (q1, q2) w = (DFARun d1 q1 w, DFARun d2 q2 w)
  | [], _, _ => rfl | b :: rest, q1, q2 => dfaRun_union d1 d2 rest (d1.step q1 b) (d2.step q2 b)

/-- `dfaUnion d1 d2` accepts `w` iff either `d1` or `d2` accepts `w`. -/
theorem dfaAccepts_union {B Q1 Q2 : Type} (d1 : FinDFA B Q1) (d2 : FinDFA B Q2) (w : List B) :
    DFAAccepts (dfaUnion d1 d2) w <-> DFAAccepts d1 w \/ DFAAccepts d2 w := by
  simp only [DFAAccepts]; rw [show (dfaUnion d1 d2).init = (d1.init, d2.init) from rfl, dfaRun_union]
  simp only [dfaUnion, Bool.or_eq_true]

/-- NFA projection collapsing symbols equal under `f : B -> C`. -/
def nfaQuot {B C Q : Type} (dfa : FinDFA B Q) (f : B -> C) : FinNFA B Q where
  init q := q = dfa.init; accept q := dfa.accept q = true; trans q b q' := exists b', f b' = f b /\ dfa.step q b' = q'

private theorem nfaPath_nfaQuot_iff {B C Q : Type} (dfa : FinDFA B Q) (f : B -> C) :
    forall (w : List B) (q q' : Q),
      NFAPath (nfaQuot dfa f) q w q' <-> exists w' : List B, w'.map f = w.map f /\ DFARun dfa q w' = q'
  | [], q, q' => by
      simp only [NFAPath]; constructor
      . intro heq; subst heq; exact Exists.intro [] (And.intro rfl rfl)
      . intro h; cases h with | intro w' hw =>
          cases w' with | nil => exact hw.2 | cons _ _ => have hm := hw.1; simp at hm
  | b :: rest, q, q' => by
      simp only [NFAPath]; constructor
      . intro h; cases h with | intro qMid hm => cases hm.1 with | intro b' hb =>
          cases (nfaPath_nfaQuot_iff dfa f rest qMid q').mp hm.2 with | intro wRest hmr =>
            exact Exists.intro (b' :: wRest)
              (And.intro (by simp only [List.map_cons, hb.1, hmr.1]) (by simp only [DFARun, hb.2, hmr.2]))
      . intro h; cases h with | intro w' hw => cases w' with
        | nil => have hm := hw.1; simp at hm
        | cons b' wRest =>
            have hm := hw.1; simp only [List.map_cons, List.cons.injEq] at hm
            have hrun := hw.2; simp only [DFARun] at hrun
            exact Exists.intro (dfa.step q b') (And.intro (Exists.intro b' (And.intro hm.1 rfl))
              ((nfaPath_nfaQuot_iff dfa f rest _ q').mpr (Exists.intro wRest (And.intro hm.2 hrun))))

/-- `nfaQuot dfa f` accepts `w` iff some `w'` with `w'.map f = w.map f` is accepted by `dfa`. -/
theorem nfaAccepts_nfaQuot_iff {B C Q : Type} (dfa : FinDFA B Q) (f : B -> C) (w : List B) :
    NFAAccepts (nfaQuot dfa f) w <-> exists w' : List B, w'.map f = w.map f /\ DFAAccepts dfa w' := by
  simp only [NFAAccepts, DFAAccepts]; constructor
  . intro h; cases h with | intro q0 h0 => cases h0 with | intro qF hf =>
      have h0' : q0 = dfa.init := hf.1; subst h0'
      cases (nfaPath_nfaQuot_iff dfa f w dfa.init qF).mp hf.2.2 with | intro w' hw =>
        exact Exists.intro w' (And.intro hw.1 (by dsimp only [nfaQuot] at hf; rw [hw.2]; exact hf.2.1))
  . intro h; cases h with | intro w' hw =>
      exact Exists.intro dfa.init (Exists.intro (DFARun dfa dfa.init w')
        (And.intro rfl (And.intro hw.2
          ((nfaPath_nfaQuot_iff dfa f w dfa.init _).mpr (Exists.intro w' (And.intro hw.1 rfl))))))

private theorem edGr_iso_idx {B : Type} (w1 w2 : List B) (j : GraphIso (edGr w1) (edGr w2)) :
    forall k (hk1 : k <= w1.length) (_hk2 : k <= w2.length), (j.toFun (Fin.mk k (Nat.lt_succ_of_le hk1))).val = k
  | 0, hk1, _ => by
      apply Classical.byContradiction; intro hnz
      let v0 := j.toFun (Fin.mk 0 (Nat.lt_succ_of_le hk1))
      have hpos : 0 < v0.val := Nat.pos_of_ne_zero hnz
      have hlt2 : v0.val - 1 < w2.length := by have := v0.isLt; omega
      let p2 : (edGr w2).V := Fin.mk (v0.val - 1) (by omega)
      have he2 : (edGr w2).edge p2 (w2[p2.val]'hlt2) v0 := Exists.intro hlt2 (And.intro (by dsimp [p2]; omega) rfl)
      have he1 := (j.map_edge (j.invFun p2) (w2[p2.val]'hlt2) (Fin.mk 0 (Nat.lt_succ_of_le hk1))).mpr
        (by rw [j.right_inv p2]; exact he2)
      cases he1 with | intro _ hs => simp at hs
  | k + 1, hk1, hk2 => by
      have hprev := edGr_iso_idx w1 w2 j k (Nat.le_of_lt hk1) (Nat.le_of_lt hk2)
      have he1 := (j.map_edge _ (w1[k]'hk1) _).mp (Exists.intro hk1 (And.intro rfl rfl) :
        (edGr w1).edge (Fin.mk k (Nat.lt_succ_of_le (Nat.le_of_lt hk1))) (w1[k]'hk1)
          (Fin.mk (k + 1) (Nat.lt_succ_of_le hk1)))
      cases he1 with | intro _ hs => exact hs.1.trans (congrArg Nat.succ hprev)

private theorem edGr_iso_len_le {B : Type} (w1 w2 : List B) (j : GraphIso (edGr w1) (edGr w2)) :
    w1.length <= w2.length := by
  apply Classical.byContradiction; intro hgt; have hlt : w2.length < w1.length := Nat.lt_of_not_ge hgt
  have hj := edGr_iso_idx w1 w2 j w2.length (Nat.le_of_lt hlt) (Nat.le_refl w2.length)
  have he1 : (edGr w1).edge (Fin.mk w2.length (Nat.lt_succ_of_le (Nat.le_of_lt hlt)))
      (w1[w2.length]'hlt) (Fin.mk (w2.length + 1) (Nat.lt_succ_of_le hlt)) := Exists.intro hlt (And.intro rfl rfl)
  cases (j.map_edge _ _ _).mp he1 with | intro hlt_out _ => rw [hj] at hlt_out; exact Nat.lt_irrefl _ hlt_out

/-- Two `edGr` string graphs are isomorphic if and only if their underlying words are equal. -/
theorem edGr_iso_iff {B : Type} (w1 w2 : List B) : Nonempty (GraphIso (edGr w1) (edGr w2)) <-> w1 = w2 := by
  constructor
  . intro h; cases h with | intro iso =>
      apply List.ext_getElem (Nat.le_antisymm (edGr_iso_len_le w1 w2 iso) (edGr_iso_len_le w2 w1 iso.symm))
      intro i hi1 hi2
      have h1 := edGr_iso_idx w1 w2 iso i (Nat.le_of_lt hi1) (Nat.le_of_lt hi2)
      have he1 : (edGr w1).edge (Fin.mk i (Nat.lt_succ_of_le (Nat.le_of_lt hi1))) (w1[i]'hi1)
          (Fin.mk (i + 1) (Nat.lt_succ_of_le hi1)) := Exists.intro hi1 (And.intro rfl rfl)
      cases (iso.map_edge _ (w1[i]'hi1) _).mp he1 with | intro _ hsym => simp only [h1] at hsym; exact hsym.2.symm
  . intro h; subst h; exact Nonempty.intro (GraphIso.refl (edGr w1))

/-! ## Section 2: Classical Buechi-Elgot-Trakhtenbrot on String Graphs (`Prop 2.2`) -/

/-- Bind `k` existential set variables `0, 1, ..., k - 1` around `body`. -/
def bindExSets {Sigma Gamma : Type} : Nat -> MSOFormula Sigma Gamma -> MSOFormula Sigma Gamma
  | 0, body => body
  | k + 1, body => .exSet k (bindExSets k body)

private theorem eval_congr_fs {Sigma Gamma : Type} {g : FinGraph Sigma Gamma}
    (body : MSOFormula Sigma Gamma) {rho1 rho2 : Valuation g}
    (hev : eval g rho1 body) (hfn : rho1.fn = rho2.fn)
    (hfs : forall Z u, rho1.fs Z u <-> rho2.fs Z u) :
    eval g rho2 body :=
  (eval_congr_free body (fun x _ => congrFun hfn x) (fun Z _ u => hfs Z u)).mp hev

private theorem updS_bind_iff {V : Type} {k : Nat} (Sk : V -> Prop) (S0 : Fin k -> V -> Prop)
    (S1 : Fin (k + 1) -> V -> Prop)
    (h0 : forall i u, S0 i u <-> S1 (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)) u)
    (hk : forall u, Sk u <-> S1 (Fin.mk k (Nat.lt_succ_self k)) u)
    (fs : SVar -> V -> Prop) (Z : SVar) (u : V) :
    (if h : Z < k then S0 (Fin.mk Z h) u else (if Z = k then Sk else fs Z) u) <->
      (if h : Z < k + 1 then S1 (Fin.mk Z h) u else fs Z u) := by
  by_cases hlt : Z < k
  . simp only [hlt, Nat.lt_succ_of_lt hlt, dite_true, h0]
  . by_cases heq : Z = k
    . subst heq; simp only [Nat.lt_irrefl, dite_false, ite_true, Nat.lt_succ_self, dite_true, hk]
    . have hnl : Not (Z < k + 1) :=
        fun h => heq (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.not_lt.mp hlt))
      simp only [hlt, dite_false, heq, ite_false, hnl]

private theorem eval_bindExSets {Sigma Gamma : Type} {g : FinGraph Sigma Gamma}
    (body : MSOFormula Sigma Gamma) :
    forall (k : Nat) (rho : Valuation g),
      eval g rho (bindExSets k body) <->
        exists S : Fin k -> g.V -> Prop,
          eval g { rho with fs := fun Z u => if h : Z < k then S (Fin.mk Z h) u else rho.fs Z u } body
  | 0, rho => by
      simp only [bindExSets]; constructor
      . intro h; exact Exists.intro (fun i => nomatch i) (eval_congr_fs body h rfl (fun _ _ => by simp))
      . intro h; cases h with | intro _ hb => exact eval_congr_fs body hb rfl (fun _ _ => by simp)
  | k + 1, rho => by
      simp only [bindExSets, eval]; constructor
      . intro h; cases h with | intro Sk hSk =>
          cases (eval_bindExSets body k (rho.updS k Sk)).mp hSk with | intro S hS =>
            let S1 : Fin (k + 1) -> g.V -> Prop :=
              fun i u => if h : i.val < k then S (Fin.mk i.val h) u else Sk u
            refine Exists.intro S1 (eval_congr_fs body hS rfl (fun Z u => ?_))
            simp only [Valuation.updS]
            exact updS_bind_iff Sk S S1
              (fun i _ => by simp only [i.isLt, dite_true, S1])
              (fun _ => by simp only [Nat.lt_irrefl, dite_false, S1]) rho.fs Z u
      . intro h; cases h with | intro S hS =>
          refine Exists.intro (S (Fin.mk k (Nat.lt_succ_self k)))
            ((eval_bindExSets body k (rho.updS k (S (Fin.mk k (Nat.lt_succ_self k))))).mpr
              (Exists.intro (fun i => S (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)))
                (eval_congr_fs body hS rfl (fun Z u => ?_))))
          simp only [Valuation.updS]
          exact (updS_bind_iff (S (Fin.mk k (Nat.lt_succ_self k)))
            (fun i => S (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))) S
            (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) rho.fs Z u).symm

private theorem freeF_bindExSets {Sigma Gamma : Type} (body : MSOFormula Sigma Gamma) :
    forall k, FreeF (bindExSets k body) = FreeF body
  | 0 => rfl
  | k + 1 => freeF_bindExSets body k

private theorem freeS_bindExSets_sub {Sigma Gamma : Type} (body : MSOFormula Sigma Gamma) :
    forall k Z, Membership.mem (FreeS (bindExSets k body)) Z ->
      Membership.mem (FreeS body) Z /\ k <= Z
  | 0, Z, h => And.intro h (Nat.zero_le Z)
  | k + 1, Z, h => by
      simp only [bindExSets, FreeS, List.mem_filter] at h
      have hrec := freeS_bindExSets_sub body k Z h.1
      exact And.intro hrec.1 (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hrec.2 (Ne.symm (bne_iff_ne.mp h.2))))

private theorem freeF_bigOr_sub {Sigma Gamma alpha : Type} (xs : List alpha)
    (f : alpha -> MSOFormula Sigma Gamma) (P : FVar -> Prop)
    (hf : forall a z, Membership.mem (FreeF (f a)) z -> P z) :
    forall z, Membership.mem (FreeF (bigOr xs f)) z -> P z := by
  induction xs with
  | nil => intro z hz; simp [bigOr, msoFalse, msoTrue, FreeF] at hz
  | cons a _ ih => intro z hz; simp only [bigOr, FreeF, List.mem_append] at hz
                   cases hz with | inl h1 => exact hf a z h1 | inr h2 => exact ih z h2

private theorem freeF_bigAnd_sub {Sigma Gamma alpha : Type} (xs : List alpha)
    (f : alpha -> MSOFormula Sigma Gamma) (P : FVar -> Prop)
    (hf : forall a z, Membership.mem (FreeF (f a)) z -> P z) :
    forall z, Membership.mem (FreeF (bigAnd xs f)) z -> P z := by
  induction xs with
  | nil => intro z hz; simp [bigAnd, msoTrue, FreeF] at hz
  | cons a _ ih => intro z hz; simp only [bigAnd, conj, FreeF, List.mem_append] at hz
                   cases hz with | inl h1 => exact hf a z h1 | inr h2 => exact ih z h2

private theorem freeS_bigOr_sub {Sigma Gamma alpha : Type} (xs : List alpha)
    (f : alpha -> MSOFormula Sigma Gamma) (P : SVar -> Prop)
    (hf : forall a Z, Membership.mem (FreeS (f a)) Z -> P Z) :
    forall Z, Membership.mem (FreeS (bigOr xs f)) Z -> P Z := by
  induction xs with
  | nil => intro Z hZ; simp [bigOr, msoFalse, msoTrue, FreeS] at hZ
  | cons a _ ih => intro Z hZ; simp only [bigOr, FreeS, List.mem_append] at hZ
                   cases hZ with | inl h1 => exact hf a Z h1 | inr h2 => exact ih Z h2

private theorem freeS_bigAnd_sub {Sigma Gamma alpha : Type} (xs : List alpha)
    (f : alpha -> MSOFormula Sigma Gamma) (P : SVar -> Prop)
    (hf : forall a Z, Membership.mem (FreeS (f a)) Z -> P Z) :
    forall Z, Membership.mem (FreeS (bigAnd xs f)) Z -> P Z := by
  induction xs with
  | nil => intro Z hZ; simp [bigAnd, msoTrue, FreeS] at hZ
  | cons a _ ih => intro Z hZ; simp only [bigAnd, conj, FreeS, List.mem_append] at hZ
                   cases hZ with | inl h1 => exact hf a Z h1 | inr h2 => exact ih Z h2

/-- Constructive MSO formula over `(Unit, B)` defining `edGr(L(nfa))` (`Prop 2.2`, forward). -/
noncomputable def nfaToMSO {B Q : Type} [FinAlpha B] [DecidableEq B] [FinAlpha Q]
    (nfa : FinNFA B Q) : MSOFormula Unit B :=
  let qs := (FinAlpha.univ : List Q); let m := qs.length; let bs := (FinAlpha.univ : List B)
  let pairs := (List.finRange m).flatMap (fun i => (List.finRange m).map (fun j => (i, j)))
  let partFormula : MSOFormula Unit B :=
    allNode 0 (conj (bigOr (List.finRange m) (fun i => .mem 0 i.val))
      (bigAnd pairs (fun p => if p.1 = p.2 then msoTrue else .neg (conj (.mem 0 p.1.val) (.mem 0 p.2.val)))))
  let initFormula : MSOFormula Unit B :=
    .exNode 0 (conj (.neg (.exNode 1 (edgeList bs 1 0)))
      (bigOr (List.finRange m) (fun i =>
        open Classical in if nfa.init (qs[i.val]'i.isLt) then .mem 0 i.val else msoFalse)))
  let accFormula : MSOFormula Unit B :=
    .exNode 0 (conj (.neg (.exNode 1 (edgeList bs 0 1)))
      (bigOr (List.finRange m) (fun i =>
        open Classical in if nfa.accept (qs[i.val]'i.isLt) then .mem 0 i.val else msoFalse)))
  let transFormula : MSOFormula Unit B :=
    allNode 0 (allNode 1 (bigAnd bs (fun b => imp (.edge b 0 1) (bigOr pairs (fun p =>
      open Classical in if nfa.trans (qs[p.1.val]'p.1.isLt) b (qs[p.2.val]'p.2.isLt)
      then conj (.mem 0 p.1.val) (.mem 1 p.2.val) else msoFalse)))))
  conj stringFormula (bindExSets m (conj partFormula (conj initFormula (conj accFormula transFormula))))

private theorem endCond_freeF {B : Type} {m : Nat} (bs : List B) (a b : FVar)
    (P : Fin m -> Prop) (z : FVar)
    (hz : Membership.mem (FreeF (Sigma := Unit) (.exNode 0 (conj (.neg (.exNode 1 (edgeList bs a b)))
      (bigOr (List.finRange m) (fun i => open Classical in if P i then .mem 0 i.val else msoFalse))))) z) :
    (a = 0 /\ b = 1) \/ (a = 1 /\ b = 0) -> False := by
  intro hab; simp only [conj, FreeF, List.mem_filter, List.mem_append] at hz
  have hz1 : z != 0 := hz.2
  rcases hz.1 with h1 | h2
  . cases freeF_edgeList bs a b z h1.1 with
    | inl ha => subst ha; rcases hab with h01 | h10
                . simp [h01.1] at hz1
                . exact absurd h1.2 (by simp [h10.1])
    | inr hb => subst hb; rcases hab with h01 | h10
                . exact absurd h1.2 (by simp [h01.2])
                . simp [h10.2] at hz1
  . have h0 := freeF_bigOr_sub (List.finRange m) (fun i => (open Classical in
        if P i then .mem 0 i.val else msoFalse : MSOFormula Unit B)) (fun z0 => z0 = 0) (fun i z0 h => by
      by_cases hi : P i
      . simp only [hi, ite_true, FreeF, List.mem_singleton] at h; exact h
      . simp [hi, msoFalse, msoTrue, FreeF] at h) z h2
    subst h0; simp at hz1

private theorem endCond_freeS {B : Type} {m : Nat} (bs : List B) (a b : FVar)
    (P : Fin m -> Prop) (Z : SVar)
    (hZ : Membership.mem (FreeS (Sigma := Unit) (edgeList bs a b)) Z \/
      Membership.mem (FreeS (Sigma := Unit) (Gamma := B) (bigOr (List.finRange m) (fun i =>
        open Classical in if P i then .mem 0 i.val else msoFalse))) Z) :
    Z < m := by
  simp only [freeS_edgeList, List.not_mem_nil, false_or] at hZ
  exact freeS_bigOr_sub (List.finRange m) (fun i => (open Classical in
    if P i then .mem 0 i.val else msoFalse : MSOFormula Unit B)) (fun Z0 => Z0 < m) (fun i _ h => by
    by_cases hi : P i
    . simp only [hi, ite_true, FreeS, List.mem_singleton] at h; rw [h]; exact i.isLt
    . simp [hi, msoFalse, msoTrue, FreeS] at h) Z hZ

/-- `nfaToMSO nfa` is closed. -/
theorem nfaToMSO_closed {B Q : Type} [FinAlpha B] [DecidableEq B] [FinAlpha Q]
    (nfa : FinNFA B Q) : Closed (nfaToMSO nfa) := by
  unfold nfaToMSO; refine closed_conj stringFormula_closed ?_
  let qs := (FinAlpha.univ : List Q); let m := qs.length; let bs := (FinAlpha.univ : List B)
  let pairs := (List.finRange m).flatMap (fun i => (List.finRange m).map (fun j => (i, j)))
  constructor
  . rw [freeF_bindExSets]; apply List.eq_nil_iff_forall_not_mem.mpr; intro z hz
    simp only [conj, FreeF, List.mem_append] at hz
    rcases hz with hp | hi | ha | ht
    . simp only [allNode, FreeF, List.mem_filter, List.mem_append] at hp
      rcases hp.1 with h1 | h2
      . have := freeF_bigOr_sub (List.finRange m) (fun i => .mem 0 i.val) (fun z0 => z0 = 0)
          (fun _ _ h => List.mem_singleton.mp h) z h1; subst this; simp at hp
      . have := freeF_bigAnd_sub pairs (fun p => if p.1 = p.2 then msoTrue else
            .neg (conj (.mem 0 p.1.val) (.mem 0 p.2.val))) (fun z0 => z0 = 0) (fun p _ h0 => by
          by_cases heq : p.1 = p.2
          . simp [heq, msoTrue, FreeF] at h0
          . simp only [heq, ite_false, FreeF, conj, List.mem_append, List.mem_singleton] at h0
            cases h0 with | inl h => exact h | inr h => exact h) z h2
        subst this; simp at hp
    . exact endCond_freeF bs 1 0 _ z hi (Or.inr (And.intro rfl rfl))
    . exact endCond_freeF bs 0 1 _ z ha (Or.inl (And.intro rfl rfl))
    . simp only [allNode, FreeF, List.mem_filter] at ht
      have h01 := freeF_bigAnd_sub bs (fun b => imp (.edge b 0 1) (bigOr pairs (fun p =>
          open Classical in if nfa.trans (qs[p.1.val]'p.1.isLt) b (qs[p.2.val]'p.2.isLt)
          then conj (.mem 0 p.1.val) (.mem 1 p.2.val) else msoFalse)))
        (fun z0 => z0 = 0 \/ z0 = 1) (fun b z0 h0 => by
        simp only [imp, FreeF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h0
        rcases h0 with (rfl | rfl) | hr
        . exact Or.inl rfl
        . exact Or.inr rfl
        . exact freeF_bigOr_sub pairs _ (fun z1 => z1 = 0 \/ z1 = 1) (fun p _ h1 => by
            by_cases hc : nfa.trans (qs[p.1.val]'p.1.isLt) b (qs[p.2.val]'p.2.isLt)
            . simp only [hc, ite_true, conj, FreeF, List.mem_append, List.mem_singleton] at h1
              cases h1 with | inl h => exact Or.inl h | inr h => exact Or.inr h
            . simp [hc, msoFalse, msoTrue, FreeF] at h1) z0 hr) z ht.1.1
      cases h01 with | inl h => subst h; simp at ht | inr h => subst h; simp at ht
  . apply List.eq_nil_iff_forall_not_mem.mpr; intro Z hZ
    have hsub := freeS_bindExSets_sub _ m Z hZ
    have hin : Z < m := by
      simp only [conj, FreeS, List.mem_append] at hsub
      rcases hsub.1 with hp | hi | ha | ht
      . simp only [allNode, FreeS, List.mem_append] at hp; cases hp with
        | inl h1 =>
            exact freeS_bigOr_sub (List.finRange m) (fun i => .mem 0 i.val) (fun Z0 => Z0 < m)
              (fun i _ h0 => by rw [List.mem_singleton.mp h0]; exact i.isLt) Z h1
        | inr h2 =>
            exact freeS_bigAnd_sub pairs _ (fun Z0 => Z0 < m) (fun p _ h0 => by
              by_cases heq : p.1 = p.2
              . simp [heq, msoTrue, FreeS] at h0
              . simp only [heq, ite_false, FreeS, List.mem_append, List.mem_singleton] at h0
                cases h0 with | inl h => rw [h]; exact p.1.isLt | inr h => rw [h]; exact p.2.isLt) Z h2
      . exact endCond_freeS bs 1 0 _ Z hi
      . exact endCond_freeS bs 0 1 _ Z ha
      . simp only [allNode, FreeS] at ht
        exact freeS_bigAnd_sub bs _ (fun Z0 => Z0 < m) (fun b Z0 h0 => by
          simp only [imp, FreeS, List.mem_append, List.not_mem_nil, false_or] at h0
          exact freeS_bigOr_sub pairs _ (fun Z1 => Z1 < m) (fun p _ h1 => by
            split at h1
            . simp only [FreeS, List.mem_append, List.mem_singleton] at h1
              cases h1 with | inl h => rw [h]; exact p.1.isLt | inr h => rw [h]; exact p.2.isLt
            . simp [msoFalse, msoTrue, FreeS] at h1) Z0 h0) Z ht
    exact False.elim (Nat.not_le_of_gt hin hsub.2)

private theorem list_getElem_congr {alpha : Type u} {l1 l2 : List alpha} (h : l1 = l2)
    (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length) : l1[i]'h1 = l2[i]'h2 := by subst h; rfl

private def edV {B : Type} (w : List B) (k : Nat) (hk : k < w.length + 1) : (edGr w).V := Fin.mk k hk
private def edIdx {B : Type} {w : List B} (u : (edGr w).V) : Nat := u.val
private theorem edIdx_lt {B : Type} {w : List B} (u : (edGr w).V) : edIdx u < w.length + 1 := u.isLt
private theorem edV_ext {B : Type} {w : List B} {u v : (edGr w).V} (h : edIdx u = edIdx v) : u = v := Fin.ext h
private theorem ed_edge_iff {B : Type} (w : List B) (u v : (edGr w).V) (b : B) :
    (edGr w).edge u b v <-> exists h : edIdx u < w.length, edIdx v = edIdx u + 1 /\ w[edIdx u]'h = b := Iff.rfl
private theorem eval_exNode {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (x : FVar) (p : MSOFormula Sigma Gamma) :
    eval g rho (.exNode x p) <-> exists u : g.V, eval g (rho.updN x u) p := Iff.rfl
private theorem eval_neg {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (p : MSOFormula Sigma Gamma) : eval g rho (.neg p) <-> Not (eval g rho p) := Iff.rfl
private theorem eval_mem_u {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (x : FVar) (Z : SVar) : eval g rho (.mem x Z) <-> rho.fs Z (rho.fn x) := Iff.rfl
private theorem updN_fn_self {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (x : FVar) (u : g.V) : (rho.updN x u).fn x = u := by simp [Valuation.updN]
private theorem updN_fn_ne {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    {x y : FVar} (u : g.V) (hne : Not (y = x)) : (rho.updN x u).fn y = rho.fn y := by simp [Valuation.updN, hne]
private theorem updN_fs {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (x : FVar) (u : g.V) : (rho.updN x u).fs = rho.fs := rfl

private theorem eval_mem_bind {B Q : Type} [FinAlpha Q] {w : List B}
    (S : Fin (FinAlpha.univ : List Q).length -> (edGr w).V -> Prop)
    (rho : Valuation (edGr w)) (u : (edGr w).V) (i : Fin (FinAlpha.univ : List Q).length) :
    eval (edGr w) ({ rho with fs := fun Z k =>
      if h : Z < (FinAlpha.univ : List Q).length then S (Fin.mk Z h) k else rho.fs Z k }.updN 0 u)
      (.mem 0 i.val) <-> S i u := by
  rw [eval_mem_u, updN_fs, updN_fn_self]; simp only [i.isLt, dite_true]

/-- `nfaToMSO nfa` holds on `g` iff `g` is isomorphic to `edGr w` for some `w` accepted by `nfa`. -/
theorem evalClosed_nfaToMSO_iff {B Q : Type} [FinAlpha B] [DecidableEq B] [FinAlpha Q]
    (nfa : FinNFA B Q) (g : FinGraph Unit B) :
    evalClosed (nfaToMSO nfa) g <-> exists w : List B, NFAAccepts nfa w /\ Nonempty (GraphIso g (edGr w)) := by
  classical
  let qs := (FinAlpha.univ : List Q); let m := qs.length; let bs := (FinAlpha.univ : List B)
  let pairs := (List.finRange m).flatMap (fun i => (List.finRange m).map (fun j => (i, j)))
  have hpair_mem : forall i j : Fin m, Membership.mem pairs (i, j) := fun i j =>
    List.mem_flatMap.mpr (Exists.intro i (And.intro (List.mem_finRange i)
      (List.mem_map.mpr (Exists.intro j (And.intro (List.mem_finRange j) rfl)))))
  unfold nfaToMSO; dsimp only [evalClosed]; rw [eval_conj]
  rw [show eval g (defaultValuation g) stringFormula = evalClosed stringFormula g from rfl,
    evalClosed_stringFormula_edGr_iff]
  constructor
  . intro h; cases h with | intro hw hrest => cases hw with | intro w hiso => cases hiso with | intro iso =>
      refine Exists.intro w (And.intro ?_ (Nonempty.intro iso))
      have hrun := (graphIso_eval_iff iso _ (defaultValuation g)).mp hrest
      rw [eval_bindExSets] at hrun; cases hrun with | intro S hbody =>
        simp only [eval_conj, eval_allNode, eval_exNode, eval_neg, eval_bigOr, eval_bigAnd, eval_imp,
          eval_edgeList] at hbody
        have hpart := hbody.1; have hinit := hbody.2.1; have hacc := hbody.2.2.1; have htrans := hbody.2.2.2
        have huniq : forall k : (edGr w).V,
            exists i : Fin m, S i k /\ (forall j : Fin m, S j k -> j = i) := fun k => by
          cases (hpart k).1 with | intro i hi =>
            have hik : S i k := (eval_mem_bind S _ k i).mp hi.2
            refine Exists.intro i (And.intro hik (fun j hj => Classical.byContradiction (fun hne => by
              have hdis := (hpart k).2 (j, i) (hpair_mem j i); dsimp only at hdis
              rw [ite_neg hne, eval_neg, eval_conj, eval_mem_bind, eval_mem_bind] at hdis
              exact hdis (And.intro hj hik))))
        let idxAt : (edGr w).V -> Fin m := fun k => Classical.choose (huniq k)
        have hidxUniq : forall k j, S j k -> j = idxAt k := fun k => (Classical.choose_spec (huniq k)).2
        let stateSeq : Fin (w.length + 1) -> Q := fun k => let idx := idxAt (edV w k.val k.isLt); qs[idx.val]'idx.isLt
        have hq0 : nfa.init (stateSeq (Fin.mk 0 (Nat.zero_lt_succ w.length))) := by
          cases hinit with | intro k0 hk0_ex => cases hk0_ex.2 with | intro i0 hi0_ex =>
            have hk0 : edIdx k0 = 0 := Classical.byContradiction (fun hnz => by
              have hpos : 0 < edIdx k0 := Nat.pos_of_ne_zero hnz
              have hlt : edIdx k0 - 1 < w.length := by have := edIdx_lt k0; omega
              exact hk0_ex.1 (Exists.intro (edV w (edIdx k0 - 1) (Nat.lt_succ_of_lt hlt))
                (Exists.intro (w[edIdx k0 - 1]'hlt) (And.intro (FinAlpha.mem_univ _)
                  (by simp only [updN_fn_ne _ _ (by decide : Not ((0 : FVar) = 1)), updN_fn_self]
                      exact (ed_edge_iff w _ k0 _).mpr
                        (Exists.intro hlt (And.intro (Nat.sub_add_cancel hpos).symm rfl)))))))
            have hk0' : k0 = edV w 0 (Nat.zero_lt_succ w.length) := edV_ext hk0
            subst hk0'; have hi0 := hi0_ex.2; split at hi0
            next hinit_i0 =>
              rw [eval_mem_bind] at hi0
              have heq := congrArg (fun idx : Fin m => qs[idx.val]'idx.isLt) (hidxUniq _ i0 hi0).symm
              change stateSeq (Fin.mk 0 (Nat.zero_lt_succ w.length)) = qs[i0.val]'i0.isLt at heq
              rw [heq]; exact hinit_i0
            next => simp only [eval_msoFalse] at hi0
        have hqF : nfa.accept (stateSeq (Fin.mk w.length (Nat.lt_succ_self w.length))) := by
          cases hacc with | intro kF hkF_ex => cases hkF_ex.2 with | intro iF hiF_ex =>
            have hkF : edIdx kF = w.length := Classical.byContradiction (fun hne => by
              have hlt : edIdx kF < w.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (edIdx_lt kF)) hne
              exact hkF_ex.1 (Exists.intro (edV w (edIdx kF + 1) (Nat.succ_lt_succ hlt))
                (Exists.intro (w[edIdx kF]'hlt) (And.intro (FinAlpha.mem_univ _)
                  (by simp only [updN_fn_ne _ _ (by decide : Not ((0 : FVar) = 1)), updN_fn_self]
                      exact (ed_edge_iff w kF _ _).mpr (Exists.intro hlt (And.intro rfl rfl)))))))
            have hkF' : kF = edV w w.length (Nat.lt_succ_self w.length) := edV_ext hkF
            subst hkF'; have hiF := hiF_ex.2; split at hiF
            next hacc_iF =>
              rw [eval_mem_bind] at hiF
              have heq := congrArg (fun idx : Fin m => qs[idx.val]'idx.isLt) (hidxUniq _ iF hiF).symm
              change stateSeq (Fin.mk w.length (Nat.lt_succ_self w.length)) = qs[iF.val]'iF.isLt at heq
              rw [heq]; exact hacc_iF
            next => simp only [eval_msoFalse] at hiF
        have hstep : forall k : Fin w.length,
            nfa.trans (stateSeq (Fin.mk k.val (Nat.lt_succ_of_lt k.isLt))) (w[k.val]'k.isLt)
              (stateSeq (Fin.mk (k.val + 1) (Nat.succ_lt_succ k.isLt))) := fun k => by
          have hk := htrans (edV w k.val (Nat.lt_succ_of_lt k.isLt)) (edV w (k.val + 1) (Nat.succ_lt_succ k.isLt))
            (w[k.val]'k.isLt) (FinAlpha.mem_univ _)
            (by simp only [eval, updN_fn_ne _ _ (by decide : Not ((0 : FVar) = 1)), updN_fn_self]
                exact (ed_edge_iff w _ _ _).mpr (Exists.intro k.isLt (And.intro rfl rfl)))
          cases hk with | intro p hp_ex => cases p with | mk i j =>
            have hp := hp_ex.2; dsimp only at hp; split at hp
            next htr =>
              rw [eval_conj, eval_mem_u, eval_mem_u, updN_fn_ne _ _ (by decide : Not ((0 : FVar) = 1)),
                updN_fn_self, updN_fn_self] at hp
              simp only [updN_fs, show i.val < (FinAlpha.univ : List Q).length from i.isLt,
                show j.val < (FinAlpha.univ : List Q).length from j.isLt, dite_true] at hp
              have hi_eq := congrArg (fun idx : Fin m => qs[idx.val]'idx.isLt) (hidxUniq _ i hp.1).symm
              have hj_eq := congrArg (fun idx : Fin m => qs[idx.val]'idx.isLt) (hidxUniq _ j hp.2).symm
              change stateSeq (Fin.mk k.val (Nat.lt_succ_of_lt k.isLt)) = qs[i.val]'i.isLt at hi_eq
              change stateSeq (Fin.mk (k.val + 1) (Nat.succ_lt_succ k.isLt)) = qs[j.val]'j.isLt at hj_eq
              rw [hi_eq, hj_eq]; exact htr
            next => simp only [eval_msoFalse] at hp
        exact Exists.intro (stateSeq (Fin.mk 0 (Nat.zero_lt_succ w.length)))
          (Exists.intro (stateSeq (Fin.mk w.length (Nat.lt_succ_self w.length)))
            (And.intro hq0 (And.intro hqF ((nfaPath_iff_seq nfa w _ _).mpr
              (Exists.intro stateSeq (And.intro rfl (And.intro rfl hstep)))))))
  . intro h; cases h with | intro w hw => cases hw.2 with | intro iso =>
      refine And.intro (Exists.intro w (Nonempty.intro iso)) ((graphIso_eval_iff iso _ (defaultValuation g)).mpr ?_)
      rw [eval_bindExSets]; cases hw.1 with | intro q0 h0 => cases h0 with | intro qF hf =>
        cases (nfaPath_iff_seq nfa w q0 qF).mp hf.2.2 with | intro seq hseq =>
          let S : Fin m -> (edGr w).V -> Prop := fun i k => seq (Fin.mk (edIdx k) (edIdx_lt k)) = qs[i.val]'i.isLt
          refine Exists.intro S ?_
          simp only [eval_conj, eval_allNode, eval_exNode, eval_neg, eval_bigOr, eval_bigAnd, eval_imp, eval_edgeList]
          refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
          . intro k; constructor
            . have hmem := FinAlpha.mem_univ (seq (Fin.mk (edIdx k) (edIdx_lt k)))
              cases List.getElem_of_mem hmem with | intro iVal hi =>
                let i : Fin m := Fin.mk iVal hi.1
                refine Exists.intro i (And.intro (List.mem_finRange i) ?_); rw [eval_mem_bind]; exact hi.2.symm
            . intro p _; by_cases heq : p.1 = p.2
              . simp [heq, eval_msoTrue]
              . rw [ite_neg heq, eval_neg, eval_conj, eval_mem_bind, eval_mem_bind]
                intro hp; exact heq (nodup_getElem_inj (FinAlpha.nodup_univ : (FinAlpha.univ : List Q).Nodup)
                  p.1 p.2 (hp.1.symm.trans hp.2))
          . refine Exists.intro (edV w 0 (Nat.zero_lt_succ w.length)) (And.intro ?_ ?_)
            . intro h; cases h with | intro _ h1 => cases h1 with | intro _ h2 =>
                simp only [updN_fn_self, ed_edge_iff] at h2
                cases h2.2 with | intro _ h3 => exact Nat.succ_ne_zero _ h3.1.symm
            . cases List.getElem_of_mem (FinAlpha.mem_univ q0) with | intro iVal hi =>
                let i : Fin m := Fin.mk iVal hi.1
                have hinit_i : nfa.init (qs[i.val]'i.isLt) := by rw [hi.2]; exact hf.1
                refine Exists.intro i (And.intro (List.mem_finRange i) ?_); split
                next => rw [eval_mem_bind]; exact hseq.1.trans hi.2.symm
                next hni => exact False.elim (hni hinit_i)
          . refine Exists.intro (edV w w.length (Nat.lt_succ_self w.length)) (And.intro ?_ ?_)
            . intro h; cases h with | intro _ h1 => cases h1 with | intro _ h2 =>
                simp only [updN_fn_ne _ _ (by decide : Not ((0 : FVar) = 1)), updN_fn_self, ed_edge_iff] at h2
                cases h2.2 with | intro hlt _ => exact Nat.lt_irrefl w.length hlt
            . cases List.getElem_of_mem (FinAlpha.mem_univ qF) with | intro iVal hi =>
                let i : Fin m := Fin.mk iVal hi.1
                have hacc_i : nfa.accept (qs[i.val]'i.isLt) := by rw [hi.2]; exact hf.2.1
                refine Exists.intro i (And.intro (List.mem_finRange i) ?_); split
                next => rw [eval_mem_bind]; exact hseq.2.1.trans hi.2.symm
                next hna => exact False.elim (hna hacc_i)
          . intro u v b _ hvu
            simp only [eval, updN_fn_ne _ _ (by decide : Not ((0 : FVar) = 1)), updN_fn_self] at hvu
            cases (ed_edge_iff w u v b).mp hvu with | intro hlt hr =>
              have huMem := FinAlpha.mem_univ (seq (Fin.mk (edIdx u) (edIdx_lt u)))
              have hvMem := FinAlpha.mem_univ (seq (Fin.mk (edIdx v) (edIdx_lt v)))
              cases List.getElem_of_mem huMem with | intro iVal hi =>
                cases List.getElem_of_mem hvMem with | intro jVal hj =>
                  let i : Fin m := Fin.mk iVal hi.1; let j : Fin m := Fin.mk jVal hj.1
                  have hv_eq : Fin.mk (edIdx v) (edIdx_lt v) =
                      Fin.mk (edIdx u + 1) (Nat.succ_lt_succ hlt) := Fin.ext hr.1
                  have htr_ij : nfa.trans (qs[i.val]'i.isLt) b (qs[j.val]'j.isLt) := by
                    rw [hi.2, hj.2, hv_eq, <- hr.2]; exact hseq.2.2 (Fin.mk (edIdx u) hlt)
                  refine Exists.intro (i, j) (And.intro (hpair_mem i j) ?_); dsimp only; split
                  next => rw [eval_conj, eval_mem_u, eval_mem_u, updN_fn_ne _ _ (by decide : Not ((0 : FVar) = 1)),
                            updN_fn_self, updN_fn_self]
                          simp only [updN_fs, show i.val < (FinAlpha.univ : List Q).length from i.isLt,
                            show j.val < (FinAlpha.univ : List Q).length from j.isLt, dite_true, S]
                          exact And.intro hi.2.symm hj.2.symm
                  next hnt => exact False.elim (hnt htr_ij)

/-- Alphabet symbol encoding a vertex position of `edGr w` together with `kF` FO and `kS` SO bits. -/
abbrev EncSym (B : Type) (kF kS : Nat) : Type :=
  Prod (Option B) (Prod (BoolVec kF) (BoolVec kS))

/-- Validity predicate for the `Option B` string backbone of `ew : List (EncSym B kF kS)`. -/
def ValidStr {B : Type} {kF kS : Nat} (ew : List (EncSym B kF kS)) : Prop :=
  0 < ew.length /\
  forall i (hi : i < ew.length),
    (i + 1 < ew.length -> (ew[i]'hi).1.isSome = true) /\
    (i + 1 = ew.length -> (ew[i]'hi).1 = none)

private theorem validStr_tail {B : Type} {kF kS : Nat} (b : B) (fv : BoolVec kF) (sv : BoolVec kS)
    (rest : List (EncSym B kF kS)) (h : ValidStr ((some b, fv, sv) :: rest)) : ValidStr rest := by
  cases rest with
  | nil => have := (h.2 0 (by simp)).2 rfl; simp at this
  | cons _ _ =>
      refine And.intro (by simp) (fun i hi => ?_)
      have hs := h.2 (i + 1) (Nat.succ_lt_succ hi)
      exact And.intro (fun hlt => hs.1 (Nat.succ_lt_succ hlt)) (fun heq => hs.2 (congrArg Nat.succ heq))

/-- Direct 3-state DFA recognizing `ValidStr` (`0` = scanning `some`, `1` = saw final `none`, `2` = dead). -/
def validStrDFA (B : Type) (kF kS : Nat) : FinDFA (EncSym B kF kS) (Fin 3) where
  init := Fin.mk 0 (by decide); accept q := q.val == 1
  step q s :=
    if q.val = 0 then (if s.1.isSome then Fin.mk 0 (by decide) else Fin.mk 1 (by decide)) else Fin.mk 2 (by decide)

private theorem dfaRun_validStrDFA_one {B : Type} {kF kS : Nat} :
    forall ew : List (EncSym B kF kS), (DFARun (validStrDFA B kF kS) (Fin.mk 1 (by decide)) ew).val = 1 <-> ew = []
  | [] => Iff.intro (fun _ => rfl) (fun _ => rfl)
  | s :: rest => by
      rw [DFARun, show (validStrDFA B kF kS).step (Fin.mk 1 (by decide)) s = Fin.mk 2 (by decide) from rfl,
        dfaRun_sink (validStrDFA B kF kS) (Fin.mk 2 (by decide)) (fun _ => rfl) rest]; simp

private theorem dfaRun_validStrDFA_zero {B : Type} {kF kS : Nat} :
    forall ew : List (EncSym B kF kS), (DFARun (validStrDFA B kF kS) (Fin.mk 0 (by decide)) ew).val = 1 <-> ValidStr ew
  | [] => by
      simp only [DFARun, ValidStr, List.length_nil]
      exact Iff.intro (fun h => by cases h) (fun h => False.elim (Nat.lt_irrefl 0 h.1))
  | s :: rest => by
      rw [DFARun, show (validStrDFA B kF kS).step (Fin.mk 0 (by decide)) s =
        (if s.1.isSome then Fin.mk 0 (by decide) else Fin.mk 1 (by decide)) from rfl]
      cases hsome : s.1.isSome with
      | false =>
          have hnone : s.1 = none := by cases h1 : s.1 <;> simp_all
          simp only [Bool.false_eq_true, ite_false, dfaRun_validStrDFA_one]; constructor
          . intro h; subst h; refine And.intro (by simp) (fun i hi => ?_)
            cases i with | zero => exact And.intro (fun hlt => by simp at hlt) (fun _ => hnone) | succ j => simp at hi
          . intro hv; cases rest with
            | nil => rfl | cons _ _ => have := (hv.2 0 (by simp)).1 (by simp); simp [hnone] at this
      | true =>
          simp only [ite_true, dfaRun_validStrDFA_zero rest]; constructor
          . intro hv; refine And.intro (by simp) (fun i hi => ?_)
            cases i with
            | zero =>
                exact And.intro (fun _ => hsome)
                  (fun heq => by simp only [List.length_cons] at heq; have := hv.1; omega)
            | succ j =>
                simp only [List.getElem_cons_succ, List.length_cons]; have h' := hv.2 j (Nat.lt_of_succ_lt_succ hi)
                exact And.intro (fun hlt => h'.1 (by omega)) (fun heq => h'.2 (by omega))
          . intro hv; cases rest with
            | nil => have hn := (hv.2 0 (by simp)).2 rfl
                     simp only [List.getElem_cons_zero] at hn; rw [hn] at hsome; simp at hsome
            | cons _ _ => exact And.intro (by simp) (fun j hj => by
                have h' := hv.2 (j + 1) (Nat.succ_lt_succ hj)
                simp only [List.getElem_cons_succ, List.length_cons] at h'
                simp only [List.length_cons]
                exact And.intro (fun hlt => h'.1 (by omega)) (fun heq => h'.2 (by omega)))

/-- Singleton predicate for FO variable `x : Fin kF` inside `ew`. -/
def ValidFVar {B : Type} {kF kS : Nat} (x : Fin kF) (ew : List (EncSym B kF kS)) : Prop :=
  exists i : Fin ew.length, bget (ew[i.val]'i.isLt).2.1 x = true /\
    forall j : Fin ew.length, bget (ew[j.val]'j.isLt).2.1 x = true -> j = i

private theorem validFVar_rest_false {B : Type} {kF kS : Nat} {x : Fin kF}
    {s : EncSym B kF kS} {rest : List (EncSym B kF kS)}
    (hv : ValidFVar x (s :: rest)) (hs : bget s.2.1 x = true) :
    forall j : Fin rest.length, bget (rest[j.val]'j.isLt).2.1 x = false := by
  intro j; apply Classical.byContradiction; intro hne
  have hjt : bget (rest[j.val]'j.isLt).2.1 x = true := by cases hb : bget (rest[j.val]'j.isLt).2.1 x <;> simp_all
  cases hv with | intro _ hi =>
    cases Fin.ext_iff.mp ((hi.2 (Fin.mk 0 (Nat.zero_lt_succ rest.length)) hs).trans
      (hi.2 (Fin.mk (j.val + 1) (Nat.succ_lt_succ j.isLt)) hjt).symm)

private theorem validFVar_cons_false {B : Type} {kF kS : Nat} {x : Fin kF}
    {s : EncSym B kF kS} {rest : List (EncSym B kF kS)} (hs : bget s.2.1 x = false) :
    ValidFVar x (s :: rest) <-> ValidFVar x rest := by
  constructor
  . intro h; cases h with | intro i hi => cases i with | mk iv hilt => cases iv with
      | zero => simp [hs] at hi
      | succ i' =>
          refine Exists.intro (Fin.mk i' (Nat.lt_of_succ_lt_succ hilt)) (And.intro hi.1 (fun j hj => ?_))
          exact Fin.ext (Nat.succ.inj (congrArg Fin.val (hi.2 (Fin.mk (j.val + 1) (Nat.succ_lt_succ j.isLt)) hj)))
  . intro h; cases h with | intro i hi =>
      refine Exists.intro (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)) (And.intro hi.1 (fun j hj => ?_))
      cases j with | mk jv hjlt => cases jv with
        | zero => simp [hs] at hj
        | succ j' =>
            exact Fin.ext (congrArg Nat.succ (congrArg Fin.val (hi.2 (Fin.mk j' (Nat.lt_of_succ_lt_succ hjlt)) hj)))

/-- Direct 3-state DFA recognizing `ValidFVar x` (`0` = unseen, `1` = seen once, `2` = dead). -/
def validFVarDFA (B : Type) (kF kS : Nat) (x : Fin kF) : FinDFA (EncSym B kF kS) (Fin 3) where
  init := Fin.mk 0 (by decide); accept q := q.val == 1
  step q s :=
    if q.val = 0 then (if bget s.2.1 x then Fin.mk 1 (by decide) else Fin.mk 0 (by decide))
    else if q.val = 1 then (if bget s.2.1 x then Fin.mk 2 (by decide) else Fin.mk 1 (by decide))
    else Fin.mk 2 (by decide)

private theorem dfaRun_validFVar_one {B : Type} {kF kS : Nat} (x : Fin kF) :
    forall ew : List (EncSym B kF kS),
      (DFARun (validFVarDFA B kF kS x) (Fin.mk 1 (by decide)) ew).val = 1 <->
        forall i : Fin ew.length, bget (ew[i.val]'i.isLt).2.1 x = false
  | [] => Iff.intro (fun _ i => nomatch i) (fun _ => rfl)
  | s :: rest => by
      rw [DFARun, show (validFVarDFA B kF kS x).step (Fin.mk 1 (by decide)) s =
        (if bget s.2.1 x then Fin.mk 2 (by decide) else Fin.mk 1 (by decide)) from rfl]
      cases hx : bget s.2.1 x with
      | true =>
          simp only [ite_true, dfaRun_sink (validFVarDFA B kF kS x) (Fin.mk 2 (by decide)) (fun _ => rfl) rest]
          exact Iff.intro (fun h => by cases h) (fun h => by have := h (Fin.mk 0 (by simp)); simp [hx] at this)
      | false =>
          simp only [Bool.false_eq_true, ite_false, dfaRun_validFVar_one x rest]; constructor
          . intro h i; cases i with | mk iv hilt => cases iv with
              | zero => exact hx | succ j => exact h (Fin.mk j (Nat.lt_of_succ_lt_succ hilt))
          . intro h j; exact h (Fin.mk (j.val + 1) (Nat.succ_lt_succ j.isLt))

private theorem dfaAccepts_validFVarDFA_iff {B : Type} {kF kS : Nat} (x : Fin kF) :
    forall ew : List (EncSym B kF kS), DFAAccepts (validFVarDFA B kF kS x) ew <-> ValidFVar x ew
  | [] => by simp only [DFAAccepts, DFARun, validFVarDFA, ValidFVar]
             exact Iff.intro (fun h => by cases h) (fun (Exists.intro i _) => nomatch i)
  | s :: rest => by
      rw [DFAAccepts, show (validFVarDFA B kF kS x).init = Fin.mk 0 (by decide) from rfl,
        show forall q, (validFVarDFA B kF kS x).accept q = (q.val == 1) from fun _ => rfl, DFARun,
        show (validFVarDFA B kF kS x).step (Fin.mk 0 (by decide)) s =
          (if bget s.2.1 x then Fin.mk 1 (by decide) else Fin.mk 0 (by decide)) from rfl, beq_iff_eq]
      cases hx : bget s.2.1 x with
      | true =>
          simp only [ite_true, dfaRun_validFVar_one]; constructor
          . intro hfalse; refine Exists.intro (Fin.mk 0 (by simp)) (And.intro hx (fun j hj => ?_))
            cases j with | mk jv hjlt => cases jv with
              | zero => rfl | succ j' => have := hfalse (Fin.mk j' (Nat.lt_of_succ_lt_succ hjlt)); simp [this] at hj
          . intro h; exact validFVar_rest_false h hx
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          have ih := dfaAccepts_validFVarDFA_iff x rest
          rw [DFAAccepts, show (validFVarDFA B kF kS x).init = Fin.mk 0 (by decide) from rfl,
            show forall q, (validFVarDFA B kF kS x).accept q = (q.val == 1) from fun _ => rfl, beq_iff_eq] at ih
          exact ih.trans (validFVar_cons_false hx).symm

/-- Full validity predicate for `EncSym B kF kS` words. -/
def ValidEnc {B : Type} {kF kS : Nat} (ew : List (EncSym B kF kS)) : Prop :=
  ValidStr ew /\ forall x : Fin kF, ValidFVar x ew

/-- Existentially packaged DFA witness over `EncSym B kF kS`. -/
structure EncDFA (B : Type) (kF kS : Nat) where
  -- State space of the DFA.
  Q : Type
  -- Finite-alphabet witness for `Q`.
  finQ : FinAlpha Q
  -- Decidable-equality witness for `Q`.
  decQ : DecidableEq Q
  -- Underlying deterministic automaton.
  dfa : FinDFA (EncSym B kF kS) Q

private def validEncFVarsDFA (B : Type) (kF kS : Nat) : forall m : Nat, m <= kF -> EncDFA B kF kS
  | 0, _ => { Q := Unit, finQ := inferInstance, decQ := inferInstance
              dfa := { init := (), step := fun _ _ => (), accept := fun _ => true } }
  | m + 1, hm =>
      let prev := validEncFVarsDFA B kF kS m (Nat.le_of_lt hm); letI := prev.finQ; letI := prev.decQ
      { Q := Prod prev.Q (Fin 3), finQ := inferInstance, decQ := inferInstance
        dfa := dfaInter prev.dfa (validFVarDFA B kF kS (Fin.mk m hm)) }

private theorem dfaAccepts_validEncFVarsDFA {B : Type} (kF kS : Nat) :
    forall (m : Nat) (hm : m <= kF) (ew : List (EncSym B kF kS)),
      DFAAccepts (validEncFVarsDFA B kF kS m hm).dfa ew <-> forall x : Fin kF, x.val < m -> ValidFVar x ew
  | 0, _, ew => by
      have hacc : DFAAccepts (validEncFVarsDFA B kF kS 0 (Nat.zero_le kF)).dfa ew := by
        simp [DFAAccepts, validEncFVarsDFA]
      exact Iff.intro (fun _ x hx => False.elim (Nat.not_lt_zero _ hx)) (fun _ => hacc)
  | m + 1, hm, ew => by
      simp only [validEncFVarsDFA, dfaAccepts_inter, dfaAccepts_validEncFVarsDFA kF kS m, dfaAccepts_validFVarDFA_iff]
      constructor
      . intro h x hx; by_cases hxm : x.val < m
        . exact h.1 x hxm
        . have hxeq : x = Fin.mk m hm := Fin.ext (show x.val = m by have := x.isLt; omega)
          rw [hxeq]; exact h.2
      . intro hall
        exact And.intro (fun x hx => hall x (Nat.lt_succ_of_lt hx)) (hall (Fin.mk m hm) (Nat.lt_succ_self m))

/-- Canonical DFA recognizing `ValidEnc`. -/
def validEncDFA (B : Type) (kF kS : Nat) : EncDFA B kF kS :=
  let fv := validEncFVarsDFA B kF kS kF (Nat.le_refl kF); letI := fv.finQ; letI := fv.decQ
  { Q := Prod (Fin 3) fv.Q, finQ := inferInstance, decQ := inferInstance
    dfa := dfaInter (validStrDFA B kF kS) fv.dfa }

private theorem dfaAccepts_validEncDFA_iff {B : Type} (kF kS : Nat) (ew : List (EncSym B kF kS)) :
    DFAAccepts (validEncDFA B kF kS).dfa ew <-> ValidEnc ew := by
  simp only [validEncDFA, dfaAccepts_inter, dfaAccepts_validEncFVarsDFA, ValidEnc]
  rw [DFAAccepts, show (validStrDFA B kF kS).init = Fin.mk 0 (by decide) from rfl,
    show forall q, (validStrDFA B kF kS).accept q = (q.val == 1) from fun _ => rfl,
    beq_iff_eq, dfaRun_validStrDFA_zero]
  exact Iff.intro (fun h => And.intro h.1 (fun x => h.2 x x.isLt)) (fun h => And.intro h.1 (fun x _ => h.2 x))

/-- Extract word `w : List B` from a `ValidStr` encoded list `ew`. -/
def decodeWord {B : Type} {kF kS : Nat} (ew : List (EncSym B kF kS)) : List B :=
  (ew.map Prod.fst).filterMap id

private theorem decodeWord_cons_some {B : Type} {kF kS : Nat} (b : B) (fv : BoolVec kF) (sv : BoolVec kS)
    (rest : List (EncSym B kF kS)) :
    decodeWord ((some b, fv, sv) :: rest) = b :: decodeWord rest := rfl

/-- `decodeWord ew` has length `ew.length - 1` under `ValidStr ew`. -/
theorem decodeWord_length {B : Type} {kF kS : Nat} :
    forall ew : List (EncSym B kF kS), ValidStr ew -> (decodeWord ew).length + 1 = ew.length
  | [], And.intro hpos _ => False.elim (Nat.lt_irrefl 0 hpos)
  | (none, _, _) :: rest, And.intro _ hspec => by
      cases rest with | nil => rfl | cons _ _ => have := (hspec 0 (by simp)).1 (by simp); simp at this
  | (some b, fv, sv) :: rest, h => by
      have ih := decodeWord_length rest (validStr_tail b fv sv rest h)
      rw [decodeWord_cons_some, List.length_cons, List.length_cons, ih]

/-- Every prefix index `i < (decodeWord ew).length` recovers the `some`-symbol at `ew[i]`. -/
theorem decodeWord_getElem {B : Type} {kF kS : Nat} :
    forall (ew : List (EncSym B kF kS)) (hew : ValidStr ew) (i : Nat) (hi : i < (decodeWord ew).length),
      (ew[i]'(by have := decodeWord_length ew hew; omega)).1 = some ((decodeWord ew)[i]'hi)
  | [], And.intro hpos _, _, _ => False.elim (Nat.lt_irrefl 0 hpos)
  | (none, _, _) :: rest, And.intro _ hspec, _, hi => by
      cases rest with
      | nil => simp [decodeWord] at hi
      | cons _ _ => have := (hspec 0 (by simp)).1 (by simp); simp at this
  | (some b, fv, sv) :: rest, hew, i, hi => by
      have hrest := validStr_tail b fv sv rest hew
      cases i with
      | zero => rfl
      | succ j =>
          simp only [decodeWord_cons_some] at hi
          simp only [decodeWord_cons_some, List.getElem_cons_succ]
          exact decodeWord_getElem rest hrest j (Nat.lt_of_succ_lt_succ hi)

private noncomputable def pickFVar {B : Type} {kF kS : Nat} {ew : List (EncSym B kF kS)}
    (x : Fin kF) (hx : ValidFVar x ew) : Fin ew.length := Classical.choose hx

private theorem pickFVar_spec {B : Type} {kF kS : Nat} {ew : List (EncSym B kF kS)}
    (x : Fin kF) (hx : ValidFVar x ew) :
    bget (ew[(pickFVar x hx).val]'(pickFVar x hx).isLt).2.1 x = true /\
    forall j : Fin ew.length, bget (ew[j.val]'j.isLt).2.1 x = true -> j = pickFVar x hx :=
  Classical.choose_spec hx

/-- Extract a valuation on `edGr (decodeWord ew)` from `ew` satisfying `ValidEnc ew`. -/
noncomputable def decodeVal {B : Type} {kF kS : Nat} (ew : List (EncSym B kF kS))
    (hew : ValidEnc ew) : Valuation (edGr (decodeWord ew)) where
  fn x := if h : x < kF then edV (decodeWord ew) (pickFVar (Fin.mk x h) (hew.2 (Fin.mk x h))).val
      (by have hl := decodeWord_length ew hew.1; have hi := (pickFVar (Fin.mk x h) (hew.2 (Fin.mk x h))).isLt; omega)
    else edV (decodeWord ew) 0 (Nat.zero_lt_succ _)
  fs X v := if h : X < kS then
      bget (ew[edIdx v]'(by have hl := decodeWord_length ew hew.1;
                             have hv := edIdx_lt v; omega)).2.2 (Fin.mk X h) = true
    else False

private theorem decodeVal_fn_iff {B : Type} {kF kS : Nat} (ew : List (EncSym B kF kS))
    (hew : ValidEnc ew) (x : Fin kF) (v : (edGr (decodeWord ew)).V) :
    (decodeVal ew hew).fn x.val = v <->
      bget (ew[edIdx v]'(by have hl := decodeWord_length ew hew.1; have hv := edIdx_lt v; omega)).2.1 x = true := by
  have hl := decodeWord_length ew hew.1
  cases x with | mk xv hx =>
    have hfn : (decodeVal ew hew).fn xv = edV (decodeWord ew) (pickFVar (Fin.mk xv hx) (hew.2 (Fin.mk xv hx))).val
        (by have hi := (pickFVar (Fin.mk xv hx) (hew.2 (Fin.mk xv hx))).isLt; omega) := by
      simp only [decodeVal, hx, dite_true]
    have hspec := pickFVar_spec (Fin.mk xv hx) (hew.2 (Fin.mk xv hx))
    constructor
    . intro h; rw [<- h, hfn]; exact hspec.1
    . intro hv; rw [hfn]; refine Fin.ext ?_
      exact (congrArg Fin.val (hspec.2 (Fin.mk (edIdx v) (by have := edIdx_lt v; omega)) hv)).symm

/-- Direct 2-state DFA for `x in X`. -/
def memAtomDFA (B : Type) (kF kS : Nat) (x : Fin kF) (X : Fin kS) : FinDFA (EncSym B kF kS) Bool where
  init := false; accept q := q; step q s := q || (bget s.2.1 x && bget s.2.2 X)

private theorem dfaRun_memAtomDFA_iff {B : Type} {kF kS : Nat} (x : Fin kF) (X : Fin kS) :
    forall (ew : List (EncSym B kF kS)) (q : Bool),
      DFARun (memAtomDFA B kF kS x X) q ew = true <-> q = true \/
        exists i : Fin ew.length, bget (ew[i.val]'i.isLt).2.1 x = true /\ bget (ew[i.val]'i.isLt).2.2 X = true
  | [], _ => by
      simp only [DFARun]; exact Iff.intro Or.inl
        (fun h => by cases h with | inl hq => exact hq | inr hi => cases hi with | intro i _ => exact nomatch i)
  | s :: rest, q => by
      rw [DFARun, show (memAtomDFA B kF kS x X).step q s = (q || (bget s.2.1 x && bget s.2.2 X)) from rfl,
        dfaRun_memAtomDFA_iff x X rest, Bool.or_eq_true, Bool.and_eq_true]; constructor
      . intro h; cases h with
        | inl h1 => cases h1 with
          | inl hq => exact Or.inl hq | inr hs => exact Or.inr (Exists.intro (Fin.mk 0 (by simp)) hs)
        | inr hr => cases hr with
          | intro i hi => exact Or.inr (Exists.intro (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)) hi)
      . intro h; cases h with
        | inl hq => exact Or.inl (Or.inl hq)
        | inr hi => cases hi with | intro i hp => cases i with | mk iv hilt => cases iv with
            | zero => exact Or.inl (Or.inr hp)
            | succ j => exact Or.inr (Exists.intro (Fin.mk j (Nat.lt_of_succ_lt_succ hilt)) hp)

/-- Direct 4-state DFA checking `edge_b(x, y)` on `ValidEnc` strings. -/
noncomputable def edgeAtomDFA (B : Type) (kF kS : Nat) (b : B) (x y : Fin kF) :
    FinDFA (EncSym B kF kS) (Fin 4) where
  init := Fin.mk 0 (by decide); accept q := q.val == 2
  step q s :=
    if q.val = 0 then
      if bget s.2.1 x then (open Classical in if s.1 = some b then Fin.mk 1 (by decide) else Fin.mk 3 (by decide))
      else Fin.mk 0 (by decide)
    else if q.val = 1 then (if bget s.2.1 y then Fin.mk 2 (by decide) else Fin.mk 3 (by decide))
    else if q.val = 2 then Fin.mk 2 (by decide) else Fin.mk 3 (by decide)

private theorem dfaRun_edgeAtom_one {B : Type} {kF kS : Nat} (b : B) (x y : Fin kF) :
    forall ew : List (EncSym B kF kS),
      (DFARun (edgeAtomDFA B kF kS b x y) (Fin.mk 1 (by decide)) ew).val = 2 <->
        exists s rest, ew = s :: rest /\ bget s.2.1 y = true
  | [] => Iff.intro (fun h => by cases h)
      (fun h => by cases h with | intro _ hr => cases hr with | intro _ hc => cases hc.1)
  | s :: rest => by
      rw [DFARun, show (edgeAtomDFA B kF kS b x y).step (Fin.mk 1 (by decide)) s =
        (if bget s.2.1 y then Fin.mk 2 (by decide) else Fin.mk 3 (by decide)) from rfl]
      cases hy : bget s.2.1 y with
      | true =>
          simp only [ite_true, dfaRun_sink (edgeAtomDFA B kF kS b x y) (Fin.mk 2 (by decide)) (fun _ => rfl) rest]
          exact Iff.intro (fun _ => Exists.intro s (Exists.intro rest (And.intro rfl hy))) (fun _ => trivial)
      | false =>
          simp only [Bool.false_eq_true, ite_false,
            dfaRun_sink (edgeAtomDFA B kF kS b x y) (Fin.mk 3 (by decide)) (fun _ => rfl) rest]; constructor
          . intro h; cases h
          . intro h; cases h with | intro _ hr => cases hr with | intro _ hc => cases hc.1; simp [hy] at hc

private theorem dfaAccepts_edgeAtom_of_valid {B : Type} {kF kS : Nat} (b : B) (x y : Fin kF) :
    forall ew : List (EncSym B kF kS), ValidFVar x ew ->
      (DFAAccepts (edgeAtomDFA B kF kS b x y) ew <->
        exists i : Nat, exists h : i + 1 < ew.length,
          (ew[i]'(Nat.lt_trans (Nat.lt_succ_self i) h)).1 = some b /\
          bget (ew[i]'(Nat.lt_trans (Nat.lt_succ_self i) h)).2.1 x = true /\ bget (ew[i + 1]'h).2.1 y = true)
  | [], hvf => by cases hvf with | intro i _ => exact nomatch i
  | s :: rest, hvf => by
      classical
      rw [DFAAccepts, show (edgeAtomDFA B kF kS b x y).init = Fin.mk 0 (by decide) from rfl,
        show forall q, (edgeAtomDFA B kF kS b x y).accept q = (q.val == 2) from fun _ => rfl, DFARun,
        show (edgeAtomDFA B kF kS b x y).step (Fin.mk 0 (by decide)) s =
          (if bget s.2.1 x then (open Classical in if s.1 = some b then Fin.mk 1 (by decide) else Fin.mk 3 (by decide))
           else Fin.mk 0 (by decide)) from rfl, beq_iff_eq]
      cases hx : bget s.2.1 x with
      | true =>
          have hrf := validFVar_rest_false hvf hx
          by_cases hs1 : s.1 = some b
          . simp only [ite_true, hs1, dfaRun_edgeAtom_one]; constructor
            . intro h; cases h with | intro s' hr => cases hr with | intro r' hsr =>
                cases hsr with | intro hrest hy =>
                  subst hrest; exact Exists.intro 0 (Exists.intro (by simp) (And.intro hs1 (And.intro hx hy)))
            . intro h; cases h with | intro i hi => cases hi with | intro hlt hc => cases i with
                | zero => cases rest with
                    | nil => simp at hlt | cons s' r' => exact Exists.intro s' (Exists.intro r' (And.intro rfl hc.2.2))
                | succ j => have := hrf (Fin.mk j (by simp only [List.length_cons] at hlt; omega)); simp [this] at hc
          . simp only [ite_true, hs1, ite_false,
              dfaRun_sink (edgeAtomDFA B kF kS b x y) (Fin.mk 3 (by decide)) (fun _ => rfl) rest]; constructor
            . intro h; cases h
            . intro h; cases h with | intro i hi => cases hi with | intro hlt hc => cases i with
                | zero => exact False.elim (hs1 hc.1)
                | succ j => have := hrf (Fin.mk j (by simp only [List.length_cons] at hlt; omega)); simp [this] at hc
      | false =>
          have hvf_rest := (validFVar_cons_false hx).mp hvf
          simp only [Bool.false_eq_true, ite_false]
          have ih := dfaAccepts_edgeAtom_of_valid b x y rest hvf_rest
          rw [DFAAccepts, show (edgeAtomDFA B kF kS b x y).init = Fin.mk 0 (by decide) from rfl,
            show forall q, (edgeAtomDFA B kF kS b x y).accept q = (q.val == 2) from fun _ => rfl, beq_iff_eq] at ih
          rw [ih]; constructor
          . intro h; cases h with | intro i hi => cases hi with | intro hlt hc =>
              exact Exists.intro (i + 1) (Exists.intro (Nat.succ_lt_succ hlt) hc)
          . intro h; cases h with | intro i hi => cases hi with | intro hlt hc => cases i with
              | zero => simp [hx] at hc | succ j => exact Exists.intro j (Exists.intro (Nat.lt_of_succ_lt_succ hlt) hc)

/-- Drop coordinate `x : Fin kF` of an `EncSym` by resetting it to `false`. -/
def dropFVar {B : Type} {kF kS : Nat} (x : Fin kF) : EncSym B kF kS -> EncSym B kF kS
  | (ob, fv, sv) => (ob, bset fv x false, sv)

/-- Drop coordinate `X : Fin kS` of an `EncSym` by resetting it to `false`. -/
def dropSVar {B : Type} {kF kS : Nat} (X : Fin kS) : EncSym B kF kS -> EncSym B kF kS
  | (ob, fv, sv) => (ob, fv, bset sv X false)

/-- Inductive compilation of an MSO formula over `(Unit, B)` into an `EncDFA` (`Prop 2.2`). -/
noncomputable def msoToEncDFA {B : Type} [FinAlpha B] (kF kS : Nat) : MSOFormula Unit B -> EncDFA B kF kS
  | .lab () _ => validEncDFA B kF kS
  | .edge b x y =>
      let ve := validEncDFA B kF kS; letI := ve.finQ; letI := ve.decQ
      if hx : x < kF then if hy : y < kF then
          { Q := Prod ve.Q (Fin 4), finQ := inferInstance, decQ := inferInstance
            dfa := dfaInter ve.dfa (edgeAtomDFA B kF kS b (Fin.mk x hx) (Fin.mk y hy)) }
        else ve else ve
  | .mem x X =>
      let ve := validEncDFA B kF kS; letI := ve.finQ; letI := ve.decQ
      if hx : x < kF then if hX : X < kS then
          { Q := Prod ve.Q Bool, finQ := inferInstance, decQ := inferInstance
            dfa := dfaInter ve.dfa (memAtomDFA B kF kS (Fin.mk x hx) (Fin.mk X hX)) }
        else ve else ve
  | .neg phi =>
      let ve := validEncDFA B kF kS; let dphi := msoToEncDFA kF kS phi
      letI := ve.finQ; letI := ve.decQ; letI := dphi.finQ; letI := dphi.decQ
      { Q := Prod ve.Q dphi.Q, finQ := inferInstance, decQ := inferInstance
        dfa := dfaInter ve.dfa (dfaComplement dphi.dfa) }
  | .disj phi psi =>
      let d1 := msoToEncDFA kF kS phi; let d2 := msoToEncDFA kF kS psi
      letI := d1.finQ; letI := d1.decQ; letI := d2.finQ; letI := d2.decQ
      { Q := Prod d1.Q d2.Q, finQ := inferInstance, decQ := inferInstance, dfa := dfaUnion d1.dfa d2.dfa }
  | .exNode x phi =>
      let ve := validEncDFA B kF kS; let dphi := msoToEncDFA kF kS phi
      letI := ve.finQ; letI := ve.decQ; letI := dphi.finQ; letI := dphi.decQ
      if hx : x < kF then
        let proj := subsetDFA (nfaQuot dphi.dfa (dropFVar (Fin.mk x hx)))
        { Q := Prod ve.Q (BoolVec (FinAlpha.univ : List dphi.Q).length), finQ := inferInstance, decQ := inferInstance
          dfa := dfaInter ve.dfa proj }
      else dphi
  | .exSet X phi =>
      let ve := validEncDFA B kF kS; let dphi := msoToEncDFA kF kS phi
      letI := ve.finQ; letI := ve.decQ; letI := dphi.finQ; letI := dphi.decQ
      if hX : X < kS then
        let proj := subsetDFA (nfaQuot dphi.dfa (dropSVar (Fin.mk X hX)))
        { Q := Prod ve.Q (BoolVec (FinAlpha.univ : List dphi.Q).length), finQ := inferInstance, decQ := inferInstance
          dfa := dfaInter ve.dfa proj }
      else dphi

private theorem encDFA_dite_pos {B : Type} {kF kS : Nat} {P : Prop} [d : Decidable P]
    (h : P) (f : P -> EncDFA B kF kS) (g : Not P -> EncDFA B kF kS) :
    dite P f g = f h := by
  cases d with | isTrue _ => rfl | isFalse hnp => exact False.elim (hnp h)

private theorem dfaAccepts_msoEdge {B : Type} [FinAlpha B] (kF kS : Nat) (b : B)
    (x y : Nat) (hx : x < kF) (hy : y < kF) (ew : List (EncSym B kF kS)) :
    DFAAccepts (msoToEncDFA kF kS (.edge b x y)).dfa ew <->
      DFAAccepts (validEncDFA B kF kS).dfa ew /\
      DFAAccepts (edgeAtomDFA B kF kS b (Fin.mk x hx) (Fin.mk y hy)) ew := by
  have heq : msoToEncDFA (B := B) kF kS (.edge b x y) =
      let ve := validEncDFA B kF kS; letI := ve.finQ; letI := ve.decQ
      { Q := Prod ve.Q (Fin 4), finQ := inferInstance, decQ := inferInstance
        dfa := dfaInter ve.dfa (edgeAtomDFA B kF kS b (Fin.mk x hx) (Fin.mk y hy)) } := by
    simp only [msoToEncDFA]; rw [encDFA_dite_pos hx, encDFA_dite_pos hy]
  rw [heq]; exact dfaAccepts_inter _ _ ew

private theorem dfaAccepts_msoMem {B : Type} [FinAlpha B] (kF kS : Nat)
    (x X : Nat) (hx : x < kF) (hX : X < kS) (ew : List (EncSym B kF kS)) :
    DFAAccepts (msoToEncDFA kF kS (.mem x X)).dfa ew <->
      DFAAccepts (validEncDFA B kF kS).dfa ew /\
      DFAAccepts (memAtomDFA B kF kS (Fin.mk x hx) (Fin.mk X hX)) ew := by
  have heq : msoToEncDFA (B := B) kF kS (.mem x X) =
      let ve := validEncDFA B kF kS; letI := ve.finQ; letI := ve.decQ
      { Q := Prod ve.Q Bool, finQ := inferInstance, decQ := inferInstance
        dfa := dfaInter ve.dfa (memAtomDFA B kF kS (Fin.mk x hx) (Fin.mk X hX)) } := by
    simp only [msoToEncDFA]; rw [encDFA_dite_pos hx, encDFA_dite_pos hX]
  rw [heq]; exact dfaAccepts_inter _ _ ew

private theorem dfaAccepts_msoExNode {B : Type} [FinAlpha B] (kF kS : Nat)
    (x : Nat) (phi : MSOFormula Unit B) (hx : x < kF) (ew : List (EncSym B kF kS)) :
    DFAAccepts (msoToEncDFA kF kS (.exNode x phi)).dfa ew <->
      DFAAccepts (validEncDFA B kF kS).dfa ew /\
      exists ew' : List (EncSym B kF kS),
        ew'.map (dropFVar (Fin.mk x hx)) = ew.map (dropFVar (Fin.mk x hx)) /\
        DFAAccepts (msoToEncDFA kF kS phi).dfa ew' := by
  letI := (msoToEncDFA (B := B) kF kS phi).finQ
  letI := (msoToEncDFA (B := B) kF kS phi).decQ
  have heq : msoToEncDFA (B := B) kF kS (.exNode x phi) =
      let ve := validEncDFA B kF kS; let dphi := msoToEncDFA kF kS phi
      letI := ve.finQ; letI := ve.decQ; letI := dphi.finQ; letI := dphi.decQ
      { Q := Prod ve.Q (BoolVec (FinAlpha.univ : List dphi.Q).length)
        finQ := inferInstance, decQ := inferInstance
        dfa := dfaInter ve.dfa (subsetDFA (nfaQuot dphi.dfa (dropFVar (Fin.mk x hx)))) } := by
    simp only [msoToEncDFA]; rw [encDFA_dite_pos hx]
  rw [heq, dfaAccepts_inter, dfaAccepts_subsetDFA_iff, nfaAccepts_nfaQuot_iff]

private theorem dfaAccepts_msoExSet {B : Type} [FinAlpha B] (kF kS : Nat)
    (X : Nat) (phi : MSOFormula Unit B) (hX : X < kS) (ew : List (EncSym B kF kS)) :
    DFAAccepts (msoToEncDFA kF kS (.exSet X phi)).dfa ew <->
      DFAAccepts (validEncDFA B kF kS).dfa ew /\
      exists ew' : List (EncSym B kF kS),
        ew'.map (dropSVar (Fin.mk X hX)) = ew.map (dropSVar (Fin.mk X hX)) /\
        DFAAccepts (msoToEncDFA kF kS phi).dfa ew' := by
  letI := (msoToEncDFA (B := B) kF kS phi).finQ
  letI := (msoToEncDFA (B := B) kF kS phi).decQ
  have heq : msoToEncDFA (B := B) kF kS (.exSet X phi) =
      let ve := validEncDFA B kF kS; let dphi := msoToEncDFA kF kS phi
      letI := ve.finQ; letI := ve.decQ; letI := dphi.finQ; letI := dphi.decQ
      { Q := Prod ve.Q (BoolVec (FinAlpha.univ : List dphi.Q).length)
        finQ := inferInstance, decQ := inferInstance
        dfa := dfaInter ve.dfa (subsetDFA (nfaQuot dphi.dfa (dropSVar (Fin.mk X hX)))) } := by
    simp only [msoToEncDFA]; rw [encDFA_dite_pos hX]
  rw [heq, dfaAccepts_inter, dfaAccepts_subsetDFA_iff, nfaAccepts_nfaQuot_iff]

private theorem map_validStr_iff {B : Type} {kF kS : Nat}
    (f : EncSym B kF kS -> EncSym B kF kS) (hf : forall s, (f s).1 = s.1)
    (ew1 ew2 : List (EncSym B kF kS)) (hmap : ew1.map f = ew2.map f) : ValidStr ew1 <-> ValidStr ew2 := by
  have hlen : ew1.length = ew2.length := by have := congrArg List.length hmap; simp at this; exact this
  have hfst : forall i (hi1 : i < ew1.length) (hi2 : i < ew2.length), (ew1[i]'hi1).1 = (ew2[i]'hi2).1 := by
    intro i hi1 hi2; have hg := list_getElem_congr hmap i (by simp [hi1]) (by simp [hi2])
    simp only [List.getElem_map] at hg; rw [<- hf (ew1[i]'hi1), <- hf (ew2[i]'hi2), hg]
  constructor
  . intro h; refine And.intro (by rw [<- hlen]; exact h.1) (fun i hi2 => ?_)
    have hi1 : i < ew1.length := by omega
    have hfi := hfst i hi1 hi2
    exact And.intro (fun hlt => by rw [<- hfi]; exact (h.2 i hi1).1 (by omega))
      (fun heq => by rw [<- hfi]; exact (h.2 i hi1).2 (by omega))
  . intro h; refine And.intro (by rw [hlen]; exact h.1) (fun i hi1 => ?_)
    have hi2 : i < ew2.length := by omega
    have hfi := hfst i hi1 hi2
    exact And.intro (fun hlt => by rw [hfi]; exact (h.2 i hi2).1 (by omega))
      (fun heq => by rw [hfi]; exact (h.2 i hi2).2 (by omega))

private theorem map_fst_of_fst_eq {B : Type} {kF kS : Nat}
    (f : EncSym B kF kS -> EncSym B kF kS) (hf : forall s, (f s).1 = s.1) :
    forall xs : List (EncSym B kF kS), (xs.map f).map Prod.fst = xs.map Prod.fst
  | [] => rfl | s :: rest => by simp only [List.map_cons, hf s, map_fst_of_fst_eq f hf rest]

private theorem decodeWord_of_map_fst {B : Type} {kF kS : Nat}
    (f : EncSym B kF kS -> EncSym B kF kS) (hf : forall s, (f s).1 = s.1)
    (ew1 ew2 : List (EncSym B kF kS)) (hmap : ew1.map f = ew2.map f) : decodeWord ew1 = decodeWord ew2 := by
  have hfst : ew1.map Prod.fst = ew2.map Prod.fst := by
    rw [<- map_fst_of_fst_eq f hf ew1, <- map_fst_of_fst_eq f hf ew2, hmap]
  simp only [decodeWord, hfst]

private theorem edGr_eval_congr {B : Type} (phi : MSOFormula Unit B)
    {w1 w2 : List B} (hw : w1 = w2) (r1 : Valuation (edGr w1)) (r2 : Valuation (edGr w2))
    (hfn : forall z, Membership.mem (FreeF phi) z -> (r1.fn z).val = (r2.fn z).val)
    (hfs : forall Z, Membership.mem (FreeS phi) Z ->
      forall (k : Nat) (hk1 : k < w1.length + 1) (hk2 : k < w2.length + 1),
        r1.fs Z (Fin.mk k hk1) <-> r2.fs Z (Fin.mk k hk2)) :
    eval (edGr w1) r1 phi <-> eval (edGr w2) r2 phi := by
  subst hw; exact eval_congr_free phi (fun z hz => Fin.ext (hfn z hz)) (fun Z hZ v => hfs Z hZ v.val v.isLt v.isLt)

private theorem fn_val_eq_of_map {B : Type} {kF kS : Nat} (f : EncSym B kF kS -> EncSym B kF kS)
    (ew1 ew2 : List (EncSym B kF kS)) (hew1 : ValidEnc ew1) (hew2 : ValidEnc ew2)
    (z : Fin kF) (hf : forall s1 s2, f s1 = f s2 -> bget s1.2.1 z = bget s2.2.1 z)
    (hmap : ew1.map f = ew2.map f) :
    ((decodeVal ew1 hew1).fn z.val).val = ((decodeVal ew2 hew2).fn z.val).val := by
  have hl1 := decodeWord_length ew1 hew1.1; have hl2 := decodeWord_length ew2 hew2.1
  have hlen : ew1.length = ew2.length := by have := congrArg List.length hmap; simp at this; exact this
  have hidx : ((decodeVal ew1 hew1).fn z.val).val < ew1.length := by
    have := ((decodeVal ew1 hew1).fn z.val).isLt; omega
  have hz1 := (decodeVal_fn_iff ew1 hew1 z ((decodeVal ew1 hew1).fn z.val)).mp rfl
  have hg := list_getElem_congr hmap ((decodeVal ew1 hew1).fn z.val).val (by simp [hidx]) (by simp [<- hlen, hidx])
  simp only [List.getElem_map] at hg
  have hz2 : bget (ew2[((decodeVal ew1 hew1).fn z.val).val]'(by omega)).2.1 z = true :=
    (hf _ _ hg).symm.trans hz1
  exact congrArg Fin.val
    ((decodeVal_fn_iff ew2 hew2 z (Fin.mk ((decodeVal ew1 hew1).fn z.val).val (by omega))).mpr hz2).symm

private theorem fs_iff_of_map {B : Type} {kF kS : Nat} (f : EncSym B kF kS -> EncSym B kF kS)
    (ew1 ew2 : List (EncSym B kF kS)) (hew1 : ValidEnc ew1) (hew2 : ValidEnc ew2)
    (Z : Fin kS) (hf : forall s1 s2, f s1 = f s2 -> bget s1.2.2 Z = bget s2.2.2 Z)
    (hmap : ew1.map f = ew2.map f)
    (k : Nat) (hk1 : k < (decodeWord ew1).length + 1) (hk2 : k < (decodeWord ew2).length + 1) :
    (decodeVal ew1 hew1).fs Z.val (Fin.mk k hk1) <-> (decodeVal ew2 hew2).fs Z.val (Fin.mk k hk2) := by
  have hl1 := decodeWord_length ew1 hew1.1; have hl2 := decodeWord_length ew2 hew2.1
  have hlen : ew1.length = ew2.length := by have := congrArg List.length hmap; simp at this; exact this
  have hk_lt1 : k < ew1.length := by omega
  have hg := list_getElem_congr hmap k (by simp [hk_lt1]) (by simp [<- hlen, hk_lt1])
  simp only [List.getElem_map] at hg
  cases Z with | mk Zv hZ =>
    simp only [decodeVal, hZ, dite_true, edIdx]
    exact iff_of_eq (congrArg (fun b => b = true) (hf _ _ hg))

private theorem dropFVar_eq_fn {B : Type} {kF kS : Nat} (x z : Fin kF) (hzx : z.val != x.val)
    (s1 s2 : EncSym B kF kS) (h : dropFVar x s1 = dropFVar x s2) : bget s1.2.1 z = bget s2.2.1 z := by
  dsimp only [dropFVar] at h
  have hne : Not (x = z) := fun h => by simp [Fin.ext_iff.mp h] at hzx
  have hb1 := bget_bset s1.2.1 x z false; have hb2 := bget_bset s2.2.1 x z false
  rw [ite_neg hne] at hb1 hb2
  have h21 : bset s1.2.1 x false = bset s2.2.1 x false := congrArg (fun p => p.2.1) h
  rw [<- hb1, <- hb2, h21]

private theorem dropFVar_eq_fs {B : Type} {kF kS : Nat} (x : Fin kF) (Z : Fin kS)
    (s1 s2 : EncSym B kF kS) (h : dropFVar x s1 = dropFVar x s2) : bget s1.2.2 Z = bget s2.2.2 Z := by
  dsimp only [dropFVar] at h
  have h22 : s1.2.2 = s2.2.2 := congrArg (fun p => p.2.2) h
  rw [h22]

private theorem dropSVar_eq_fn {B : Type} {kF kS : Nat} (X : Fin kS) (z : Fin kF)
    (s1 s2 : EncSym B kF kS) (h : dropSVar X s1 = dropSVar X s2) : bget s1.2.1 z = bget s2.2.1 z := by
  dsimp only [dropSVar] at h
  have h21 : s1.2.1 = s2.2.1 := congrArg (fun p => p.2.1) h
  rw [h21]

private theorem dropSVar_eq_fs {B : Type} {kF kS : Nat} (X Z : Fin kS) (hZX : Z.val != X.val)
    (s1 s2 : EncSym B kF kS) (h : dropSVar X s1 = dropSVar X s2) : bget s1.2.2 Z = bget s2.2.2 Z := by
  dsimp only [dropSVar] at h
  have hne : Not (X = Z) := fun h => by simp [Fin.ext_iff.mp h] at hZX
  have hb1 := bget_bset s1.2.2 X Z false; have hb2 := bget_bset s2.2.2 X Z false
  rw [ite_neg hne] at hb1 hb2
  have h22 : bset s1.2.2 X false = bset s2.2.2 X false := congrArg (fun p => p.2.2) h
  rw [<- hb1, <- hb2, h22]

private def ewSetFVar {B : Type} {kF kS : Nat} (ew : List (EncSym B kF kS)) (x : Fin kF) (u : Nat) :
    List (EncSym B kF kS) :=
  (List.finRange ew.length).map (fun i => let s := ew[i.val]'i.isLt; (s.1, bset s.2.1 x (decide (i.val = u)), s.2.2))

private theorem ewSetFVar_valid {B : Type} {kF kS : Nat} (ew : List (EncSym B kF kS)) (hew : ValidEnc ew)
    (x : Fin kF) (u : Nat) (hu : u < ew.length) :
    (ewSetFVar ew x u).map (dropFVar x) = ew.map (dropFVar x) /\ ValidEnc (ewSetFVar ew x u) := by
  have hmap : (ewSetFVar ew x u).map (dropFVar x) = ew.map (dropFVar x) := by
    apply List.ext_getElem (by simp [ewSetFVar])
    intro i hi1 hi2; simp only [List.getElem_map, List.getElem_finRange, dropFVar, ewSetFVar]
    refine Prod.ext rfl (Prod.ext (boolVec_ext _ _ (fun j => ?_)) rfl)
    simp only [bget_bset]; by_cases hj : x = j <;> simp [hj]
  refine And.intro hmap (And.intro ((map_validStr_iff (dropFVar x) (fun _ => rfl) _ ew hmap).mpr hew.1) (fun z => ?_))
  have hlen : (ewSetFVar ew x u).length = ew.length := by simp [ewSetFVar]
  by_cases hzx : z = x
  . subst hzx; refine Exists.intro (Fin.mk u (by omega)) (And.intro ?_ (fun j hj => ?_))
    . simp only [ewSetFVar, List.getElem_map, List.getElem_finRange, Fin.val_cast, bget_bset, ite_true,
        decide_eq_true_eq]
    . simp only [ewSetFVar, List.getElem_map, List.getElem_finRange, Fin.val_cast, bget_bset, ite_true,
        decide_eq_true_eq] at hj
      exact Fin.ext hj
  . cases hew.2 z with | intro i0 hi0 =>
      refine Exists.intro (Fin.mk i0.val (by omega)) (And.intro ?_ (fun j hj => ?_))
      . simp only [ewSetFVar, List.getElem_map, List.getElem_finRange, Fin.val_cast, bget_bset, Ne.symm hzx,
          ite_false]; exact hi0.1
      . simp only [ewSetFVar, List.getElem_map, List.getElem_finRange, Fin.val_cast, bget_bset, Ne.symm hzx,
          ite_false] at hj
        have heq : j.val = i0.val := congrArg Fin.val (hi0.2 (Fin.mk j.val (by omega)) hj)
        exact Fin.ext heq

private noncomputable def ewSetSVar {B : Type} {kF kS : Nat} (ew : List (EncSym B kF kS))
    (X : Fin kS) (U : Nat -> Prop) : List (EncSym B kF kS) :=
  (List.finRange ew.length).map (fun i =>
    let s := ew[i.val]'i.isLt; (s.1, s.2.1, bset s.2.2 X (open Classical in decide (U i.val))))

private theorem ewSetSVar_valid {B : Type} {kF kS : Nat} (ew : List (EncSym B kF kS)) (hew : ValidEnc ew)
    (X : Fin kS) (U : Nat -> Prop) :
    (ewSetSVar ew X U).map (dropSVar X) = ew.map (dropSVar X) /\ ValidEnc (ewSetSVar ew X U) := by
  have hmap : (ewSetSVar ew X U).map (dropSVar X) = ew.map (dropSVar X) := by
    apply List.ext_getElem (by simp [ewSetSVar])
    intro i hi1 hi2; simp only [List.getElem_map, List.getElem_finRange, dropSVar, ewSetSVar]
    refine Prod.ext rfl (Prod.ext rfl (boolVec_ext _ _ (fun j => ?_)))
    simp only [bget_bset]; by_cases hj : X = j <;> simp [hj]
  refine And.intro hmap (And.intro ((map_validStr_iff (dropSVar X) (fun _ => rfl) _ ew hmap).mpr hew.1) (fun z => ?_))
  have hlen : (ewSetSVar ew X U).length = ew.length := by simp [ewSetSVar]
  cases hew.2 z with | intro i0 hi0 =>
    refine Exists.intro (Fin.mk i0.val (by omega)) (And.intro ?_ (fun j hj => ?_))
    . simp only [ewSetSVar, List.getElem_map, List.getElem_finRange, Fin.val_cast]; exact hi0.1
    . simp only [ewSetSVar, List.getElem_map, List.getElem_finRange, Fin.val_cast] at hj
      have heq : j.val = i0.val := congrArg Fin.val (hi0.2 (Fin.mk j.val (by omega)) hj)
      exact Fin.ext heq

private theorem eval_msoToEncDFA {B : Type} [FinAlpha B] (kF kS : Nat) :
    forall (phi : MSOFormula Unit B),
      (forall x, Membership.mem (AllF phi) x -> x < kF) ->
      (forall X, Membership.mem (AllS phi) X -> X < kS) ->
      forall ew : List (EncSym B kF kS),
        DFAAccepts (msoToEncDFA kF kS phi).dfa ew <->
          exists hew : ValidEnc ew, eval (edGr (decodeWord ew)) (decodeVal ew hew) phi
  | .lab () _, _, _, ew => by
      simp only [msoToEncDFA, dfaAccepts_validEncDFA_iff, eval]
      exact Iff.intro (fun hew => Exists.intro hew trivial) (fun h => by cases h with | intro hew _ => exact hew)
  | .edge b x y, hF, _, ew => by
      have hx := hF x List.mem_cons_self; have hy := hF y (List.mem_cons_of_mem x List.mem_cons_self)
      rw [dfaAccepts_msoEdge kF kS b x y hx hy, dfaAccepts_validEncDFA_iff]; constructor
      . intro h; have hew := h.1; refine Exists.intro hew ?_
        have hres := (dfaAccepts_edgeAtom_of_valid b (Fin.mk x hx) (Fin.mk y hy) ew (hew.2 (Fin.mk x hx))).mp h.2
        cases hres with | intro i hi => cases hi with | intro hlt hc =>
          have hlen := decodeWord_length ew hew.1; have hiw : i < (decodeWord ew).length := by omega
          have hsym := decodeWord_getElem ew hew.1 i hiw; rw [hc.1] at hsym
          have hbx := congrArg Fin.val ((decodeVal_fn_iff ew hew (Fin.mk x hx) (Fin.mk i (by omega))).mpr hc.2.1)
          have hby := congrArg Fin.val ((decodeVal_fn_iff ew hew (Fin.mk y hy) (Fin.mk (i + 1) (by omega))).mpr hc.2.2)
          simp only [eval, edGr, FinGraph.stringGraph]; rw [hbx, hby]
          exact Exists.intro hiw (And.intro rfl (Option.some.inj hsym).symm)
      . intro h; cases h with | intro hew hed =>
          refine And.intro hew ((dfaAccepts_edgeAtom_of_valid b (Fin.mk x hx) (Fin.mk y hy) ew
            (hew.2 (Fin.mk x hx))).mpr ?_)
          simp only [eval, edGr, FinGraph.stringGraph] at hed
          cases hed with | intro hiw hr =>
            have hlen := decodeWord_length ew hew.1
            have hs1 := decodeWord_getElem ew hew.1 ((decodeVal ew hew).fn x).val hiw; rw [hr.2] at hs1
            have hsx := (decodeVal_fn_iff ew hew (Fin.mk x hx) ((decodeVal ew hew).fn x)).mp rfl
            have hsy := (decodeVal_fn_iff ew hew (Fin.mk y hy) ((decodeVal ew hew).fn y)).mp rfl
            dsimp only [edIdx] at hsx hsy
            exact Exists.intro ((decodeVal ew hew).fn x).val (Exists.intro (by omega)
              (And.intro hs1 (And.intro hsx (by simpa only [hr.1] using hsy))))
  | .mem x X, hF, hS, ew => by
      have hx := hF x List.mem_cons_self; have hX := hS X List.mem_cons_self
      rw [dfaAccepts_msoMem kF kS x X hx hX, dfaAccepts_validEncDFA_iff,
        DFAAccepts, show (memAtomDFA B kF kS (Fin.mk x hx) (Fin.mk X hX)).init = false from rfl,
        show forall q, (memAtomDFA B kF kS (Fin.mk x hx) (Fin.mk X hX)).accept q = q from fun _ => rfl,
        dfaRun_memAtomDFA_iff]; constructor
      . intro h; have hew := h.1; refine Exists.intro hew ?_; cases h.2 with
        | inl hf => cases hf
        | inr hi => cases hi with | intro i hp =>
            have hlen := decodeWord_length ew hew.1
            have heq := (decodeVal_fn_iff ew hew (Fin.mk x hx) (Fin.mk i.val (by omega))).mpr hp.1
            dsimp only [eval]; rw [heq]; simp only [decodeVal, hX, dite_true]; exact hp.2
      . intro h; cases h with | intro hew hmem =>
          refine And.intro hew (Or.inr ?_); have hlen := decodeWord_length ew hew.1
          have hlt : ((decodeVal ew hew).fn x).val < ew.length := by have := ((decodeVal ew hew).fn x).isLt; omega
          have hsx := (decodeVal_fn_iff ew hew (Fin.mk x hx) ((decodeVal ew hew).fn x)).mp rfl
          simp only [eval, decodeVal, hX, dite_true] at hmem
          exact Exists.intro (Fin.mk ((decodeVal ew hew).fn x).val hlt) (And.intro hsx hmem)
  | .neg phi, hF, hS, ew => by
      have ih := eval_msoToEncDFA kF kS phi hF hS ew
      simp only [msoToEncDFA, dfaAccepts_inter, dfaAccepts_validEncDFA_iff, dfaAccepts_complement, ih]; constructor
      . intro h; exact Exists.intro h.1 (fun hev => h.2 (Exists.intro h.1 hev))
      . intro h; cases h with | intro hew hnot =>
          exact And.intro hew (fun (Exists.intro hew' hev') =>
            hnot (by cases Subsingleton.elim hew' hew; exact hev'))
  | .disj phi psi, hF, hS, ew => by
      have ih1 := eval_msoToEncDFA kF kS phi (fun z hz => hF z (List.mem_append_left _ hz))
        (fun Z hZ => hS Z (List.mem_append_left _ hZ)) ew
      have ih2 := eval_msoToEncDFA kF kS psi (fun z hz => hF z (List.mem_append_right _ hz))
        (fun Z hZ => hS Z (List.mem_append_right _ hZ)) ew
      simp only [msoToEncDFA, dfaAccepts_union, ih1, ih2, eval]; constructor
      . intro h; cases h with
        | inl h1 => cases h1 with | intro hew hv => exact Exists.intro hew (Or.inl hv)
        | inr h2 => cases h2 with | intro hew hv => exact Exists.intro hew (Or.inr hv)
      . intro h; cases h with | intro hew hd => cases hd with
        | inl hv => exact Or.inl (Exists.intro hew hv) | inr hv => exact Or.inr (Exists.intro hew hv)
  | .exNode x phi, hF, hS, ew => by
      have hx := hF x List.mem_cons_self
      have hF' : forall z, Membership.mem (AllF phi) z -> z < kF := fun z hz => hF z (List.mem_cons_of_mem x hz)
      rw [dfaAccepts_msoExNode kF kS x phi hx, dfaAccepts_validEncDFA_iff]; constructor
      . intro h; have hew := h.1; cases h.2 with | intro ew' hw' =>
          cases (eval_msoToEncDFA kF kS phi hF' hS ew').mp hw'.2 with | intro hew' hev' =>
            have hdw := decodeWord_of_map_fst (dropFVar (Fin.mk x hx)) (fun _ => rfl) ew' ew hw'.1
            let u : (edGr (decodeWord ew)).V :=
              Fin.mk ((decodeVal ew' hew').fn x).val (by rw [<- hdw]; exact ((decodeVal ew' hew').fn x).isLt)
            refine Exists.intro hew (Exists.intro u ((edGr_eval_congr phi hdw (decodeVal ew' hew')
              ((decodeVal ew hew).updN x u) (fun z hz => ?_) (fun Z hZ k hk1 hk2 => ?_)).mp hev'))
            . have hzlt := hF' z (mem_freeF_allF phi z hz)
              by_cases hzx : z = x
              . subst hzx; simp [Valuation.updN, u]
              . simp only [Valuation.updN, hzx, ite_false]
                exact fn_val_eq_of_map (dropFVar (Fin.mk x hx)) ew' ew hew' hew (Fin.mk z hzlt)
                  (dropFVar_eq_fn (Fin.mk x hx) (Fin.mk z hzlt) (by simp [hzx])) hw'.1
            . have hZlt := hS Z (mem_freeS_allS phi Z hZ)
              rw [updN_fs]
              exact fs_iff_of_map (dropFVar (Fin.mk x hx)) ew' ew hew' hew (Fin.mk Z hZlt)
                (dropFVar_eq_fs (Fin.mk x hx) (Fin.mk Z hZlt)) hw'.1 k hk1 hk2
      . intro h; cases h with | intro hew hu_ex => cases hu_ex with | intro u hu =>
          have hlen := decodeWord_length ew hew.1; have hu_lt : u.val < ew.length := by have := u.isLt; omega
          have hset := ewSetFVar_valid ew hew (Fin.mk x hx) u.val hu_lt
          let ew' := ewSetFVar ew (Fin.mk x hx) u.val; have hew' := hset.2
          have hlen_eq : ew'.length = ew.length := by simp [ew', ewSetFVar]
          have hdw := decodeWord_of_map_fst (dropFVar (Fin.mk x hx)) (fun _ => rfl) ew' ew hset.1
          have hlen' := decodeWord_length ew' hew'.1
          have hval := edGr_eval_congr phi hdw.symm ((decodeVal ew hew).updN x u) (decodeVal ew' hew')
            (fun z hz => by
              have hzlt := hF' z (mem_freeF_allF phi z hz)
              by_cases hzx : z = x
              . subst hzx; simp only [Valuation.updN, ite_true]
                exact congrArg Fin.val ((decodeVal_fn_iff ew' hew' (Fin.mk z hzlt) (Fin.mk u.val (by omega))).mpr
                  (by simp only [edIdx, ew', ewSetFVar, List.getElem_map, List.getElem_finRange, Fin.val_cast,
                        bget_bset, ite_true, decide_eq_true_eq])).symm
              . simp only [Valuation.updN, hzx, ite_false]
                exact fn_val_eq_of_map (dropFVar (Fin.mk x hx)) ew ew' hew hew' (Fin.mk z hzlt)
                  (dropFVar_eq_fn (Fin.mk x hx) (Fin.mk z hzlt) (by simp [hzx])) hset.1.symm)
            (fun Z hZ k hk1 hk2 => by
              have hZlt := hS Z (mem_freeS_allS phi Z hZ); rw [updN_fs]
              exact fs_iff_of_map (dropFVar (Fin.mk x hx)) ew ew' hew hew' (Fin.mk Z hZlt)
                (dropFVar_eq_fs (Fin.mk x hx) (Fin.mk Z hZlt)) hset.1.symm k hk1 hk2)
          exact And.intro hew (Exists.intro ew' (And.intro hset.1
            ((eval_msoToEncDFA kF kS phi hF' hS ew').mpr (Exists.intro hew' (hval.mp hu)))))
  | .exSet X phi, hF, hS, ew => by
      have hX := hS X List.mem_cons_self
      have hS' : forall Z, Membership.mem (AllS phi) Z -> Z < kS := fun Z hZ => hS Z (List.mem_cons_of_mem X hZ)
      rw [dfaAccepts_msoExSet kF kS X phi hX, dfaAccepts_validEncDFA_iff]; constructor
      . intro h; have hew := h.1; cases h.2 with | intro ew' hw' =>
          cases (eval_msoToEncDFA kF kS phi hF hS' ew').mp hw'.2 with | intro hew' hev' =>
            have hdw := decodeWord_of_map_fst (dropSVar (Fin.mk X hX)) (fun _ => rfl) ew' ew hw'.1
            let Sset : (edGr (decodeWord ew)).V -> Prop :=
              fun v => (decodeVal ew' hew').fs X
                (Fin.mk v.val (Nat.lt_of_lt_of_eq v.isLt (congrArg (fun l : List B => l.length + 1) hdw.symm)))
            refine Exists.intro hew (Exists.intro Sset ((edGr_eval_congr phi hdw (decodeVal ew' hew')
              ((decodeVal ew hew).updS X Sset) (fun z hz => ?_) (fun Z hZ k hk1 hk2 => ?_)).mp hev'))
            . have hzlt := hF z (mem_freeF_allF phi z hz)
              exact fn_val_eq_of_map (dropSVar (Fin.mk X hX)) ew' ew hew' hew (Fin.mk z hzlt)
                (dropSVar_eq_fn (Fin.mk X hX) (Fin.mk z hzlt)) hw'.1
            . have hZlt := hS' Z (mem_freeS_allS phi Z hZ)
              by_cases hZX : Z = X
              . subst hZX; simp only [Valuation.updS, ite_true, Sset]
              . simp only [Valuation.updS, hZX, ite_false]
                exact fs_iff_of_map (dropSVar (Fin.mk X hX)) ew' ew hew' hew (Fin.mk Z hZlt)
                  (dropSVar_eq_fs (Fin.mk X hX) (Fin.mk Z hZlt) (by simp [hZX])) hw'.1 k hk1 hk2
      . intro h; cases h with | intro hew hS_ex => cases hS_ex with | intro Sset hSset =>
          let U : Nat -> Prop := fun i => if hi : i < (decodeWord ew).length + 1 then Sset (Fin.mk i hi) else False
          have hset := ewSetSVar_valid ew hew (Fin.mk X hX) U
          let ew' := ewSetSVar ew (Fin.mk X hX) U; have hew' := hset.2
          have hdw := decodeWord_of_map_fst (dropSVar (Fin.mk X hX)) (fun _ => rfl) ew' ew hset.1
          have hval := edGr_eval_congr phi hdw.symm ((decodeVal ew hew).updS X Sset) (decodeVal ew' hew')
            (fun z hz => by
              have hzlt := hF z (mem_freeF_allF phi z hz)
              exact fn_val_eq_of_map (dropSVar (Fin.mk X hX)) ew ew' hew hew' (Fin.mk z hzlt)
                (dropSVar_eq_fn (Fin.mk X hX) (Fin.mk z hzlt)) hset.1.symm)
            (fun Z hZ k hk1 hk2 => by
              have hZlt := hS' Z (mem_freeS_allS phi Z hZ)
              by_cases hZX : Z = X
              . subst hZX; simp only [Valuation.updS, ite_true, decodeVal, hZlt, dite_true, edIdx, ew', ewSetSVar,
                  List.getElem_map, List.getElem_finRange, Fin.val_cast, bget_bset, decide_eq_true_eq, U, hk1,
                  dite_true]
              . simp only [Valuation.updS, hZX, ite_false]
                exact fs_iff_of_map (dropSVar (Fin.mk X hX)) ew ew' hew hew' (Fin.mk Z hZlt)
                  (dropSVar_eq_fs (Fin.mk X hX) (Fin.mk Z hZlt) (by simp [hZX])) hset.1.symm k hk1 hk2)
          exact And.intro hew (Exists.intro ew' (And.intro hset.1
            ((eval_msoToEncDFA kF kS phi hF hS' ew').mpr (Exists.intro hew' (hval.mp hSset)))))

/-- Restrict an `EncDFA B kF kS` to canonical encodings `(w, 0, empty)` yielding a `FinDFA` over `B`. -/
def closeEncDFA {B Q : Type} (kF kS : Nat) (dfa : FinDFA (EncSym B kF kS) Q) : FinDFA B (Prod (Option Q) Bool) where
  init := (none, false)
  step st b := let sv0 : BoolVec kS := bOfPred (fun _ => false); match st.1 with
    | none => (some (dfa.step dfa.init (some b, bOfPred (fun _ => true), sv0)), false)
    | some q => (some (dfa.step q (some b, bOfPred (fun _ => false), sv0)), false)
  accept st := let sv0 : BoolVec kS := bOfPred (fun _ => false); match st.1 with
    | none => dfa.accept (dfa.step dfa.init (none, bOfPred (fun _ => true), sv0))
    | some q => dfa.accept (dfa.step q (none, bOfPred (fun _ => false), sv0))

/-- Canonical encoding of `(w, fun _ => 0, fun _ => empty)`. -/
def canonEncWord {B : Type} (kF kS : Nat) (w : List B) : List (EncSym B kF kS) :=
  (List.finRange (w.length + 1)).map (fun i =>
    (if h : i.val < w.length then some (w[i.val]'h) else none,
     bOfPred (fun _ => decide (i.val = 0)), bOfPred (fun _ => false)))

private theorem canonEncWord_cons {B : Type} (kF kS : Nat) (b : B) (rest : List B) :
    canonEncWord kF kS (b :: rest) =
      (some b, bOfPred (fun _ => true), bOfPred (fun _ => false)) ::
        rest.map (fun b' => (some b', bOfPred (fun _ => false), bOfPred (fun _ => false))) ++
        [(none, bOfPred (fun _ => false), bOfPred (fun _ => false))] := by
  apply List.ext_getElem (by simp [canonEncWord])
  intro i hi1 hi2
  simp only [canonEncWord] at hi1
  simp only [canonEncWord, List.getElem_map, List.getElem_finRange]
  cases i with | zero => simp | succ j =>
    simp only [List.cons_append, List.getElem_cons_succ]; by_cases hj : j < rest.length
    . rw [List.getElem_append_left (by simp [hj])]; simp [hj]
    . have hjeq : j = rest.length := by
        simp only [List.length_map, List.length_finRange, List.length_cons] at hi1; omega
      subst hjeq; rw [List.getElem_append_right (by simp)]; simp

private theorem closeEncDFA_run {B Q : Type} (kF kS : Nat) (dfa : FinDFA (EncSym B kF kS) Q) :
    forall (w : List B) (q : Q), DFARun (closeEncDFA kF kS dfa) (some q, false) w =
      (some (DFARun dfa q (w.map (fun b' => (some b', bOfPred (fun _ => false), bOfPred (fun _ => false))))), false)
  | [], _ => rfl
  | b :: rest, q =>
      closeEncDFA_run kF kS dfa rest (dfa.step q (some b, bOfPred (fun _ => false), bOfPred (fun _ => false)))

private theorem dfaAccepts_closeEncDFA_iff {B Q : Type} (kF kS : Nat)
    (dfa : FinDFA (EncSym B kF kS) Q) (w : List B) :
    DFAAccepts (closeEncDFA kF kS dfa) w <-> DFAAccepts dfa (canonEncWord kF kS w) := by
  cases w with
  | nil =>
      have hc0 : canonEncWord kF kS ([] : List B) = [(none, bOfPred (fun _ => true), bOfPred (fun _ => false))] := by
        apply List.ext_getElem (by simp [canonEncWord])
        intro i hi1 _; have hi0 : i = 0 := by simp [canonEncWord] at hi1; exact hi1
        subst hi0; simp [canonEncWord]
      rw [hc0]; simp only [DFAAccepts, DFARun, closeEncDFA]
  | cons b rest =>
      rw [canonEncWord_cons]; simp only [DFAAccepts]; dsimp only [DFARun]
      have hstep0 : (closeEncDFA kF kS dfa).step (closeEncDFA kF kS dfa).init b =
          (some (dfa.step dfa.init (some b, bOfPred (fun _ => true), bOfPred (fun _ => false))), false) := rfl
      rw [hstep0, closeEncDFA_run]; simp only [closeEncDFA, List.cons_append, dfaRun_append, DFARun]

private theorem validEnc_canonEncWord {B : Type} (kF kS : Nat) (w : List B) : ValidEnc (canonEncWord kF kS w) := by
  have hlen : (canonEncWord kF kS w).length = w.length + 1 := by simp [canonEncWord]
  refine And.intro (And.intro (by rw [hlen]; omega)
    (fun i hi => And.intro (fun hlt => ?_) (fun heq => ?_))) (fun _ => ?_)
  . rw [hlen] at hlt; simp only [canonEncWord, List.getElem_map, List.getElem_finRange, Fin.val_cast,
      show i < w.length by omega, dite_true]; rfl
  . rw [hlen] at heq; have hnl : Not (i < w.length) := by omega
    simp only [canonEncWord, List.getElem_map, List.getElem_finRange, Fin.val_cast, hnl, dite_false]
  . refine Exists.intro (Fin.mk 0 (by rw [hlen]; omega))
      (And.intro (by simp [canonEncWord, bget_bOfPred]) (fun j hj => ?_))
    simp only [canonEncWord, List.getElem_map, List.getElem_finRange, Fin.val_cast,
      bget_bOfPred, decide_eq_true_eq] at hj
    exact Fin.ext hj

private theorem decodeWord_canonEncWord {B : Type} (kF kS : Nat) (w : List B) :
    decodeWord (canonEncWord kF kS w) = w := by
  have hv := (validEnc_canonEncWord (B := B) kF kS w).1
  have hl : (decodeWord (canonEncWord kF kS w)).length = w.length := by
    have hdl := decodeWord_length (canonEncWord kF kS w) hv
    have hcl : (canonEncWord kF kS w).length = w.length + 1 := by simp [canonEncWord]
    omega
  apply List.ext_getElem hl; intro i hi1 hi2
  have hg := decodeWord_getElem (canonEncWord kF kS w) hv i hi1
  simp only [canonEncWord, List.getElem_map, List.getElem_finRange, Fin.val_cast, hi2, dite_true] at hg
  exact Option.some.inj hg.symm

/-- Closed MSO formulas over `(Unit, B)` define regular languages (`Prop 2.2`, backward). -/
theorem msoToRegLang {B : Type} [FinAlpha B] (phi : MSOFormula Unit B) (hcl : Closed phi) :
    RegLang B (fun w => evalClosed phi (edGr w)) := by
  let kF := maxAllF phi + 1; let kS := maxAllS phi + 1
  let enc := msoToEncDFA (B := B) kF kS phi; letI := enc.finQ; letI := enc.decQ
  refine regLang_of_dfa (closeEncDFA kF kS enc.dfa) (fun w => ?_); dsimp only [enc]
  rw [dfaAccepts_closeEncDFA_iff, eval_msoToEncDFA kF kS phi
    (fun x hx => Nat.lt_succ_of_le (le_maxAllF phi x hx)) (fun X hX => Nat.lt_succ_of_le (le_maxAllS phi X hX))]
  have hew := validEnc_canonEncWord (B := B) kF kS w; have hdw := decodeWord_canonEncWord (B := B) kF kS w; constructor
  . intro hev; exact Exists.intro hew ((eval_closed_iff hcl _).mpr (by rw [hdw]; exact hev))
  . intro h; cases h with | intro _ hev => have hc := (eval_closed_iff hcl _).mp hev; rw [hdw] at hc; exact hc

/-- Classical Buechi-Elgot-Trakhtenbrot theorem on edge-labeled string graphs (`Prop 2.2`). -/
theorem prop2_2_bet_strings {B : Type} [FinAlpha B] [DecidableEq B] (L : List B -> Prop) :
    RegLang B L <-> exists phi : MSOFormula Unit B, Closed phi /\
      forall g : FinGraph Unit B, evalClosed phi g <-> exists w : List B, L w /\ Nonempty (GraphIso g (edGr w)) := by
  constructor
  . intro h; cases h with | intro Q hQ => cases hQ with | intro hfq hQ => cases hQ with | intro hdq hQ =>
      cases hQ with | intro nfa hL =>
        refine Exists.intro (nfaToMSO nfa) (And.intro (nfaToMSO_closed nfa) (fun g => ?_))
        rw [evalClosed_nfaToMSO_iff]; constructor
        . intro hw; cases hw with | intro w hw => exact Exists.intro w (And.intro ((hL w).mpr hw.1) hw.2)
        . intro hw; cases hw with | intro w hw => exact Exists.intro w (And.intro ((hL w).mp hw.1) hw.2)
  . intro h; cases h with | intro phi hphi =>
      cases msoToRegLang phi hphi.1 with | intro Q hQ => cases hQ with | intro hfq hQ =>
        cases hQ with | intro hdq hQ => cases hQ with | intro nfa hnfa =>
          refine Exists.intro Q (Exists.intro hfq (Exists.intro hdq (Exists.intro nfa (fun w => ?_))))
          rw [<- hnfa w]; constructor
          . intro hw
            exact (hphi.2 (edGr w)).mpr (Exists.intro w (And.intro hw (Nonempty.intro (GraphIso.refl (edGr w)))))
          . intro hev
            cases (hphi.2 (edGr w)).mp hev with | intro w' hw' => rw [(edGr_iso_iff w w').mp hw'.2]; exact hw'.1

end PNP.Engelfriet20
