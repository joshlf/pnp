/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BaeldeLS18HypersequentRulesAndSoundnessCore

/-!
# Appendix A Hilbert Axiom Derivations in `HK_t L_l.3`

Complete formal derivations of all 7 Hilbert axioms from Appendix A of David Baelde,
Anthony Lick, and Sylvain Schmitz, *"A Hypersequent Calculus with Clusters for Tense Logic
over Ordinals"*, *FSTTCS 2018*, LIPIcs Vol. 122, pp. 15:1-15:19
(`doi:10.4230/LIPIcs.FSTTCS.2018.15`).

## Contents

1. **Structural Derivation Helpers:**
   - Membership-driven wrappers for `(ax)`, `(bot)`, `(imp L)`, `(imp R)`, `(G L)`, `(H L)`,
     derived connectives (`neg`, `disj`, `conj`), and `(glob R)` / `(hist R)`.
2. **All 7 Appendix A Hilbert Axioms:**
   - `hilbert_axKr`, `hilbert_axKl`, `hilbert_axTr`, `hilbert_axTl`,
     `hilbert_axDot3r` (case-splitting `p = q` for annotation uniqueness),
     `hilbert_axDot3l`, and `hilbert_axLl` (`Derivable none [.seq (Sequent.mk [] [phi] [])]`).
-/

set_option autoImplicit false

namespace PNP.BaeldeLS18

/-! ## Section 1: Membership-Driven Rule Wrappers -/

private theorem mapSeqListAt_mapSeqListAt (idx : Nat) (f g : Sequent -> Sequent) (ss : List Sequent) :
    mapSeqListAt idx f (mapSeqListAt idx g ss) = mapSeqListAt idx (fun q => f (g q)) ss := by
  induction ss generalizing idx with
  | nil => simp [mapSeqListAt]
  | cons _ _ ih => cases idx with | zero => rfl | succ k => simp [mapSeqListAt, ih]

private theorem mapCellAt_mapCellAt (idx : Nat) (f g : Sequent -> Sequent) (c : Cell) :
    mapCellAt idx f (mapCellAt idx g c) = mapCellAt idx (fun q => f (g q)) c := by
  cases c with
  | seq _ => cases idx <;> rfl
  | cluster _ _ => cases idx with | zero => rfl | succ k => simp [mapCellAt, mapSeqListAt_mapSeqListAt]

private theorem mapSeqAt_cons (c : Cell) (cs : List Cell) (pos : Nat) (f : Sequent -> Sequent) :
    mapSeqAt (c :: cs) pos f =
      if pos < c.seqs.length then mapCellAt pos f c :: cs else c :: mapSeqAt cs (pos - c.seqs.length) f :=
  rfl

/-- `mapSeqAt` at the same position composes the sequent transformers. -/
theorem mapSeqAt_mapSeqAt (H : Hypersequent) (pos : Nat) (f g : Sequent -> Sequent) :
    mapSeqAt (mapSeqAt H pos g) pos f = mapSeqAt H pos (fun q => f (g q)) := by
  induction H generalizing pos with
  | nil => rfl
  | cons c cs ih =>
    cases (inferInstance : Decidable (pos < c.seqs.length)) with
    | isTrue h =>
      rw [mapSeqAt_cons, ite_eq_left h, mapSeqAt_cons, length_seqs_mapCellAt, ite_eq_left h,
        mapSeqAt_cons, ite_eq_left h, mapCellAt_mapCellAt]
    | isFalse h =>
      rw [mapSeqAt_cons, ite_eq_right h, mapSeqAt_cons, ite_eq_right h, mapSeqAt_cons, ite_eq_right h, ih]

/-- Lookup at the mapped position in `mapSeqAt H pos f`. -/
theorem seqAt_mapSeqAt_self {H : Hypersequent} {pos : Nat} {s : Sequent}
    (h : seqAt H pos = some s) (f : Sequent -> Sequent) :
    seqAt (mapSeqAt H pos f) pos = some (f s) := by
  rw [seqAt_mapSeqAt, h]; simp

private theorem mapSeqAt_zero_seq (s : Sequent) (cs : Hypersequent) (f : Sequent -> Sequent) :
    mapSeqAt (.seq s :: cs) 0 f = .seq (f s) :: cs := by
  rw [mapSeqAt_cons]; exact ite_eq_left (Nat.lt_succ_self 0)

private theorem mapSeqAt_one_seq (s0 : Sequent) (c1 : Cell) (cs : Hypersequent) (f : Sequent -> Sequent) :
    mapSeqAt (.seq s0 :: c1 :: cs) 1 f = .seq s0 :: mapSeqAt (c1 :: cs) 0 f := by
  rw [mapSeqAt_cons, show (Cell.seq s0).seqs.length = 1 from rfl, ite_eq_right (Nat.lt_irrefl 1)]

private theorem insertCellAt_one (c0 c : Cell) (cs : Hypersequent) :
    insertCellAt (c0 :: cs) 1 c = c0 :: c :: cs := rfl

private theorem globRPremises_seq_one (s : Sequent) (phi : TenseFormula) :
    globRPremises [.seq s] 0 (.seq s) phi =
      [[.seq s, .seq (Sequent.mk [] [phi] [phi])],
       [.seq s, .cluster (Sequent.mk [] [phi] [phi]) []]] := rfl

private theorem histRPremises_seq_one (s : Sequent) (phi : TenseFormula) :
    histRPremises [.seq s] 0 phi = [[.seq (Sequent.mk [.hist phi] [phi] []), .seq s]] := rfl

local macro "bls_mem" : tactic =>
  `(tactic| (
    dsimp only [addLhs, addRhs, addAnn, MemL]
    repeat (first | assumption | exact List.mem_cons_self .. | apply List.mem_cons_of_mem)))

private theorem seqAt_head_seq (s0 : Sequent) (cs : Hypersequent) :
    seqAt (.seq s0 :: cs) 0 = some s0 := rfl

private theorem len_cons (c : Cell) (cs : Hypersequent) :
    len (c :: cs) = c.seqs.length + len cs := by
  unfold len flatEntries
  simp only [flatEntriesAux, List.length_append, List.length_map]
  rw [length_flatEntriesAux_indep 1 0 cs]

private theorem len_two_lt_one (c0 c1 : Cell) (h0 : c0.seqs.length = 1) (h1 : c1.seqs.length = 1) :
    1 < len [c0, c1] := by
  rw [len_cons, len_cons, show len [] = 0 from rfl, h0, h1]
  decide

private theorem len_three_lt_two (c0 c1 c2 : Cell)
    (h0 : c0.seqs.length = 1) (h1 : c1.seqs.length = 1) (h2 : c2.seqs.length = 1) :
    2 < len [c0, c1, c2] := by
  rw [len_cons, len_cons, len_cons, show len [] = 0 from rfl, h0, h1, h2]
  decide

/-- Close by `(ax)` whenever `phi` appears in both `lhs` and `rhs` of position `i`. -/
theorem deriv_ax {bd : Option Ord2} {H : Hypersequent} (i : Nat) (phi : TenseFormula) {s : Sequent}
    (hs : seqAt H i = some s) (hl : MemL phi s.lhs) (hr : MemL phi s.rhs) : Derivable bd H :=
  deriv_zero (.ax i phi) (by
    simp only [applyRule, hs, List.contains_iff_mem.mpr hl, List.contains_iff_mem.mpr hr,
      Bool.and_self, ite_true])

/-- Close by `(bot)` whenever `TenseFormula.bot` appears in `lhs` of position `i`. -/
theorem deriv_bot {bd : Option Ord2} {H : Hypersequent} (i : Nat) {s : Sequent}
    (hs : seqAt H i = some s) (hl : MemL .bot s.lhs) : Derivable bd H :=
  deriv_zero (.bot i) (by
    simp only [applyRule, hs, List.contains_iff_mem.mpr hl, ite_true])

/-- Apply `(imp L)` to `a -> b` in `lhs` of position `i`. -/
theorem deriv_impL {bd : Option Ord2} {H : Hypersequent} (i : Nat) (a b : TenseFormula) {s : Sequent}
    (hs : seqAt H i = some s) (hl : MemL (.imp a b) s.lhs)
    (h1 : Derivable bd (mapSeqAt H i (addRhs a)))
    (h2 : Derivable bd (mapSeqAt H i (addLhs b))) : Derivable bd H :=
  deriv_two (.impL i a b) (by
    simp only [applyRule, hs, List.contains_iff_mem.mpr hl, ite_true]) h1 h2

/-- Apply `(imp R)` to `a -> b` in `rhs` of position `i`. -/
theorem deriv_impR {bd : Option Ord2} {H : Hypersequent} (i : Nat) (a b : TenseFormula) {s : Sequent}
    (hs : seqAt H i = some s) (hr : MemL (.imp a b) s.rhs)
    (h1 : Derivable bd (mapSeqAt H i (fun q => addRhs b (addLhs a q)))) : Derivable bd H :=
  deriv_one (.impR i a b) (by
    simp only [applyRule, hs, List.contains_iff_mem.mpr hr, ite_true]) h1

/-- Derived left-negation rule for `phi.neg` in `lhs` of position `i`. -/
theorem deriv_negL {bd : Option Ord2} {H : Hypersequent} (i : Nat) (phi : TenseFormula) {s : Sequent}
    (hs : seqAt H i = some s) (hl : MemL phi.neg s.lhs)
    (h1 : Derivable bd (mapSeqAt H i (addRhs phi))) : Derivable bd H :=
  deriv_impL i phi .bot hs hl h1
    (deriv_bot i (seqAt_mapSeqAt_self hs (addLhs .bot)) (by bls_mem))

/-- Derived right-negation rule for `phi.neg` in `rhs` of position `i`. -/
theorem deriv_negR {bd : Option Ord2} {H : Hypersequent} (i : Nat) (phi : TenseFormula) {s : Sequent}
    (hs : seqAt H i = some s) (hr : MemL phi.neg s.rhs)
    (h1 : Derivable bd (mapSeqAt H i (fun q => addRhs .bot (addLhs phi q)))) : Derivable bd H :=
  deriv_impR i phi .bot hs hr h1

/-- Derived right-disjunction rule for `a.disj b` in `rhs` of position `i`. -/
theorem deriv_disjR {bd : Option Ord2} {H : Hypersequent} (i : Nat) (a b : TenseFormula) {s : Sequent}
    (hs : seqAt H i = some s) (hr : MemL (a.disj b) s.rhs)
    (h1 : Derivable bd (mapSeqAt H i (fun q => addRhs b (addLhs a.neg q)))) : Derivable bd H :=
  deriv_impR i a.neg b hs hr h1

/-- Derived left-conjunction rule for `a.conj b` in `lhs` of position `i`. -/
theorem deriv_conjL {bd : Option Ord2} {H : Hypersequent} (i : Nat) (a b : TenseFormula) {s : Sequent}
    (hs : seqAt H i = some s) (hl : MemL (a.conj b) s.lhs)
    (h1 : Derivable bd (mapSeqAt H i (fun q =>
      addRhs .bot (addLhs b (addRhs b.neg (addLhs a (addRhs (.imp a b.neg) q))))))) :
    Derivable bd H := by
  refine deriv_negL i (.imp a b.neg) hs hl ?_
  have hs1 := seqAt_mapSeqAt_self hs (addRhs (.imp a b.neg))
  refine deriv_impR i a b.neg hs1 (by bls_mem) ?_
  rw [mapSeqAt_mapSeqAt]
  have hs2 := seqAt_mapSeqAt_self hs (fun q => addRhs b.neg (addLhs a (addRhs (.imp a b.neg) q)))
  refine deriv_negR i b hs2 (by bls_mem) ?_
  rw [mapSeqAt_mapSeqAt]; exact h1

/-- Apply `(G L)` from position `i` (`G phi` in `lhs`) to position `j` with `RelPos H i j`. -/
theorem deriv_globL {bd : Option Ord2} {H : Hypersequent} (i j : Nat) (phi : TenseFormula) {si : Sequent}
    (hne : i != j) (hrel : relPosBool H i j = true) (hj : j < len H)
    (hsi : seqAt H i = some si) (hl : MemL (.glob phi) si.lhs)
    (h1 : Derivable bd (mapSeqAt H j (fun q => addLhs phi (addLhs (.glob phi) q)))) : Derivable bd H :=
  deriv_one (.globL i j phi) (by
    simp only [applyRule, hne, hrel, Bool.and_self, ite_true, hsi, decide_eq_true hj,
      List.contains_iff_mem.mpr hl]) h1

/-- Apply `(H L)` from position `j` (`H phi` in `lhs`) to position `i` with `RelPos H i j`. -/
theorem deriv_histL {bd : Option Ord2} {H : Hypersequent} (i j : Nat) (phi : TenseFormula) {sj : Sequent}
    (hne : i != j) (hrel : relPosBool H i j = true) (hi : i < len H)
    (hsj : seqAt H j = some sj) (hl : MemL (.hist phi) sj.lhs)
    (h1 : Derivable bd (mapSeqAt H i (fun q => addLhs phi (addLhs (.hist phi) q)))) : Derivable bd H :=
  deriv_one (.histL i j phi) (by
    simp only [applyRule, hne, hrel, Bool.and_self, ite_true, hsj, decide_eq_true hi,
      List.contains_iff_mem.mpr hl]) h1

/-- Apply `(G R)` at cell `cIdx`, offset `offset`, formula `phi` when `hasAnnotationBool H phi = false`. -/
theorem deriv_globR {bd : Option Ord2} {H : Hypersequent} (cIdx offset : Nat) (phi : TenseFormula)
    {c : Cell} {s : Sequent} (hc : H[cIdx]? = some c) (hs : c.seqs[offset]? = some s)
    (hr : MemL (.glob phi) s.rhs) (hnann : hasAnnotationBool H phi = false)
    (hp : forall p, MemL p (globRPremises H cIdx c phi) -> Derivable bd p) : Derivable bd H :=
  Derivable.step (.globR cIdx offset phi) (by
    simp only [applyRule, hc, hs, List.contains_iff_mem.mpr hr, hnann, Bool.not_false,
      Bool.and_self, ite_true]) hp

/-- Apply `(H R)` at cell `cIdx`, offset `offset`, formula `phi`. -/
theorem deriv_histR {bd : Option Ord2} {H : Hypersequent} (cIdx offset : Nat) (phi : TenseFormula)
    {c : Cell} {s : Sequent} (hc : H[cIdx]? = some c) (hs : c.seqs[offset]? = some s)
    (hr : MemL (.hist phi) s.rhs)
    (hp : forall p, MemL p (histRPremises H cIdx phi) -> Derivable bd p) : Derivable bd H :=
  Derivable.step (.histR cIdx offset phi) (by
    simp only [applyRule, hc, hs, List.contains_iff_mem.mpr hr, ite_true]) hp

/-! ## Section 2: Appendix A Hilbert Axiom Proofs -/

/-- Appendix A axiom `(Kr)`: `G (p -> q) -> (G p -> G q)`. -/
def axKr (p q : TenseFormula) : TenseFormula :=
  .imp (.glob (.imp p q)) (.imp (.glob p) (.glob q))

/-- Appendix A axiom `(Kl)`: `H (p -> q) -> (H p -> H q)`. -/
def axKl (p q : TenseFormula) : TenseFormula :=
  .imp (.hist (.imp p q)) (.imp (.hist p) (.hist q))

/-- Appendix A axiom `(tr)`: `p -> G (P p)`. -/
def axTr (p : TenseFormula) : TenseFormula :=
  .imp p (.glob p.past)

/-- Appendix A axiom `(tl)`: `p -> H (F p)`. -/
def axTl (p : TenseFormula) : TenseFormula :=
  .imp p (.hist p.fut)

/-- Appendix A axiom `(.3r)`: `F p /\ F q -> F (p /\ F q) \/ F (p /\ q) \/ F (q /\ F p)`. -/
def axDot3r (p q : TenseFormula) : TenseFormula :=
  .imp (.conj p.fut q.fut)
    (.disj (.fut (.conj p q.fut)) (.disj (.fut (.conj p q)) (.fut (.conj q p.fut))))

/-- Appendix A axiom `(.3l)`: `P p /\ P q -> P (p /\ P q) \/ P (p /\ q) \/ P (q /\ P p)`. -/
def axDot3l (p q : TenseFormula) : TenseFormula :=
  .imp (.conj p.past q.past)
    (.disj (.past (.conj p q.past)) (.disj (.past (.conj p q)) (.past (.conj q p.past))))

/-- Appendix A axiom `(Ll)`: `H (H phi -> phi) -> H phi`. -/
def axLl (phi : TenseFormula) : TenseFormula :=
  .imp (.hist (.imp (.hist phi) phi)) (.hist phi)

private theorem relPos_two_seq_head (s0 : Sequent) {c1 : Cell} {s1 : Sequent}
    (hc1 : c1.seqs = [s1]) :
    seqAt [.seq s0, c1] 1 = some s1 /\ relPosBool [.seq s0, c1] 0 1 = true /\ 1 < len [.seq s0, c1] := by
  have h1 : c1.seqs.length = 1 := by rw [hc1]; rfl
  cases c1 with
  | seq _ => cases hc1; exact And.intro rfl (And.intro rfl (len_two_lt_one (.seq s0) _ rfl h1))
  | cluster _ _ =>
    simp only [Cell.seqs, List.cons.injEq] at hc1
    cases hc1.1; cases hc1.2
    exact And.intro rfl (And.intro rfl (len_two_lt_one (.seq s0) _ rfl h1))

private theorem relPos_three_mid (s0 : Sequent) {c1 c2 : Cell} {s1 s2 : Sequent}
    (hc1 : c1.seqs = [s1]) (hc2 : c2.seqs = [s2]) :
    seqAt [.seq s0, c1, c2] 1 = some s1 /\ seqAt [.seq s0, c1, c2] 2 = some s2 /\
    relPosBool [.seq s0, c1, c2] 0 1 = true /\ relPosBool [.seq s0, c1, c2] 1 2 = true /\
    2 < len [.seq s0, c1, c2] := by
  have h1 : c1.seqs.length = 1 := by rw [hc1]; rfl
  have h2 : c2.seqs.length = 1 := by rw [hc2]; rfl
  cases c1 with
  | seq _ =>
    cases hc1
    cases c2 with
    | seq _ => cases hc2; exact And.intro rfl (And.intro rfl (And.intro rfl
        (And.intro rfl (len_three_lt_two (.seq s0) _ _ rfl h1 h2))))
    | cluster _ _ =>
      simp only [Cell.seqs, List.cons.injEq] at hc2; cases hc2.1; cases hc2.2
      exact And.intro rfl (And.intro rfl (And.intro rfl
        (And.intro rfl (len_three_lt_two (.seq s0) _ _ rfl h1 h2))))
  | cluster _ _ =>
    simp only [Cell.seqs, List.cons.injEq] at hc1; cases hc1.1; cases hc1.2
    cases c2 with
    | seq _ => cases hc2; exact And.intro rfl (And.intro rfl (And.intro rfl
        (And.intro rfl (len_three_lt_two (.seq s0) _ _ rfl h1 h2))))
    | cluster _ _ =>
      simp only [Cell.seqs, List.cons.injEq] at hc2; cases hc2.1; cases hc2.2
      exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (len_three_lt_two (.seq s0) _ _ rfl h1 h2))))

private theorem kr_branch {p q : TenseFormula} {s0 : Sequent} (c1 : Cell)
    (hp : MemL (.glob p) s0.lhs) (hpq : MemL (.glob (.imp p q)) s0.lhs)
    (hseqs : c1.seqs = [Sequent.mk [] [q] [q]]) :
    Derivable none [.seq s0, c1] := by
  have hinfo := relPos_two_seq_head s0 hseqs
  refine deriv_globL 0 1 (.imp p q) (by decide) hinfo.2.1 hinfo.2.2 (seqAt_head_seq s0 [c1]) hpq ?_
  let f1 := fun sq => addLhs (.imp p q) (addLhs (.glob (.imp p q)) sq)
  have hrel1 : relPosBool (mapSeqAt [.seq s0, c1] 1 f1) 0 1 = true :=
    (relPos_mapSeqAt [.seq s0, c1] 1 0 1 f1).1.mpr hinfo.2.1
  have hlen1 : 1 < len (mapSeqAt [.seq s0, c1] 1 f1) := by rw [len_mapSeqAt]; exact hinfo.2.2
  have hs0' : seqAt (mapSeqAt [.seq s0, c1] 1 f1) 0 = some s0 := by rw [seqAt_mapSeqAt]; rfl
  refine deriv_globL 0 1 p (by decide) hrel1 hlen1 hs0' hp ?_
  rw [mapSeqAt_mapSeqAt]
  have hs1 := seqAt_mapSeqAt_self hinfo.1 (fun sq => addLhs p (addLhs (.glob p) (f1 sq)))
  refine deriv_impL 1 p q hs1 (by bls_mem) ?_ ?_
  . exact deriv_ax 1 p (seqAt_mapSeqAt_self hs1 _) (by bls_mem) (by bls_mem)
  . exact deriv_ax 1 q (seqAt_mapSeqAt_self hs1 _) (by bls_mem) (by bls_mem)

/-- Derivation of Appendix A axiom `(Kr)` in `HK_t L_l.3`. -/
theorem hilbert_axKr (p q : TenseFormula) : Derivable none [.seq (Sequent.mk [] [axKr p q] [])] := by
  refine deriv_impR 0 (.glob (.imp p q)) (.imp (.glob p) (.glob q)) rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_impR 0 (.glob p) (.glob q) rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_globR 0 0 q rfl rfl (by bls_mem) rfl ?_
  intro pr hpr
  rw [globRPremises_seq_one] at hpr
  simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hpr
  cases hpr with
  | inl he => subst he; exact kr_branch (.seq _) (by bls_mem) (by bls_mem) rfl
  | inr he => subst he; exact kr_branch (.cluster _ []) (by bls_mem) (by bls_mem) rfl

/-- Derivation of Appendix A axiom `(Kl)` in `HK_t L_l.3`. -/
theorem hilbert_axKl (p q : TenseFormula) : Derivable none [.seq (Sequent.mk [] [axKl p q] [])] := by
  refine deriv_impR 0 (.hist (.imp p q)) (.imp (.hist p) (.hist q)) rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_impR 0 (.hist p) (.hist q) rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_histR 0 0 q rfl rfl (by bls_mem) ?_
  intro pr hpr
  rw [histRPremises_seq_one] at hpr
  simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hpr
  subst hpr
  have hlen2 : 0 < len [.seq (Sequent.mk [.hist q] [q] []),
      .seq (addRhs (.hist q) (addLhs (.hist p) (addRhs (.imp (.hist p) (.hist q))
        (addLhs (.hist (.imp p q)) (Sequent.mk [] [axKl p q] [])))))] :=
    Nat.lt_trans (Nat.lt_succ_self 0) (len_two_lt_one _ _ rfl rfl)
  refine deriv_histL 0 1 (.imp p q) (by decide) rfl hlen2 rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_histL 0 1 p (by decide) rfl hlen2 rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_impL 0 p q rfl (by bls_mem) ?_ ?_
  . rw [mapSeqAt_zero_seq]; exact deriv_ax 0 p rfl (by bls_mem) (by bls_mem)
  . rw [mapSeqAt_zero_seq]; exact deriv_ax 0 q rfl (by bls_mem) (by bls_mem)

private theorem tr_branch {p : TenseFormula} {s0 : Sequent} (c1 : Cell)
    (hp : MemL p s0.lhs) (hseqs : c1.seqs = [Sequent.mk [] [p.past] [p.past]]) :
    Derivable none [.seq s0, c1] := by
  have hinfo := relPos_two_seq_head s0 hseqs
  refine deriv_negR 1 (.hist p.neg) hinfo.1 (by bls_mem) ?_
  let f1 := fun q => addRhs .bot (addLhs (.hist p.neg) q)
  have hrel1 : relPosBool (mapSeqAt [.seq s0, c1] 1 f1) 0 1 = true :=
    (relPos_mapSeqAt [.seq s0, c1] 1 0 1 f1).1.mpr hinfo.2.1
  have hs1 := seqAt_mapSeqAt_self hinfo.1 f1
  refine deriv_histL 0 1 p.neg (by decide) hrel1
    (by rw [len_mapSeqAt]; exact Nat.lt_trans (Nat.lt_succ_self 0) hinfo.2.2) hs1 (by bls_mem) ?_
  rw [mapSeqAt_one_seq, mapSeqAt_zero_seq]
  refine deriv_negL 0 p rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  exact deriv_ax 0 p rfl (by bls_mem) (by bls_mem)

/-- Derivation of Appendix A axiom `(tr)` in `HK_t L_l.3`. -/
theorem hilbert_axTr (p : TenseFormula) : Derivable none [.seq (Sequent.mk [] [axTr p] [])] := by
  refine deriv_impR 0 p (.glob p.past) rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_globR 0 0 p.past rfl rfl (by bls_mem) rfl ?_
  intro pr hpr
  rw [globRPremises_seq_one] at hpr
  simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hpr
  cases hpr with
  | inl he => subst he; exact tr_branch (.seq _) (by bls_mem) rfl
  | inr he => subst he; exact tr_branch (.cluster _ []) (by bls_mem) rfl

/-- Derivation of Appendix A axiom `(tl)` in `HK_t L_l.3`. -/
theorem hilbert_axTl (p : TenseFormula) : Derivable none [.seq (Sequent.mk [] [axTl p] [])] := by
  refine deriv_impR 0 p (.hist p.fut) rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_histR 0 0 p.fut rfl rfl (by bls_mem) ?_
  intro pr hpr
  rw [histRPremises_seq_one] at hpr
  simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hpr
  subst hpr
  refine deriv_negR 0 (.glob p.neg) rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_globL 0 1 p.neg (by decide) rfl (len_two_lt_one _ _ rfl rfl) rfl (by bls_mem) ?_
  rw [mapSeqAt_one_seq, mapSeqAt_zero_seq]
  refine deriv_negL 1 p rfl (by bls_mem) ?_
  rw [mapSeqAt_one_seq, mapSeqAt_zero_seq]
  exact deriv_ax 1 p rfl (by bls_mem) (by bls_mem)

private theorem unpack_not_conj_lhs {H : Hypersequent} (pos : Nat) (a b : TenseFormula) {s : Sequent}
    (hs : seqAt H pos = some s) (hl : MemL (a.conj b).neg s.lhs)
    (ha : Derivable none (mapSeqAt H pos (fun q =>
      addRhs a (addRhs .bot (addLhs (TenseFormula.imp a b.neg) (addRhs (TenseFormula.imp a b.neg).neg q))))))
    (hb : Derivable none (mapSeqAt H pos (fun q =>
      addRhs b (addLhs b.neg (addRhs .bot (addLhs (TenseFormula.imp a b.neg)
        (addRhs (TenseFormula.imp a b.neg).neg q))))))) :
    Derivable none H := by
  refine deriv_negL pos (TenseFormula.imp a b.neg).neg hs hl ?_
  have hs1 := seqAt_mapSeqAt_self hs (addRhs (TenseFormula.imp a b.neg).neg)
  refine deriv_negR pos (TenseFormula.imp a b.neg) hs1 (by bls_mem) ?_
  rw [mapSeqAt_mapSeqAt]
  have hs2 := seqAt_mapSeqAt_self hs (fun q =>
    addRhs .bot (addLhs (TenseFormula.imp a b.neg) (addRhs (TenseFormula.imp a b.neg).neg q)))
  refine deriv_impL pos a b.neg hs2 (by bls_mem) ?_ ?_
  . rw [mapSeqAt_mapSeqAt]; exact ha
  . rw [mapSeqAt_mapSeqAt]
    have hs3 := seqAt_mapSeqAt_self hs (fun q =>
      addLhs b.neg (addRhs .bot (addLhs (TenseFormula.imp a b.neg) (addRhs (TenseFormula.imp a b.neg).neg q))))
    refine deriv_negL pos b hs3 (by bls_mem) ?_
    rw [mapSeqAt_mapSeqAt]; exact hb

private theorem deriv_double_negL {H : Hypersequent} (pos : Nat) (phi : TenseFormula) {s : Sequent}
    (hs : seqAt H pos = some s) (hl : MemL phi.neg.neg s.lhs)
    (h1 : Derivable none (mapSeqAt H pos (fun q => addRhs .bot (addLhs phi (addRhs phi.neg q))))) :
    Derivable none H := by
  refine deriv_negL pos phi.neg hs hl ?_
  refine deriv_negR pos phi (seqAt_mapSeqAt_self hs (addRhs phi.neg)) (by bls_mem) ?_
  rw [mapSeqAt_mapSeqAt]; exact h1

private theorem dot3r_close_both {s0 : Sequent} {H : Hypersequent} {pos : Nat} {a b : TenseFormula} {sx : Sequent}
    (hH0 : seqAt H 0 = some s0) (hsx : seqAt H pos = some sx)
    (ha : MemL a.neg sx.rhs) (hb : MemL b.neg sx.rhs) (hG : MemL (.glob (a.conj b).neg) s0.lhs)
    (hne : 0 != pos) (hrel : relPosBool H 0 pos = true) (hlen : pos < len H) : Derivable none H := by
  refine deriv_globL 0 pos (a.conj b).neg hne hrel hlen hH0 hG ?_
  let f0 := fun q0 => addLhs (a.conj b).neg (addLhs (TenseFormula.glob (a.conj b).neg) q0)
  have hsx1 := seqAt_mapSeqAt_self hsx f0
  refine unpack_not_conj_lhs pos a b hsx1 (by bls_mem) ?_ ?_
  . rw [mapSeqAt_mapSeqAt]
    let f1 := fun q0 => addRhs a (addRhs .bot (addLhs (TenseFormula.imp a b.neg)
      (addRhs (TenseFormula.imp a b.neg).neg (f0 q0))))
    refine deriv_negR pos a (seqAt_mapSeqAt_self hsx f1) (by bls_mem) ?_
    exact deriv_ax pos a (seqAt_mapSeqAt_self (seqAt_mapSeqAt_self hsx f1) _) (by bls_mem) (by bls_mem)
  . rw [mapSeqAt_mapSeqAt]
    let f2 := fun q0 => addRhs b (addLhs b.neg (addRhs .bot (addLhs (TenseFormula.imp a b.neg)
      (addRhs (TenseFormula.imp a b.neg).neg (f0 q0)))))
    refine deriv_negR pos b (seqAt_mapSeqAt_self hsx f2) (by bls_mem) ?_
    exact deriv_ax pos b (seqAt_mapSeqAt_self (seqAt_mapSeqAt_self hsx f2) _) (by bls_mem) (by bls_mem)

private theorem dot3r_cell1_aux {p q a b : TenseFormula} {s0 : Sequent} {c1 : Cell}
    (h1 : MemL (.glob (p.conj q.fut).neg) s0.lhs)
    (h2 : MemL (.glob (a.conj b).neg) s0.lhs)
    (h3 : MemL (.glob (q.conj p.fut).neg) s0.lhs)
    (hab : (a = p /\ b = q) \/ (a = q /\ b = p))
    (hrq : MemL (.glob q.neg) s0.rhs)
    (h0ann : s0.ann = [])
    (hc1 : c1 = .seq (Sequent.mk [] [p.neg] [p.neg]) \/
      c1 = .cluster (Sequent.mk [] [p.neg] [p.neg]) []) :
    Derivable none [.seq s0, c1] := by
  have hc1Seqs : c1.seqs = [Sequent.mk [] [p.neg] [p.neg]] := by
    cases hc1 with | inl e => subst e; rfl | inr e => subst e; rfl
  have hinfo := relPos_two_seq_head s0 hc1Seqs
  cases (inferInstance : Decidable (p = q)) with
  | isTrue hpq =>
    subst hpq
    have ha_eq : a = p := by cases hab with | inl h => exact h.1 | inr h => exact h.1
    have hb_eq : b = p := by cases hab with | inl h => exact h.2 | inr h => exact h.2
    subst ha_eq hb_eq
    exact dot3r_close_both (seqAt_head_seq s0 [c1]) hinfo.1 (by bls_mem) (by bls_mem) h2
      (by decide) hinfo.2.1 hinfo.2.2
  | isFalse hpq =>
    have hnqp : Not (p.neg = q.neg) := fun e => hpq (by cases e; rfl)
    have hnann : hasAnnotationBool [.seq s0, c1] q.neg = false := by
      have h0 : s0.ann.contains q.neg = false := by rw [h0ann]; rfl
      have h1c : ([p.neg] : List TenseFormula).contains q.neg = false := by
        cases hc : ([p.neg] : List TenseFormula).contains q.neg with
        | false => rfl
        | true =>
          have hm := List.contains_iff_mem.mp hc
          simp only [List.mem_singleton] at hm
          exact False.elim (hnqp hm.symm)
      cases hc1 with
      | inl e =>
        subst e; unfold hasAnnotationBool
        simp only [List.any_cons, List.any_nil, Cell.seqs, Bool.or_false, h0, h1c]
      | inr e =>
        subst e; unfold hasAnnotationBool
        simp only [List.any_cons, List.any_nil, Cell.seqs, Bool.or_false, h0, h1c]
    have close_q_then_p : forall (cQ : Cell), cQ.seqs = [Sequent.mk [] [q.neg] [q.neg]] ->
        Derivable none [.seq s0, cQ, c1] := by
      intro cQ hcQ
      have h3i := relPos_three_mid s0 hcQ hc1Seqs
      refine deriv_globL 0 1 (q.conj p.fut).neg (by decide) h3i.2.2.1
        (Nat.lt_trans (Nat.lt_succ_self 1) h3i.2.2.2.2) (seqAt_head_seq s0 [cQ, c1]) h3 ?_
      let g0 := fun q0 => addLhs (q.conj p.fut).neg (addLhs (TenseFormula.glob (q.conj p.fut).neg) q0)
      have hs1 := seqAt_mapSeqAt_self h3i.1 g0
      refine unpack_not_conj_lhs 1 q p.fut hs1 (by bls_mem) ?_ ?_
      . rw [mapSeqAt_mapSeqAt]
        let f1 := fun q0 => addRhs q (addRhs .bot (addLhs (TenseFormula.imp q p.fut.neg)
          (addRhs (TenseFormula.imp q p.fut.neg).neg (g0 q0))))
        refine deriv_negR 1 q (seqAt_mapSeqAt_self h3i.1 f1) (by bls_mem) ?_
        exact deriv_ax 1 q (seqAt_mapSeqAt_self (seqAt_mapSeqAt_self h3i.1 f1) _) (by bls_mem) (by bls_mem)
      . rw [mapSeqAt_mapSeqAt]
        let f1 := fun q0 => addRhs p.fut (addLhs p.fut.neg (addRhs .bot
          (addLhs (TenseFormula.imp q p.fut.neg) (addRhs (TenseFormula.imp q p.fut.neg).neg (g0 q0)))))
        refine deriv_negR 1 (.glob p.neg) (seqAt_mapSeqAt_self h3i.1 f1) (by bls_mem) ?_
        rw [mapSeqAt_mapSeqAt]
        let f1' := fun q0 => addRhs .bot (addLhs (TenseFormula.glob p.neg) (f1 q0))
        have hrel12 : relPosBool (mapSeqAt [.seq s0, cQ, c1] 1 f1') 1 2 = true :=
          (relPos_mapSeqAt [.seq s0, cQ, c1] 1 1 2 f1').1.mpr h3i.2.2.2.1
        have hlen2 : 2 < len (mapSeqAt [.seq s0, cQ, c1] 1 f1') := by
          rw [len_mapSeqAt]; exact h3i.2.2.2.2
        refine deriv_globL 1 2 p.neg (by decide) hrel12 hlen2 (seqAt_mapSeqAt_self h3i.1 f1') (by bls_mem) ?_
        have h2orig : seqAt (mapSeqAt [.seq s0, cQ, c1] 1 f1') 2 = some (Sequent.mk [] [p.neg] [p.neg]) := by
          rw [seqAt_mapSeqAt, h3i.2.1]; rfl
        let f2 := fun q0 => addLhs p.neg (addLhs (TenseFormula.glob p.neg) q0)
        exact deriv_ax 2 p.neg (seqAt_mapSeqAt_self h2orig f2) (by bls_mem) (by bls_mem)
    have close_p4 : forall (cNext : Cell),
        cNext.seqs = [Sequent.mk [] [(.glob q.neg), p.neg] [p.neg]] ->
        Derivable none [.seq s0, cNext] := by
      intro cNext hcN
      have h2i := relPos_two_seq_head s0 hcN
      refine deriv_globL 0 1 (p.conj q.fut).neg (by decide) h2i.2.1 h2i.2.2 (seqAt_head_seq s0 [cNext]) h1 ?_
      let g0 := fun q0 => addLhs (p.conj q.fut).neg (addLhs (TenseFormula.glob (p.conj q.fut).neg) q0)
      have hs1m := seqAt_mapSeqAt_self h2i.1 g0
      refine unpack_not_conj_lhs 1 p q.fut hs1m (by bls_mem) ?_ ?_
      . rw [mapSeqAt_mapSeqAt]
        let f1 := fun q0 => addRhs p (addRhs .bot (addLhs (TenseFormula.imp p q.fut.neg)
          (addRhs (TenseFormula.imp p q.fut.neg).neg (g0 q0))))
        refine deriv_negR 1 p (seqAt_mapSeqAt_self h2i.1 f1) (by bls_mem) ?_
        exact deriv_ax 1 p (seqAt_mapSeqAt_self (seqAt_mapSeqAt_self h2i.1 f1) _) (by bls_mem) (by bls_mem)
      . rw [mapSeqAt_mapSeqAt]
        let f2 := fun q0 => addRhs q.fut (addLhs q.fut.neg (addRhs .bot
          (addLhs (TenseFormula.imp p q.fut.neg) (addRhs (TenseFormula.imp p q.fut.neg).neg (g0 q0)))))
        refine deriv_negR 1 (.glob q.neg) (seqAt_mapSeqAt_self h2i.1 f2) (by bls_mem) ?_
        exact deriv_ax 1 (.glob q.neg) (seqAt_mapSeqAt_self (seqAt_mapSeqAt_self h2i.1 f2) _)
          (by bls_mem) (by bls_mem)
    cases hc1 with
    | inl e =>
      subst e
      refine deriv_globR 0 0 q.neg rfl rfl hrq hnann ?_
      intro pr hpr
      change MemL pr [insertCellAt _ 1 (.seq _), insertCellAt _ 1 (.cluster _ []),
        mapSeqAt _ (cellStart [.seq s0, .seq _] 1) _, mapSeqAt _ (cellStart [.seq s0, .seq _] 1) _] at hpr
      simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl
      . exact close_q_then_p (.seq _) rfl
      . exact close_q_then_p (.cluster _ []) rfl
      . exact close_p4 (.seq _) rfl
      . have ha_mem : MemL a.neg (addAnn q.neg (addRhs q.neg (Sequent.mk [] [p.neg] [p.neg]))).rhs := by
          cases hab with | inl h => rw [h.1]; bls_mem | inr h => rw [h.1]; bls_mem
        have hb_mem : MemL b.neg (addAnn q.neg (addRhs q.neg (Sequent.mk [] [p.neg] [p.neg]))).rhs := by
          cases hab with | inl h => rw [h.2]; bls_mem | inr h => rw [h.2]; bls_mem
        exact dot3r_close_both rfl rfl ha_mem hb_mem h2 (by decide) rfl (len_two_lt_one _ _ rfl rfl)
    | inr e =>
      subst e
      refine deriv_globR 0 0 q.neg rfl rfl hrq hnann ?_
      intro pr hpr
      change MemL pr [insertCellAt _ 1 (.seq _), insertCellAt _ 1 (.cluster _ []),
        mapSeqAt _ (cellStart [.seq s0, .cluster _ []] 1) _] at hpr
      simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      . exact close_q_then_p (.seq _) rfl
      . exact close_q_then_p (.cluster _ []) rfl
      . exact close_p4 (.cluster _ []) rfl

/-- Derivation of Appendix A axiom `(.3r)` in `HK_t L_l.3`. -/
theorem hilbert_axDot3r (p q : TenseFormula) : Derivable none [.seq (Sequent.mk [] [axDot3r p q] [])] := by
  refine deriv_impR 0 (p.fut.conj q.fut) _ rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_disjR 0 _ _ rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_disjR 0 _ _ rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_double_negL 0 (TenseFormula.glob (p.conj q.fut).neg) rfl (by dsimp only [TenseFormula.fut]; bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_double_negL 0 (TenseFormula.glob (p.conj q).neg) rfl (by dsimp only [TenseFormula.fut]; bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_negR 0 (TenseFormula.glob (q.conj p.fut).neg) rfl (by dsimp only [TenseFormula.fut]; bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_conjL 0 p.fut q.fut rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_negL 0 (TenseFormula.glob p.neg) rfl (by dsimp only [TenseFormula.fut]; bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_negL 0 (TenseFormula.glob q.neg) rfl (by dsimp only [TenseFormula.fut]; bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_globR 0 0 p.neg rfl rfl (by bls_mem) rfl ?_
  intro pr hpr
  rw [globRPremises_seq_one] at hpr
  simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hpr
  cases hpr with
  | inl he =>
    subst he
    exact dot3r_cell1_aux (by bls_mem) (by bls_mem) (by bls_mem) (Or.inl (And.intro rfl rfl))
      (by bls_mem) rfl (Or.inl rfl)
  | inr he =>
    subst he
    exact dot3r_cell1_aux (by bls_mem) (by bls_mem) (by bls_mem) (Or.inl (And.intro rfl rfl))
      (by bls_mem) rfl (Or.inr rfl)

private theorem dot3l_aux {p q a b : TenseFormula} {s0 : Sequent}
    (h1 : MemL (.hist (p.conj q.past).neg) s0.lhs)
    (h2 : MemL (.hist (a.conj b).neg) s0.lhs)
    (h3 : MemL (.hist (q.conj p.past).neg) s0.lhs)
    (hab : (a = p /\ b = q) \/ (a = q /\ b = p))
    (hrq : MemL (.hist q.neg) s0.rhs) :
    Derivable none [.seq (Sequent.mk [.hist p.neg] [p.neg] []), .seq s0] := by
  let sp := Sequent.mk [.hist p.neg] [p.neg] []
  let sq := Sequent.mk [.hist q.neg] [q.neg] []
  refine deriv_histR 1 0 q.neg rfl rfl hrq ?_
  intro pr hpr
  change MemL pr [insertCellAt [.seq sp, .seq s0] 1 (.seq sq),
    mapSeqAt [.seq sp, .seq s0] (cellStart [.seq sp, .seq s0] 0) (addRhs (.hist q.neg)),
    mapSeqAt [.seq sp, .seq s0] (cellStart [.seq sp, .seq s0] 0)
      (fun q0 => addRhs q.neg (addLhs (.hist q.neg) q0))] at hpr
  rw [show cellStart [.seq sp, .seq s0] 0 = 0 from rfl] at hpr
  simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hlen2 : 1 < len [.seq sp, .seq s0] := len_two_lt_one _ _ rfl rfl
  have hlen3 : 2 < len [.seq sp, .seq sq, .seq s0] := len_three_lt_two _ _ _ rfl rfl rfl
  rcases hpr with rfl | rfl | rfl
  . rw [insertCellAt_one]
    refine deriv_histL 1 2 (q.conj p.past).neg (by decide) rfl (Nat.lt_trans (Nat.lt_succ_self 1) hlen3) rfl h3 ?_
    rw [mapSeqAt_one_seq, mapSeqAt_zero_seq]
    refine unpack_not_conj_lhs 1 q p.past rfl (by bls_mem) ?_ ?_
    . rw [mapSeqAt_one_seq, mapSeqAt_zero_seq]
      refine deriv_negR 1 q rfl (by bls_mem) ?_
      rw [mapSeqAt_one_seq, mapSeqAt_zero_seq]
      exact deriv_ax 1 q rfl (by bls_mem) (by bls_mem)
    . rw [mapSeqAt_one_seq, mapSeqAt_zero_seq]
      refine deriv_negR 1 (.hist p.neg) rfl (by bls_mem) ?_
      rw [mapSeqAt_one_seq, mapSeqAt_zero_seq]
      refine deriv_histL 0 1 p.neg (by decide) rfl
        (by rw [len_cons]; exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right _ _)) rfl (by bls_mem) ?_
      rw [mapSeqAt_zero_seq]
      exact deriv_ax 0 p.neg rfl (by bls_mem) (by bls_mem)
  . rw [mapSeqAt_zero_seq]
    refine deriv_histL 0 1 (p.conj q.past).neg (by decide) rfl (Nat.lt_trans (Nat.lt_succ_self 0) hlen2) rfl h1 ?_
    rw [mapSeqAt_zero_seq]
    refine unpack_not_conj_lhs 0 p q.past rfl (by bls_mem) ?_ ?_
    . rw [mapSeqAt_zero_seq]
      refine deriv_negR 0 p rfl (by bls_mem) ?_
      rw [mapSeqAt_zero_seq]
      exact deriv_ax 0 p rfl (by bls_mem) (by bls_mem)
    . rw [mapSeqAt_zero_seq]
      refine deriv_negR 0 (.hist q.neg) rfl (by bls_mem) ?_
      rw [mapSeqAt_zero_seq]
      exact deriv_ax 0 (.hist q.neg) rfl (by bls_mem) (by bls_mem)
  . rw [mapSeqAt_zero_seq]
    refine deriv_histL 0 1 (a.conj b).neg (by decide) rfl (Nat.lt_trans (Nat.lt_succ_self 0) hlen2) rfl h2 ?_
    rw [mapSeqAt_zero_seq]
    refine unpack_not_conj_lhs 0 a b rfl (by bls_mem) ?_ ?_
    . rw [mapSeqAt_zero_seq]
      have ha_mem : MemL a.neg (addRhs q.neg (addLhs (.hist q.neg) sp)).rhs := by
        cases hab with | inl h => rw [h.1]; bls_mem | inr h => rw [h.1]; bls_mem
      refine deriv_negR 0 a rfl (by bls_mem) ?_
      rw [mapSeqAt_zero_seq]
      exact deriv_ax 0 a rfl (by bls_mem) (by bls_mem)
    . rw [mapSeqAt_zero_seq]
      have hb_mem : MemL b.neg (addRhs q.neg (addLhs (.hist q.neg) sp)).rhs := by
        cases hab with | inl h => rw [h.2]; bls_mem | inr h => rw [h.2]; bls_mem
      refine deriv_negR 0 b rfl (by bls_mem) ?_
      rw [mapSeqAt_zero_seq]
      exact deriv_ax 0 b rfl (by bls_mem) (by bls_mem)

/-- Derivation of Appendix A axiom `(.3l)` in `HK_t L_l.3`. -/
theorem hilbert_axDot3l (p q : TenseFormula) : Derivable none [.seq (Sequent.mk [] [axDot3l p q] [])] := by
  refine deriv_impR 0 (p.past.conj q.past) _ rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_disjR 0 _ _ rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_disjR 0 _ _ rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_double_negL 0 (TenseFormula.hist (p.conj q.past).neg) rfl (by dsimp only [TenseFormula.past]; bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_double_negL 0 (TenseFormula.hist (p.conj q).neg) rfl (by dsimp only [TenseFormula.past]; bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_negR 0 (TenseFormula.hist (q.conj p.past).neg) rfl (by dsimp only [TenseFormula.past]; bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_conjL 0 p.past q.past rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_negL 0 (TenseFormula.hist p.neg) rfl (by dsimp only [TenseFormula.past]; bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_negL 0 (TenseFormula.hist q.neg) rfl (by dsimp only [TenseFormula.past]; bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_histR 0 0 p.neg rfl rfl (by bls_mem) ?_
  intro pr hpr
  rw [histRPremises_seq_one] at hpr
  simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hpr
  subst hpr
  exact dot3l_aux (by bls_mem) (by bls_mem) (by bls_mem) (Or.inl (And.intro rfl rfl)) (by bls_mem)

/-- Derivation of Appendix A axiom `(Ll)` in `HK_t L_l.3`. -/
theorem hilbert_axLl (phi : TenseFormula) : Derivable none [.seq (Sequent.mk [] [axLl phi] [])] := by
  refine deriv_impR 0 (.hist (.imp (.hist phi) phi)) (.hist phi) rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_histR 0 0 phi rfl rfl (by bls_mem) ?_
  intro pr hpr
  rw [histRPremises_seq_one] at hpr
  simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hpr
  subst hpr
  have hlen2 : 0 < len [.seq (Sequent.mk [.hist phi] [phi] []),
      .seq (addRhs (.hist phi) (addLhs (.hist (.imp (.hist phi) phi)) (Sequent.mk [] [axLl phi] [])))] :=
    Nat.lt_trans (Nat.lt_succ_self 0) (len_two_lt_one _ _ rfl rfl)
  refine deriv_histL 0 1 (.imp (.hist phi) phi) (by decide) rfl hlen2 rfl (by bls_mem) ?_
  rw [mapSeqAt_zero_seq]
  refine deriv_impL 0 (.hist phi) phi rfl (by bls_mem) ?_ ?_
  . rw [mapSeqAt_zero_seq]; exact deriv_ax 0 (.hist phi) rfl (by bls_mem) (by bls_mem)
  . rw [mapSeqAt_zero_seq]; exact deriv_ax 0 phi rfl (by bls_mem) (by bls_mem)

end PNP.BaeldeLS18