/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Minamide16PushdownApplicationsCore

/-!
# Pushdown System Applications of Indexed Weight Domains (Minamide 2016, Sections 7.3-7.4)

Zero-Mathlib formalization of Sections 7.3-7.4 and Appendices B-C of Yasuhiko Minamide, *"Weighted
Pushdown Systems with Indexed Weight Domains"* (*Logical Methods in Computer Science*,
Vol. 12(2:9):1-27, 2016, `doi:10.2168/lmcs-12(2:9)2016`, `arXiv:1603.07790`), building on
`PNP.Minamide16PushdownApplicationsCore` (Sections 7.1-7.2).

## Main Components

1. **Well-Structured Pushdown Systems (`Section 7.3`, `Definition 7.2`, `Lemma 7.3`, `Prop 7.4`):**
   Zero-black-box WQO product and vector closure (`wqo_prod`, `wqo_wordN`), ascending-chain
   condition on ideals (`lemma_7_3_wqo_ideal_acc`), upward-closed domain guard with 2-element
   counterexample (`partial_monotone_not_ideal`), `wspdsSemiring`, Appendix B correspondence
   (`prop_7_4_forward`, `prop_7_4_backward`), and coverability `(p', #^m, p)` (`sec_7_3_coverability_iff`).
2. **Pushdown Systems with Stack Manipulation (`Section 7.4`, `Definition 7.5`, `Prop 7.6`):**
   Closed letter-to-letter transduction sets (`ClosedTransductionSet`), `TrPDS`, `trpdsSemiring`,
   local boundedness (`trpdsSemiring_locallyBounded`), and Appendix C correspondence
   (`prop_7_6_forward`, `prop_7_6_backward`).
-/

set_option autoImplicit false

namespace PNP.Minamide16

open PNP.Baudru21

/-! ## Section 3: Well-Structured Pushdown Systems (`Section 7.3`, `Def 7.2`, `Lem 7.3`, `Prop 7.4`) -/

/-- Reflexive and transitive preorder relation on type `Q` (`Section 7.3`). -/
structure QuasiOrder (Q : Type) where
  -- Order relation `x <= y`.
  le : Q -> Q -> Prop
  -- Reflexivity.
  refl : forall x : Q, le x x
  -- Transitivity.
  trans : forall x y z : Q, le x y -> le y z -> le x z

/-- Well-quasi-order (WQO) property: every infinite sequence contains an increasing pair
`i < j` with `qo.le (f i) (f j)` (`Section 7.3`). -/
def IsWQO {Q : Type} (qo : QuasiOrder Q) : Prop :=
  forall f : Nat -> Q, Exists fun i : Nat => Exists fun j : Nat => i < j /\ qo.le (f i) (f j)

/-- Product quasi-order on `Prod Q1 Q2`. -/
def prodQuasiOrder {Q1 Q2 : Type} (qo1 : QuasiOrder Q1) (qo2 : QuasiOrder Q2) : QuasiOrder (Prod Q1 Q2) where
  le a b := qo1.le a.1 b.1 /\ qo2.le a.2 b.2
  refl a := .intro (qo1.refl a.1) (qo2.refl a.2)
  trans _ _ _ h1 h2 := .intro (qo1.trans _ _ _ h1.1 h2.1) (qo2.trans _ _ _ h1.2 h2.2)

private theorem nat_mono_of_succ_lt (f : Nat -> Nat) (hf : forall k, f k < f (k + 1)) :
    forall d a, f a <= f (a + d)
  | 0, _ => Nat.le_refl _ | d + 1, a => Nat.le_trans (nat_mono_of_succ_lt f hf d a) (Nat.le_of_lt (hf (a + d)))

private theorem nat_lt_of_succ_lt (f : Nat -> Nat) (hf : forall k, f k < f (k + 1)) {a b : Nat} (hlt : a < b) :
    f a < f b := by
  have hmono := nat_mono_of_succ_lt f hf (b - (a + 1)) (a + 1)
  rw [Nat.add_sub_cancel' hlt] at hmono; exact Nat.lt_of_lt_of_le (hf a) hmono

/-- Dickson-style closure of WQO under binary products (`Section 7.3`). -/
theorem wqo_prod {Q1 Q2 : Type} {qo1 : QuasiOrder Q1} {qo2 : QuasiOrder Q2} (hqo1 : IsWQO qo1) (hqo2 : IsWQO qo2) :
    IsWQO (prodQuasiOrder qo1 qo2) := by
  intro f; let Terminal : Nat -> Prop := fun i => forall j, i < j -> Not (qo1.le (f i).1 (f j).1)
  match Classical.em (Exists fun N : Nat => forall i : Nat, N <= i -> Not (Terminal i)) with
  | .inl (.intro N hN) =>
    have hsucc : forall p : { i : Nat // N <= i },
        Exists fun q : { j : Nat // N <= j } => p.1 < q.1 /\ qo1.le (f p.1).1 (f q.1).1 := fun p => by
      match Classical.em (Exists fun j => p.1 < j /\ qo1.le (f p.1).1 (f j).1) with
      | .inl (.intro j (.intro hlt hle)) =>
        exact .intro (.mk j (Nat.le_trans p.2 (Nat.le_of_lt hlt))) (.intro hlt hle)
      | .inr hno => exact False.elim (hN p.1 p.2 (fun j hlt hle => hno (.intro j (.intro hlt hle))))
    let g : Nat -> { i : Nat // N <= i } := Nat.rec (.mk N (Nat.le_refl N)) (fun _ p => Classical.choose (hsucc p))
    have hg_lt : forall k, (g k).1 < (g (k + 1)).1 := fun k => (Classical.choose_spec (hsucc (g k))).1
    have hg_le1 : forall d k, qo1.le (f (g k).1).1 (f (g (k + d)).1).1 := fun d => by
      induction d with
      | zero => intro _; exact qo1.refl _
      | succ d ih => intro k; exact qo1.trans _ _ _ (ih k) (Classical.choose_spec (hsucc (g (k + d)))).2
    match hqo2 (fun k => (f (g k).1).2) with
    | .intro a (.intro b (.intro hab hle2)) =>
      have hle1 := hg_le1 (b - a) a; rw [Nat.add_sub_cancel' (Nat.le_of_lt hab)] at hle1
      exact .intro (g a).1 (.intro (g b).1
        (.intro (nat_lt_of_succ_lt (fun k => (g k).1) hg_lt hab) (.intro hle1 hle2)))
  | .inr hbad =>
    have hpick : forall n : Nat, Exists fun i : Nat => n <= i /\ Terminal i := fun n => by
      rcases Classical.em (Exists fun i => n <= i /\ Terminal i) with h | hno
      . exact h
      . exact False.elim (hbad (.intro n (fun i hi ht => hno (.intro i (.intro hi ht)))))
    let g : Nat -> { i : Nat // Terminal i } := Nat.rec
      (.mk (Classical.choose (hpick 0)) (Classical.choose_spec (hpick 0)).2)
      (fun _ p => .mk (Classical.choose (hpick (p.1 + 1))) (Classical.choose_spec (hpick (p.1 + 1))).2)
    match hqo1 (fun k => (f (g k).1).1) with
    | .intro a (.intro b (.intro hab hle1)) =>
      exact False.elim ((g a).2 (g b).1
        (nat_lt_of_succ_lt (fun k => (g k).1) (fun k => (Classical.choose_spec (hpick ((g k).1 + 1))).1) hab) hle1)

/-- Elementwise comparison on equal-length lists wrt relation `r`. -/
inductive WordLe {alpha : Type} (r : alpha -> alpha -> Prop) : List alpha -> List alpha -> Prop where
  | nil : WordLe r [] []
  | cons {a b : alpha} {u v : List alpha} : r a b -> WordLe r u v -> WordLe r (a :: u) (b :: v)

private theorem wordLe_refl {alpha : Type} (qo : QuasiOrder alpha) : forall w, WordLe qo.le w w
  | [] => .nil | a :: ws => .cons (qo.refl a) (wordLe_refl qo ws)

private theorem wordLe_trans {alpha : Type} (qo : QuasiOrder alpha) :
    forall {u v w : List alpha}, WordLe qo.le u v -> WordLe qo.le v w -> WordLe qo.le u w
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => .cons (qo.trans _ _ _ h1 h2) (wordLe_trans qo t1 t2)

private theorem wordLe_len {alpha : Type} {r : alpha -> alpha -> Prop} :
    forall {u v : List alpha}, WordLe r u v -> u.length = v.length
  | [], [], .nil => rfl | _ :: _, _ :: _, .cons _ ht => congrArg Nat.succ (wordLe_len ht)

private theorem wordLe_append {alpha : Type} {r : alpha -> alpha -> Prop} :
    forall {u1 v1 u2 v2 : List alpha}, WordLe r u1 v1 -> WordLe r u2 v2 -> WordLe r (u1 ++ u2) (v1 ++ v2)
  | [], [], _, _, .nil, h2 => h2 | _ :: _, _ :: _, _, _, .cons ha ht, h2 => .cons ha (wordLe_append ht h2)

private theorem wordLe_append_left_inv {alpha : Type} {r : alpha -> alpha -> Prop} :
    forall {u1 v1 u2 v2 : List alpha}, u1.length = v1.length ->
      WordLe r (u1 ++ u2) (v1 ++ v2) -> WordLe r u1 v1 /\ WordLe r u2 v2
  | [], [], _, _, _, h => .intro .nil h
  | _ :: _, _ :: _, _, _, hlen, .cons ha ht =>
    let tail := wordLe_append_left_inv (Nat.succ.inj hlen) ht; .intro (.cons ha tail.1) tail.2

private theorem wordLe_take_drop_iff {alpha : Type} {r : alpha -> alpha -> Prop}
    (k : Nat) {u v : List alpha} (hlen : u.length = v.length) :
    WordLe r u v <-> WordLe r (u.take k) (v.take k) /\ WordLe r (u.drop k) (v.drop k) := by
  refine .intro (fun h => ?_) (fun (.intro h1 h2) => ?_)
  . have htl : (u.take k).length = (v.take k).length := by simp only [List.length_take, hlen]
    rw [<- List.take_append_drop k u, <- List.take_append_drop k v] at h; exact wordLe_append_left_inv htl h
  . rw [<- List.take_append_drop k u, <- List.take_append_drop k v]; exact wordLe_append h1 h2

/-- Product quasi-order on fixed-length words `WordN Gamma k`. -/
def wordNQuasiOrder {Gamma : Type} (qo : QuasiOrder Gamma) (k : Nat) : QuasiOrder (WordN Gamma k) where
  le x y := WordLe qo.le x.1 y.1
  refl x := wordLe_refl qo x.1
  trans _ _ _ := wordLe_trans qo

private def wordNHeadTail {alpha : Type} {n : Nat} :
    (x : WordN alpha (n + 1)) -> { p : Prod alpha (WordN alpha n) // x.1 = p.1 :: p.2.1 }
  | .mk (a :: u) h => .mk (a, .mk u (Nat.succ.inj h)) rfl

/-- Closure of WQO under fixed-length words `WordN Gamma k` (`Section 7.3`). -/
theorem wqo_wordN {Gamma : Type} (qo : QuasiOrder Gamma) (hqo : IsWQO qo) :
    forall k : Nat, IsWQO (wordNQuasiOrder qo k)
  | 0 => fun f => .intro 0 (.intro 1 (.intro Nat.zero_lt_one (by
      change WordLe qo.le (f 0).1 (f 1).1
      rw [list_len_zero_eq_nil (f 0).2, list_len_zero_eq_nil (f 1).2]; exact .nil)))
  | n + 1 => fun f => by
    match wqo_prod hqo (wqo_wordN qo hqo n) (fun k => (wordNHeadTail (f k)).1) with
    | .intro i (.intro j (.intro hij (.intro hhd htl))) =>
      refine .intro i (.intro j (.intro hij ?_))
      change WordLe qo.le (f i).1 (f j).1; rw [(wordNHeadTail (f i)).2, (wordNHeadTail (f j)).2]; exact .cons hhd htl

/-- Predicate `U : Q -> Prop` is an upward-closed ideal wrt order `le` (`Section 7.3`). -/
def IsIdeal {Q : Type} (le : Q -> Q -> Prop) (U : Q -> Prop) : Prop := forall x y : Q, U x -> le x y -> U y

/-- **Lemma 7.3 (`ACC` on Ideals of a WQO):** Every ascending chain of ideals wrt a WQO
stabilizes at some finite index `N`. -/
theorem lemma_7_3_wqo_ideal_acc {Q : Type} {qo : QuasiOrder Q} (hqo : IsWQO qo)
    (I : Nat -> Q -> Prop) (hideal : forall n : Nat, IsIdeal qo.le (I n))
    (hchain : forall n : Nat, forall x : Q, I n x -> I (n + 1) x) :
    Exists fun N : Nat => forall m : Nat, N <= m -> forall x : Q, I m x <-> I N x := by
  have hmono : forall a d x, I a x -> I (a + d) x := fun a d => by
    induction d with | zero => exact fun _ h => h | succ d ih => exact fun x hx => hchain (a + d) x (ih x hx)
  match Classical.em (Exists fun N => forall m, N <= m -> forall x, I m x -> I N x) with
  | .inl (.intro N hN) =>
    exact .intro N (fun m hm x => .intro (hN m hm x) (fun hNx => by
      have := hmono N (m - N) x hNx; rw [Nat.add_sub_cancel' hm] at this; exact this))
  | .inr hno =>
    exfalso
    have hstep : forall n, Exists fun m => n < m /\ Exists fun x => I m x /\ Not (I n x) := fun n => by
      match Classical.em (Exists fun m => n < m /\ Exists fun x => I m x /\ Not (I n x)) with
      | .inl h => exact h
      | .inr hnone =>
        exfalso; apply hno; refine .intro n (fun m hm x hmx => ?_)
        match Classical.em (I n x) with
        | .inl hnx => exact hnx
        | .inr hnnx =>
          exfalso; rcases Nat.eq_or_lt_of_le hm with rfl | hlt
          . exact hnnx hmx
          . exact hnone (.intro m (.intro hlt (.intro x (.intro hmx hnnx))))
    let idx : Nat -> Nat := Nat.rec 0 (fun _ n => Classical.choose (hstep n))
    let xSeq : Nat -> Q := fun k => Classical.choose (Classical.choose_spec (hstep (idx k))).2
    match hqo xSeq with
    | .intro i (.intro j (.intro hij hle)) =>
      have hi1_le_j : idx (i + 1) <= idx j := by
        rcases Nat.eq_or_lt_of_le hij with rfl | hlt
        . exact Nat.le_refl _
        . exact Nat.le_of_lt (nat_lt_of_succ_lt idx (fun k => (Classical.choose_spec (hstep (idx k))).1) hlt)
      have hm := hmono (idx (i + 1)) (idx j - idx (i + 1)) (xSeq i)
        (Classical.choose_spec (Classical.choose_spec (hstep (idx i))).2).1
      rw [Nat.add_sub_cancel' hi1_le_j] at hm
      exact (Classical.choose_spec (Classical.choose_spec (hstep (idx j))).2).2
        (hideal (idx j) (xSeq i) (xSeq j) hm hle)

/-- Counterexample showing that partial monotonicity alone (without upward-closed domain) fails to
preserve ideals under backward preimage (`Section 7.3`). -/
theorem partial_monotone_not_ideal :
    let qo : QuasiOrder Bool :=
      { le := fun a b => a = false \/ b = true, refl := fun b => by cases b <;> simp
        trans := fun a b c _ _ => by cases a <;> cases b <;> cases c <;> simp_all }
    let phi : Bool -> Option Bool := fun b => if b then none else some false
    let X : Bool -> Prop := fun _ => True
    let pre : Bool -> Prop := fun a => Exists fun u : Bool => phi a = some u /\ X u
    (forall a b u v : Bool, qo.le a b -> phi a = some u -> phi b = some v -> qo.le u v) /\
    IsIdeal qo.le X /\ Not (IsIdeal qo.le pre) := by
  intro qo phi X pre
  refine .intro (fun a b u v _ _ _ => by cases a <;> cases b <;> cases u <;> cases v <;> simp_all [phi, qo])
    (.intro (fun _ _ h _ => h) (fun hid => ?_))
  match hid false true (.intro false (.intro rfl trivial)) (.inl rfl) with
  | .intro _ (.intro hb _) => simp [phi] at hb

/-- Well-structured pushdown transition rule with an upward-closed domain and monotone step map
(`Section 7.3`, `Definition 7.2`). -/
structure WSPDSRule (P : Type) {Gamma : Type} (qo : QuasiOrder Gamma) where
  -- Source control state.
  src : P
  -- Target control state.
  dst : P
  -- Length of pushed stack word.
  pushLen : Nat
  -- Partial top-symbol transition rule.
  step : Gamma -> Option (WordN Gamma pushLen)
  -- Upward-closedness of domain combined with monotonicity.
  step_monotone : forall a b : Gamma, forall u : WordN Gamma pushLen,
    qo.le a b -> step a = some u -> Exists fun v : WordN Gamma pushLen => step b = some v /\ WordLe qo.le u.1 v.1

/-- Well-structured pushdown system `(P, Gamma, <=, Delta)` (**Definition 7.2**). -/
structure WSPDS (Gamma : Type) (qo : QuasiOrder Gamma) where
  -- Finite control state type.
  P : Type
  [finP : FinAlpha P]
  [decP : DecidableEq P]
  -- Finite list of monotone rules.
  rules : List (WSPDSRule P qo)

attribute [instance] WSPDS.finP WSPDS.decP

/-- Operational configuration transition `<p, w> =>_P <p', w'>` of a WSPDS (`Section 7.3`). -/
inductive WSPDSConfigStep {Gamma : Type} {qo : QuasiOrder Gamma} (P : WSPDS Gamma qo) :
    P.P -> List Gamma -> P.P -> List Gamma -> Prop where
  | refl (p : P.P) (w : List Gamma) : WSPDSConfigStep P p w p w
  | step {r : WSPDSRule P.P qo} (hm : Membership.mem P.rules r) {a : Gamma} {u : WordN Gamma r.pushLen}
      (tail : List Gamma) (hs : r.step a = some u) : WSPDSConfigStep P r.src (a :: tail) r.dst (u.1 ++ tail)
  | trans {p p'' p' : P.P} {w w'' w' : List Gamma} :
      WSPDSConfigStep P p w p'' w'' -> WSPDSConfigStep P p'' w'' p' w' -> WSPDSConfigStep P p w p' w'

/-- Monotonicity of multi-step WSPDS computations wrt `WordLe qo.le` (`Section 7.3`). -/
theorem wspds_monotonic {Gamma : Type} {qo : QuasiOrder Gamma} (P : WSPDS Gamma qo)
    {p1 p2 : P.P} {w1 w2 w1' : List Gamma} (hc : WSPDSConfigStep P p1 w1 p2 w2) (hle : WordLe qo.le w1 w1') :
    Exists fun w2' : List Gamma => WSPDSConfigStep P p1 w1' p2 w2' /\ WordLe qo.le w2 w2' := by
  induction hc generalizing w1' with
  | refl p _ => exact .intro w1' (.intro (.refl p w1') hle)
  | step hm tail hs =>
    rename_i r a u
    cases hle with
    | cons hab htail =>
      rename_i b tail'
      match r.step_monotone a b u hab hs with
      | .intro v (.intro hv huv) =>
        exact .intro (v.1 ++ tail') (.intro (.step hm tail' hv) (wordLe_append huv htail))
  | trans _ _ ih1 ih2 =>
    match ih1 hle with
    | .intro _ (.intro hc1 hwm) =>
      match ih2 hwm with
      | .intro w2' (.intro hc2 hw2) => exact .intro w2' (.intro (.trans hc1 hc2) hw2)

/-- Upward-closed in source, downward-closed in target relation over fixed-length stack prefixes
(`Section 7.3`). -/
structure WSPDSRel {Gamma : Type} (qo : QuasiOrder Gamma) (m n : Nat) where
  -- Underlying relation between length-`m` and length-`n` stack prefixes.
  rel : WordN Gamma m -> WordN Gamma n -> Prop
  -- Upward closure in the first (source) word.
  upward_src : forall {x x' : WordN Gamma m} {y : WordN Gamma n}, WordLe qo.le x.1 x'.1 -> rel x y -> rel x' y
  -- Downward closure in the second (target) word.
  downward_dst : forall {x : WordN Gamma m} {y' y : WordN Gamma n}, WordLe qo.le y'.1 y.1 -> rel x y -> rel x y'

private theorem wspdsRel_ext {Gamma : Type} {qo : QuasiOrder Gamma} {m n : Nat} {R1 R2 : WSPDSRel qo m n}
    (h : forall x y, R1.rel x y <-> R2.rel x y) : R1 = R2 := by
  cases R1; cases R2; have heq : _ = _ := funext (fun x => funext (fun y => propext (h x y))); subst heq; rfl

/-- Weight structure `W_WSPDS` over singleton `Unit` for well-structured pushdown systems
(`Section 7.3`). -/
def wspdsWeightStruct {Gamma : Type} (qo : QuasiOrder Gamma) : WeightStructure Unit where
  D s := WSPDSRel qo s.1.length s.2.length
  add R1 R2 := .mk (fun x y => R1.rel x y \/ R2.rel x y)
    (fun h hx => hx.elim (fun h1 => .inl (R1.upward_src h h1)) (fun h2 => .inr (R2.upward_src h h2)))
    (fun h hx => hx.elim (fun h1 => .inl (R1.downward_dst h h1)) (fun h2 => .inr (R2.downward_dst h h2)))
  zero _ := .mk (fun _ _ => False) (fun _ h => h) (fun _ h => h)
  scMul {s1 _} hsc R1 R2 := .mk
    (fun x z => Exists fun y : WordN Gamma s1.2.length =>
      R1.rel x y /\ R2.rel (.mk y.1 (y.2.trans (congrArg List.length hsc))) z)
    (fun h (.intro y (.intro h1 h2)) => .intro y (.intro (R1.upward_src h h1) h2))
    (fun h (.intro y (.intro h1 h2)) => .intro y (.intro h1 (R2.downward_dst h h2)))
  one _ := .mk (fun x y => WordLe qo.le y.1 x.1)
    (fun hle h => wordLe_trans qo h hle) (fun hle h => wordLe_trans qo hle h)
  add_assoc _ _ _ := wspdsRel_ext (fun _ _ => or_assoc)
  zero_add _ := wspdsRel_ext (fun _ _ => iff_of_eq (false_or _))
  add_zero _ := wspdsRel_ext (fun _ _ => iff_of_eq (or_false _))
  add_comm _ _ := wspdsRel_ext (fun _ _ => or_comm)
  add_idem _ := wspdsRel_ext (fun _ _ => iff_of_eq (or_self _))
  scMul_assoc _ _ _ _ _ := wspdsRel_ext (fun _ _ => .intro
    (fun (.intro y2 (.intro (.intro y1 (.intro ha hb)) hc)) => .intro y1 (.intro ha (.intro y2 (.intro hb hc))))
    (fun (.intro y1 (.intro ha (.intro y2 (.intro hb hc)))) => .intro y2 (.intro (.intro y1 (.intro ha hb)) hc)))
  one_scMul a := wspdsRel_ext (fun x _ => .intro
    (fun (.intro _ (.intro hyx hyz)) => a.upward_src hyx hyz) (fun h => .intro x (.intro (wordLe_refl qo _) h)))
  scMul_one a := wspdsRel_ext (fun _ z => .intro
    (fun (.intro _ (.intro hxy hzy)) => a.downward_dst hzy hxy) (fun h => .intro z (.intro h (wordLe_refl qo _))))
  left_distrib _ _ _ _ := wspdsRel_ext (fun _ _ => .intro
    (fun (.intro y (.intro ha hbc)) =>
      hbc.elim (fun hb => .inl (.intro y (.intro ha hb))) (fun hc => .inr (.intro y (.intro ha hc))))
    (fun h => h.elim
      (fun (.intro y (.intro ha hb)) => .intro y (.intro ha (.inl hb)))
      (fun (.intro y (.intro ha hc)) => .intro y (.intro ha (.inr hc)))))
  right_distrib _ _ _ _ := wspdsRel_ext (fun _ _ => .intro
    (fun (.intro y (.intro hab hc)) =>
      hab.elim (fun ha => .inl (.intro y (.intro ha hc))) (fun hb => .inr (.intro y (.intro hb hc))))
    (fun h => h.elim
      (fun (.intro y (.intro ha hc)) => .intro y (.intro (.inl ha) hc))
      (fun (.intro y (.intro hb hc)) => .intro y (.intro (.inr hb) hc))))
  zero_scMul _ _ := wspdsRel_ext (fun _ _ => .intro (fun (.intro _ (.intro hf _)) => hf) False.elim)
  scMul_zero _ _ := wspdsRel_ext (fun _ _ => .intro (fun (.intro _ (.intro _ hf)) => hf) False.elim)
  ext {s1 _} hle R := .mk
    (fun x y => R.rel (wordNTake s1.1.length (properSig_le_len_fst hle) x)
        (wordNTake s1.2.length (properSig_le_len_snd hle) y) /\
      WordLe qo.le (y.1.drop s1.2.length) (x.1.drop s1.1.length))
    (fun hxx' h => let s := (wordLe_take_drop_iff s1.1.length (wordLe_len hxx')).mp hxx'
      .intro (R.upward_src (by rw [wordNTake_val, wordNTake_val]; exact s.1) h.1) (wordLe_trans qo h.2 s.2))
    (fun hy'y h => let s := (wordLe_take_drop_iff s1.2.length (wordLe_len hy'y)).mp hy'y
      .intro (R.downward_dst (by rw [wordNTake_val, wordNTake_val]; exact s.1) h.1) (wordLe_trans qo s.2 h.2))
  ext_refl _ := wspdsRel_ext (fun x y => by
    dsimp only
    rw [wordNTake_refl_eq _ x, wordNTake_refl_eq _ y]
    rw [List.drop_eq_nil_of_le (Nat.le_of_eq x.2), List.drop_eq_nil_of_le (Nat.le_of_eq y.2)]
    exact .intro (fun h => h.1) (fun h => .intro h .nil))
  ext_trans {s1 s2 s3} h12 h23 _ := wspdsRel_ext (fun x y => by
    dsimp only
    have h12a := properSig_le_len_fst h12; have h12b := properSig_le_len_snd h12
    have h23a := properSig_le_len_fst h23; have h23b := properSig_le_len_snd h23
    have hlen : ((y.1.take s2.2.length).drop s1.2.length).length =
        ((x.1.take s2.1.length).drop s1.1.length).length := by
      simp only [List.length_drop, List.length_take, x.2, y.2, Nat.min_eq_left h23a, Nat.min_eq_left h23b]
      exact (properSig_le_sub_eq h12).symm
    refine .intro (fun (.intro (.intro hr hm) ht) => by
      rw [wordNTake_take_eq h12a h23a, wordNTake_take_eq h12b h23b] at hr
      rw [<- list_take_drop_append_drop h12a x.1, <- list_take_drop_append_drop h12b y.1]
      exact .intro hr (wordLe_append hm ht))
      (fun (.intro hr hd) => by
        rw [<- wordNTake_take_eq h12a h23a x, <- wordNTake_take_eq h12b h23b y] at hr
        rw [<- list_take_drop_append_drop h12a x.1, <- list_take_drop_append_drop h12b y.1] at hd
        have hp := wordLe_append_left_inv hlen hd; exact .intro (.intro hr hp.1) hp.2))
  ext_zero _ := wspdsRel_ext (fun _ _ => .intro (fun h => h.1) False.elim)
  ext_add _ _ _ := wspdsRel_ext (fun _ _ => .intro
    (fun (.intro h hd) => h.elim (fun ha => .inl (.intro ha hd)) (fun hb => .inr (.intro hb hd)))
    (fun h => h.elim (fun (.intro ha hd) => .intro (.inl ha) hd) (fun (.intro hb hd) => .intro (.inr hb) hd)))
  ext_scMul {s1 s1' s2 s2'} h1 h2 hsc hsc' a b := wspdsRel_ext (fun x z => by
    dsimp only
    have h1b := properSig_le_len_snd h1; have h2a := properSig_le_len_fst h2
    have hm0 : s1.2.length = s2.1.length := congrArg List.length hsc
    have hm0' : s1'.2.length = s2'.1.length := congrArg List.length hsc'
    refine .intro (fun (.intro (.intro y1 (.intro ha hb)) hdrop) => ?_)
      (fun (.intro y (.intro (.intro ha hxy) (.intro hb hyz))) => ?_)
    . let y : WordN Gamma s1'.2.length := .mk (y1.1 ++ x.1.drop s1.1.length)
        (by rw [List.length_append, y1.2, wordN_drop_sub_len h1 x]; exact Nat.add_sub_of_le h1b)
      have hyt := wordNTake_eq_of_append y1.2 h1b y rfl
      have hyd := list_drop_append_of_len y1.2 (v := x.1.drop s1.1.length)
      have hy2t := wordNTake_eq_of_append (y1.2.trans hm0) h2a (.mk y.1 (y.2.trans hm0')) rfl
      refine .intro y (.intro (.intro (by rw [hyt]; exact ha) (by rw [hyd]; exact wordLe_refl qo _))
        (.intro (by rw [hy2t]; exact hb) ?_))
      change WordLe qo.le (z.1.drop s2.2.length) (y.1.drop s2.1.length); rw [<- hm0, hyd]; exact hdrop
    . refine .intro (.intro (wordNTake s1.2.length h1b y) (.intro ha ?_))
        (wordLe_trans qo (by rw [hm0]; exact hyz) hxy)
      have hy2t : Subtype.mk (wordNTake s1.2.length h1b y).1 ((wordNTake s1.2.length h1b y).2.trans hm0) =
          wordNTake s2.1.length h2a (.mk y.1 (y.2.trans hm0')) := wordN_ext (by simp only [wordNTake_val, hm0])
      rw [hy2t]; exact hb)
  ext_one {w _} _ := wspdsRel_ext (fun x y => (wordLe_take_drop_iff w.length (y.2.trans x.2.symm)).symm)

/-- Conversion-equipped indexed semiring induced by `wspdsWeightStruct qo` (`Section 7.3`). -/
def wspdsSemiring {Gamma : Type} (qo : QuasiOrder Gamma) : ConvIndexedSemiring (StackSig Unit) :=
  (wspdsWeightStruct qo).toConvIndexedSemiring

/-- `wspdsSemiring qo` is locally bounded whenever `qo` is a well-quasi-order (`Section 7.3`). -/
theorem wspdsSemiring_locallyBounded {Gamma : Type} (qo : QuasiOrder Gamma) (hqo : IsWQO qo) :
    LocallyBounded (wspdsSemiring qo).toIdempotentIndexedSemiring := by
  intro u; refine .intro (fun a0 => ?_)
  let R := fun b a : (wspdsSemiring qo).D (.proper [u] []) =>
    StrictILt (wspdsSemiring qo).toIdempotentIndexedSemiring (.proper [u] []) a b
  rcases Classical.em (Acc R a0) with h | hn
  . exact h
  . exfalso
    have hstep : forall p : { a // Not (Acc R a) }, Exists fun q : { b // Not (Acc R b) } => R q.1 p.1 := fun p => by
      match Classical.em (Exists fun b => R b p.1 /\ Not (Acc R b)) with
      | .inl (.intro b (.intro hr hnb)) => exact .intro (.mk b hnb) hr
      | .inr hnone =>
        exact False.elim (p.2 (.intro p.1 (fun y hy => Classical.byContradiction (fun hny =>
          hnone (.intro y (.intro hy hny))))))
    let f : Nat -> { a // Not (Acc R a) } := Nat.rec (.mk a0 hn) (fun _ p => Classical.choose (hstep p))
    have hf_ilt : forall k, R (f (k + 1)).1 (f k).1 := fun k => Classical.choose_spec (hstep (f k))
    have hf_sub : forall k (x : WordN Gamma [u].length), (f k).1.rel x (.mk [] rfl) ->
        (f (k + 1)).1.rel x (.mk [] rfl) := fun k x hx => by
      have hmem : ((f k).1.rel x (.mk [] rfl) \/ (f (k + 1)).1.rel x (.mk [] rfl)) =
          (f (k + 1)).1.rel x (.mk [] rfl) :=
        congrFun (congrFun (congrArg WSPDSRel.rel (hf_ilt k).1) x) (.mk [] rfl)
      rw [<- hmem]; exact .inl hx
    match lemma_7_3_wqo_ideal_acc (wqo_wordN qo hqo [u].length) (fun k x => (f k).1.rel x (.mk [] rfl))
        (fun k _ _ hx hxy => (f k).1.upward_src hxy hx) hf_sub with
    | .intro N hN =>
      exact (hf_ilt N).2 (wspdsRel_ext (fun x y => match y with
        | .mk [] _ => hN (N + 1) (Nat.le_succ N) x | .mk (_ :: _) hy => by cases hy)).symm

private def word1Head {alpha : Type} : WordN alpha 1 -> alpha | .mk [a] _ => a
private theorem word1Head_eq {alpha : Type} : forall x : WordN alpha 1, x.1 = [word1Head x] | .mk [_] _ => rfl

/-- Weight in `wspdsSemiring qo` induced by a single WSPDS rule `r` (`Section 7.3`). -/
def wspdsRuleWeight {Gamma : Type} (qo : QuasiOrder Gamma) {P : Type} (r : WSPDSRule P qo) :
    (wspdsSemiring qo).D (.proper [()] (List.replicate r.pushLen ())) :=
  .mk (fun x y => Exists fun u : WordN Gamma r.pushLen => r.step (word1Head x) = some u /\ WordLe qo.le y.1 u.1)
    (fun {x x' _} hle (.intro u (.intro ha hyu)) => by
      rw [word1Head_eq x, word1Head_eq x'] at hle; cases hle with | cons hab _ =>
      match r.step_monotone _ _ u hab ha with
      | .intro v (.intro hv huv) => exact .intro v (.intro hv (wordLe_trans qo hyu huv)))
    (fun hle (.intro u (.intro ha hyu)) => .intro u (.intro ha (wordLe_trans qo hle hyu)))

/-- Singleton-stack WPDS over `wspdsSemiring qo` simulating WSPDS `P` (`Section 7.3`). -/
def wspdsToWPDS {Gamma : Type} (qo : QuasiOrder Gamma) (P : WSPDS Gamma qo) :
    IndexedWPDS (wspdsSemiring qo).toIndexedSemiring where
  P := P.P
  rules := P.rules.map (fun r => WPDSRule.mk r.src () r.dst (List.replicate r.pushLen ()) (wspdsRuleWeight qo r))

private theorem mem_wspdsToWPDS_iff {Gamma : Type} {qo : QuasiOrder Gamma} {P : WSPDS Gamma qo}
    {r' : WPDSRule P.P (wspdsSemiring qo).toIndexedSemiring} :
    Membership.mem (wspdsToWPDS qo P).rules r' <-> Exists fun r : WSPDSRule P.P qo =>
      Membership.mem P.rules r /\
        r' = WPDSRule.mk r.src () r.dst (List.replicate r.pushLen ()) (wspdsRuleWeight qo r) :=
  .intro (fun h => match List.mem_map.mp h with | .intro r (.intro hr heq) => .intro r (.intro hr heq.symm))
    (fun (.intro r (.intro hr heq)) => List.mem_map.mpr (.intro r (.intro hr heq.symm)))

private theorem wspds_mul_left_eval {Gamma : Type} {qo : QuasiOrder Gamma} {u1 u1' u2 u2' d : List Unit}
    (hd : u1' = u2 ++ d) (a1 : (wspdsSemiring qo).D (.proper u1 u1')) (a2 : (wspdsSemiring qo).D (.proper u2 u2'))
    (x : WordN Gamma u1.length) (z : WordN Gamma (u2' ++ d).length) :
    (castD (wspdsSemiring qo).D (sigMul_proper_left hd) ((wspdsSemiring qo).mul a1 a2)).rel x z <->
      Exists fun y : WordN Gamma u1'.length => a1.rel x y /\
        a2.rel (wordNTake u2.length (by rw [hd, List.length_append]; exact Nat.le_add_right _ _) y)
               (wordNTake u2'.length (by rw [List.length_append]; exact Nat.le_add_right _ _) z) /\
        WordLe qo.le (z.1.drop u2'.length) (y.1.drop u2.length) := by
  have hle : sigLe (.proper u2 u2') (.proper u1' (u2' ++ d)) := by rw [hd]; exact sigLe_proper_append u2 u2' d
  exact iff_of_eq (congrFun (congrFun
    (congrArg WSPDSRel.rel (weightStruct_mul_left_cast (wspdsWeightStruct qo) hd hle a1 a2)) x) z)

private theorem wspds_mul_right_eval {Gamma : Type} {qo : QuasiOrder Gamma} {u1 u1' u2 u2' d : List Unit}
    (hd : u2 = u1' ++ d) (a1 : (wspdsSemiring qo).D (.proper u1 u1')) (a2 : (wspdsSemiring qo).D (.proper u2 u2'))
    (x : WordN Gamma (u1 ++ d).length) (z : WordN Gamma u2'.length) :
    (castD (wspdsSemiring qo).D (sigMul_proper_right hd) ((wspdsSemiring qo).mul a1 a2)).rel x z <->
      Exists fun y : WordN Gamma u2.length =>
        a1.rel (wordNTake u1.length (by rw [List.length_append]; exact Nat.le_add_right _ _) x)
               (wordNTake u1'.length (by rw [hd, List.length_append]; exact Nat.le_add_right _ _) y) /\
        WordLe qo.le (y.1.drop u1'.length) (x.1.drop u1.length) /\ a2.rel y z := by
  have hle : sigLe (.proper u1 u1') (.proper (u1 ++ d) u2) := by rw [hd]; exact sigLe_proper_append u1 u1' d
  have hiff := iff_of_eq (congrFun (congrFun
    (congrArg WSPDSRel.rel (weightStruct_mul_right_cast (wspdsWeightStruct qo) hd hle a1 a2)) x) z)
  dsimp only [wspdsWeightStruct, WeightStructure.toExt] at hiff
  exact hiff.trans (.intro (fun (.intro y (.intro (.intro h1 hdp) h2)) => .intro y (.intro h1 (.intro hdp h2)))
                           (fun (.intro y (.intro h1 (.intro hdp h2))) => .intro y (.intro (.intro h1 hdp) h2)))

private abbrev wsCast {Gamma : Type} {qo : QuasiOrder Gamma} {s : StackSig Unit} {u1 u2 : List Unit}
    (h : s = .proper u1 u2) (a : (wspdsSemiring qo).D s) : WSPDSRel qo u1.length u2.length :=
  castD (wspdsSemiring qo).D h a

private theorem wspds_castD_rel {Gamma : Type} {qo : QuasiOrder Gamma} {u1 u2 v1 v2 : List Unit}
    (h1 : u1 = v1) (h2 : u2 = v2) (a : (wspdsSemiring qo).D (.proper u1 u2))
    (x : WordN Gamma v1.length) (y : WordN Gamma v2.length) :
    ((castD (wspdsSemiring qo).D (by rw [h1, h2] : StackSig.proper u1 u2 = .proper v1 v2) a) :
        WSPDSRel qo v1.length v2.length).rel x y <->
      a.rel (.mk x.1 (x.2.trans (congrArg List.length h1.symm)))
        (.mk y.1 (y.2.trans (congrArg List.length h2.symm))) := by subst h1; subst h2; exact Iff.rfl

private theorem wspds_forward_aux {Gamma : Type} {qo : QuasiOrder Gamma} (P : WSPDS Gamma qo)
    {p1 p2 : P.P} {w1 w2 : List Gamma} (hc : WSPDSConfigStep P p1 w1 p2 w2) :
    Exists fun u1 : List Gamma => Exists fun u2 : List Gamma => Exists fun suf : List Gamma =>
      Exists fun a : (wspdsSemiring qo).D (.proper (repU u1) (repU u2)) =>
        WPDSStep (wspdsToWPDS qo P) p1 (.proper (repU u1) (repU u2)) a p2 /\
        a.rel (mkW u1) (mkW u2) /\ w1 = u1 ++ suf /\ w2 = u2 ++ suf := by
  induction hc with
  | refl p w =>
    exact .intro [] (.intro [] (.intro w (.intro (wspdsSemiring qo).one
      (.intro (@WPDSStep.one _ _ _ (wspdsToWPDS qo P) p) (.intro WordLe.nil (.intro rfl rfl))))))
  | step hm tail hs =>
    rename_i r a u
    have hmem : Membership.mem (wspdsToWPDS qo P).rules
        (WPDSRule.mk r.src () r.dst (List.replicate r.pushLen ()) (wspdsRuleWeight qo r)) :=
      mem_wspdsToWPDS_iff.mpr (.intro r (.intro hm rfl))
    have hrep : List.replicate r.pushLen () = repU u.1 := congrArg (fun k => List.replicate k ()) u.2.symm
    have hsig : StackSig.proper [()] (List.replicate r.pushLen ()) = .proper [()] (repU u.1) :=
      congrArg (StackSig.proper [()]) hrep
    refine .intro [a] (.intro u.1 (.intro tail (.intro (castD (wspdsSemiring qo).D hsig (wspdsRuleWeight qo r))
      (.intro (wpdsStep_castD hsig (.rule hmem)) (.intro ?_ (.intro rfl rfl))))))
    exact (wspds_castD_rel rfl hrep (wspdsRuleWeight qo r) (mkW [a]) (mkW u.1)).mpr
      (.intro u (.intro hs (wordLe_refl qo u.1)))
  | trans _ _ ih1 ih2 =>
    match ih1, ih2 with
    | .intro u1 (.intro u1' (.intro s1 (.intro a1 (.intro hs1 (.intro ha1 (.intro hw1 hm1)))))),
      .intro u2 (.intro u2' (.intro s2 (.intro a2 (.intro hs2 (.intro ha2 (.intro hm2 hw2)))))) =>
      match list_prefix_dichotomy (hm1.symm.trans hm2) with
      | .inl (.intro d (.intro hu2 hs1d)) =>
        have hdu : repU u2 = repU u1' ++ repU d := by rw [hu2, repU_append]
        have hmul' : sigMul (.proper (repU u1) (repU u1')) (.proper (repU u2) (repU u2')) =
            .proper (repU (u1 ++ d)) (repU u2') := by rw [sigMul_proper_right hdu, repU_append]
        refine .intro (u1 ++ d) (.intro u2' (.intro s2 (.intro _
          (.intro (wpdsStep_castD hmul' (.trans hs1 hs2 (sigMul_proper_ne_top hmul')))
          (.intro ?_ (.intro (by rw [hw1, hs1d, List.append_assoc]) hw2))))))
        let z1 : WordN Gamma (repU u1 ++ repU d).length :=
          .mk (u1 ++ d) (by simp only [repU, List.length_append, List.length_replicate])
        rw [castD_repU_right (wspdsSemiring qo).D hdu rfl hmul', wspds_castD_rel (repU_append u1 d) rfl]
        refine (wspds_mul_right_eval hdu a1 a2 z1 (mkW u2')).mpr (.intro (mkW u2) (.intro ?_ (.intro ?_ ha2)))
        . rw [wordNTake_eq_of_append (mkW u1).2 _ z1 rfl, wordNTake_eq_of_append (mkW u1').2 _ (mkW u2) hu2]
          exact ha1
        . change WordLe qo.le (List.drop _ u2) (List.drop _ (u1 ++ d))
          rw [hu2, list_drop_append_of_len (List.length_replicate ..).symm,
            list_drop_append_of_len (List.length_replicate ..).symm]; exact wordLe_refl qo d
      | .inr (.intro d (.intro hu1' hs2d)) =>
        have hdu : repU u1' = repU u2 ++ repU d := by rw [hu1', repU_append]
        have hmul' : sigMul (.proper (repU u1) (repU u1')) (.proper (repU u2) (repU u2')) =
            .proper (repU u1) (repU (u2' ++ d)) := by rw [sigMul_proper_left hdu, repU_append]
        refine .intro u1 (.intro (u2' ++ d) (.intro s1 (.intro _
          (.intro (wpdsStep_castD hmul' (.trans hs1 hs2 (sigMul_proper_ne_top hmul')))
          (.intro ?_ (.intro hw1 (by rw [hw2, hs2d, List.append_assoc])))))))
        let z2 : WordN Gamma (repU u2' ++ repU d).length :=
          .mk (u2' ++ d) (by simp only [repU, List.length_append, List.length_replicate])
        rw [castD_repU_left (wspdsSemiring qo).D hdu rfl hmul', wspds_castD_rel rfl (repU_append u2' d)]
        refine (wspds_mul_left_eval hdu a1 a2 (mkW u1) z2).mpr (.intro (mkW u1') (.intro ha1 (.intro ?_ ?_)))
        . rw [wordNTake_eq_of_append (mkW u2).2 _ (mkW u1') hu1', wordNTake_eq_of_append (mkW u2').2 _ z2 rfl]
          exact ha2
        . change WordLe qo.le (List.drop _ (u2' ++ d)) (List.drop _ u1')
          rw [hu1', list_drop_append_of_len (List.length_replicate ..).symm,
            list_drop_append_of_len (List.length_replicate ..).symm]; exact wordLe_refl qo d

/-- **Proposition 7.4 (Forward Direction, Appendix B):** If `<p1, w1> =>_P <p2, w2'>` covers `w2`
(`w2 <= w2'`), then `wspdsToWPDS qo P` has a configuration step `(p1, #^|w1|) --a--> (p2, #^|w2|)`
with `a.rel w1 w2`. -/
theorem prop_7_4_forward {Gamma : Type} {qo : QuasiOrder Gamma} (P : WSPDS Gamma qo)
    {p1 p2 : P.P} {w1 w2 w2' : List Gamma} (hc : WSPDSConfigStep P p1 w1 p2 w2') (hle : WordLe qo.le w2 w2') :
    Exists fun a : (wspdsSemiring qo).D (.proper (List.replicate w1.length ()) (List.replicate w2.length ())) =>
      WPDSConfigStep (wspdsToWPDS qo P) p1 (List.replicate w1.length ()) p2 (List.replicate w2.length ()) a /\
      a.rel (.mk w1 (List.length_replicate ..).symm) (.mk w2 (List.length_replicate ..).symm) := by
  match wspds_forward_aux P hc with
  | .intro u1 (.intro u2 (.intro suf (.intro a' (.intro hs (.intro ha' (.intro hw1 hw2')))))) =>
    have hlen2 : w2.length = (u2 ++ suf).length := (wordLe_len hle).trans (congrArg List.length hw2')
    have hsle : sigLe (.proper (repU u1) (repU u2)) (.proper (repU w1) (repU w2)) := by
      dsimp only [repU]
      rw [hw1, List.length_append, hlen2, List.length_append, <- replicate_unit_add, <- replicate_unit_add]
      exact sigLe_proper_append _ _ (repU suf)
    have hsp := (wordLe_take_drop_iff u2.length hlen2).mp (by rw [<- hw2']; exact hle)
    refine .intro ((wspdsSemiring qo).ext hsle a') (.intro (prop_5_4_backward hs hsle) (.intro ?_ ?_))
    . rw [wordNTake_eq_of_append (mkW u1).2 (sigLe_proper_len_fst hsle) _ hw1]
      exact a'.downward_dst
        (by simpa [wordNTake_val, repU, List.length_replicate, hw2', list_take_append_self] using hsp.1) ha'
    . simp only [repU, List.length_replicate]; rw [hw1, list_drop_append_self]
      simpa [hw2', list_drop_append_self] using hsp.2

private theorem wspdsConfigStep_append {Gamma : Type} {qo : QuasiOrder Gamma} (P : WSPDS Gamma qo)
    {p1 p2 : P.P} {w1 w2 : List Gamma} (d : List Gamma) (hc : WSPDSConfigStep P p1 w1 p2 w2) :
    WSPDSConfigStep P p1 (w1 ++ d) p2 (w2 ++ d) := by
  induction hc with
  | refl p w => exact .refl p (w ++ d)
  | step hm _ hs => rw [List.cons_append, List.append_assoc]; exact .step hm (_ ++ d) hs
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem wspds_backward_step_aux {Gamma : Type} {qo : QuasiOrder Gamma} (P : WSPDS Gamma qo)
    {p1 p2 : P.P} {s : StackSig Unit} {a : (wspdsSemiring qo).D s} (hs : WPDSStep (wspdsToWPDS qo P) p1 s a p2) :
    forall (u1 u2 : List Unit) (heq : s = .proper u1 u2) (w1 : WordN Gamma u1.length) (w2 : WordN Gamma u2.length),
      (wsCast heq a).rel w1 w2 ->
      Exists fun w2' : WordN Gamma u2.length => WSPDSConfigStep P p1 w1.1 p2 w2'.1 /\ WordLe qo.le w2.1 w2'.1 :=
  @WPDSStep.rec _ _ _ (wspdsToWPDS qo P)
    (fun p1 s a p2 _ => forall u1 u2 (heq : s = .proper u1 u2)
      (w1 : WordN Gamma u1.length) (w2 : WordN Gamma u2.length),
      (wsCast heq a).rel w1 w2 ->
      Exists fun w2' : WordN Gamma u2.length => WSPDSConfigStep P p1 w1.1 p2 w2'.1 /\ WordLe qo.le w2.1 w2'.1)
    (fun q _ _ heq w1 w2 h => by
      injection heq with h1 h2; subst h1; subst h2; dsimp only [wsCast] at h; rw [castD_rfl] at h
      exact .intro (.mk w1.1 w1.2) (.intro (.refl q w1.1) h))
    (fun {r'} hm' _ _ heq w1 w2 h => by
      match mem_wspdsToWPDS_iff.mp hm' with
      | .intro r (.intro hr hreq) =>
        subst hreq; injection heq with h1 h2; subst h1; subst h2; dsimp only [wsCast] at h; rw [castD_rfl] at h
        match h with
        | .intro u (.intro hstep hle) =>
          have hs_cfg : WSPDSConfigStep P r.src [word1Head w1] r.dst u.1 := by
            have h0 := WSPDSConfigStep.step hr [] hstep; rw [List.append_nil] at h0; exact h0
          rw [word1Head_eq w1]; exact .intro (.mk u.1 (u.2.trans (List.length_replicate ..).symm)) (.intro hs_cfg hle))
    (fun {p1 pm p2 s1 s2 a1 a2} _ _ hne ih1 ih2 _ _ heq w1 w2 ha => by
      have hcmp := (sigMul_ne_top_iff s1 s2).mp hne
      cases s1 with | top => cases hcmp | proper v1 v1' =>
      cases s2 with | top => cases hcmp | proper v2 v2' =>
      match hcmp with
      | .inl (.intro d hd) =>
        have heq' := (sigMul_proper_left hd).symm.trans heq; injection heq' with hv1 hv2d; subst hv1; subst hv2d
        dsimp only [wsCast] at ha; rw [castD_irrel (wspdsSemiring qo).D heq (sigMul_proper_left hd)] at ha
        match (wspds_mul_left_eval hd a1 a2 w1 w2).mp ha with
        | .intro y (.intro hy1 (.intro hy2 hdrop)) =>
          match ih1 v1 v1' rfl w1 y hy1, ih2 v2 v2' rfl _ _ hy2 with
          | .intro u1' (.intro hc1 hle1), .intro u2' (.intro hc2 hle2) =>
            have hy_sp : WordLe qo.le (y.1.take v2.length ++ w2.1.drop v2'.length) u1'.1 := by
              have h1 := wordLe_append (wordLe_refl qo (y.1.take v2.length)) hdrop
              rw [List.take_append_drop] at h1; exact wordLe_trans qo h1 hle1
            match wspds_monotonic P (wspdsConfigStep_append P (w2.1.drop v2'.length) hc2) hy_sp with
            | .intro w2' (.intro hc2' hw2') =>
              have hle_w2 : WordLe qo.le w2.1 w2' := by
                have h2 := wordLe_append hle2 (wordLe_refl qo (w2.1.drop v2'.length))
                rw [wordNTake_val, List.take_append_drop] at h2; exact wordLe_trans qo h2 hw2'
              exact .intro (.mk w2' ((wordLe_len hle_w2).symm.trans w2.2)) (.intro (.trans hc1 hc2') hle_w2)
      | .inr (.intro d hd) =>
        have heq' := (sigMul_proper_right hd).symm.trans heq; injection heq' with hv1d hv2'; subst hv1d; subst hv2'
        dsimp only [wsCast] at ha; rw [castD_irrel (wspdsSemiring qo).D heq (sigMul_proper_right hd)] at ha
        match (wspds_mul_right_eval hd a1 a2 w1 w2).mp ha with
        | .intro y (.intro hy1 (.intro hdrop hy2)) =>
          match ih1 v1 v1' rfl _ _ hy1, ih2 v2 v2' rfl y w2 hy2 with
          | .intro u1' (.intro hc1 hle1), .intro u2' (.intro hc2 hle2) =>
            have hc1_app := wspdsConfigStep_append P (w1.1.drop v1.length) hc1
            rw [wordNTake_val, List.take_append_drop] at hc1_app
            have hy_sp : WordLe qo.le y.1 (u1'.1 ++ w1.1.drop v1.length) := by
              have h1 := wordLe_append hle1 hdrop; rw [wordNTake_val, List.take_append_drop] at h1; exact h1
            match wspds_monotonic P hc2 hy_sp with
            | .intro w2' (.intro hc2' hw2') =>
              have hle_w2 := wordLe_trans qo hle2 hw2'
              exact .intro (.mk w2' ((wordLe_len hle_w2).symm.trans w2.2)) (.intro (.trans hc1_app hc2') hle_w2))
    _ _ _ _ hs

/-- **Proposition 7.4 (Backward Direction, Appendix B):** Every configuration step
`(p1, #^|w1|) --a--> (p2, #^|w2|)` of `wspdsToWPDS qo P` with `a.rel w1 w2` yields a WSPDS
computation `<p1, w1> =>_P <p2, w2'>` covering `w2` (`w2 <= w2'`). -/
theorem prop_7_4_backward {Gamma : Type} {qo : QuasiOrder Gamma} (P : WSPDS Gamma qo) {p1 p2 : P.P} {w1 w2 : List Gamma}
    {a : (wspdsSemiring qo).D (.proper (List.replicate w1.length ()) (List.replicate w2.length ()))}
    (hc : WPDSConfigStep (wspdsToWPDS qo P) p1 (List.replicate w1.length ()) p2 (List.replicate w2.length ()) a)
    (ha : a.rel (.mk w1 (List.length_replicate (n := w1.length) (a := ())).symm)
      (.mk w2 (List.length_replicate (n := w2.length) (a := ())).symm)) :
    Exists fun w2' : List Gamma => WSPDSConfigStep P p1 w1 p2 w2' /\ WordLe qo.le w2 w2' := by
  match prop_5_4_forward hc with
  | .intro s (.intro hle (.intro a' (.intro hs heq))) =>
    cases s with | top => exact False.elim hle | proper k1 k2 =>
    rw [heq] at ha
    match wspds_backward_step_aux P hs k1 k2 rfl (wordNTake k1.length (sigLe_proper_len_fst hle) (mkW w1))
        (wordNTake k2.length (sigLe_proper_len_snd hle) (mkW w2))
        (by dsimp only [wsCast]; rw [castD_rfl]; exact ha.1) with
    | .intro u2' (.intro hc_sub hle_sub) =>
      have hc_app := wspdsConfigStep_append P (w1.drop k1.length) hc_sub
      rw [wordNTake_val] at hc_app
      change WSPDSConfigStep P p1 (w1.take k1.length ++ w1.drop k1.length) p2 (u2'.1 ++ w1.drop k1.length) at hc_app
      rw [List.take_append_drop] at hc_app
      have hle_w2 : WordLe qo.le w2 (u2'.1 ++ w1.drop k1.length) := by
        have h := wordLe_append hle_sub ha.2; rw [wordNTake_val, List.take_append_drop] at h; exact h
      exact .intro _ (.intro hc_app hle_w2)

private theorem take_succ_drop {alpha : Type} :
    forall (xs : List alpha) (i : Fin xs.length), (xs.take (i.1 + 1)).drop i.1 = [listGet xs i]
  | _ :: _, .mk 0 _ => rfl
  | _ :: xs, .mk (k + 1) hk => by
    simp only [List.take_succ_cons, List.drop_succ_cons]; exact take_succ_drop xs (.mk k (Nat.lt_of_succ_lt_succ hk))

private theorem drop_take_split {alpha : Type} : forall (a b c : Nat), a <= b -> b <= c -> forall xs : List alpha,
    (xs.take c).drop a = (xs.take b).drop a ++ (xs.take c).drop b
  | 0, b, c, _, hbc, xs => by
    simp only [List.drop_zero, <- list_take_take_of_le hbc xs]; exact (List.take_append_drop b (xs.take c)).symm
  | _ + 1, 0, _, hab, _, _ => False.elim (Nat.not_succ_le_zero _ hab)
  | _ + 1, _ + 1, 0, _, hbc, _ => False.elim (Nat.not_succ_le_zero _ hbc)
  | _ + 1, _ + 1, _ + 1, _, _, [] => rfl
  | a + 1, b + 1, c + 1, hab, hbc, _ :: xs => by
    simp only [List.take_succ_cons, List.drop_succ_cons]
    exact drop_take_split a b c (Nat.le_of_succ_le_succ hab) (Nat.le_of_succ_le_succ hbc) xs

private def wspdsCoverEdge {Gamma : Type} (qo : QuasiOrder Gamma) (w_tgt : List Gamma)
    (q1 q2 : Fin (w_tgt.length + 1)) : (restrictToWords (wspdsSemiring qo).toIdempotentIndexedSemiring).D [()] :=
  match Nat.decEq (q1.1 + 1) q2.1 with
  | isTrue h =>
    let hk : q1.1 < w_tgt.length := by have hle := Nat.le_of_lt_succ q2.2; rw [<- h] at hle; exact hle
    .mk (fun x _ => qo.le (listGet w_tgt (.mk q1.1 hk)) (word1Head x))
      (fun hle ha => by
        rw [word1Head_eq _, word1Head_eq _] at hle; cases hle with | cons hhd _ => exact qo.trans _ _ _ ha hhd)
      (fun _ ha => ha)
  | isFalse _ => (wspdsSemiring qo).zero (.proper [()] [])

/-- Target weighted automaton over `Fin (w_tgt.length + 1)` recognizing `#^|w_tgt|` weighted by
upward closure `>= w_tgt` (`Section 7.3`). -/
def wspdsCoverTargetAut {Gamma : Type} (qo : QuasiOrder Gamma) (w_tgt : List Gamma) :
    IndexedWAut (restrictToWords (wspdsSemiring qo).toIdempotentIndexedSemiring) (Fin (w_tgt.length + 1)) where
  edge q1 _ q2 := wspdsCoverEdge qo w_tgt q1 q2

private theorem wspdsCoverTargetAut_no_in_q0 {Gamma : Type} (qo : QuasiOrder Gamma) (w_tgt : List Gamma)
    (q : Fin (w_tgt.length + 1)) (u : Unit) :
    (wspdsCoverTargetAut qo w_tgt).edge q u (.mk 0 (Nat.zero_lt_succ w_tgt.length)) =
      (wspdsSemiring qo).zero (.proper [u] []) := by
  cases u; dsimp only [wspdsCoverTargetAut, wspdsCoverEdge]
  cases Nat.decEq (q.1 + 1) 0 with | isTrue h => exact False.elim (Nat.succ_ne_zero q.1 h) | isFalse _ => rfl

private theorem autTrans_coverTarget_sound {Gamma : Type} (qo : QuasiOrder Gamma) (w_tgt : List Gamma)
    {q1 q2 : Fin (w_tgt.length + 1)} {w : List Unit} {a : (wspdsSemiring qo).D (.proper w [])}
    (ht : AutTrans (wspdsCoverTargetAut qo w_tgt) q1 w q2 a) :
    forall x : WordN Gamma w.length,
      a.rel x (.mk [] rfl) -> q1.1 + w.length = q2.1 /\ WordLe qo.le ((w_tgt.take q2.1).drop q1.1) x.1 :=
  @AutTrans.rec _ _ _ (wspdsCoverTargetAut qo w_tgt)
    (fun q1 w q2 a _ => forall x : WordN Gamma w.length,
      a.rel x (.mk [] rfl) -> q1.1 + w.length = q2.1 /\ WordLe qo.le ((w_tgt.take q2.1).drop q1.1) x.1)
    (fun _ x _ => by
      rw [list_len_zero_eq_nil x.2, List.drop_eq_nil_of_le (by rw [List.length_take]; exact Nat.min_le_left _ _)]
      exact .intro rfl .nil)
    (fun q1 q2 u x ha => by
      cases u; dsimp only [wspdsCoverTargetAut, wspdsCoverEdge] at ha
      cases heq : Nat.decEq (q1.1 + 1) q2.1 with
      | isFalse _ => rw [heq] at ha; exact False.elim ha
      | isTrue h =>
        rw [heq] at ha
        have hk : q1.1 < w_tgt.length := by have hle := Nat.le_of_lt_succ q2.2; rw [<- h] at hle; exact hle
        have heq_sub : (w_tgt.take q2.1).drop q1.1 = [listGet w_tgt (.mk q1.1 hk)] := by
          rw [<- h]; exact take_succ_drop w_tgt (.mk q1.1 hk)
        rw [heq_sub, word1Head_eq x]; exact .intro h (.cons ha .nil))
    (fun {q1 qm q2 w1 w2 a1 a2} _ _ ih1 ih2 x ha => by
      match (wspds_mul_right_eval (d := w2) rfl a1 a2 x (.mk [] rfl)).mp ha with
      | .intro ym (.intro ha1 (.intro hdrop ha2)) =>
        match ih1 _ ha1, ih2 ym ha2 with
        | .intro hlen1 hle1, .intro hlen2 hle2 =>
          refine .intro (by rw [List.length_append, <- Nat.add_assoc, hlen1, hlen2]) ?_
          rw [drop_take_split q1.1 qm.1 q2.1
            (by rw [<- hlen1]; exact Nat.le_add_right _ _) (by rw [<- hlen2]; exact Nat.le_add_right _ _) w_tgt]
          have h12 := wordLe_append hle1 (wordLe_trans qo hle2 hdrop)
          rw [wordNTake_val, List.take_append_drop] at h12; exact h12)
    q1 w q2 a ht

private theorem prop_7_4_backward_len {Gamma : Type} {qo : QuasiOrder Gamma} (P : WSPDS Gamma qo)
    {p1 p2 : P.P} {w1 w2 : List Gamma} (m : Nat) (hm : w2.length = m)
    {a : (wspdsSemiring qo).D (.proper (List.replicate w1.length ()) (List.replicate m ()))}
    (hc : WPDSConfigStep (wspdsToWPDS qo P) p1 (List.replicate w1.length ()) p2 (List.replicate m ()) a)
    (ha : a.rel (.mk w1 (List.length_replicate ..).symm) (.mk w2 (by rw [List.length_replicate, hm]))) :
    Exists fun w2' : List Gamma => WSPDSConfigStep P p1 w1 p2 w2' /\ WordLe qo.le w2 w2' := by
  subst hm; exact prop_7_4_backward P hc ha

private theorem autTrans_cast {Gamma : Type} {S : IdempotentIndexedSemiring (List Gamma)} {Q : Type}
    {A : IndexedWAut S Q} {q1 q2 : Q} {w1 w2 : List Gamma} (h : w1 = w2) {a : S.D w1}
    (ht : AutTrans A q1 w1 q2 a) : AutTrans A q1 w2 q2 (castD S.D h a) := by subst h; exact ht

private theorem wspds_restrict_castD_rel {Gamma : Type} {qo : QuasiOrder Gamma} {u v : List Unit} (h : u = v)
    (a : (restrictToWords (wspdsSemiring qo).toIdempotentIndexedSemiring).D u)
    (x : WordN Gamma v.length) (y : WordN Gamma ([] : List Unit).length) :
    WSPDSRel.rel (castD (restrictToWords (wspdsSemiring qo).toIdempotentIndexedSemiring).D h a) x y <->
      a.rel (.mk x.1 (x.2.trans (congrArg List.length h.symm))) y := by subst h; exact Iff.rfl

private theorem autTrans_coverTarget_complete {Gamma : Type} (qo : QuasiOrder Gamma) (w_tgt : List Gamma) :
    forall (k : Nat) (hk : k <= w_tgt.length),
      Exists fun a : (wspdsSemiring qo).D (.proper (List.replicate k ()) []) =>
        AutTrans (wspdsCoverTargetAut qo w_tgt) (.mk 0 (Nat.zero_lt_succ w_tgt.length))
          (List.replicate k ()) (.mk k (Nat.lt_succ_of_le hk)) a /\
        forall x : WordN Gamma (List.replicate k ()).length, WordLe qo.le (w_tgt.take k) x.1 -> a.rel x (.mk [] rfl)
  | 0, _ => .intro (wspdsSemiring qo).one (.intro (.nil _) (fun x _ => by
      change WordLe qo.le [] x.1; rw [list_len_zero_eq_nil x.2]; exact .nil))
  | k + 1, hk => by
    have hk0 : k <= w_tgt.length := Nat.le_of_succ_le hk
    match autTrans_coverTarget_complete qo w_tgt k hk0 with
    | .intro a1 (.intro ht1 ha1) =>
      let qk : Fin (w_tgt.length + 1) := .mk k (Nat.lt_succ_of_le hk0)
      let qk1 : Fin (w_tgt.length + 1) := .mk (k + 1) (Nat.lt_succ_of_le hk)
      have hrep : List.replicate k () ++ [()] = List.replicate (k + 1) () :=
        unit_word_eq_of_len_eq (by simp [List.length_replicate])
      let S := restrictToWords (wspdsSemiring qo).toIdempotentIndexedSemiring
      let a_raw : S.D (List.replicate k () ++ [()]) := S.mul a1 ((wspdsCoverTargetAut qo w_tgt).edge qk () qk1)
      refine .intro (castD S.D hrep a_raw)
        (.intro (autTrans_cast hrep (.concat ht1 (.single qk qk1 ()))) (fun x hle => ?_))
      have hx_len : x.1.length = k + 1 := x.2.trans (List.length_replicate ..)
      have hk_len : (w_tgt.take (k + 1)).length = k + 1 := by rw [List.length_take]; exact Nat.min_eq_left hk
      let x' : WordN Gamma (List.replicate k () ++ [()]).length := .mk x.1 (x.2.trans (congrArg List.length hrep.symm))
      refine (wspds_restrict_castD_rel hrep a_raw x (.mk [] rfl)).mpr
        ((wspds_mul_right_eval (d := [()]) rfl a1 _ x' (.mk [] rfl)).mpr ?_)
      have hdrop_len : (x.1.drop (List.replicate k ()).length).length = [()].length := by
        rw [List.length_drop, hx_len, List.length_replicate, Nat.add_sub_cancel_left]; rfl
      have hsp := (wordLe_take_drop_iff k (hk_len.trans hx_len.symm)).mp hle
      refine .intro (.mk (x.1.drop (List.replicate k ()).length) hdrop_len)
        (.intro (ha1 _ ?_) (.intro (wordLe_refl qo _) ?_))
      . rw [wordNTake_val, list_take_take_of_le (Nat.le_succ k)] at *; simpa [List.length_replicate] using hsp.1
      . dsimp only [wspdsCoverTargetAut, wspdsCoverEdge]
        cases heq : Nat.decEq (qk.1 + 1) qk1.1 with
        | isFalse hbad => exact False.elim (hbad rfl)
        | isTrue _ =>
          dsimp only; have hdrop_le := hsp.2; rw [take_succ_drop w_tgt (.mk k (Nat.lt_of_succ_le hk))] at hdrop_le
          have hword_eq : [word1Head (.mk (x.1.drop (List.replicate k ()).length) hdrop_len)] = x.1.drop k := by
            rw [<- word1Head_eq]; simp only [List.length_replicate]
          rw [<- hword_eq] at hdrop_le; cases hdrop_le with | cons hhd _ => exact hhd

/-- **Section 7.3 Coverability via Saturation (`Theorem 5.3` + `Prop 7.4`):**
Target configuration `(p', w_tgt)` is coverable from `(p, w_init)` in WSPDS `P` iff the
saturated combined automaton `A_comb` evaluates to `true` at `(Sum.inl p, #^|w_init|, combState p' q0 qf)`
on `(w_init, [])`. -/
theorem sec_7_3_coverability_of_saturated {Gamma : Type} (qo : QuasiOrder Gamma) (P : WSPDS Gamma qo)
    (p p' : P.P) (w_init w_tgt : List Gamma)
    {A_comb : WAut (wspdsSemiring qo).toIdempotentIndexedSemiring (Sum P.P (Fin (w_tgt.length + 1)))}
    (hsub : EdgeSubWPDSSum (combinedWPDS (wspdsToWPDS qo P) p' (wspdsCoverTargetAut qo w_tgt)
      (.mk 0 (Nat.zero_lt_succ w_tgt.length))) A_comb)
    (hsat : Saturated (combinedWPDS (wspdsToWPDS qo P) p' (wspdsCoverTargetAut qo w_tgt)
      (.mk 0 (Nat.zero_lt_succ w_tgt.length))) A_comb) :
    (Exists fun w2' : List Gamma => WSPDSConfigStep P p w_init p' w2' /\ WordLe qo.le w_tgt w2') <->
      (evalAut A_comb (Sum.inl p) (List.replicate w_init.length ())
        (combState p' (.mk 0 (Nat.zero_lt_succ w_tgt.length)) (.mk w_tgt.length (Nat.lt_succ_self w_tgt.length)))).rel
        (.mk w_init (List.length_replicate (n := w_init.length) (a := ())).symm) (.mk [] rfl) := by
  let S := (wspdsSemiring qo).toIdempotentIndexedSemiring
  let q0 : Fin (w_tgt.length + 1) := .mk 0 (Nat.zero_lt_succ w_tgt.length)
  let qf : Fin (w_tgt.length + 1) := .mk w_tgt.length (Nat.lt_succ_self w_tgt.length)
  let isFinal : Fin (w_tgt.length + 1) -> Bool := fun q => decide (q.1 = w_tgt.length)
  let A := wspdsCoverTargetAut qo w_tgt
  let fsum : Fin (w_tgt.length + 1) -> S.D (.proper (repU w_init) []) := fun q =>
    if isFinal q = true then evalAut A_comb (Sum.inl p) (repU w_init) (combState p' q0 q)
    else S.zero (.proper (repU w_init) [])
  let sumVal : S.D (.proper (repU w_init) []) :=
    finSum S.toIndexedSemiring (.proper (repU w_init) []) FinAlpha.univ fsum
  have hlub : IsIndexedLUB S (.proper (repU w_init) [])
      (RegTargetTerm (wspdsToWPDS qo P) A q0 isFinal p (repU w_init) p') sumVal :=
    section_5_3_regular_reachability (wspdsToWPDS qo P) p' A q0 isFinal
      (wspdsCoverTargetAut_no_in_q0 qo w_tgt) hsub hsat p (repU w_init)
  have hsum_eq : sumVal = evalAut A_comb (Sum.inl p) (repU w_init) (combState p' q0 qf) := by
    have h1 := finSum_eq_single S (.proper (repU w_init) []) fsum FinAlpha.univ qf (FinAlpha.mem_univ qf)
      (fun q _ hne => by
        have hnf : isFinal q = false := decide_eq_false (fun h => hne (Fin.ext h))
        simp only [fsum, hnf]; rfl)
    have hqf : isFinal qf = true := decide_eq_true rfl
    simpa [sumVal, fsum, hqf] using h1
  refine .intro (fun (.intro w2' (.intro hcfg hle)) => ?_) (fun hev => ?_)
  . match prop_7_4_forward P hcfg hle, autTrans_coverTarget_complete qo w_tgt w_tgt.length (Nat.le_refl _) with
    | .intro b (.intro hb_cfg hb_rel), .intro a' (.intro ha_tr ha_rel) =>
      have ha_w := ha_rel (mkW w_tgt) (by rw [List.take_of_length_le (Nat.le_refl _)]; exact wordLe_refl qo w_tgt)
      let c : S.D (.proper (repU w_init) []) := castD S.D (sigMul_proper_left (List.append_nil _).symm) (S.mul b a')
      have hterm : RegTargetTerm (wspdsToWPDS qo P) A q0 isFinal p (repU w_init) p' c :=
        (regTargetTerm_iff_config (wspdsToWPDS qo P) A q0 isFinal p (repU w_init) p' c).mpr
          (.intro qf (.intro (repU w_tgt) (.intro b (.intro a'
            (.intro (decide_eq_true rfl) (.intro hb_cfg (.intro ha_tr rfl)))))))
      have hc_rel : c.rel (mkW w_init) (.mk [] rfl) := by
        refine (wspds_mul_left_eval (List.append_nil _).symm b a' (mkW w_init) (.mk [] rfl)).mpr
          (.intro (mkW w_tgt) (.intro hb_rel (.intro ?_ ?_)))
        . have htk1 : wordNTake (repU w_tgt).length (Nat.le_refl _) (mkW w_tgt) = mkW w_tgt :=
            wordNTake_refl_eq _ (mkW w_tgt)
          have htk2 : wordNTake (Gamma := Gamma) ([] : List Unit).length (Nat.le_refl _) (.mk [] rfl) =
              (Subtype.mk [] rfl : WordN Gamma ([] : List Unit).length) := wordNTake_refl_eq _ _
          rw [htk1, htk2]; exact ha_w
        . change WordLe qo.le ([].drop 0) (w_tgt.drop (repU w_tgt).length)
          rw [repU, List.length_replicate, List.drop_eq_nil_of_le (Nat.le_refl _)]; exact .nil
      have hmem : (c.rel (mkW w_init) (.mk [] rfl) \/ sumVal.rel (mkW w_init) (.mk [] rfl)) =
          sumVal.rel (mkW w_init) (.mk [] rfl) :=
        congrFun (congrFun (congrArg WSPDSRel.rel (hlub.1 c hterm)) (mkW w_init)) (.mk [] rfl)
      rw [<- hsum_eq, <- hmem]; exact .inl hc_rel
  . let upper : S.D (.proper (repU w_init) []) :=
      .mk (fun x _ => Exists fun c =>
          RegTargetTerm (wspdsToWPDS qo P) A q0 isFinal p (repU w_init) p' c /\ c.rel x (.mk [] rfl))
        (fun hle (.intro c (.intro ht hc)) => .intro c (.intro ht (c.upward_src hle hc))) (fun _ h => h)
    have hupper_le := hlub.2 upper (fun c hc => wspdsRel_ext (fun _ y => match y with
      | .mk [] _ => .intro (fun h => h.elim (fun hx => .intro c (.intro hc hx)) (fun hx => hx)) .inr
      | .mk (_ :: _) hy => by cases hy))
    have hin : upper.rel (mkW w_init) (.mk [] rfl) := by
      have hm := congrFun (congrFun (congrArg WSPDSRel.rel hupper_le) (mkW w_init)) (.mk [] rfl)
      change (_ \/ upper.rel (mkW w_init) _) = upper.rel (mkW w_init) _ at hm
      rw [<- hm]; exact .inl (by rw [hsum_eq]; exact hev)
    match hin with
    | .intro c (.intro hterm hc_rel) =>
      match (regTargetTerm_iff_config (wspdsToWPDS qo P) A q0 isFinal p (repU w_init) p' c).mp hterm with
      | .intro q (.intro w' (.intro b (.intro a' (.intro hq (.intro hb_cfg (.intro ha_tr hceq)))))) =>
        rw [hceq] at hc_rel
        match (wspds_mul_left_eval (List.append_nil _).symm b a' (mkW w_init) (.mk [] rfl)).mp hc_rel with
        | .intro u (.intro hu_b (.intro hu_a _)) =>
          rw [wordNTake_refl_eq _ u] at hu_a
          match autTrans_coverTarget_sound qo w_tgt ha_tr u hu_a with
          | .intro hlen hle_tgt =>
            have hq_eq : q.1 = w_tgt.length := of_decide_eq_true hq
            have hw'_eq : w' = repU w_tgt := unit_word_eq_of_len_eq (by
              change q0.1 + w'.length = q.1 at hlen; dsimp only [q0] at hlen; rw [Nat.zero_add] at hlen
              exact hlen.trans (hq_eq.trans (List.length_replicate ..).symm))
            subst hw'_eq
            have hw_tgt_eq : (w_tgt.take q.1).drop q0.1 = w_tgt := by
              dsimp only [q0]; rw [hq_eq, List.drop_zero, List.take_of_length_le (Nat.le_refl _)]
            rw [hw_tgt_eq] at hle_tgt
            match prop_7_4_backward_len P w_tgt.length (u.2.trans (List.length_replicate ..)) hb_cfg hu_b with
            | .intro w2' (.intro hcfg_out hle_out) =>
              exact .intro w2' (.intro hcfg_out (wordLe_trans qo hle_tgt hle_out))

/-- **Section 7.3 Decision Equivalence (`satRun`):** Coverability of `(p', w_tgt)` from `(p, w_init)`
in WSPDS `P` is decided by running `satRun` on the combined saturation WPDS. -/
theorem sec_7_3_coverability_iff {Gamma : Type} (qo : QuasiOrder Gamma) (hqo : IsWQO qo)
    (P : WSPDS Gamma qo) (p p' : P.P) (w_init w_tgt : List Gamma)
    (dec : (u : Unit) -> DecidableEq ((wspdsSemiring qo).D (.proper [u] []))) :
    (Exists fun w2' : List Gamma => WSPDSConfigStep P p w_init p' w2' /\ WordLe qo.le w_tgt w2') <->
      (evalAut (satRun (combinedWPDS (wspdsToWPDS qo P) p' (wspdsCoverTargetAut qo w_tgt)
        (.mk 0 (Nat.zero_lt_succ w_tgt.length))) dec (wspdsSemiring_locallyBounded qo hqo))
        (Sum.inl p) (List.replicate w_init.length ())
        (combState p' (.mk 0 (Nat.zero_lt_succ w_tgt.length)) (.mk w_tgt.length (Nat.lt_succ_self w_tgt.length)))).rel
        (.mk w_init (List.length_replicate (n := w_init.length) (a := ())).symm) (.mk [] rfl) :=
  let hspec := satRun_spec (combinedWPDS (wspdsToWPDS qo P) p' (wspdsCoverTargetAut qo w_tgt)
    (.mk 0 (Nat.zero_lt_succ w_tgt.length))) dec (wspdsSemiring_locallyBounded qo hqo)
  sec_7_3_coverability_of_saturated qo P p p' w_init w_tgt hspec.1 hspec.2


/-! ## Section 4: Pushdown Systems with Stack Manipulation (`Section 7.4`, `Def 7.5`, `Prop 7.6`) -/

/-- A finite closed set `T` of letter-to-letter transductions over `Gamma`, equipped with empty
`tZero`, identity `tOne`, union, relational composition `comp`, and single-pair left quotient
`leftQuot` (`Section 7.4`, `Definition 7.5`). -/
structure ClosedTransductionSet (Gamma : Type) where
  -- Carrier type of transductions.
  Carrier : Type
  -- Aligned symbol-pair relation semantics `(w1, w2) in tau`.
  eval : Carrier -> List (Prod Gamma Gamma) -> Prop
  -- Empty transduction `{}`.
  tZero : Carrier
  -- Identity letter-to-letter transduction `{(w, w) | w in Gamma^*}`.
  tOne : Carrier
  -- Union of two transductions.
  union : Carrier -> Carrier -> Carrier
  -- Relational composition `t1 ; t2`.
  comp : Carrier -> Carrier -> Carrier
  -- Single-pair left quotient `(a, b)^{-1} t`.
  leftQuot : Prod Gamma Gamma -> Carrier -> Carrier
  -- Finite upper bound on distinct carriers in `T`.
  bound : Nat
  -- Injective encoding witnessing finiteness `|T| <= bound`.
  enc : Carrier -> Fin bound
  -- Injectivity of `enc`.
  enc_inj : forall {t1 t2 : Carrier}, enc t1 = enc t2 -> t1 = t2
  -- Union semilattice laws.
  union_assoc : forall a b c : Carrier, union (union a b) c = union a (union b c)
  tZero_union : forall a : Carrier, union tZero a = a
  union_tZero : forall a : Carrier, union a tZero = a
  union_comm : forall a b : Carrier, union a b = union b a
  union_idem : forall a : Carrier, union a a = a
  -- Relational composition monoid and distributivity laws.
  comp_assoc : forall a b c : Carrier, comp (comp a b) c = comp a (comp b c)
  tOne_comp : forall a : Carrier, comp tOne a = a
  comp_tOne : forall a : Carrier, comp a tOne = a
  left_distrib : forall a b c : Carrier, comp a (union b c) = union (comp a b) (comp a c)
  right_distrib : forall a b c : Carrier, comp (union a b) c = union (comp a c) (comp b c)
  tZero_comp : forall a : Carrier, comp tZero a = tZero
  comp_tZero : forall a : Carrier, comp a tZero = tZero
  -- Left quotient algebraic laws.
  leftQuot_tZero : forall p : Prod Gamma Gamma, leftQuot p tZero = tZero
  leftQuot_union : forall (p : Prod Gamma Gamma) (a b : Carrier),
    leftQuot p (union a b) = union (leftQuot p a) (leftQuot p b)
  leftQuot_tOne_eq : forall a : Gamma, leftQuot (a, a) tOne = tOne
  leftQuot_tOne_ne : forall {a b : Gamma}, Not (a = b) -> leftQuot (a, b) tOne = tZero
  leftQuot_comp : forall [FinAlpha Gamma] (a b : Gamma) (t1 t2 : Carrier),
    leftQuot (a, b) (comp t1 t2) = (FinAlpha.univ : List Gamma).foldr
      (fun c acc => union (comp (leftQuot (a, c) t1) (leftQuot (c, b) t2)) acc) tZero
  -- Pair-relation semantic correspondence laws.
  eval_tZero : forall ps : List (Prod Gamma Gamma), Not (eval tZero ps)
  eval_tOne : forall ps : List (Prod Gamma Gamma), eval tOne ps <-> forall p, Membership.mem ps p -> p.1 = p.2
  eval_union : forall (t1 t2 : Carrier) (ps : List (Prod Gamma Gamma)),
    eval (union t1 t2) ps <-> eval t1 ps \/ eval t2 ps
  eval_comp : forall (t1 t2 : Carrier) (ps : List (Prod Gamma Gamma)),
    eval (comp t1 t2) ps <-> Exists fun ws : List Gamma => ws.length = ps.length /\
      eval t1 (List.zip (ps.map Prod.fst) ws) /\ eval t2 (List.zip ws (ps.map Prod.snd))
  eval_leftQuot : forall (p : Prod Gamma Gamma) (t : Carrier) (ps : List (Prod Gamma Gamma)),
    eval (leftQuot p t) ps <-> eval t (p :: ps)

private def finUnion {Gamma alpha : Type} (T : ClosedTransductionSet Gamma) :
    List alpha -> (alpha -> T.Carrier) -> T.Carrier
  | [], _ => T.tZero | x :: xs, f => T.union (f x) (finUnion T xs f)

private theorem finUnion_tZero_of_all {Gamma alpha : Type} (T : ClosedTransductionSet Gamma) (f : alpha -> T.Carrier) :
    forall xs : List alpha, (forall x, Membership.mem xs x -> f x = T.tZero) -> finUnion T xs f = T.tZero
  | [], _ => rfl
  | x :: xs, h => by
    dsimp only [finUnion]
    rw [h x (List.mem_cons_self ..),
      finUnion_tZero_of_all T f xs (fun y hy => h y (List.mem_cons_of_mem _ hy)), T.tZero_union]

private theorem finUnion_union {Gamma alpha : Type} (T : ClosedTransductionSet Gamma) (f g : alpha -> T.Carrier) :
    forall xs : List alpha, finUnion T xs (fun x => T.union (f x) (g x)) = T.union (finUnion T xs f) (finUnion T xs g)
  | [] => (T.tZero_union T.tZero).symm
  | x :: xs => by
    dsimp only [finUnion]; rw [finUnion_union T f g xs]
    rw [T.union_assoc, T.union_assoc]; congr 1
    rw [<- T.union_assoc (g x), T.union_comm (g x) (finUnion T xs f), T.union_assoc]

private theorem finUnion_comm {Gamma alpha beta : Type} (T : ClosedTransductionSet Gamma)
    (h : alpha -> beta -> T.Carrier) :
    forall (xs : List alpha) (ys : List beta),
      finUnion T xs (fun x => finUnion T ys (fun y => h x y)) = finUnion T ys (fun y => finUnion T xs (fun x => h x y))
  | [], ys => (finUnion_tZero_of_all T _ ys (fun _ _ => rfl)).symm
  | x :: xs, ys => by dsimp only [finUnion]; rw [finUnion_comm T h xs ys, finUnion_union]

private theorem finUnion_comp_left {Gamma alpha : Type} (T : ClosedTransductionSet Gamma)
    (a : T.Carrier) (f : alpha -> T.Carrier) :
    forall xs : List alpha, T.comp a (finUnion T xs f) = finUnion T xs (fun x => T.comp a (f x))
  | [] => T.comp_tZero a | x :: xs => by dsimp only [finUnion]; rw [T.left_distrib, finUnion_comp_left T a f xs]

private theorem finUnion_comp_right {Gamma alpha : Type} (T : ClosedTransductionSet Gamma)
    (f : alpha -> T.Carrier) (b : T.Carrier) :
    forall xs : List alpha, T.comp (finUnion T xs f) b = finUnion T xs (fun x => T.comp (f x) b)
  | [] => T.tZero_comp b | x :: xs => by dsimp only [finUnion]; rw [T.right_distrib, finUnion_comp_right T f b xs]

private theorem finUnion_leftQuot {Gamma alpha : Type} (T : ClosedTransductionSet Gamma)
    (p : Prod Gamma Gamma) (f : alpha -> T.Carrier) :
    forall xs : List alpha, T.leftQuot p (finUnion T xs f) = finUnion T xs (fun x => T.leftQuot p (f x))
  | [] => T.leftQuot_tZero p | x :: xs => by dsimp only [finUnion]; rw [T.leftQuot_union, finUnion_leftQuot T p f xs]

private theorem finUnion_eval {Gamma alpha : Type} (T : ClosedTransductionSet Gamma)
    (f : alpha -> T.Carrier) (ps : List (Prod Gamma Gamma)) :
    forall xs : List alpha, T.eval (finUnion T xs f) ps <-> Exists fun x => Membership.mem xs x /\ T.eval (f x) ps
  | [] => .intro (fun h => False.elim (T.eval_tZero ps h)) (fun (.intro _ (.intro hm _)) => nomatch hm)
  | x :: xs => by
    dsimp only [finUnion]; rw [T.eval_union, finUnion_eval T f ps xs]
    refine .intro (fun h => h.elim (fun h1 => .intro x (.intro (List.mem_cons_self ..) h1))
      (fun (.intro y (.intro hy hy2)) => .intro y (.intro (List.mem_cons_of_mem _ hy) hy2)))
      (fun (.intro y (.intro hy hy2)) => ?_)
    rcases List.mem_cons.mp hy with rfl | ht; exact .inl hy2; exact .inr (.intro y (.intro ht hy2))

private theorem finUnion_eq_single {Gamma alpha : Type} [DecidableEq alpha]
    (T : ClosedTransductionSet Gamma) (x0 : alpha) :
    forall (xs : List alpha), xs.Nodup -> Membership.mem xs x0 -> forall (f : alpha -> T.Carrier),
      (forall x : alpha, Not (x = x0) -> f x = T.tZero) -> finUnion T xs f = f x0
  | x :: xs, hnd, hmem, f, hzero => by
    dsimp only [finUnion]; have hcons := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hmem with rfl | htail
    . rw [finUnion_tZero_of_all T f xs (fun y hy => hzero y (fun heq => hcons.1 (by rw [<- heq]; exact hy))),
        T.union_tZero]
    . rw [hzero x (fun heq => hcons.1 (by rw [heq]; exact htail)),
        finUnion_eq_single T x0 xs hcons.2 htail f hzero, T.tZero_union]

private theorem finUnion_map {Gamma alpha beta : Type} (T : ClosedTransductionSet Gamma)
    (g : alpha -> beta) (f : beta -> T.Carrier) :
    forall xs : List alpha, finUnion T (xs.map g) f = finUnion T xs (fun x => f (g x))
  | [] => rfl | _ :: xs => by dsimp only [List.map, finUnion]; rw [finUnion_map T g f xs]

private theorem finUnion_listFlatMap {Gamma alpha beta : Type} (T : ClosedTransductionSet Gamma)
    (g : alpha -> List beta) (f : beta -> T.Carrier) :
    forall xs : List alpha, finUnion T (listFlatMap xs g) f = finUnion T xs (fun x => finUnion T (g x) f)
  | [] => rfl
  | x :: xs => by
    dsimp only [listFlatMap, finUnion]
    induction (g x) with
    | nil => dsimp only [List.nil_append, finUnion]; rw [finUnion_listFlatMap T g f xs, T.tZero_union]
    | cons _ _ ih => dsimp only [List.cons_append, finUnion]; rw [ih, T.union_assoc]

private def wordNList (Gamma : Type) [FinAlpha Gamma] : (n : Nat) -> List (WordN Gamma n)
  | 0 => [.mk [] rfl]
  | n + 1 => listFlatMap FinAlpha.univ
      (fun a => (wordNList Gamma n).map (fun u => .mk (a :: u.1) (congrArg Nat.succ u.2)))

private theorem mem_wordNList {Gamma : Type} [FinAlpha Gamma] :
    forall {n : Nat} (x : WordN Gamma n), Membership.mem (wordNList Gamma n) x
  | 0, x => by
      have hx : x = .mk [] rfl := wordN_ext (list_len_zero_eq_nil x.2)
      rw [hx]; exact List.mem_cons_self ..
  | _ + 1, .mk (a :: u) hu => (mem_listFlatMap _).mpr (.intro a (.intro (FinAlpha.mem_univ a)
      (List.mem_map.mpr (.intro (.mk u (Nat.succ.inj hu)) (.intro (mem_wordNList _) rfl)))))

private theorem nodup_wordNList {Gamma : Type} [FinAlpha Gamma] : forall n : Nat, (wordNList Gamma n).Nodup
  | 0 => List.nodup_cons.mpr (.intro (fun h => nomatch h) List.nodup_nil)
  | n + 1 => nodup_listFlatMap _
      (fun _ => List.Pairwise.map _ (fun _ _ hne heq => hne (wordN_ext (List.cons.inj (congrArg Subtype.val heq)).2))
        (nodup_wordNList n))
      (fun _ _ _ hne ha1 ha2 => by
        match List.mem_map.mp ha1, List.mem_map.mp ha2 with
        | .intro _ (.intro _ h1), .intro _ (.intro _ h2) =>
          exact hne (List.cons.inj ((congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm)).1)
      FinAlpha.univ FinAlpha.nodup_univ

private theorem finUnion_wordNList_succ {Gamma : Type} [FinAlpha Gamma]
    (T : ClosedTransductionSet Gamma) (n : Nat) (f : WordN Gamma (n + 1) -> T.Carrier) :
    finUnion T (wordNList Gamma (n + 1)) f =
      finUnion T FinAlpha.univ (fun a =>
        finUnion T (wordNList Gamma n) (fun u => f (.mk (a :: u.1) (congrArg Nat.succ u.2)))) := by
  dsimp only [wordNList]; rw [finUnion_listFlatMap]
  induction (FinAlpha.univ : List Gamma) with
  | nil => rfl | cons a as ih => dsimp only [finUnion]; rw [finUnion_map, ih]

private theorem finUnion_wordNList_cast {Gamma : Type} [FinAlpha Gamma]
    (T : ClosedTransductionSet Gamma) {m n : Nat} (h : m = n) (f : WordN Gamma m -> T.Carrier) :
    finUnion T (wordNList Gamma m) f = finUnion T (wordNList Gamma n) (fun x => f (.mk x.1 (x.2.trans h.symm))) := by
  subst h; rfl

private theorem finUnion_congr {Gamma alpha : Type} (T : ClosedTransductionSet Gamma)
    (xs : List alpha) (f g : alpha -> T.Carrier) (h : forall x, f x = g x) : finUnion T xs f = finUnion T xs g := by
  have heq : f = g := funext h; subst heq; rfl

private theorem finUnion_wordNList_add {Gamma : Type} [FinAlpha Gamma] (T : ClosedTransductionSet Gamma) :
    forall (m n : Nat) (f : WordN Gamma (m + n) -> T.Carrier),
      finUnion T (wordNList Gamma (m + n)) f =
        finUnion T (wordNList Gamma m) (fun u => finUnion T (wordNList Gamma n) (fun v =>
          f (.mk (u.1 ++ v.1) (by rw [List.length_append, u.2, v.2]))))
  | 0, n, f => by
    rw [finUnion_wordNList_cast T (Nat.zero_add n)]; dsimp only [wordNList, finUnion]; rw [T.union_tZero]
    exact finUnion_congr T (wordNList Gamma n) _ _ (fun _ => congrArg f (wordN_ext rfl))
  | m + 1, n, f => by
    rw [finUnion_wordNList_cast T (Nat.succ_add m n), finUnion_wordNList_succ, finUnion_wordNList_succ]
    refine finUnion_congr T FinAlpha.univ _ _ (fun a => ?_); rw [finUnion_wordNList_add T m n]
    refine finUnion_congr T (wordNList Gamma m) _ _ (fun u => ?_)
    exact finUnion_congr T (wordNList Gamma n) _ _ (fun v => congrArg f (wordN_ext rfl))

private def transLeftQuotList {Gamma : Type} (T : ClosedTransductionSet Gamma) :
    List (Prod Gamma Gamma) -> T.Carrier -> T.Carrier
  | [], t => t | p :: ps, t => transLeftQuotList T ps (T.leftQuot p t)

private theorem transLeftQuotList_append {Gamma : Type} (T : ClosedTransductionSet Gamma) :
    forall ps qs t, transLeftQuotList T (ps ++ qs) t = transLeftQuotList T qs (transLeftQuotList T ps t)
  | [], _, _ => rfl | _ :: ps, qs, t => transLeftQuotList_append T ps qs (T.leftQuot _ t)

private theorem transLeftQuotList_tZero {Gamma : Type} (T : ClosedTransductionSet Gamma) :
    forall ps, transLeftQuotList T ps T.tZero = T.tZero
  | [] => rfl | p :: ps => by dsimp only [transLeftQuotList]; rw [T.leftQuot_tZero, transLeftQuotList_tZero T ps]

private theorem transLeftQuotList_union {Gamma : Type} (T : ClosedTransductionSet Gamma) :
    forall ps a b, transLeftQuotList T ps (T.union a b) = T.union (transLeftQuotList T ps a) (transLeftQuotList T ps b)
  | [], _, _ => rfl
  | p :: ps, a, b => by dsimp only [transLeftQuotList]; rw [T.leftQuot_union, transLeftQuotList_union T ps]

private theorem transLeftQuotList_finUnion {Gamma alpha : Type} (T : ClosedTransductionSet Gamma) :
    forall ps (xs : List alpha) (f : alpha -> T.Carrier),
      transLeftQuotList T ps (finUnion T xs f) = finUnion T xs (fun x => transLeftQuotList T ps (f x))
  | [], _, _ => rfl
  | p :: ps, xs, f => by
    dsimp only [transLeftQuotList]
    rw [finUnion_leftQuot, transLeftQuotList_finUnion T ps xs (fun x => T.leftQuot p (f x))]

private theorem transLeftQuotList_tOne {Gamma : Type} [DecidableEq Gamma] (T : ClosedTransductionSet Gamma) :
    forall (xs ys : List Gamma), xs.length = ys.length ->
      transLeftQuotList T (List.zip xs ys) T.tOne = if xs = ys then T.tOne else T.tZero
  | [], [], _ => (ite_eq_left_of_eq_true _ _ (eq_true rfl)).symm
  | a :: xs, b :: ys, hlen => by
    have hz : List.zip (a :: xs) (b :: ys) = (a, b) :: List.zip xs ys := rfl
    rw [hz]; dsimp only [transLeftQuotList]
    by_cases hab : a = b
    . subst hab; rw [T.leftQuot_tOne_eq, transLeftQuotList_tOne T xs ys (Nat.succ.inj hlen)]
      by_cases hxy : xs = ys
      . subst hxy; simp only [ite_true]
      . have hne : Not (a :: xs = a :: ys) := fun h => hxy (List.cons.inj h).2
        simp only [hxy, hne, ite_false]
    . have hne : Not (a :: xs = b :: ys) := fun h => hab (List.cons.inj h).1
      rw [T.leftQuot_tOne_ne hab, transLeftQuotList_tZero]; simp only [hne, ite_false]

private theorem transLeftQuotList_comp {Gamma : Type} [FinAlpha Gamma] (T : ClosedTransductionSet Gamma) :
    forall (k : Nat) (d1 d2 : WordN Gamma k) (t1 t2 : T.Carrier),
      transLeftQuotList T (List.zip d1.1 d2.1) (T.comp t1 t2) =
        finUnion T (wordNList Gamma k) (fun ym =>
          T.comp (transLeftQuotList T (List.zip d1.1 ym.1) t1) (transLeftQuotList T (List.zip ym.1 d2.1) t2))
  | 0, d1, d2, t1, t2 => by
    rw [list_len_zero_eq_nil d1.2, list_len_zero_eq_nil d2.2]
    dsimp only [List.zip, transLeftQuotList, wordNList, finUnion]; exact (T.union_tZero (T.comp t1 t2)).symm
  | k + 1, .mk (a :: u1) h1, .mk (b :: u2) h2, t1, t2 => by
    have hz : List.zip (a :: u1) (b :: u2) = (a, b) :: List.zip u1 u2 := rfl
    rw [hz]; dsimp only [transLeftQuotList]
    have hlq : T.leftQuot (a, b) (T.comp t1 t2) =
        finUnion T FinAlpha.univ (fun c => T.comp (T.leftQuot (a, c) t1) (T.leftQuot (c, b) t2)) := by
      have heq := T.leftQuot_comp a b t1 t2; change T.leftQuot (a, b) (T.comp t1 t2) = _ at heq; rw [heq]; clear heq
      induction (FinAlpha.univ : List Gamma) with
      | nil => rfl | cons c cs ih => dsimp only [List.foldr, finUnion]; rw [ih]
    rw [hlq, transLeftQuotList_finUnion, finUnion_wordNList_succ]
    refine finUnion_congr T FinAlpha.univ _ _ (fun c => ?_)
    exact transLeftQuotList_comp T k (.mk u1 (Nat.succ.inj h1)) (.mk u2 (Nat.succ.inj h2))
      (T.leftQuot (a, c) t1) (T.leftQuot (c, b) t2)

private theorem eval_transLeftQuotList {Gamma : Type} (T : ClosedTransductionSet Gamma) :
    forall ps t qs, T.eval (transLeftQuotList T ps t) qs <-> T.eval t (ps ++ qs)
  | [], _, _ => Iff.rfl
  | p :: ps, t, qs => by
    dsimp only [transLeftQuotList, List.cons_append]
    exact (eval_transLeftQuotList T ps (T.leftQuot p t) qs).trans (T.eval_leftQuot p t (ps ++ qs))

private theorem trpdsRel_ext {Gamma : Type} {T : ClosedTransductionSet Gamma} {m n : Nat}
    {R1 R2 : WordN Gamma m -> WordN Gamma n -> T.Carrier} (h : forall x y, R1 x y = R2 x y) : R1 = R2 :=
  funext (fun x => funext (fun y => h x y))

/-- Weight structure `W_T` over singleton `Unit` mapping stack signatures `m / n` to
`T`-valued matrices `Gamma^m -> Gamma^n -> T` (`Section 7.4`). -/
def trpdsWeightStruct {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    (T : ClosedTransductionSet Gamma) : WeightStructure Unit where
  D s := WordN Gamma s.1.length -> WordN Gamma s.2.length -> T.Carrier
  add R1 R2 x y := T.union (R1 x y) (R2 x y)
  zero _ _ _ := T.tZero
  scMul {s1 _} hsc R1 R2 x z := finUnion T (wordNList Gamma s1.2.length)
    (fun y => T.comp (R1 x y) (R2 (.mk y.1 (y.2.trans (congrArg List.length hsc))) z))
  one _ x y := if x.1 = y.1 then T.tOne else T.tZero
  add_assoc _ _ _ := trpdsRel_ext (fun _ _ => T.union_assoc _ _ _)
  zero_add _ := trpdsRel_ext (fun _ _ => T.tZero_union _)
  add_zero _ := trpdsRel_ext (fun _ _ => T.union_tZero _)
  add_comm _ _ := trpdsRel_ext (fun _ _ => T.union_comm _ _)
  add_idem _ := trpdsRel_ext (fun _ _ => T.union_idem _)
  scMul_assoc _ _ _ _ _ := trpdsRel_ext (fun _ _ => by
    dsimp only
    rw [finUnion_congr T (wordNList Gamma _) _ _ (fun _ => finUnion_comp_right T _ _ _), finUnion_comm T]
    refine finUnion_congr T (wordNList Gamma _) _ _ (fun _ => ?_)
    rw [finUnion_comp_left T]; exact finUnion_congr T (wordNList Gamma _) _ _ (fun _ => T.comp_assoc _ _ _))
  one_scMul _ := trpdsRel_ext (fun x _ => by
    dsimp only
    rw [finUnion_eq_single T x (wordNList Gamma _) (nodup_wordNList _) (mem_wordNList x) _ (fun y hne => by
      have hne' : Not (x.1 = y.1) := fun h => hne (wordN_ext h.symm)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne'), T.tZero_comp])]
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), T.tOne_comp])
  scMul_one _ := trpdsRel_ext (fun _ z => by
    dsimp only
    rw [finUnion_eq_single T z (wordNList Gamma _) (nodup_wordNList _) (mem_wordNList z) _ (fun y hne => by
      have hne' : Not (y.1 = z.1) := fun h => hne (wordN_ext h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne'), T.comp_tZero])]
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), T.comp_tOne])
  left_distrib _ _ _ _ := trpdsRel_ext (fun _ _ => by
    dsimp only; rw [<- finUnion_union]; exact finUnion_congr T _ _ _ (fun _ => T.left_distrib _ _ _))
  right_distrib _ _ _ _ := trpdsRel_ext (fun _ _ => by
    dsimp only; rw [<- finUnion_union]; exact finUnion_congr T _ _ _ (fun _ => T.right_distrib _ _ _))
  zero_scMul _ _ := trpdsRel_ext (fun _ _ => by
    dsimp only; exact finUnion_tZero_of_all T _ _ (fun _ _ => T.tZero_comp _))
  scMul_zero _ _ := trpdsRel_ext (fun _ _ => by
    dsimp only; exact finUnion_tZero_of_all T _ _ (fun _ _ => T.comp_tZero _))
  ext {s1 _} hle R x y := transLeftQuotList T (List.zip (x.1.drop s1.1.length) (y.1.drop s1.2.length))
    (R (wordNTake s1.1.length (properSig_le_len_fst hle) x) (wordNTake s1.2.length (properSig_le_len_snd hle) y))
  ext_refl _ := trpdsRel_ext (fun x y => by
    rw [wordNTake_refl_eq _ x, wordNTake_refl_eq _ y]
    rw [List.drop_eq_nil_of_le (Nat.le_of_eq x.2), List.drop_eq_nil_of_le (Nat.le_of_eq y.2)]; rfl)
  ext_trans {s1 s2 s3} h12 h23 _ := trpdsRel_ext (fun x y => by
    dsimp only
    have h12a := properSig_le_len_fst h12; have h12b := properSig_le_len_snd h12
    have h23a := properSig_le_len_fst h23; have h23b := properSig_le_len_snd h23
    have hlen : ((x.1.take s2.1.length).drop s1.1.length).length =
        ((y.1.take s2.2.length).drop s1.2.length).length := by
      simp only [List.length_drop, List.length_take, x.2, y.2, Nat.min_eq_left h23a, Nat.min_eq_left h23b]
      exact properSig_le_sub_eq h12
    rw [wordNTake_take_eq h12a h23a, wordNTake_take_eq h12b h23b, <- list_take_drop_append_drop h12a x.1,
      <- list_take_drop_append_drop h12b y.1, list_zip_append _ _ _ _ hlen, transLeftQuotList_append]; rfl)
  ext_zero _ := trpdsRel_ext (fun _ _ => transLeftQuotList_tZero T _)
  ext_add _ _ _ := trpdsRel_ext (fun _ _ => transLeftQuotList_union T _ _ _)
  ext_scMul {s1 s1' s2 s2'} h1 h2 hsc hsc' a b := trpdsRel_ext (fun x z => by
    dsimp only
    have h1a := properSig_le_len_fst h1; have h1b := properSig_le_len_snd h1; have h2a := properSig_le_len_fst h2
    have h2b := properSig_le_len_snd h2
    have hm0 : s1.2.length = s2.1.length := congrArg List.length hsc
    have hm0' : s1'.2.length = s2'.1.length := congrArg List.length hsc'
    have hsub1 : s1'.1.length - s1.1.length = s1'.2.length - s1.2.length := properSig_le_sub_eq h1
    have hsub2 : s2'.2.length - s2.2.length = s1'.2.length - s1.2.length := by
      rw [hm0', hm0]; exact (properSig_le_sub_eq h2).symm
    let k := s1'.2.length - s1.2.length
    let d1 : WordN Gamma k := .mk (x.1.drop s1.1.length) (by rw [List.length_drop, x.2, hsub1])
    let d2 : WordN Gamma k := .mk (z.1.drop s2.2.length) (by rw [List.length_drop, z.2, hsub2])
    rw [transLeftQuotList_finUnion]
    have hcomp_congr : finUnion T (wordNList Gamma s1.2.length)
        (fun y1 => transLeftQuotList T (List.zip (x.1.drop s1.1.length) (z.1.drop s2.2.length))
          (T.comp (a (wordNTake s1.1.length h1a x) y1) (b (.mk y1.1 (y1.2.trans hm0)) (wordNTake s2.2.length h2b z)))) =
        finUnion T (wordNList Gamma s1.2.length) (fun y1 => finUnion T (wordNList Gamma k) (fun y2 =>
          T.comp (transLeftQuotList T (List.zip d1.1 y2.1) (a (wordNTake s1.1.length h1a x) y1))
                 (transLeftQuotList T (List.zip y2.1 d2.1)
                   (b (.mk y1.1 (y1.2.trans hm0)) (wordNTake s2.2.length h2b z))))) :=
      finUnion_congr T _ _ _ (fun y1 => transLeftQuotList_comp T k d1 d2 _ _)
    rw [hcomp_congr, finUnion_wordNList_cast T (Nat.add_sub_of_le h1b).symm, finUnion_wordNList_add]
    refine finUnion_congr T (wordNList Gamma s1.2.length) _ _ (fun y1 =>
      finUnion_congr T (wordNList Gamma k) _ _ (fun y2 => ?_))
    let y' : WordN Gamma s1'.2.length :=
      .mk (y1.1 ++ y2.1) (by rw [List.length_append, y1.2, y2.2]; exact Nat.add_sub_of_le h1b)
    have hyt := wordNTake_eq_of_append y1.2 h1b y' rfl
    have hyd : y'.1.drop s1.2.length = y2.1 := list_drop_append_of_len y1.2
    have hy2t : Subtype.mk (wordNTake s1.2.length h1b y').1 ((wordNTake s1.2.length h1b y').2.trans hm0) =
        wordNTake s2.1.length h2a (.mk y'.1 (y'.2.trans hm0')) := wordN_ext (by simp only [wordNTake_val, hm0])
    have hyd2 : y'.1.drop s2.1.length = y2.1 := by rw [<- hm0, hyd]
    dsimp only [y', d1, d2] at *; rw [hyt, hyd, <- hy2t, hyt, hyd2])
  ext_one {w _} hle := trpdsRel_ext (fun x y => by
    dsimp only
    by_cases ht : (wordNTake w.length (properSig_le_len_fst hle) x).1 =
        (wordNTake w.length (properSig_le_len_snd hle) y).1
    . have hx_eq : x.1 = y.1 <-> x.1.drop w.length = y.1.drop w.length :=
        .intro (congrArg (List.drop w.length)) (list_take_drop_split w.length ht)
      have hlen : (x.1.drop w.length).length = (y.1.drop w.length).length := by simp only [List.length_drop, x.2, y.2]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ht), transLeftQuotList_tOne T _ _ hlen]
      by_cases hd : x.1.drop w.length = y.1.drop w.length
      . rw [ite_eq_left_of_eq_true _ _ (eq_true hd), ite_eq_left_of_eq_true _ _ (eq_true (hx_eq.mpr hd))]
      . rw [ite_eq_right_of_eq_false _ _ (eq_false hd),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => hd (hx_eq.mp h)))]
    . have hne : Not (x.1 = y.1) := fun h => ht (by simp only [wordNTake_val, h])
      rw [ite_eq_right_of_eq_false _ _ (eq_false ht), transLeftQuotList_tZero,
        ite_eq_right_of_eq_false _ _ (eq_false hne)])

/-- Conversion-equipped indexed semiring induced by `trpdsWeightStruct T` (`Section 7.4`). -/
def trpdsSemiring {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma] (T : ClosedTransductionSet Gamma) :
    ConvIndexedSemiring (StackSig Unit) := (trpdsWeightStruct T).toConvIndexedSemiring

/-- `trpdsSemiring T` is locally bounded for any finite closed transduction set `T` (`Section 7.4`). -/
theorem trpdsSemiring_locallyBounded {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    (T : ClosedTransductionSet Gamma) : LocallyBounded (trpdsSemiring T).toIdempotentIndexedSemiring := by
  let pairs : List (Prod Gamma (Fin T.bound)) :=
    listFlatMap FinAlpha.univ (fun g => (FinAlpha.univ : List (Fin T.bound)).map (fun k => (g, k)))
  let rank : (u : Unit) -> (trpdsSemiring T).D (.proper [u] []) -> Nat := fun _ R =>
    letI := Classical.propDecidable
    pairs.length - countPBool (fun gk => decide (Exists fun t : T.Carrier => T.enc t = gk.2 /\
      T.union t (R (.mk [gk.1] rfl) (.mk [] rfl)) = R (.mk [gk.1] rfl) (.mk [] rfl))) pairs
  refine locallyBounded_of_rank (trpdsSemiring T).toIdempotentIndexedSemiring rank (fun u R1 R2 (.intro hle hne) => ?_)
  cases u
  have hsub : forall g : Gamma, T.union (R1 (.mk [g] rfl) (.mk [] rfl)) (R2 (.mk [g] rfl) (.mk [] rfl)) =
      R2 (.mk [g] rfl) (.mk [] rfl) := fun g => congrFun (congrFun hle (.mk [g] rfl)) (.mk [] rfl)
  have hex : Exists fun g0 : Gamma => Not (R1 (.mk [g0] rfl) (.mk [] rfl) = R2 (.mk [g0] rfl) (.mk [] rfl)) := by
    match Classical.em (Exists fun g0 => Not (R1 (.mk [g0] rfl) (.mk [] rfl) = R2 (.mk [g0] rfl) (.mk [] rfl))) with
    | .inl h => exact h
    | .inr hno =>
      exfalso; apply hne; refine trpdsRel_ext (fun x y => ?_)
      match list_len_one_exists x.2 with
      | .intro g hg =>
        have hx : x = .mk [g] rfl := wordN_ext hg
        have hy : y = .mk [] rfl := wordN_ext (list_len_zero_eq_nil y.2)
        rw [hx, hy]; exact Classical.byContradiction (fun hne' => hno (.intro g hne'))
  match hex with
  | .intro g0 hne0 =>
    dsimp only [rank]; letI := Classical.propDecidable
    refine nat_sub_lt_of_lt_le
      (countPBool_lt_of_imp_strict _ _ pairs (fun gk _ hgk => ?_) ?_) (countPBool_le_length _ _)
    . match of_decide_eq_true hgk with
      | .intro t (.intro ht_enc ht_dom) =>
        refine decide_eq_true (.intro t (.intro ht_enc ?_)); rw [<- hsub gk.1, <- T.union_assoc, ht_dom]
    . let t0 := R2 (.mk [g0] rfl) (.mk [] rfl)
      refine .intro (g0, T.enc t0) (.intro ((mem_listFlatMap _).mpr (.intro g0 (.intro (FinAlpha.mem_univ g0)
        (List.mem_map.mpr (.intro (T.enc t0) (.intro (FinAlpha.mem_univ _) rfl))))))
        (.intro (decide_eq_true (.intro t0 (.intro rfl (T.union_idem t0)))) (decide_eq_false (fun hbad => ?_))))
      match hbad with
      | .intro t (.intro ht_enc ht_dom) =>
        rw [T.enc_inj ht_enc, T.union_comm, hsub g0] at ht_dom; exact hne0 ht_dom.symm

/-- Transition rule `(src, pop) --(push, trans)--> dst` of a transducer PDS (`Definition 7.5`). -/
structure TrPDSRule (P Gamma : Type) (T : ClosedTransductionSet Gamma) where
  -- Source control state.
  src : P
  -- Top stack symbol popped.
  pop : Gamma
  -- Target control state.
  dst : P
  -- Word pushed onto the top of stack.
  push : List Gamma
  -- Length-preserving letter-to-letter transduction applied to the remaining stack.
  trans : T.Carrier

/-- Pushdown system with stack manipulation via finite transductions (`Section 7.4`,
`Definition 7.5`). -/
structure TrPDS (Gamma : Type) (T : ClosedTransductionSet Gamma) where
  -- Finite control state type.
  P : Type
  [finP : FinAlpha P]
  [decP : DecidableEq P]
  -- Finite list of transducer transition rules.
  rules : List (TrPDSRule P Gamma T)

attribute [instance] TrPDS.finP TrPDS.decP

/-- Operational configuration transition `<p, w> =>_Tr <p', w'>` (`Section 7.4`). -/
inductive TrPDSStep {Gamma : Type} {T : ClosedTransductionSet Gamma} (P : TrPDS Gamma T) :
    P.P -> List Gamma -> P.P -> List Gamma -> Prop where
  | refl (p : P.P) (w : List Gamma) : TrPDSStep P p w p w
  | step {r : TrPDSRule P.P Gamma T} (hm : Membership.mem P.rules r) (w1 w2 : List Gamma) :
      w1.length = w2.length -> T.eval r.trans (List.zip w1 w2) -> TrPDSStep P r.src (r.pop :: w1) r.dst (r.push ++ w2)
  | trans {p p'' p' : P.P} {w w'' w' : List Gamma} :
      TrPDSStep P p w p'' w'' -> TrPDSStep P p'' w'' p' w' -> TrPDSStep P p w p' w'

/-- Single-rule weight in `trpdsSemiring T` (`Section 7.4`). -/
def trpdsRuleWeight {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma] (T : ClosedTransductionSet Gamma)
    {P : Type} (r : TrPDSRule P Gamma T) : (trpdsSemiring T).D (.proper [()] (List.replicate r.push.length ())) :=
  fun x y => if x.1 = [r.pop] /\ y.1 = r.push then r.trans else T.tZero

/-- Singleton-stack WPDS over `trpdsSemiring T` simulating `TrPDS` `P` (`Section 7.4`). -/
def trpdsToWPDS {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma] (T : ClosedTransductionSet Gamma)
    (P : TrPDS Gamma T) : IndexedWPDS (trpdsSemiring T).toIndexedSemiring where
  P := P.P
  rules := P.rules.map (fun r => WPDSRule.mk r.src () r.dst (List.replicate r.push.length ()) (trpdsRuleWeight T r))

private theorem mem_trpdsToWPDS_iff {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {T : ClosedTransductionSet Gamma} {P : TrPDS Gamma T} {r' : WPDSRule P.P (trpdsSemiring T).toIndexedSemiring} :
    Membership.mem (trpdsToWPDS T P).rules r' <-> Exists fun r : TrPDSRule P.P Gamma T =>
      Membership.mem P.rules r /\
        r' = WPDSRule.mk r.src () r.dst (List.replicate r.push.length ()) (trpdsRuleWeight T r) :=
  .intro (fun h => match List.mem_map.mp h with | .intro r (.intro hr heq) => .intro r (.intro hr heq.symm))
    (fun (.intro r (.intro hr heq)) => List.mem_map.mpr (.intro r (.intro hr heq.symm)))

private theorem trpds_mul_left_eval {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {T : ClosedTransductionSet Gamma} {u1 u1' u2 u2' d : List Unit} (hd : u1' = u2 ++ d)
    (a1 : (trpdsSemiring T).D (.proper u1 u1')) (a2 : (trpdsSemiring T).D (.proper u2 u2'))
    (x : WordN Gamma u1.length) (z : WordN Gamma (u2' ++ d).length) :
    (castD (trpdsSemiring T).D (sigMul_proper_left hd) ((trpdsSemiring T).mul a1 a2)) x z =
      finUnion T (wordNList Gamma u1'.length) (fun y =>
        T.comp (a1 x y) (transLeftQuotList T (List.zip (y.1.drop u2.length) (z.1.drop u2'.length))
          (a2 (wordNTake u2.length (by rw [hd, List.length_append]; exact Nat.le_add_right _ _) y)
              (wordNTake u2'.length (by rw [List.length_append]; exact Nat.le_add_right _ _) z)))) := by
  have hle : sigLe (.proper u2 u2') (.proper u1' (u2' ++ d)) := by rw [hd]; exact sigLe_proper_append u2 u2' d
  exact congrFun (congrFun (weightStruct_mul_left_cast (trpdsWeightStruct T) hd hle a1 a2) x) z

private theorem trpds_mul_right_eval {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {T : ClosedTransductionSet Gamma} {u1 u1' u2 u2' d : List Unit} (hd : u2 = u1' ++ d)
    (a1 : (trpdsSemiring T).D (.proper u1 u1')) (a2 : (trpdsSemiring T).D (.proper u2 u2'))
    (x : WordN Gamma (u1 ++ d).length) (z : WordN Gamma u2'.length) :
    (castD (trpdsSemiring T).D (sigMul_proper_right hd) ((trpdsSemiring T).mul a1 a2)) x z =
      finUnion T (wordNList Gamma u2.length) (fun y =>
        T.comp (transLeftQuotList T (List.zip (x.1.drop u1.length) (y.1.drop u1'.length))
          (a1 (wordNTake u1.length (by rw [List.length_append]; exact Nat.le_add_right _ _) x)
              (wordNTake u1'.length (by rw [hd, List.length_append]; exact Nat.le_add_right _ _) y))) (a2 y z)) := by
  have hle : sigLe (.proper u1 u1') (.proper (u1 ++ d) u2) := by rw [hd]; exact sigLe_proper_append u1 u1' d
  exact congrFun (congrFun (weightStruct_mul_right_cast (trpdsWeightStruct T) hd hle a1 a2) x) z

private theorem trpds_castD_rel {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    {T : ClosedTransductionSet Gamma} {u1 u2 v1 v2 : List Unit} (h1 : u1 = v1) (h2 : u2 = v2)
    (a : (trpdsSemiring T).D (.proper u1 u2)) (x : WordN Gamma v1.length) (y : WordN Gamma v2.length) :
    castD (trpdsSemiring T).D (by rw [h1, h2] : StackSig.proper u1 u2 = .proper v1 v2) a x y =
      a (.mk x.1 (x.2.trans (congrArg List.length h1.symm))) (.mk y.1 (y.2.trans (congrArg List.length h2.symm))) := by
  subst h1; subst h2; rfl

private theorem trpds_forward_aux {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    (T : ClosedTransductionSet Gamma) (P : TrPDS Gamma T) {p1 p2 : P.P} {w1 w2 : List Gamma}
    (hc : TrPDSStep P p1 w1 p2 w2) :
    Exists fun u1 : List Gamma => Exists fun u2 : List Gamma =>
      Exists fun v1 : List Gamma => Exists fun v2 : List Gamma =>
      Exists fun a : (trpdsSemiring T).D (.proper (repU u1) (repU u2)) =>
        WPDSStep (trpdsToWPDS T P) p1 (.proper (repU u1) (repU u2)) a p2 /\
        T.eval (a (mkW u1) (mkW u2)) (List.zip v1 v2) /\ v1.length = v2.length /\ w1 = u1 ++ v1 /\ w2 = u2 ++ v2 := by
  induction hc with
  | refl p w =>
    refine .intro [] (.intro [] (.intro w (.intro w (.intro (trpdsSemiring T).one
      (.intro (@WPDSStep.one _ _ _ (trpdsToWPDS T P) p) (.intro ?_ (.intro rfl (.intro rfl rfl))))))))
    dsimp only [trpdsSemiring, WeightStructure.toConvIndexedSemiring, trpdsWeightStruct]
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact (T.eval_tOne _).mpr (list_zip_mem_diag w)
  | step hm w1 w2 hlen heval =>
    rename_i r
    have hmem : Membership.mem (trpdsToWPDS T P).rules
        (WPDSRule.mk r.src () r.dst (List.replicate r.push.length ()) (trpdsRuleWeight T r)) :=
      mem_trpdsToWPDS_iff.mpr (.intro r (.intro hm rfl))
    refine .intro [r.pop] (.intro r.push (.intro w1 (.intro w2 (.intro (trpdsRuleWeight T r)
      (.intro (.rule hmem) (.intro ?_ (.intro hlen (.intro rfl rfl))))))))
    dsimp only [trpdsRuleWeight]; rw [ite_eq_left_of_eq_true _ _ (eq_true (And.intro rfl rfl))]; exact heval
  | trans _ _ ih1 ih2 =>
    match ih1, ih2 with
    | .intro u1 (.intro u1' (.intro s1 (.intro s1' (.intro a1 (.intro hs1
          (.intro hev1 (.intro hsl1 (.intro hw1 hm1)))))))),
      .intro u2 (.intro u2' (.intro s2 (.intro s2' (.intro a2 (.intro hs2
          (.intro hev2 (.intro hsl2 (.intro hm2 hw2)))))))) =>
      match list_prefix_dichotomy (hm1.symm.trans hm2) with
      | .inl (.intro d (.intro hu2 hs1d)) =>
        have hs1_ge : d.length <= s1.length := by rw [hsl1, hs1d, List.length_append]; exact Nat.le_add_right _ _
        let d1 := s1.take d.length; let s1t := s1.drop d.length
        have hd1_len : d1.length = d.length := by dsimp only [d1]; rw [List.length_take]; exact Nat.min_eq_left hs1_ge
        have hlen_t : s1t.length = s2'.length := by
          have h1 : s1.length = d.length + s2.length := by rw [hsl1, hs1d, List.length_append]
          dsimp only [s1t]; rw [List.length_drop, h1, Nat.add_sub_cancel_left]; exact hsl2
        have hdu : repU u2 = repU u1' ++ repU d := by rw [hu2, repU_append]
        have hrep : repU u1 ++ repU d = repU (u1 ++ d1) := by
          rw [repU_len_eq (u := d) (v := d1) hd1_len.symm, repU_append]
        have hmul' : sigMul (.proper (repU u1) (repU u1')) (.proper (repU u2) (repU u2')) =
            .proper (repU (u1 ++ d1)) (repU u2') := by rw [sigMul_proper_right hdu, hrep]
        refine .intro (u1 ++ d1) (.intro u2' (.intro s1t (.intro s2' (.intro _
          (.intro (wpdsStep_castD hmul' (.trans hs1 hs2 (sigMul_proper_ne_top hmul')))
          (.intro ?_ (.intro hlen_t (.intro (by rw [hw1, List.append_assoc, List.take_append_drop]) hw2))))))))
        let z1 : WordN Gamma (repU u1 ++ repU d).length :=
          .mk (u1 ++ d1) (by simp only [repU, List.length_append, List.length_replicate, hd1_len])
        rw [castD_repU_right (trpdsSemiring T).D hdu hd1_len hmul', trpds_castD_rel hrep rfl,
          trpds_mul_right_eval hdu a1 a2 z1 (mkW u2')]
        refine (finUnion_eval T _ _ (wordNList Gamma (repU u2).length)).mpr
          (.intro (mkW u2) (.intro (mem_wordNList _) ?_))
        refine (T.eval_comp _ _ _).mpr (.intro s2 (.intro (by rw [list_zip_length_eq s1t s2' hlen_t, hlen_t, hsl2])
          (.intro ?_ (by rw [list_map_snd_zip s1t s2' hlen_t]; exact hev2))))
        have hdz : List.drop (repU u1).length z1.1 = d1 := list_drop_append_of_len (List.length_replicate ..).symm
        have hdu2 : List.drop (repU u1').length (mkW u2).1 = d := by
          dsimp only [mkW]; rw [hu2, list_drop_append_of_len (List.length_replicate ..).symm]
        rw [list_map_fst_zip s1t s2' hlen_t, wordNTake_eq_of_append (mkW u1).2 _ z1 rfl,
          wordNTake_eq_of_append (mkW u1').2 _ (mkW u2) hu2, hdz, hdu2]
        exact (eval_transLeftQuotList T _ _ _).mpr
          (by rw [<- list_zip_append _ _ _ _ hd1_len, List.take_append_drop, <- hs1d]; exact hev1)
      | .inr (.intro d (.intro hu1' hs2d)) =>
        have hs2'_ge : d.length <= s2'.length := by rw [<- hsl2, hs2d, List.length_append]; exact Nat.le_add_right _ _
        let d2 := s2'.take d.length; let s2t := s2'.drop d.length
        have hd2_len : d2.length = d.length := by dsimp only [d2]; rw [List.length_take]; exact Nat.min_eq_left hs2'_ge
        have hlen_t : s1.length = s2t.length := by
          have h2 : s2'.length = d.length + s1'.length := by rw [<- hsl2, hs2d, List.length_append]
          dsimp only [s2t]; rw [List.length_drop, h2, Nat.add_sub_cancel_left]; exact hsl1
        have hdu : repU u1' = repU u2 ++ repU d := by rw [hu1', repU_append]
        have hrep : repU u2' ++ repU d = repU (u2' ++ d2) := by
          rw [repU_len_eq (u := d) (v := d2) hd2_len.symm, repU_append]
        have hmul' : sigMul (.proper (repU u1) (repU u1')) (.proper (repU u2) (repU u2')) =
            .proper (repU u1) (repU (u2' ++ d2)) := by rw [sigMul_proper_left hdu, hrep]
        refine .intro u1 (.intro (u2' ++ d2) (.intro s1 (.intro s2t (.intro _
          (.intro (wpdsStep_castD hmul' (.trans hs1 hs2 (sigMul_proper_ne_top hmul')))
          (.intro ?_ (.intro hlen_t (.intro hw1 (by rw [hw2, List.append_assoc, List.take_append_drop])))))))))
        let z2 : WordN Gamma (repU u2' ++ repU d).length :=
          .mk (u2' ++ d2) (by simp only [repU, List.length_append, List.length_replicate, hd2_len])
        rw [castD_repU_left (trpdsSemiring T).D hdu hd2_len hmul', trpds_castD_rel rfl hrep,
          trpds_mul_left_eval hdu a1 a2 (mkW u1) z2]
        refine (finUnion_eval T _ _ (wordNList Gamma (repU u1').length)).mpr
          (.intro (mkW u1') (.intro (mem_wordNList _) ?_))
        refine (T.eval_comp _ _ _).mpr (.intro s1'
          (.intro (by rw [list_zip_length_eq s1 s2t hlen_t]; exact hsl1.symm)
          (.intro (by rw [list_map_fst_zip s1 s2t hlen_t]; exact hev1) ?_)))
        have hdz : List.drop (repU u2').length z2.1 = d2 := list_drop_append_of_len (List.length_replicate ..).symm
        have hdu1' : List.drop (repU u2).length (mkW u1').1 = d := by
          dsimp only [mkW]; rw [hu1', list_drop_append_of_len (List.length_replicate ..).symm]
        rw [list_map_snd_zip s1 s2t hlen_t, wordNTake_eq_of_append (mkW u2).2 _ (mkW u1') hu1',
          wordNTake_eq_of_append (mkW u2').2 _ z2 rfl, hdu1', hdz]
        exact (eval_transLeftQuotList T _ _ _).mpr
          (by rw [<- list_zip_append _ _ _ _ hd2_len.symm, List.take_append_drop, <- hs2d]; exact hev2)

private abbrev trCast {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma] {T : ClosedTransductionSet Gamma}
    {s : StackSig Unit} {u1 u2 : List Unit} (h : s = .proper u1 u2) (a : (trpdsSemiring T).D s) :
    WordN Gamma u1.length -> WordN Gamma u2.length -> T.Carrier := castD (trpdsSemiring T).D h a

private theorem trpds_backward_aux {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma]
    (T : ClosedTransductionSet Gamma) (P : TrPDS Gamma T) {p1 p2 : P.P} {s : StackSig Unit} {a : (trpdsSemiring T).D s}
    (hs : WPDSStep (trpdsToWPDS T P) p1 s a p2) :
    forall (u1 u2 : List Unit) (heq : s = .proper u1 u2)
      (w1 : WordN Gamma u1.length) (w2 : WordN Gamma u2.length) (v1 v2 : List Gamma),
      v1.length = v2.length -> T.eval (trCast heq a w1 w2) (List.zip v1 v2) ->
      TrPDSStep P p1 (w1.1 ++ v1) p2 (w2.1 ++ v2) :=
  @WPDSStep.rec _ _ _ (trpdsToWPDS T P)
    (fun p1 s a p2 _ => forall u1 u2 (heq : s = .proper u1 u2)
      (w1 : WordN Gamma u1.length) (w2 : WordN Gamma u2.length) (v1 v2 : List Gamma),
      v1.length = v2.length -> T.eval (trCast heq a w1 w2) (List.zip v1 v2) ->
      TrPDSStep P p1 (w1.1 ++ v1) p2 (w2.1 ++ v2))
    (fun q _ _ heq w1 w2 v1 v2 hlen hev => by
      injection heq with h1 h2; subst h1; subst h2; dsimp only [trCast] at hev; rw [castD_rfl] at hev
      rw [list_len_zero_eq_nil w1.2, list_len_zero_eq_nil w2.2]
      dsimp only [trpdsSemiring, WeightStructure.toConvIndexedSemiring, trpdsWeightStruct] at hev
      by_cases hw : w1.1 = w2.1
      . rw [ite_eq_left_of_eq_true _ _ (eq_true hw)] at hev
        rw [list_eq_of_zip_mem_eq v1 v2 hlen ((T.eval_tOne _).mp hev)]; exact .refl q v2
      . rw [ite_eq_right_of_eq_false _ _ (eq_false hw)] at hev; exact False.elim (T.eval_tZero _ hev))
    (fun {r'} hm' _ _ heq w1 w2 v1 v2 hlen hev => by
      match mem_trpdsToWPDS_iff.mp hm' with
      | .intro r (.intro hr hreq) =>
        subst hreq; injection heq with h1 h2; subst h1; subst h2; dsimp only [trCast] at hev; rw [castD_rfl] at hev
        dsimp only [trpdsRuleWeight] at hev
        by_cases hm : w1.1 = [r.pop] /\ w2.1 = r.push
        . rw [ite_eq_left_of_eq_true _ _ (eq_true hm)] at hev; rw [hm.1, hm.2]; exact .step hr v1 v2 hlen hev
        . rw [ite_eq_right_of_eq_false _ _ (eq_false hm)] at hev; exact False.elim (T.eval_tZero _ hev))
    (fun {p1 pm p2 s1 s2 a1 a2} _ _ hne ih1 ih2 _ _ heq w1 w2 v1 v2 hlen ha => by
      have hcmp := (sigMul_ne_top_iff s1 s2).mp hne
      cases s1 with | top => cases hcmp | proper k1 k1' =>
      cases s2 with | top => cases hcmp | proper k2 k2' =>
      match hcmp with
      | .inl (.intro d hd) =>
        have heq' := (sigMul_proper_left hd).symm.trans heq; injection heq' with hk1 hk2d; subst hk1; subst hk2d
        dsimp only [trCast] at ha
        rw [castD_irrel (trpdsSemiring T).D heq (sigMul_proper_left hd), trpds_mul_left_eval hd a1 a2 w1 w2] at ha
        match (finUnion_eval T _ _ (wordNList Gamma k1'.length)).mp ha with
        | .intro y (.intro _ hy) =>
          match (T.eval_comp _ _ _).mp hy with
          | .intro ws (.intro hwslen (.intro hev1 hev2)) =>
            rw [list_zip_length_eq v1 v2 hlen] at hwslen
            rw [list_map_fst_zip v1 v2 hlen] at hev1; rw [list_map_snd_zip v1 v2 hlen] at hev2
            have hstep1 := ih1 k1 k1' rfl w1 y v1 ws hwslen.symm hev1
            have hdl : (y.1.drop k2.length).length = (w2.1.drop k2'.length).length := by
              simp only [List.length_drop, y.2, w2.2, hd, List.length_append, Nat.add_sub_cancel_left]
            have hev2' : T.eval (trCast rfl a2
                (wordNTake k2.length (by rw [hd, List.length_append]; exact Nat.le_add_right _ _) y)
                (wordNTake k2'.length (by rw [List.length_append]; exact Nat.le_add_right _ _) w2))
                (List.zip (y.1.drop k2.length ++ ws) (w2.1.drop k2'.length ++ v2)) := by
              dsimp only [trCast]; rw [castD_rfl, list_zip_append _ _ _ _ hdl]
              exact (eval_transLeftQuotList T _ _ _).mp hev2
            have hstep2 := ih2 k2 k2' rfl _ _ _ _
              (by rw [List.length_append, List.length_append, hdl, hwslen, hlen]) hev2'
            rw [wordNTake_val, wordNTake_val] at hstep2
            rw [<- List.append_assoc (y.1.take _), List.take_append_drop,
              <- List.append_assoc (w2.1.take _), List.take_append_drop] at hstep2
            exact .trans hstep1 hstep2
      | .inr (.intro d hd) =>
        have heq' := (sigMul_proper_right hd).symm.trans heq; injection heq' with hk1d hk2'; subst hk1d; subst hk2'
        dsimp only [trCast] at ha
        rw [castD_irrel (trpdsSemiring T).D heq (sigMul_proper_right hd), trpds_mul_right_eval hd a1 a2 w1 w2] at ha
        match (finUnion_eval T _ _ (wordNList Gamma k2.length)).mp ha with
        | .intro y (.intro _ hy) =>
          match (T.eval_comp _ _ _).mp hy with
          | .intro ws (.intro hwslen (.intro hev1 hev2)) =>
            rw [list_zip_length_eq v1 v2 hlen] at hwslen
            rw [list_map_fst_zip v1 v2 hlen] at hev1; rw [list_map_snd_zip v1 v2 hlen] at hev2
            have hdl : (w1.1.drop k1.length).length = (y.1.drop k1'.length).length := by
              simp only [List.length_drop, w1.2, y.2, hd, List.length_append, Nat.add_sub_cancel_left]
            have hev1' : T.eval (trCast rfl a1
                (wordNTake k1.length (by rw [List.length_append]; exact Nat.le_add_right _ _) w1)
                (wordNTake k1'.length (by rw [hd, List.length_append]; exact Nat.le_add_right _ _) y))
                (List.zip (w1.1.drop k1.length ++ v1) (y.1.drop k1'.length ++ ws)) := by
              dsimp only [trCast]; rw [castD_rfl, list_zip_append _ _ _ _ hdl]
              exact (eval_transLeftQuotList T _ _ _).mp hev1
            have hlen1 : (w1.1.drop k1.length ++ v1).length = (y.1.drop k1'.length ++ ws).length := by
              simp only [List.length_append]; rw [hdl, hwslen]
            have hstep1 := ih1 k1 k1' rfl _ _ _ _ hlen1 hev1'
            rw [wordNTake_val, wordNTake_val] at hstep1
            rw [<- List.append_assoc (w1.1.take _), List.take_append_drop,
              <- List.append_assoc (y.1.take _), List.take_append_drop] at hstep1
            exact .trans hstep1 (ih2 k2 k2' rfl y w2 ws v2 (hwslen.trans hlen) hev2))
    _ _ _ _ hs

/-- **Proposition 7.6 (Forward Direction, Appendix C):** Every `TrPDS` computation `<p1, w1> =>_Tr <p2, w2>`
is witnessed by a `WPDSConfigStep` of `trpdsToWPDS T P` from `(p1, #^|w1|)` to `(p2, #^|w2|)` whose weight
at `(w1, w2)` accepts `(eps, eps)`. -/
theorem prop_7_6_forward {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma] (T : ClosedTransductionSet Gamma)
    (P : TrPDS Gamma T) {p1 p2 : P.P} {w1 w2 : List Gamma} (hc : TrPDSStep P p1 w1 p2 w2) :
    Exists fun a : (trpdsSemiring T).D (.proper (List.replicate w1.length ()) (List.replicate w2.length ())) =>
      WPDSConfigStep (trpdsToWPDS T P) p1 (List.replicate w1.length ()) p2 (List.replicate w2.length ()) a /\
      T.eval (a (.mk w1 (List.length_replicate ..).symm) (.mk w2 (List.length_replicate ..).symm)) [] := by
  match trpds_forward_aux T P hc with
  | .intro u1 (.intro u2 (.intro v1 (.intro v2 (.intro a' (.intro hs (.intro hev (.intro hlen (.intro hw1 hw2)))))))) =>
    have hsle : sigLe (.proper (repU u1) (repU u2)) (.proper (repU w1) (repU w2)) := by
      dsimp only [repU]
      rw [hw1, hw2, List.length_append, List.length_append, hlen, <- replicate_unit_add, <- replicate_unit_add]
      exact sigLe_proper_append _ _ (repU v2)
    refine .intro ((trpdsSemiring T).ext hsle a') (.intro (prop_5_4_backward hs hsle) ?_)
    dsimp only [trpdsSemiring, WeightStructure.toConvIndexedSemiring, WeightStructure.toExt, trpdsWeightStruct]
    rw [wordNTake_eq_of_append (mkW u1).2 (sigLe_proper_len_fst hsle) _ hw1,
      wordNTake_eq_of_append (mkW u2).2 (sigLe_proper_len_snd hsle) _ hw2]
    simp only [repU, List.length_replicate]; rw [hw1, hw2, list_drop_append_self, list_drop_append_self]
    exact (eval_transLeftQuotList T (List.zip v1 v2) _ []).mpr (by rw [List.append_nil]; exact hev)

/-- **Proposition 7.6 (Backward Direction, Appendix C):** Every `WPDSConfigStep` of `trpdsToWPDS T P`
from `(p1, #^|w1|)` to `(p2, #^|w2|)` whose weight at `(w1, w2)` accepts `(eps, eps)` projects to a
`TrPDS` computation `<p1, w1> =>_Tr <p2, w2>`. -/
theorem prop_7_6_backward {Gamma : Type} [DecidableEq Gamma] [FinAlpha Gamma] (T : ClosedTransductionSet Gamma)
    (P : TrPDS Gamma T) {p1 p2 : P.P} {w1 w2 : List Gamma}
    {a : (trpdsSemiring T).D (.proper (List.replicate w1.length ()) (List.replicate w2.length ()))}
    (hc : WPDSConfigStep (trpdsToWPDS T P) p1 (List.replicate w1.length ()) p2 (List.replicate w2.length ()) a)
    (ha : T.eval (a (.mk w1 (List.length_replicate ..).symm) (.mk w2 (List.length_replicate ..).symm)) []) :
    TrPDSStep P p1 w1 p2 w2 := by
  match prop_5_4_forward hc with
  | .intro s (.intro hle (.intro a' (.intro hs heq))) =>
    cases s with | top => exact False.elim hle | proper k1 k2 =>
    rw [heq] at ha
    dsimp only [trpdsSemiring, WeightStructure.toConvIndexedSemiring, WeightStructure.toExt, trpdsWeightStruct] at ha
    have hev := (eval_transLeftQuotList T (List.zip (w1.drop k1.length) (w2.drop k2.length)) _ []).mp ha
    rw [List.append_nil] at hev
    have hdl : (w1.drop k1.length).length = (w2.drop k2.length).length := by
      have hl := congrArg List.length (properSig_le_drop_eq (s1 := (k1, k2)) (s2 := (repU w1, repU w2)) hle)
      simp only [List.length_drop, repU, List.length_replicate] at hl
      simp only [List.length_drop]; exact hl
    have hstep := trpds_backward_aux T P hs k1 k2 rfl
      (wordNTake k1.length (sigLe_proper_len_fst hle) (mkW w1))
      (wordNTake k2.length (sigLe_proper_len_snd hle) (mkW w2))
      (w1.drop k1.length) (w2.drop k2.length) hdl (by dsimp only [trCast]; rw [castD_rfl]; exact hev)
    rw [wordNTake_val, wordNTake_val, List.take_append_drop, List.take_append_drop] at hstep; exact hstep

end PNP.Minamide16
