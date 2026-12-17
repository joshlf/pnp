/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BaudruDLMRT22RationallyAdditiveCore
import PNP.BaudruDLMRT22CountableKleeneCore

/-!
# Finite NFAs, Powerset Determinization, and Rational-Language Semirings (Baudru et al. 2022)

Independent pure-Lean formalization of:
1. Boolean NFAs (`BoolNFA`) with explicit subset determinization (`powersetDFA`) over `BoolVec n`,
   closing `IsRegular` under concatenation and Kleene star (`kleeneRegex_isRegular`).
2. The non-commutative rationally additive semiring `RatLang A` of regular languages over a
   finite alphabet `A` (Baudru et al. 2022, Section 2), supporting the constructive `M = (Int, +)`
   counterexample to literal `Lemma 13`.
-/

set_option autoImplicit false

namespace PNP.Baudru21

/-! ## Section 1: Boolean NFAs, Powerset DFA Determinization, and `kleeneRegex_isRegular` -/

/-- Fixed-length boolean vector supporting decidable equality and finite enumeration. -/
inductive BoolVec : Nat -> Type
  | nil : BoolVec 0
  | cons : Bool -> {n : Nat} -> BoolVec n -> BoolVec (n + 1)
  deriving DecidableEq

/-- Lookup entry `i : Fin n` in `BoolVec n`. -/
def BoolVec.get : {n : Nat} -> BoolVec n -> Fin n -> Bool
  | _ + 1, .cons b _, Fin.mk 0 _ => b
  | _ + 1, .cons _ v, Fin.mk (k + 1) h => v.get (Fin.mk k (Nat.lt_of_succ_lt_succ h))

/-- Construct `BoolVec n` from a boolean function `Fin n -> Bool`. -/
def BoolVec.ofFn : {n : Nat} -> (Fin n -> Bool) -> BoolVec n
  | 0, _ => .nil
  | n + 1, f => .cons (f (Fin.mk 0 (Nat.zero_lt_succ n))) (BoolVec.ofFn (fun i => f i.succ))

/-- Indexing `BoolVec.ofFn f` returns `f i`. -/
theorem BoolVec.get_ofFn {n : Nat} (f : Fin n -> Bool) (i : Fin n) :
    (BoolVec.ofFn f).get i = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih (fun x => f x.succ) j

private theorem nodup_map_vec {alpha beta : Type} {f : alpha -> beta}
    (hf : forall x y, f x = f y -> x = y) {xs : List alpha} (hn : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hc := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (ih hc.2))
    match List.mem_map.mp hm with
    | Exists.intro y (And.intro hym heq) => exact hc.1 (Eq.subst (hf y x heq) hym)

private def boolVecUniv : (n : Nat) -> List (BoolVec n)
  | 0 => [.nil]
  | n + 1 => (boolVecUniv n).map (BoolVec.cons false) ++ (boolVecUniv n).map (BoolVec.cons true)

private theorem mem_boolVecUniv {n : Nat} (v : BoolVec n) : Membership.mem (boolVecUniv n) v := by
  induction v with
  | nil => exact List.Mem.head _
  | @cons b k rest ih =>
    cases b with
    | false => exact List.mem_append_left _ (List.mem_map.mpr (Exists.intro rest (And.intro ih rfl)))
    | true => exact List.mem_append_right _ (List.mem_map.mpr (Exists.intro rest (And.intro ih rfl)))

private theorem nodup_boolVecUniv (n : Nat) : (boolVecUniv n).Nodup := by
  induction n with
  | zero => exact List.nodup_cons.mpr (And.intro (fun h => by cases h) List.nodup_nil)
  | succ k ih =>
    have h0 : ((boolVecUniv k).map (BoolVec.cons false)).Nodup :=
      nodup_map_vec (fun _ _ h => by injection h) ih
    have h1 : ((boolVecUniv k).map (BoolVec.cons true)).Nodup :=
      nodup_map_vec (fun _ _ h => by injection h) ih
    refine List.nodup_append.mpr (And.intro h0 (And.intro h1 (fun x hx y hy heq => ?_)))
    match List.mem_map.mp hx, List.mem_map.mp hy with
    | Exists.intro _ (And.intro _ hfx), Exists.intro _ (And.intro _ hfy) =>
      rw [<- hfx, <- hfy] at heq; cases heq

/-- `FinAlpha` instance for `BoolVec n`. -/
instance (n : Nat) : FinAlpha (BoolVec n) where
  univ := boolVecUniv n
  mem_univ := mem_boolVecUniv
  nodup_univ := nodup_boolVecUniv n

/-- Finite `eps`-free NFA over `Fin n` states with explicit empty-word acceptance bit `acceptEmpty`. -/
structure BoolNFA (A : Type) where
  n : Nat
  acceptEmpty : Bool
  init : Fin n -> Bool
  step : Fin n -> A -> Fin n -> Bool
  final : Fin n -> Bool
  disj : forall q : Fin n, init q = true -> final q = false

/-- Non-empty suffix acceptance from state `q` in a `BoolNFA`. -/
def BoolNFA.AcceptsFrom {A : Type} (N : BoolNFA A) (q : Fin N.n) : List A -> Prop
  | [] => N.final q = true
  | a :: as => Exists fun q' : Fin N.n => N.step q a q' = true /\ N.AcceptsFrom q' as

/-- Language accepted by a `BoolNFA`. -/
def BoolNFA.Accepts {A : Type} (N : BoolNFA A) : List A -> Prop
  | [] => N.acceptEmpty = true
  | a :: as => Exists fun q0 : Fin N.n => Exists fun q1 : Fin N.n =>
      N.init q0 = true /\ N.step q0 a q1 = true /\ N.AcceptsFrom q1 as

/-- Subset construction (`powersetDFA N`) determinizing `N : BoolNFA A`. -/
def BoolNFA.powersetDFA {A : Type} (N : BoolNFA A) : FinDFA A where
  Q := Option (BoolVec N.n)
  start := none
  step
    | none, a => some (BoolVec.ofFn (fun q' => (finList N.n).any (fun q0 => N.init q0 && N.step q0 a q')))
    | some v, a => some (BoolVec.ofFn (fun q' => (finList N.n).any (fun q => v.get q && N.step q a q')))
  accept
    | none => N.acceptEmpty
    | some v => (finList N.n).any (fun q => v.get q && N.final q)

private theorem powersetDFA_some_spec {A : Type} (N : BoolNFA A) (v : BoolVec N.n) (w : List A) :
    N.powersetDFA.accept (N.powersetDFA.run (some v) w) = true <->
      Exists fun q : Fin N.n => v.get q = true /\ N.AcceptsFrom q w := by
  induction w generalizing v with
  | nil =>
    simp only [FinDFA.run, BoolNFA.powersetDFA, BoolNFA.AcceptsFrom, List.any_eq_true, Bool.and_eq_true]
    exact Iff.intro
      (fun h => match h with | Exists.intro q (And.intro _ hq) => Exists.intro q hq)
      (fun h => match h with | Exists.intro q hq => Exists.intro q (And.intro (mem_finList q) hq))
  | cons a as ih =>
    let v' : BoolVec N.n :=
      BoolVec.ofFn (fun q' => (finList N.n).any (fun q => v.get q && N.step q a q'))
    have hst : N.powersetDFA.run (some v) (a :: as) = N.powersetDFA.run (some v') as := rfl
    change N.powersetDFA.accept (N.powersetDFA.run (some v) (a :: as)) = true <-> _
    rw [hst, ih]
    dsimp only [v']
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Exists.intro q' (And.intro hv' has) =>
        rw [BoolVec.get_ofFn] at hv'
        match List.any_eq_true.mp hv' with
        | Exists.intro q (And.intro _ hqs) =>
          have hqb := Bool.and_eq_true _ _ |>.mp hqs
          exact Exists.intro q (And.intro hqb.1 (Exists.intro q' (And.intro hqb.2 has)))
    . match h with
      | Exists.intro q (And.intro hq (Exists.intro q' (And.intro hst has))) =>
        refine Exists.intro q' (And.intro ?_ has)
        rw [BoolVec.get_ofFn]
        exact List.any_eq_true.mpr (Exists.intro q (And.intro (mem_finList q)
          (Bool.and_eq_true _ _ |>.mpr (And.intro hq hst))))

/-- Determinization correctness: `N.powersetDFA` accepts the exact language of `N`. -/
theorem BoolNFA.powersetDFA_spec {A : Type} (N : BoolNFA A) (w : List A) :
    N.powersetDFA.Accepts w <-> N.Accepts w := by
  cases w with
  | nil => rfl
  | cons a as =>
    let v' : BoolVec N.n :=
      BoolVec.ofFn (fun q' => (finList N.n).any (fun q0 => N.init q0 && N.step q0 a q'))
    have hst : N.powersetDFA.run none (a :: as) = N.powersetDFA.run (some v') as := rfl
    change N.powersetDFA.accept (N.powersetDFA.run none (a :: as)) = true <-> _
    rw [hst, powersetDFA_some_spec]
    dsimp only [v', BoolNFA.Accepts]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Exists.intro q1 (And.intro hv has) =>
        rw [BoolVec.get_ofFn] at hv
        match List.any_eq_true.mp hv with
        | Exists.intro q0 (And.intro _ hqs) =>
          have hqb := Bool.and_eq_true _ _ |>.mp hqs
          exact Exists.intro q0 (Exists.intro q1 (And.intro hqb.1 (And.intro hqb.2 has)))
    . match h with
      | Exists.intro q0 (Exists.intro q1 (And.intro hi (And.intro hst has))) =>
        refine Exists.intro q1 (And.intro ?_ has)
        rw [BoolVec.get_ofFn]
        exact List.any_eq_true.mpr (Exists.intro q0 (And.intro (mem_finList q0)
          (Bool.and_eq_true _ _ |>.mpr (And.intro hi hst))))

/-- Every `BoolNFA` recognizes a regular language. -/
theorem isRegular_of_boolNFA {A : Type} (N : BoolNFA A) : IsRegular N.Accepts :=
  Exists.intro N.powersetDFA (fun w => (N.powersetDFA_spec w).symm)

private def finInl {n1 n2 : Nat} (i : Fin n1) : Fin (n1 + n2) :=
  Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _))

private def finInr {n1 n2 : Nat} (j : Fin n2) : Fin (n1 + n2) :=
  Fin.mk (n1 + j.val) (Nat.add_lt_add_left j.isLt n1)

private def finSplit {n1 n2 : Nat} (x : Fin (n1 + n2)) : Sum (Fin n1) (Fin n2) :=
  if h : x.val < n1 then Sum.inl (Fin.mk x.val h) else Sum.inr (Fin.mk (x.val - n1) (by omega))

private theorem finSplit_finInl {n1 n2 : Nat} (i : Fin n1) : finSplit (finInl (n2 := n2) i) = Sum.inl i := by
  simp [finSplit, finInl, i.isLt]

private theorem finSplit_finInr {n1 n2 : Nat} (j : Fin n2) : finSplit (finInr (n1 := n1) j) = Sum.inr j := by
  have hnot : Not (n1 + j.val < n1) := by omega
  simp [finSplit, finInr, hnot]

private theorem eq_finInl_of_finSplit {n1 n2 : Nat} {x : Fin (n1 + n2)} {i : Fin n1}
    (h : finSplit x = Sum.inl i) : x = finInl i := by
  simp only [finSplit] at h; split at h
  . have hv := congrArg Fin.val (Sum.inl.inj h); exact Fin.ext hv
  . cases h

private theorem eq_finInr_of_finSplit {n1 n2 : Nat} {x : Fin (n1 + n2)} {j : Fin n2}
    (h : finSplit x = Sum.inr j) : x = finInr j := by
  simp only [finSplit] at h; split at h
  . cases h
  . have hv := congrArg Fin.val (Sum.inr.inj h); dsimp only at hv
    exact Fin.ext (by dsimp [finInr]; omega)

/-- Concatenation NFA `nfaCat N1 N2` over `Fin (N1.n + N2.n)`. -/
def nfaCat {A : Type} (N1 N2 : BoolNFA A) : BoolNFA A where
  n := N1.n + N2.n
  acceptEmpty := N1.acceptEmpty && N2.acceptEmpty
  init x := match finSplit x with | .inl i => N1.init i | .inr j => N1.acceptEmpty && N2.init j
  step x a y := match finSplit x, finSplit y with
    | .inl i, .inl i' => N1.step i a i'
    | .inl i, .inr j' => (finList N1.n).any (fun pf => N1.step i a pf && N1.final pf) && N2.init j'
    | .inr j, .inr j' => N2.step j a j'
    | .inr _, .inl _ => false
  final x := match finSplit x with | .inl i => N1.final i && N2.acceptEmpty | .inr j => N2.final j
  disj x h := by
    cases hx : finSplit x with
    | inl i => rw [hx] at h; simp [N1.disj i h]
    | inr j =>
      rw [hx] at h
      have h2 := (Bool.and_eq_true _ _).mp h
      exact N2.disj j h2.2

/-- Kleene-star NFA `nfaStar N` over `Fin N.n`. -/
def nfaStar {A : Type} (N : BoolNFA A) : BoolNFA A where
  n := N.n
  acceptEmpty := true
  init := N.init
  step q a q' := N.step q a q' || ((finList N.n).any (fun pf => N.step q a pf && N.final pf) && N.init q')
  final := N.final
  disj := N.disj

private theorem nfaCat_from_inr {A : Type} (N1 N2 : BoolNFA A) (j : Fin N2.n) (w : List A) :
    (nfaCat N1 N2).AcceptsFrom (finInr j) w <-> N2.AcceptsFrom j w := by
  induction w generalizing j with
  | nil => simp [BoolNFA.AcceptsFrom, nfaCat, finSplit_finInr]
  | cons a as ih =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Exists.intro y (And.intro hst has) =>
        dsimp only [nfaCat] at hst; rw [finSplit_finInr] at hst
        cases hy : finSplit y with
        | inl i' => rw [hy] at hst; cases hst
        | inr j' =>
          rw [hy] at hst
          have hy' : y = finInr j' := eq_finInr_of_finSplit hy
          subst hy'; exact Exists.intro j' (And.intro hst ((ih j').mp has))
    . match h with
      | Exists.intro j' (And.intro hst has) =>
        refine Exists.intro (finInr j') (And.intro ?_ ((ih j').mpr has))
        dsimp only [nfaCat]; rw [finSplit_finInr, finSplit_finInr]; exact hst

private theorem nfaCat_from_inl {A : Type} (N1 N2 : BoolNFA A) (i : Fin N1.n) (w : List A) :
    (nfaCat N1 N2).AcceptsFrom (finInl i) w <->
      (N1.AcceptsFrom i w /\ N2.acceptEmpty = true) \/
      Exists fun u => Exists fun v => Not (u = []) /\ Not (v = []) /\ u ++ v = w /\
        N1.AcceptsFrom i u /\ N2.Accepts v := by
  induction w generalizing i with
  | nil =>
    simp only [BoolNFA.AcceptsFrom, nfaCat, finSplit_finInl, Bool.and_eq_true]
    refine Iff.intro (fun h => Or.inl h) (fun h => ?_)
    cases h with
    | inl hl => exact hl
    | inr hr =>
      match hr with
      | Exists.intro u (Exists.intro _ (And.intro hu (And.intro _ (And.intro hc _)))) =>
        cases u with
        | nil => exact False.elim (hu rfl)
        | cons _ _ => cases hc
  | cons a as ih =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Exists.intro y (And.intro hst has) =>
        dsimp only [nfaCat] at hst; rw [finSplit_finInl] at hst
        cases hy : finSplit y with
        | inl i' =>
          rw [hy] at hst
          have hy' : y = finInl i' := eq_finInl_of_finSplit hy
          subst hy'
          cases (ih i').mp has with
          | inl hl => exact Or.inl (And.intro (Exists.intro i' (And.intro hst hl.1)) hl.2)
          | inr hr =>
            match hr with
            | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv (And.intro hc (And.intro h1 h2))))) =>
              exact Or.inr (Exists.intro (a :: u) (Exists.intro v
                (And.intro (by simp) (And.intro hv (And.intro (by simp [hc])
                  (And.intro (Exists.intro i' (And.intro hst h1)) h2))))))
        | inr j' =>
          rw [hy] at hst
          have hy' : y = finInr j' := eq_finInr_of_finSplit hy
          subst hy'
          have hpb := (Bool.and_eq_true _ _).mp hst
          match List.any_eq_true.mp hpb.1 with
          | Exists.intro pf (And.intro _ hpf) =>
            have hpfb := (Bool.and_eq_true _ _).mp hpf
            have hn2 := (nfaCat_from_inr N1 N2 j' as).mp has
            cases as with
            | nil => exact False.elim (Bool.noConfusion ((N2.disj j' hpb.2).symm.trans hn2))
            | cons b bs =>
              match hn2 with
              | Exists.intro q1 (And.intro hst2 has2) =>
                exact Or.inr (Exists.intro [a] (Exists.intro (b :: bs)
                  (And.intro (by simp) (And.intro (by simp) (And.intro rfl
                    (And.intro (Exists.intro pf hpfb)
                      (Exists.intro j' (Exists.intro q1 (And.intro hpb.2 (And.intro hst2 has2))))))))))
    . cases h with
      | inl hl =>
        match hl.1 with
        | Exists.intro i' (And.intro hst has) =>
          refine Exists.intro (finInl i') (And.intro ?_ ((ih i').mpr (Or.inl (And.intro has hl.2))))
          dsimp only [nfaCat]; rw [finSplit_finInl, finSplit_finInl]; exact hst
      | inr hr =>
        match hr with
        | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv (And.intro hc (And.intro h1 h2))))) =>
          cases u with
          | nil => exact False.elim (hu rfl)
          | cons a' u' =>
            simp only [List.cons_append] at hc; injection hc with haa htl
            subst haa
            match h1 with
            | Exists.intro i' (And.intro hst1 has1) =>
              cases u' with
              | nil =>
                cases v with
                | nil => exact False.elim (hv rfl)
                | cons b bs =>
                  rw [List.nil_append] at htl; subst htl
                  match h2 with
                  | Exists.intro q0 (Exists.intro q1 (And.intro hq0 (And.intro hst2 has2))) =>
                    refine Exists.intro (finInr q0) (And.intro ?_ ((nfaCat_from_inr N1 N2 q0 (b :: bs)).mpr
                      (Exists.intro q1 (And.intro hst2 has2))))
                    dsimp only [nfaCat]; rw [finSplit_finInl, finSplit_finInr]
                    exact (Bool.and_eq_true _ _).mpr (And.intro
                      (List.any_eq_true.mpr (Exists.intro i' (And.intro (mem_finList i')
                        ((Bool.and_eq_true _ _).mpr (And.intro hst1 has1))))) hq0)
              | cons c cs =>
                refine Exists.intro (finInl i') (And.intro ?_ ((ih i').mpr (Or.inr
                  (Exists.intro (c :: cs) (Exists.intro v
                    (And.intro (by simp) (And.intro hv (And.intro htl (And.intro has1 h2)))))))))
                dsimp only [nfaCat]; rw [finSplit_finInl, finSplit_finInl]; exact hst1

/-- Correctness of `nfaCat N1 N2`. -/
theorem nfaCat_spec {A : Type} (N1 N2 : BoolNFA A) (w : List A) :
    (nfaCat N1 N2).Accepts w <-> Exists fun p : Prod (List A) (List A) =>
      p.1 ++ p.2 = w /\ N1.Accepts p.1 /\ N2.Accepts p.2 := by
  cases w with
  | nil =>
    refine Iff.intro (fun h => Exists.intro ([], []) (And.intro rfl ((Bool.and_eq_true _ _).mp h)))
      (fun h => match h with
        | Exists.intro (u, v) (And.intro hc (And.intro h1 h2)) => by
          cases u with
          | cons _ _ => cases hc
          | nil => cases v with
            | cons _ _ => cases hc
            | nil => exact (Bool.and_eq_true _ _).mpr (And.intro h1 h2))
  | cons a as =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Exists.intro x0 (Exists.intro x1 (And.intro hi (And.intro hst has))) =>
        cases hx0 : finSplit x0 with
        | inl i0 =>
          dsimp only [nfaCat] at hi hst; rw [hx0] at hi hst
          cases hx1 : finSplit x1 with
          | inl i1 =>
            rw [hx1] at hst
            have hx1' : x1 = finInl i1 := eq_finInl_of_finSplit hx1
            subst hx1'
            cases (nfaCat_from_inl N1 N2 i1 as).mp has with
            | inl hl =>
              exact Exists.intro (a :: as, []) (And.intro (by simp)
                (And.intro (Exists.intro i0 (Exists.intro i1 (And.intro hi (And.intro hst hl.1)))) hl.2))
            | inr hr =>
              match hr with
              | Exists.intro u (Exists.intro v (And.intro _ (And.intro _ (And.intro hc (And.intro h1 h2))))) =>
                exact Exists.intro (a :: u, v) (And.intro (by simp [hc])
                  (And.intro (Exists.intro i0 (Exists.intro i1 (And.intro hi (And.intro hst h1)))) h2))
          | inr j1 =>
            rw [hx1] at hst
            have hx1' : x1 = finInr j1 := eq_finInr_of_finSplit hx1
            subst hx1'
            have hpb := (Bool.and_eq_true _ _).mp hst
            match List.any_eq_true.mp hpb.1 with
            | Exists.intro pf (And.intro _ hpf) =>
              have hpfb := (Bool.and_eq_true _ _).mp hpf
              have hn2 := (nfaCat_from_inr N1 N2 j1 as).mp has
              cases as with
              | nil => exact False.elim (Bool.noConfusion ((N2.disj j1 hpb.2).symm.trans hn2))
              | cons b bs =>
                match hn2 with
                | Exists.intro q1 (And.intro hst2 has2) =>
                  exact Exists.intro ([a], b :: bs) (And.intro rfl
                    (And.intro (Exists.intro i0 (Exists.intro pf (And.intro hi hpfb)))
                      (Exists.intro j1 (Exists.intro q1 (And.intro hpb.2 (And.intro hst2 has2))))))
        | inr j0 =>
          dsimp only [nfaCat] at hi hst; rw [hx0] at hi hst
          have hba := (Bool.and_eq_true _ _).mp hi
          cases hx1 : finSplit x1 with
          | inl _ => rw [hx1] at hst; cases hst
          | inr j1 =>
            rw [hx1] at hst
            have hx1' : x1 = finInr j1 := eq_finInr_of_finSplit hx1
            subst hx1'
            exact Exists.intro ([], a :: as) (And.intro rfl (And.intro hba.1
              (Exists.intro j0 (Exists.intro j1 (And.intro hba.2
                (And.intro hst ((nfaCat_from_inr N1 N2 j1 as).mp has)))))))
    . match h with
      | Exists.intro (u, v) (And.intro hc (And.intro h1 h2)) =>
        cases u with
        | nil =>
          rw [List.nil_append] at hc; subst hc
          match h2 with
          | Exists.intro q0 (Exists.intro q1 (And.intro hq0 (And.intro hst has))) =>
            refine Exists.intro (finInr q0) (Exists.intro (finInr q1) (And.intro ?_ (And.intro ?_ ?_)))
            . dsimp only [nfaCat]; rw [finSplit_finInr]
              exact (Bool.and_eq_true _ _).mpr (And.intro h1 hq0)
            . dsimp only [nfaCat]; rw [finSplit_finInr, finSplit_finInr]; exact hst
            . exact (nfaCat_from_inr N1 N2 q1 as).mpr has
        | cons a' u' =>
          simp only [List.cons_append] at hc; injection hc with haa htl
          subst haa
          match h1 with
          | Exists.intro p0 (Exists.intro p1 (And.intro hp0 (And.intro hst1 has1))) =>
            cases u' with
            | nil =>
              cases v with
              | nil =>
                rw [List.nil_append] at htl; subst htl
                refine Exists.intro (finInl p0) (Exists.intro (finInl p1) (And.intro ?_ (And.intro ?_ ?_)))
                . dsimp only [nfaCat]; rw [finSplit_finInl]; exact hp0
                . dsimp only [nfaCat]; rw [finSplit_finInl, finSplit_finInl]; exact hst1
                . exact (nfaCat_from_inl N1 N2 p1 []).mpr (Or.inl (And.intro has1 h2))
              | cons b bs =>
                rw [List.nil_append] at htl; subst htl
                match h2 with
                | Exists.intro q0 (Exists.intro q1 (And.intro hq0 (And.intro hst2 has2))) =>
                  refine Exists.intro (finInl p0) (Exists.intro (finInr q0) (And.intro ?_ (And.intro ?_ ?_)))
                  . dsimp only [nfaCat]; rw [finSplit_finInl]; exact hp0
                  . dsimp only [nfaCat]; rw [finSplit_finInl, finSplit_finInr]
                    exact (Bool.and_eq_true _ _).mpr (And.intro
                      (List.any_eq_true.mpr (Exists.intro p1 (And.intro (mem_finList p1)
                        ((Bool.and_eq_true _ _).mpr (And.intro hst1 has1))))) hq0)
                  . exact (nfaCat_from_inr N1 N2 q0 (b :: bs)).mpr (Exists.intro q1 (And.intro hst2 has2))
            | cons c cs =>
              cases v with
              | nil =>
                rw [List.append_nil] at htl; subst htl
                refine Exists.intro (finInl p0) (Exists.intro (finInl p1) (And.intro ?_ (And.intro ?_ ?_)))
                . dsimp only [nfaCat]; rw [finSplit_finInl]; exact hp0
                . dsimp only [nfaCat]; rw [finSplit_finInl, finSplit_finInl]; exact hst1
                . exact (nfaCat_from_inl N1 N2 p1 (c :: cs)).mpr (Or.inl (And.intro has1 h2))
              | cons b bs =>
                refine Exists.intro (finInl p0) (Exists.intro (finInl p1) (And.intro ?_ (And.intro ?_ ?_)))
                . dsimp only [nfaCat]; rw [finSplit_finInl]; exact hp0
                . dsimp only [nfaCat]; rw [finSplit_finInl, finSplit_finInl]; exact hst1
                . exact (nfaCat_from_inl N1 N2 p1 as).mpr (Or.inr
                    (Exists.intro (c :: cs) (Exists.intro (b :: bs)
                      (And.intro (by simp) (And.intro (by simp) (And.intro htl (And.intro has1 h2)))))))

private inductive StarBlocks {A : Type} (P : List A -> Prop) : List A -> Prop
  | nil : StarBlocks P []
  | cons (u v : List A) : Not (u = []) -> P u -> StarBlocks P v -> StarBlocks P (u ++ v)

private theorem starBlocks_of_flatten {A : Type} (P : List A -> Prop) (xs : List (List A))
    (hmem : forall u, Membership.mem xs u -> P u) : StarBlocks P xs.flatten := by
  induction xs with
  | nil => exact StarBlocks.nil
  | cons u xs ih =>
    have ih' := ih (fun x hx => hmem x (List.Mem.tail _ hx))
    cases u with
    | nil => exact ih'
    | cons a as => exact StarBlocks.cons (a :: as) xs.flatten (by simp) (hmem _ (List.Mem.head _)) ih'

private theorem starBlocks_iff_flatten {A : Type} (P : List A -> Prop) (w : List A) :
    StarBlocks P w <->
      Exists fun xs : List (List A) => xs.flatten = w /\ forall u, Membership.mem xs u -> P u := by
  refine Iff.intro (fun hs => ?_) (fun h => ?_)
  . induction hs with
    | nil => exact Exists.intro [] (And.intro rfl (fun _ hm => by cases hm))
    | cons u v _ hu _ ih =>
      match ih with
      | Exists.intro xs (And.intro hf hmem) =>
        refine Exists.intro (u :: xs) (And.intro (by simp [List.flatten, hf]) (fun x hx => ?_))
        cases hx with | head => exact hu | tail _ ht => exact hmem x ht
  . match h with
    | Exists.intro xs (And.intro hf hmem) => subst hf; exact starBlocks_of_flatten P xs hmem

private theorem starBlocks_cons_inv_aux {A : Type} {P : List A -> Prop} {w : List A} (h : StarBlocks P w) :
    forall a as, w = a :: as ->
      Exists fun u => Exists fun v => Not (u = []) /\ u ++ v = a :: as /\ P u /\ StarBlocks P v := by
  cases h with
  | nil => intro _ _ hc; cases hc
  | cons u v hu hpu hv =>
    intro _ _ hc
    exact Exists.intro u (Exists.intro v (And.intro hu (And.intro hc (And.intro hpu hv))))

private theorem starBlocks_cons_inv {A : Type} {P : List A -> Prop} {a : A} {as : List A}
    (h : StarBlocks P (a :: as)) :
    Exists fun u => Exists fun v => Not (u = []) /\ u ++ v = a :: as /\ P u /\ StarBlocks P v :=
  starBlocks_cons_inv_aux h a as rfl

private theorem nfaStar_from_iff {A : Type} (N : BoolNFA A) (q : Fin N.n) (w : List A) :
    (nfaStar N).AcceptsFrom q w <->
      (w = [] /\ N.final q = true) \/
      Exists fun u => Exists fun v => Not (u = []) /\ u ++ v = w /\
        N.AcceptsFrom q u /\ StarBlocks N.Accepts v := by
  induction w generalizing q with
  | nil =>
    simp only [BoolNFA.AcceptsFrom, nfaStar]
    refine Iff.intro (fun h => Or.inl (And.intro trivial h)) (fun h => ?_)
    cases h with
    | inl hl => exact hl.2
    | inr hr =>
      match hr with
      | Exists.intro u (Exists.intro _ (And.intro hu (And.intro hc _))) =>
        cases u with | nil => exact False.elim (hu rfl) | cons _ _ => cases hc
  | cons a as ih =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Exists.intro q' (And.intro hst has) =>
        dsimp only [nfaStar] at hst
        cases (Bool.or_eq_true _ _).mp hst with
        | inl hstep =>
          cases (ih q').mp has with
          | inl hl =>
            refine Or.inr (Exists.intro [a] (Exists.intro []
              (And.intro (by simp) (And.intro (by simp [hl.1]) ?_))))
            exact And.intro (Exists.intro q' (And.intro hstep hl.2)) StarBlocks.nil
          | inr hr =>
            match hr with
            | Exists.intro u' (Exists.intro v' (And.intro _ (And.intro hc' (And.intro hu' hv')))) =>
              exact Or.inr (Exists.intro (a :: u') (Exists.intro v'
                (And.intro (by simp) (And.intro (by simp [hc'])
                  (And.intro (Exists.intro q' (And.intro hstep hu')) hv')))))
        | inr hjump =>
          have hb := (Bool.and_eq_true _ _).mp hjump
          match List.any_eq_true.mp hb.1 with
          | Exists.intro pf (And.intro _ hpf) =>
            have hpfb := (Bool.and_eq_true _ _).mp hpf
            cases (ih q').mp has with
            | inl hl => exact False.elim (Bool.noConfusion ((N.disj q' hb.2).symm.trans hl.2))
            | inr hr =>
              match hr with
              | Exists.intro u' (Exists.intro v' (And.intro hu' (And.intro hc' (And.intro hu_acc hv')))) =>
                cases u' with
                | nil => exact False.elim (hu' rfl)
                | cons b u'' =>
                  match hu_acc with
                  | Exists.intro q2 (And.intro hst2 has2) =>
                    exact Or.inr (Exists.intro [a] (Exists.intro ((b :: u'') ++ v')
                      (And.intro (by simp) (And.intro (by simp [hc'])
                        (And.intro (Exists.intro pf hpfb)
                          (StarBlocks.cons (b :: u'') v' (by simp)
                            (Exists.intro q' (Exists.intro q2 (And.intro hb.2 (And.intro hst2 has2)))) hv'))))))
    . cases h with
      | inl hl => cases hl.1
      | inr hr =>
        match hr with
        | Exists.intro u (Exists.intro v (And.intro hu (And.intro hc (And.intro hacc hsb)))) =>
          cases u with
          | nil => exact False.elim (hu rfl)
          | cons a' u' =>
            simp only [List.cons_append] at hc; injection hc with haa htl; subst haa
            match hacc with
            | Exists.intro q1 (And.intro hst1 has1) =>
              cases u' with
              | nil =>
                rw [List.nil_append] at htl; subst htl
                cases hsb with
                | nil =>
                  refine Exists.intro q1 (And.intro ?_ ((ih q1).mpr (Or.inl (And.intro rfl has1))))
                  dsimp only [nfaStar]; exact (Bool.or_eq_true _ _).mpr (Or.inl hst1)
                | cons u2 v2 hu2 hu2_acc hv2 =>
                  cases u2 with
                  | nil => exact False.elim (hu2 rfl)
                  | cons b bs =>
                    match hu2_acc with
                    | Exists.intro q0 (Exists.intro q2 (And.intro hq0 (And.intro hst2 has2))) =>
                      refine Exists.intro q0 (And.intro ?_ ((ih q0).mpr (Or.inr
                        (Exists.intro (b :: bs) (Exists.intro v2 (And.intro (by simp)
                          (And.intro rfl (And.intro (Exists.intro q2 (And.intro hst2 has2)) hv2))))))))
                      dsimp only [nfaStar]; refine (Bool.or_eq_true _ _).mpr (Or.inr ?_)
                      exact (Bool.and_eq_true _ _).mpr (And.intro
                        (List.any_eq_true.mpr (Exists.intro q1 (And.intro (mem_finList q1)
                          ((Bool.and_eq_true _ _).mpr (And.intro hst1 has1))))) hq0)
              | cons c cs =>
                refine Exists.intro q1 (And.intro ?_ ((ih q1).mpr (Or.inr
                  (Exists.intro (c :: cs) (Exists.intro v
                    (And.intro (by simp) (And.intro htl (And.intro has1 hsb))))))))
                dsimp only [nfaStar]; exact (Bool.or_eq_true _ _).mpr (Or.inl hst1)

/-- Correctness of `nfaStar N`. -/
theorem nfaStar_spec {A : Type} (N : BoolNFA A) (w : List A) :
    (nfaStar N).Accepts w <->
      Exists fun xs : List (List A) => xs.flatten = w /\ forall u, Membership.mem xs u -> N.Accepts u := by
  rw [<- starBlocks_iff_flatten N.Accepts w]
  cases w with
  | nil =>
    exact Iff.intro (fun _ => StarBlocks.nil) (fun _ => rfl)
  | cons a as =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Exists.intro q0 (Exists.intro q1 (And.intro hq0 (And.intro hst has))) =>
        dsimp only [nfaStar] at hq0 hst
        cases (Bool.or_eq_true _ _).mp hst with
        | inl hstep =>
          cases (nfaStar_from_iff N q1 as).mp has with
          | inl hl =>
            rw [hl.1]
            exact StarBlocks.cons [a] [] (by simp)
              (Exists.intro q0 (Exists.intro q1 (And.intro hq0 (And.intro hstep hl.2)))) StarBlocks.nil
          | inr hr =>
            match hr with
            | Exists.intro u (Exists.intro v (And.intro _ (And.intro hc (And.intro hacc hsb)))) =>
              rw [<- hc]
              exact StarBlocks.cons (a :: u) v (by simp)
                (Exists.intro q0 (Exists.intro q1 (And.intro hq0 (And.intro hstep hacc)))) hsb
        | inr hjump =>
          have hb := (Bool.and_eq_true _ _).mp hjump
          match List.any_eq_true.mp hb.1 with
          | Exists.intro pf (And.intro _ hpf) =>
            have hpfb := (Bool.and_eq_true _ _).mp hpf
            cases (nfaStar_from_iff N q1 as).mp has with
            | inl hl => exact False.elim (Bool.noConfusion ((N.disj q1 hb.2).symm.trans hl.2))
            | inr hr =>
              match hr with
              | Exists.intro u (Exists.intro v (And.intro hu (And.intro hc (And.intro hacc hsb)))) =>
                cases u with
                | nil => exact False.elim (hu rfl)
                | cons b bs =>
                  match hacc with
                  | Exists.intro q2 (And.intro hst2 has2) =>
                    rw [<- hc]
                    exact StarBlocks.cons [a] ((b :: bs) ++ v) (by simp)
                      (Exists.intro q0 (Exists.intro pf (And.intro hq0 hpfb)))
                      (StarBlocks.cons (b :: bs) v (by simp)
                        (Exists.intro q1 (Exists.intro q2 (And.intro hb.2 (And.intro hst2 has2)))) hsb)
    . match starBlocks_cons_inv h with
      | Exists.intro u (Exists.intro v (And.intro hu (And.intro hc (And.intro hu_acc hv)))) =>
        cases u with
        | nil => exact False.elim (hu rfl)
        | cons a' u' =>
          simp only [List.cons_append] at hc; injection hc with haa htl; subst haa
          match hu_acc with
          | Exists.intro q0 (Exists.intro q1 (And.intro hq0 (And.intro hst1 has1))) =>
            cases u' with
            | nil =>
              rw [List.nil_append] at htl; subst htl
              cases hv with
              | nil =>
                refine Exists.intro q0 (Exists.intro q1 (And.intro hq0 (And.intro ?_ ?_)))
                . dsimp only [nfaStar]; exact (Bool.or_eq_true _ _).mpr (Or.inl hst1)
                . exact (nfaStar_from_iff N q1 []).mpr (Or.inl (And.intro rfl has1))
              | cons u2 v2 hu2 hu2_acc hv2 =>
                cases u2 with
                | nil => exact False.elim (hu2 rfl)
                | cons b bs =>
                  match hu2_acc with
                  | Exists.intro q0' (Exists.intro q2 (And.intro hq0' (And.intro hst2 has2))) =>
                    refine Exists.intro q0 (Exists.intro q0' (And.intro hq0 (And.intro ?_ ?_)))
                    . dsimp only [nfaStar]; refine (Bool.or_eq_true _ _).mpr (Or.inr ?_)
                      exact (Bool.and_eq_true _ _).mpr (And.intro
                        (List.any_eq_true.mpr (Exists.intro q1 (And.intro (mem_finList q1)
                          ((Bool.and_eq_true _ _).mpr (And.intro hst1 has1))))) hq0')
                    . exact (nfaStar_from_iff N q0' ((b :: bs) ++ v2)).mpr (Or.inr
                        (Exists.intro (b :: bs) (Exists.intro v2 (And.intro (by simp)
                          (And.intro rfl (And.intro (Exists.intro q2 (And.intro hst2 has2)) hv2))))))
            | cons c cs =>
              refine Exists.intro q0 (Exists.intro q1 (And.intro hq0 (And.intro ?_ ?_)))
              . dsimp only [nfaStar]; exact (Bool.or_eq_true _ _).mpr (Or.inl hst1)
              . exact (nfaStar_from_iff N q1 as).mpr (Or.inr
                  (Exists.intro (c :: cs) (Exists.intro v (And.intro (by simp)
                    (And.intro htl (And.intro has1 hv))))))

private def nfaEmpty (A : Type) : BoolNFA A where
  n := 0; acceptEmpty := false; init := Fin.elim0
  step q := Fin.elim0 q; final := Fin.elim0; disj q _ := Fin.elim0 q

private def nfaEps (A : Type) : BoolNFA A where
  n := 0; acceptEmpty := true; init := Fin.elim0
  step q := Fin.elim0 q; final := Fin.elim0; disj q _ := Fin.elim0 q

private def nfaAtom {A : Type} [DecidableEq A] (a : A) : BoolNFA A where
  n := 2; acceptEmpty := false
  init q := decide (q.val = 0)
  step q x q' := decide (q.val = 0) && decide (x = a) && decide (q'.val = 1)
  final q := decide (q.val = 1)
  disj q h := by have hv := of_decide_eq_true h; simp [hv]

private def listGetAt {alpha : Type} : (xs : List alpha) -> Fin xs.length -> alpha
  | x :: _, Fin.mk 0 _ => x
  | _ :: xs, Fin.mk (k + 1) h => listGetAt xs (Fin.mk k (Nat.lt_of_succ_lt_succ h))

private def listIdxOf {alpha : Type} [DecidableEq alpha] : List alpha -> alpha -> Nat
  | [], _ => 0
  | x :: xs, y => if y = x then 0 else listIdxOf xs y + 1

private theorem listIdxOf_lt {alpha : Type} [DecidableEq alpha] (xs : List alpha) (y : alpha)
    (hy : Membership.mem xs y) : listIdxOf xs y < xs.length := by
  induction xs with
  | nil => cases hy
  | cons x xs ih =>
    simp only [listIdxOf, List.length_cons]
    split
    . exact Nat.zero_lt_succ _
    . next hne =>
      cases hy with | head => exact False.elim (hne rfl) | tail _ ht => exact Nat.succ_lt_succ (ih ht)

private theorem listGetAt_idxOf {alpha : Type} [DecidableEq alpha] (xs : List alpha) (y : alpha)
    (hy : Membership.mem xs y) : listGetAt xs (Fin.mk (listIdxOf xs y) (listIdxOf_lt xs y hy)) = y := by
  induction xs with
  | nil => cases hy
  | cons x xs ih =>
    simp only [listIdxOf]
    split
    . next heq => exact heq.symm
    . next hne =>
      cases hy with
      | head => exact False.elim (hne rfl)
      | tail _ ht => exact ih ht

/-- Convert any `FinDFA A` to an equivalent `BoolNFA A`. -/
def dfaToBoolNFA {A : Type} (D : FinDFA A) : BoolNFA A where
  n := 1 + (FinAlpha.univ : List D.Q).length
  acceptEmpty := D.accept D.start
  init x := match finSplit x with | .inl _ => true | .inr _ => false
  step x a y := match finSplit x, finSplit y with
    | .inl _, .inr j => decide (listGetAt FinAlpha.univ j = D.step D.start a)
    | .inr i, .inr j => decide (listGetAt FinAlpha.univ j = D.step (listGetAt FinAlpha.univ i) a)
    | _, .inl _ => false
  final x := match finSplit x with
    | .inl _ => false
    | .inr i => D.accept (listGetAt FinAlpha.univ i)
  disj x h := by
    cases hx : finSplit x with
    | inl i => simp
    | inr j => rw [hx] at h; cases h

private theorem dfaToBoolNFA_inr_spec {A : Type} (D : FinDFA A)
    (i : Fin (FinAlpha.univ : List D.Q).length) (w : List A) :
    (dfaToBoolNFA D).AcceptsFrom (finInr i) w <-> D.accept (D.run (listGetAt FinAlpha.univ i) w) = true := by
  induction w generalizing i with
  | nil => simp [BoolNFA.AcceptsFrom, dfaToBoolNFA, finSplit_finInr, FinDFA.run]
  | cons a as ih =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Exists.intro y (And.intro hst has) =>
        dsimp only [dfaToBoolNFA] at hst; rw [finSplit_finInr] at hst
        cases hy : finSplit y with
        | inl _ => rw [hy] at hst; cases hst
        | inr j =>
          rw [hy] at hst
          have hy' : y = finInr j := eq_finInr_of_finSplit hy
          subst hy'
          have hq := (ih j).mp has
          rw [of_decide_eq_true hst] at hq
          exact hq
    . let q' := D.step (listGetAt FinAlpha.univ i) a
      let j : Fin (FinAlpha.univ : List D.Q).length :=
        Fin.mk (listIdxOf FinAlpha.univ q') (listIdxOf_lt FinAlpha.univ q' (FinAlpha.mem_univ q'))
      refine Exists.intro (finInr j) (And.intro ?_ ?_)
      . dsimp only [dfaToBoolNFA]; rw [finSplit_finInr, finSplit_finInr]
        exact decide_eq_true (listGetAt_idxOf FinAlpha.univ q' (FinAlpha.mem_univ q'))
      . refine (ih j).mpr ?_; rw [listGetAt_idxOf FinAlpha.univ q' (FinAlpha.mem_univ q')]; exact h

/-- Language correctness of `dfaToBoolNFA D`. -/
theorem dfaToBoolNFA_spec {A : Type} (D : FinDFA A) (w : List A) :
    (dfaToBoolNFA D).Accepts w <-> D.Accepts w := by
  cases w with
  | nil => rfl
  | cons a as =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Exists.intro x0 (Exists.intro x1 (And.intro hi (And.intro hst has))) =>
        dsimp only [dfaToBoolNFA] at hi hst
        cases hx0 : finSplit x0 with
        | inr j0 => rw [hx0] at hi; cases hi
        | inl _ =>
          rw [hx0] at hst
          cases hx1 : finSplit x1 with
          | inl _ => rw [hx1] at hst; cases hst
          | inr j =>
            rw [hx1] at hst
            have hx1' : x1 = finInr j := eq_finInr_of_finSplit hx1
            subst hx1'
            have hrun := (dfaToBoolNFA_inr_spec D j as).mp has
            rw [of_decide_eq_true hst] at hrun; exact hrun
    . let q' := D.step D.start a
      let j : Fin (FinAlpha.univ : List D.Q).length :=
        Fin.mk (listIdxOf FinAlpha.univ q') (listIdxOf_lt FinAlpha.univ q' (FinAlpha.mem_univ q'))
      refine Exists.intro (finInl (Fin.mk 0 (Nat.zero_lt_succ 0))) (Exists.intro (finInr j)
        (And.intro (by dsimp only [dfaToBoolNFA]; rw [finSplit_finInl]) (And.intro ?_ ?_)))
      . dsimp only [dfaToBoolNFA]; rw [finSplit_finInl, finSplit_finInr]
        exact decide_eq_true (listGetAt_idxOf FinAlpha.univ q' (FinAlpha.mem_univ q'))
      . refine (dfaToBoolNFA_inr_spec D j as).mpr ?_
        rw [listGetAt_idxOf FinAlpha.univ q' (FinAlpha.mem_univ q')]; exact h

/-- The empty language is regular. -/
theorem isRegular_empty (A : Type) : IsRegular (fun _ : List A => False) := by
  match isRegular_of_boolNFA (nfaEmpty A) with
  | Exists.intro d hd =>
    refine Exists.intro d (fun w => Iff.intro (fun hf => False.elim hf) (fun ha => ?_))
    have hacc := (hd w).mpr ha
    cases w with
    | nil => dsimp only [BoolNFA.Accepts, nfaEmpty] at hacc; cases hacc
    | cons a _ => match hacc with | Exists.intro q _ => exact Fin.elim0 q

/-- The epsilon-singleton language `{[]}` is regular. -/
theorem isRegular_eps (A : Type) : IsRegular (fun w : List A => w = []) := by
  match isRegular_of_boolNFA (nfaEps A) with
  | Exists.intro d hd =>
    refine Exists.intro d (fun w => Iff.intro (fun hw => (hd w).mp (by rw [hw]; rfl))
      (fun ha => by
        have hacc := (hd w).mpr ha
        cases w with | nil => rfl | cons _ _ => match hacc with | Exists.intro q _ => exact Fin.elim0 q))

/-- Every single-letter language `{[a]}` is regular. -/
theorem isRegular_singleton {A : Type} [DecidableEq A] (a : A) :
    IsRegular (fun w : List A => w = [a]) := by
  match isRegular_of_boolNFA (nfaAtom a) with
  | Exists.intro d hd =>
    refine Exists.intro d (fun w => Iff.trans ?_ (hd w))
    cases w with
    | nil => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
    | cons x xs =>
      refine Iff.intro (fun h => ?_) (fun h => ?_)
      . injection h with hxa hxs; subst hxa; subst hxs
        exact Exists.intro (Fin.mk 0 (Nat.zero_lt_succ 1)) (Exists.intro (Fin.mk 1 (Nat.lt_succ_self 1))
          (And.intro rfl (And.intro (by simp [nfaAtom]) rfl)))
      . match h with
        | Exists.intro q0 (Exists.intro q1 (And.intro h0 (And.intro hst h1))) =>
          dsimp only [nfaAtom] at h0 hst
          have hb := (Bool.and_eq_true _ _).mp hst
          have hb1 := (Bool.and_eq_true _ _).mp hb.1
          have hxa := of_decide_eq_true hb1.2
          have hq1 := of_decide_eq_true hb.2
          cases xs with
          | nil => subst hxa; rfl
          | cons b bs =>
            match h1 with
            | Exists.intro _ (And.intro hst2 _) =>
              dsimp only [nfaAtom] at hst2
              have hb2 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hst2).1
              have hq10 := of_decide_eq_true hb2.1
              omega

/-- Regular languages are closed under concatenation. -/
theorem isRegular_cat {A : Type} {L1 L2 : List A -> Prop}
    (h1 : IsRegular L1) (h2 : IsRegular L2) :
    IsRegular (fun w => Exists fun p : Prod (List A) (List A) => p.1 ++ p.2 = w /\ L1 p.1 /\ L2 p.2) := by
  match h1, h2 with
  | Exists.intro d1 hd1, Exists.intro d2 hd2 =>
    match isRegular_of_boolNFA (nfaCat (dfaToBoolNFA d1) (dfaToBoolNFA d2)) with
    | Exists.intro d hd =>
      refine Exists.intro d (fun w => Iff.trans ?_ (hd w))
      rw [nfaCat_spec]
      refine exists_congr (fun p => and_congr_right (fun _ => and_congr ?_ ?_))
      . exact (hd1 p.1).trans (dfaToBoolNFA_spec d1 p.1).symm
      . exact (hd2 p.2).trans (dfaToBoolNFA_spec d2 p.2).symm

/-- Regular languages are closed under Kleene star. -/
theorem isRegular_star {A : Type} {L : List A -> Prop} (h : IsRegular L) :
    IsRegular (fun w => Exists fun xs : List (List A) => xs.flatten = w /\ forall u, Membership.mem xs u -> L u) := by
  match h with
  | Exists.intro d1 hd1 =>
    match isRegular_of_boolNFA (nfaStar (dfaToBoolNFA d1)) with
    | Exists.intro d hd =>
      refine Exists.intro d (fun w => Iff.trans ?_ (hd w))
      rw [nfaStar_spec]
      refine exists_congr (fun xs => and_congr_right (fun _ => forall_congr' (fun u => ?_)))
      exact imp_congr_right (fun _ => (hd1 u).trans (dfaToBoolNFA_spec d1 u).symm)

/-- Every `KleeneRegex A` over an equality-decidable alphabet denotes a regular language (`Theorem 8/Kleene`). -/
theorem kleeneRegex_isRegular {A : Type} [DecidableEq A] (r : KleeneRegex A) :
    IsRegular r.Lang := by
  induction r with
  | empty => exact isRegular_empty A
  | eps => exact isRegular_eps A
  | atom a => exact isRegular_singleton a
  | alt _ _ ih1 ih2 => exact isRegular_union ih1 ih2
  | cat _ _ ih1 ih2 => exact isRegular_cat ih1 ih2
  | star _ ih => exact isRegular_star ih

/-! ## Section 2: Non-Commutative Rationally Additive Semiring `RatLang A` -/

/-- Regular languages over alphabet `A`, forming a non-commutative rationally additive semiring (`Section 2`). -/
structure RatLang (A : Type) where
  pred : List A -> Prop
  reg : IsRegular pred

/-- Language-extensionality principle for `RatLang A`. -/
theorem RatLang.ext {A : Type} {x y : RatLang A} (h : forall w : List A, x.pred w <-> y.pred w) :
    x = y := by
  have hp : x.pred = y.pred := funext (fun w => propext (h w))
  cases x; cases y; subst hp; rfl

/-- Semiring operations on regular languages `(RatLang A, union, concat, empty, {[]})`. -/
instance (A : Type) : SemiringStr (RatLang A) where
  zero := { pred := fun _ => False, reg := isRegular_empty A }
  one := { pred := fun w => w = [], reg := isRegular_eps A }
  add x y := { pred := fun w => x.pred w \/ y.pred w, reg := isRegular_union x.reg y.reg }
  mul x y :=
    { pred := fun w => Exists fun p : Prod (List A) (List A) => p.1 ++ p.2 = w /\ x.pred p.1 /\ y.pred p.2
      reg := isRegular_cat x.reg y.reg }
  add_assoc _ _ _ := RatLang.ext (fun _ => or_assoc)
  zero_add _ := RatLang.ext (fun _ =>
    Iff.intro (fun h => match h with | Or.inl f => False.elim f | Or.inr hx => hx) Or.inr)
  add_zero _ := RatLang.ext (fun _ =>
    Iff.intro (fun h => match h with | Or.inl hx => hx | Or.inr f => False.elim f) Or.inl)
  add_comm _ _ := RatLang.ext (fun _ => or_comm)
  mul_assoc _ _ _ := RatLang.ext (fun _ => by
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Exists.intro (u12, u3)
          (And.intro h23 (And.intro (Exists.intro (u1, u2) (And.intro h12 (And.intro hx hy))) hz)) =>
        subst h12; exact Exists.intro (u1, u2 ++ u3) (And.intro (by rw [<- List.append_assoc, h23])
          (And.intro hx (Exists.intro (u2, u3) (And.intro rfl (And.intro hy hz)))))
    . match h with
      | Exists.intro (u1, u23)
          (And.intro h12 (And.intro hx (Exists.intro (u2, u3) (And.intro hv (And.intro hy hz))))) =>
        subst hv; exact Exists.intro (u1 ++ u2, u3) (And.intro (by rw [List.append_assoc, h12])
          (And.intro (Exists.intro (u1, u2) (And.intro rfl (And.intro hx hy))) hz)))
  one_mul _ := RatLang.ext (fun _ => Iff.intro
    (fun h => match h with
      | Exists.intro (u, v) (And.intro hc (And.intro hu hv)) => by
        subst hu; rw [List.nil_append] at hc; rw [<- hc]; exact hv)
    (fun h => Exists.intro ([], _) (And.intro rfl (And.intro rfl h))))
  mul_one _ := RatLang.ext (fun _ => Iff.intro
    (fun h => match h with
      | Exists.intro (u, v) (And.intro hc (And.intro hu hv)) => by
        subst hv; rw [List.append_nil] at hc; rw [<- hc]; exact hu)
    (fun h => Exists.intro (_, []) (And.intro (List.append_nil _) (And.intro h rfl))))
  zero_mul _ := RatLang.ext (fun _ => Iff.intro
    (fun h => match h with | Exists.intro _ (And.intro _ (And.intro hf _)) => hf) (fun h => False.elim h))
  mul_zero _ := RatLang.ext (fun _ => Iff.intro
    (fun h => match h with | Exists.intro _ (And.intro _ (And.intro _ hf)) => hf) (fun h => False.elim h))
  left_distrib _ _ _ := RatLang.ext (fun _ => Iff.intro
    (fun h => match h with
      | Exists.intro (u, v) (And.intro hc (And.intro hx (Or.inl hy))) =>
        Or.inl (Exists.intro (u, v) (And.intro hc (And.intro hx hy)))
      | Exists.intro (u, v) (And.intro hc (And.intro hx (Or.inr hz))) =>
        Or.inr (Exists.intro (u, v) (And.intro hc (And.intro hx hz))))
    (fun h => match h with
      | Or.inl (Exists.intro (u, v) (And.intro hc (And.intro hx hy))) =>
        Exists.intro (u, v) (And.intro hc (And.intro hx (Or.inl hy)))
      | Or.inr (Exists.intro (u, v) (And.intro hc (And.intro hx hz))) =>
        Exists.intro (u, v) (And.intro hc (And.intro hx (Or.inr hz)))))
  right_distrib _ _ _ := RatLang.ext (fun _ => Iff.intro
    (fun h => match h with
      | Exists.intro (u, v) (And.intro hc (And.intro (Or.inl hx) hz)) =>
        Or.inl (Exists.intro (u, v) (And.intro hc (And.intro hx hz)))
      | Exists.intro (u, v) (And.intro hc (And.intro (Or.inr hy) hz)) =>
        Or.inr (Exists.intro (u, v) (And.intro hc (And.intro hy hz))))
    (fun h => match h with
      | Or.inl (Exists.intro (u, v) (And.intro hc (And.intro hx hz))) =>
        Exists.intro (u, v) (And.intro hc (And.intro (Or.inl hx) hz))
      | Or.inr (Exists.intro (u, v) (And.intro hc (And.intro hy hz))) =>
        Exists.intro (u, v) (And.intro hc (And.intro (Or.inr hy) hz))))

/-- Inclusion order on regular languages `RatLang A`. -/
def ratLangOrder (A : Type) : LUBOrder (RatLang A) where
  le x y := forall w : List A, x.pred w -> y.pred w
  le_refl _ _ h := h
  le_trans h1 h2 w hw := h2 w (h1 w hw)
  le_antisymm h1 h2 := RatLang.ext (fun w => Iff.intro (h1 w) (h2 w))
  zero_le _ _ h := False.elim h
  add_le_add h1 h2 _ hw := by
    cases hw with | inl hx => exact Or.inl (h1 _ hx) | inr hy => exact Or.inr (h2 _ hy)

private def wordRegex {A : Type} : List A -> KleeneRegex A
  | [] => .eps
  | a :: as => .cat (.atom a) (wordRegex as)

private theorem wordRegex_lang {A : Type} (w u : List A) :
    (wordRegex w).Lang u <-> u = w := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Exists.intro (u1, u2) (And.intro hc (And.intro hu1 hu2)) =>
        have h1 : u1 = [a] := hu1
        have h2 : u2 = w := (ih u2).mp hu2
        rw [<- hc, h1, h2]; rfl
    . rw [h]; exact Exists.intro ([a], w) (And.intro rfl (And.intro rfl ((ih w).mpr rfl)))

/-- Every singleton word language `{w}` over `[DecidableEq A]` is regular. -/
theorem isRegular_word {A : Type} [DecidableEq A] (w : List A) :
    IsRegular (fun u : List A => u = w) := by
  match kleeneRegex_isRegular (wordRegex w) with
  | Exists.intro d hd => exact Exists.intro d (fun u => Iff.trans (wordRegex_lang w u).symm (hd u))

private theorem finPrefixSum_ratLang_iff {A : Type} (f : Nat -> Option (RatLang A)) (N : Nat) (w : List A) :
    (finPrefixSum f N).pred w <->
      Exists fun n : Nat => Exists fun x : RatLang A => n < N /\ f n = some x /\ x.pred w := by
  induction N with
  | zero =>
    exact Iff.intro (fun h => False.elim h)
      (fun h => match h with | Exists.intro _ (Exists.intro _ (And.intro hn _)) => by cases hn)
  | succ k ih =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . cases h with
      | inl hl =>
        match ih.mp hl with
        | Exists.intro n (Exists.intro x (And.intro hn hx)) =>
          exact Exists.intro n (Exists.intro x (And.intro (Nat.lt_succ_of_lt hn) hx))
      | inr hr =>
        cases hk : f k with
        | none => simp [hk, Option.getD_none] at hr; cases hr
        | some x =>
          rw [hk, Option.getD_some] at hr
          exact Exists.intro k (Exists.intro x (And.intro (Nat.lt_succ_self k) (And.intro hk hr)))
    . match h with
      | Exists.intro n (Exists.intro x (And.intro hn (And.intro hfn hxw))) =>
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt | heq
        . exact Or.inl (ih.mpr (Exists.intro n (Exists.intro x (And.intro hlt (And.intro hfn hxw)))))
        . subst heq; refine Or.inr ?_; rw [hfn, Option.getD_some]; exact hxw

/-- Least-upper-bound characterization in `RatLang A`: `IsLUB` is exact countable union. -/
theorem ratLang_isLUB_iff {A : Type} [DecidableEq A] (f : Nat -> Option (RatLang A)) (s : RatLang A) :
    IsLUB (ratLangOrder A) f s <->
      (forall w : List A, s.pred w <-> Exists fun n : Nat => Exists fun x : RatLang A => f n = some x /\ x.pred w) := by
  refine Iff.intro (fun hlub w => Iff.intro (fun hsw => ?_) (fun hu => ?_)) (fun hunion => ?_)
  . by_cases hmem : Exists fun n : Nat => Exists fun x : RatLang A => f n = some x /\ x.pred w
    . exact hmem
    . let B : RatLang A :=
        { pred := fun u => s.pred u /\ Not (u = w)
          reg := isRegular_inter s.reg (isRegular_compl (isRegular_word w)) }
      have hB : forall N, (ratLangOrder A).le (finPrefixSum f N) B := fun N u hu => by
        refine And.intro (hlub.1 N u hu) (fun heq => ?_)
        rw [heq] at hu
        match (finPrefixSum_ratLang_iff f N w).mp hu with
        | Exists.intro n (Exists.intro x (And.intro _ hx)) => exact hmem (Exists.intro n (Exists.intro x hx))
      exact False.elim ((hlub.2 B hB w hsw).2 rfl)
  . match hu with
    | Exists.intro n (Exists.intro x (And.intro hfn hxw)) =>
      exact hlub.1 (n + 1) w ((finPrefixSum_ratLang_iff f (n + 1) w).mpr
        (Exists.intro n (Exists.intro x (And.intro (Nat.lt_succ_self n) (And.intro hfn hxw)))))
  . refine And.intro (fun N w hw => ?_) (fun B hB w hw => ?_)
    . match (finPrefixSum_ratLang_iff f N w).mp hw with
      | Exists.intro n (Exists.intro x (And.intro _ hx)) => exact (hunion w).mpr (Exists.intro n (Exists.intro x hx))
    . match (hunion w).mp hw with
      | Exists.intro n (Exists.intro x (And.intro hfn hxw)) =>
        exact hB (n + 1) w ((finPrefixSum_ratLang_iff f (n + 1) w).mpr
          (Exists.intro n (Exists.intro x (And.intro (Nat.lt_succ_self n) (And.intro hfn hxw)))))

private theorem powK_ratLang_iff {A : Type} (a : RatLang A) (n : Nat) (w : List A) :
    (powK a n).pred w <->
      Exists fun xs : List (List A) =>
        xs.length = n /\ xs.flatten = w /\ forall u, Membership.mem xs u -> a.pred u := by
  induction n generalizing w with
  | zero =>
    refine Iff.intro (fun h => Exists.intro [] (And.intro rfl (And.intro h.symm (fun _ hm => by cases hm))))
      (fun h => match h with
        | Exists.intro xs (And.intro hl (And.intro hf _)) => by
          cases xs with | nil => rw [<- hf]; rfl | cons _ _ => cases hl)
  | succ k ih =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Exists.intro (u, v) (And.intro hc (And.intro hu hv)) =>
        match (ih v).mp hv with
        | Exists.intro xs (And.intro hl (And.intro hf hmem)) =>
          refine Exists.intro (u :: xs) (And.intro (congrArg Nat.succ hl) (And.intro ?_ (fun x hx => ?_)))
          . change u ++ xs.flatten = w; rw [hf, hc]
          . cases hx with | head => exact hu | tail _ ht => exact hmem x ht
    . match h with
      | Exists.intro xs (And.intro hl (And.intro hf hmem)) =>
        cases xs with
        | nil => cases hl
        | cons u xs =>
          injection hl with hl'; simp only [List.flatten] at hf
          exact Exists.intro (u, xs.flatten) (And.intro hf
            (And.intro (hmem u (List.Mem.head _)) ((ih xs.flatten).mpr
              (Exists.intro xs (And.intro hl' (And.intro rfl (fun x hx => hmem x (List.Mem.tail _ hx))))))))

/-- `RatLang A` is a non-commutative rationally additive semiring (`Baudru et al. 2022, Section 2`). -/
noncomputable
instance ratLangRAS (A : Type) [DecidableEq A] : RationallyAdditiveSemiring (RatLang A) where
  sumOp := lubSumOp (ratLangOrder A)
  ax1_finite f N hN := (lubSumOp_eq_some_iff (ratLangOrder A) f (finPrefixSum f N)).mpr
    ((ratLang_isLUB_iff f (finPrefixSum f N)).mpr (fun w => Iff.intro
      (fun hw => match (finPrefixSum_ratLang_iff f N w).mp hw with
        | Exists.intro n (Exists.intro x (And.intro _ hx)) => Exists.intro n (Exists.intro x hx))
      (fun hu => match hu with
        | Exists.intro n (Exists.intro x (And.intro hfn hxw)) =>
          have hlt : n < N := by
            by_cases h : N <= n
            . rw [hN n h] at hfn; cases hfn
            . exact Nat.lt_of_not_le h
          (finPrefixSum_ratLang_iff f N w).mpr (Exists.intro n (Exists.intro x (And.intro hlt (And.intro hfn hxw)))))))
  ax2_geom a := by
    let st : RatLang A := { pred := _, reg := isRegular_star a.reg }
    refine Exists.intro st ((lubSumOp_eq_some_iff (ratLangOrder A) _ st).mpr
      ((ratLang_isLUB_iff _ st).mpr (fun w => Iff.intro (fun hw => ?_) (fun hw => ?_))))
    . match hw with
      | Exists.intro xs (And.intro hf hmem) =>
        exact Exists.intro xs.length (Exists.intro (powK a xs.length)
          (And.intro rfl ((powK_ratLang_iff a xs.length w).mpr (Exists.intro xs (And.intro rfl (And.intro hf hmem))))))
    . match hw with
      | Exists.intro n (Exists.intro x (And.intro hfn hx)) =>
        injection hfn with hpow; rw [<- hpow] at hx
        match (powK_ratLang_iff a n w).mp hx with
        | Exists.intro xs (And.intro _ (And.intro hf hmem)) => exact Exists.intro xs (And.intro hf hmem)
  ax3_mul_left f s beta hs := by
    rw [lubSumOp_eq_some_iff] at hs; rw [lubSumOp_eq_some_iff]
    rw [ratLang_isLUB_iff] at hs; rw [ratLang_isLUB_iff]
    intro w; refine Iff.intro (fun hw => ?_) (fun hw => ?_)
    . match hw with
      | Exists.intro (u, v) (And.intro hc (And.intro hbu hsv)) =>
        match (hs v).mp hsv with
        | Exists.intro n (Exists.intro x (And.intro hfn hxv)) =>
          exact Exists.intro n (Exists.intro (SemiringStr.mul beta x)
            (And.intro (by rw [hfn]; rfl) (Exists.intro (u, v) (And.intro hc (And.intro hbu hxv)))))
    . match hw with
      | Exists.intro n (Exists.intro y (And.intro hmap hyw)) =>
        cases hfn : f n with
        | none => rw [hfn] at hmap; cases hmap
        | some x =>
          rw [hfn, Option.map_some] at hmap; injection hmap with hx; rw [<- hx] at hyw
          match hyw with
          | Exists.intro (u, v) (And.intro hc (And.intro hbu hxv)) =>
            exact Exists.intro (u, v) (And.intro hc (And.intro hbu
              ((hs v).mpr (Exists.intro n (Exists.intro x (And.intro hfn hxv))))))
  ax3_mul_right f s beta hs := by
    rw [lubSumOp_eq_some_iff] at hs; rw [lubSumOp_eq_some_iff]
    rw [ratLang_isLUB_iff] at hs; rw [ratLang_isLUB_iff]
    intro w; refine Iff.intro (fun hw => ?_) (fun hw => ?_)
    . match hw with
      | Exists.intro (u, v) (And.intro hc (And.intro hsu hbv)) =>
        match (hs u).mp hsu with
        | Exists.intro n (Exists.intro x (And.intro hfn hxu)) =>
          exact Exists.intro n (Exists.intro (SemiringStr.mul x beta)
            (And.intro (by rw [hfn]; rfl) (Exists.intro (u, v) (And.intro hc (And.intro hxu hbv)))))
    . match hw with
      | Exists.intro n (Exists.intro y (And.intro hmap hyw)) =>
        cases hfn : f n with
        | none => rw [hfn] at hmap; cases hmap
        | some x =>
          rw [hfn, Option.map_some] at hmap; injection hmap with hx; rw [<- hx] at hyw
          match hyw with
          | Exists.intro (u, v) (And.intro hc (And.intro hxu hbv)) =>
            exact Exists.intro (u, v) (And.intro hc (And.intro
              ((hs u).mpr (Exists.intro n (Exists.intro x (And.intro hfn hxu)))) hbv))
  ax4_partition_join f blocks activeJ r s hpart hr_act hr_none hrs := by
    rw [lubSumOp_eq_some_iff] at hrs; rw [lubSumOp_eq_some_iff]
    rw [ratLang_isLUB_iff] at hrs; rw [ratLang_isLUB_iff]
    intro w; refine Iff.intro (fun hsw => ?_) (fun hw => ?_)
    . match (hrs w).mp hsw with
      | Exists.intro j (Exists.intro rj (And.intro hrj hrjw)) =>
        by_cases hj : activeJ j
        . match hr_act j hj with
          | Exists.intro rj' (And.intro hrj' hblk) =>
            rw [hrj] at hrj'; injection hrj' with heq; subst heq
            rw [lubSumOp_eq_some_iff, ratLang_isLUB_iff] at hblk
            match (hblk w).mp hrjw with
            | Exists.intro i (Exists.intro x (And.intro hbi hxw)) =>
              exact Exists.intro i (Exists.intro x (And.intro (hpart.block_sub j i x hbi) hxw))
        . rw [hr_none j hj] at hrj; cases hrj
    . match hw with
      | Exists.intro i (Exists.intro x (And.intro hfi hxw)) =>
        match hpart.some_unique i x hfi with
        | Exists.intro j (And.intro hj (And.intro hbi _)) =>
          match hr_act j hj with
          | Exists.intro rj (And.intro hrj hblk) =>
            rw [lubSumOp_eq_some_iff, ratLang_isLUB_iff] at hblk
            exact (hrs w).mpr (Exists.intro j (Exists.intro rj (And.intro hrj
              ((hblk w).mpr (Exists.intro i (Exists.intro x (And.intro hbi hxw)))))))
  ax5_partition_split f blocks activeJ r s hpart hs hr_act hr_none := by
    rw [lubSumOp_eq_some_iff] at hs; rw [lubSumOp_eq_some_iff]
    rw [ratLang_isLUB_iff] at hs; rw [ratLang_isLUB_iff]
    intro w; refine Iff.intro (fun hsw => ?_) (fun hw => ?_)
    . match (hs w).mp hsw with
      | Exists.intro i (Exists.intro x (And.intro hfi hxw)) =>
        match hpart.some_unique i x hfi with
        | Exists.intro j (And.intro hj (And.intro hbi _)) =>
          match hr_act j hj with
          | Exists.intro rj (And.intro hrj hblk) =>
            rw [lubSumOp_eq_some_iff, ratLang_isLUB_iff] at hblk
            exact Exists.intro j (Exists.intro rj (And.intro hrj
              ((hblk w).mpr (Exists.intro i (Exists.intro x (And.intro hbi hxw))))))
    . match hw with
      | Exists.intro j (Exists.intro rj (And.intro hrj hrjw)) =>
        by_cases hj : activeJ j
        . match hr_act j hj with
          | Exists.intro rj' (And.intro hrj' hblk) =>
            rw [hrj] at hrj'; injection hrj' with heq; subst heq
            rw [lubSumOp_eq_some_iff, ratLang_isLUB_iff] at hblk
            match (hblk w).mp hrjw with
            | Exists.intro i (Exists.intro x (And.intro hbi hxw)) =>
              exact (hs w).mpr (Exists.intro i (Exists.intro x (And.intro (hpart.block_sub j i x hbi) hxw)))
        . rw [hr_none j hj] at hrj; cases hrj

private theorem pigeonhole_list {alpha : Type} (xs : List alpha) (f : Nat -> alpha)
    (hmem : forall k, k <= xs.length -> Membership.mem xs (f k)) :
    Exists fun i : Nat => Exists fun j : Nat => i < j /\ f i = f j := by
  classical
  induction xs generalizing f with
  | nil => exact False.elim (by cases hmem 0 (Nat.le_refl 0))
  | cons x xs ih =>
    by_cases h0 : Exists fun k => k <= xs.length + 1 /\ f k = x
    . match h0 with
      | Exists.intro k0 hk0 =>
        by_cases h1 : Exists fun k => k <= xs.length + 1 /\ f k = x /\ Not (k = k0)
        . match h1 with
          | Exists.intro k1 hk1 =>
            rcases Nat.lt_trichotomy k0 k1 with hlt | heq | hgt
            . exact Exists.intro k0 (Exists.intro k1 (And.intro hlt (hk0.2.trans hk1.2.1.symm)))
            . exact False.elim (hk1.2.2 heq.symm)
            . exact Exists.intro k1 (Exists.intro k0 (And.intro hgt (hk1.2.1.trans hk0.2.symm)))
        . let g : Nat -> Nat := fun k => if k < k0 then k else k + 1
          have hg_mem : forall k, k <= xs.length -> Membership.mem xs (f (g k)) := fun k hk => by
            have hle : g k <= xs.length + 1 := by dsimp only [g]; split <;> omega
            have hne : Not (g k = k0) := by dsimp only [g]; split <;> omega
            cases hmem (g k) hle with
            | head => exact False.elim (h1 (Exists.intro (g k) (And.intro hle (And.intro rfl hne))))
            | tail _ ht => exact ht
          match ih (fun k => f (g k)) hg_mem with
          | Exists.intro i (Exists.intro j (And.intro hij heq)) =>
            exact Exists.intro (g i) (Exists.intro (g j) (And.intro
              (by dsimp only [g]; split <;> split <;> omega) heq))
    . have hx_mem : forall k, k <= xs.length -> Membership.mem xs (f k) := fun k hk => by
        cases hmem k (Nat.le_succ_of_le hk) with
        | head => exact False.elim (h0 (Exists.intro k (And.intro (Nat.le_succ_of_le hk) rfl)))
        | tail _ ht => exact ht
      exact ih f hx_mem

private theorem rep_true_false_eq_elim {a b m k : Nat}
    (h : List.replicate a true ++ List.replicate b false = List.replicate m true ++ List.replicate k false) :
    a = m /\ b = k := by
  induction a generalizing m with
  | zero =>
    cases m with
    | zero =>
      have hl := congrArg List.length h
      simp at hl
      exact And.intro rfl hl
    | succ _ => cases b with | zero => cases h | succ _ => cases h
  | succ a' ih =>
    cases m with
    | zero => cases k with | zero => cases h | succ _ => cases h
    | succ m' =>
      change true :: (List.replicate a' true ++ List.replicate b false) =
        true :: (List.replicate m' true ++ List.replicate k false) at h
      injection h with _ htl
      have res := ih htl
      exact And.intro (congrArg Nat.succ res.1) res.2

/-- Non-regularity of `{ true^k ++ false^k | k >= 1 } union { false^k ++ true^k | k >= 1 }`, used
for the `M = (Int, +)` counterexample to literal Lemma 13 (`Baudru et al. 2022, Section 4`). -/
theorem not_isRegular_trueFalsePairs :
    Not (IsRegular (fun w : List Bool => Exists fun k : Nat => 1 <= k /\
      (w = List.replicate k true ++ List.replicate k false \/
       w = List.replicate k false ++ List.replicate k true))) := by
  intro hreg
  match hreg with
  | Exists.intro d hd =>
    let f : Nat -> d.Q := fun k => d.run d.start (List.replicate (k + 1) true)
    match pigeonhole_list (FinAlpha.univ : List d.Q) f (fun k _ => FinAlpha.mem_univ (f k)) with
    | Exists.intro i (Exists.intro j (And.intro hij heq)) =>
      have hacc1 : d.Accepts (List.replicate (i + 1) true ++ List.replicate (i + 1) false) :=
        (hd _).mp (Exists.intro (i + 1) (And.intro (Nat.succ_le_succ (Nat.zero_le i)) (Or.inl rfl)))
      have hrun : d.run d.start (List.replicate (i + 1) true ++ List.replicate (i + 1) false) =
          d.run d.start (List.replicate (j + 1) true ++ List.replicate (i + 1) false) := by
        rw [FinDFA.run_append, FinDFA.run_append]; exact congrArg (fun q => d.run q _) heq
      have hacc2 : d.Accepts (List.replicate (j + 1) true ++ List.replicate (i + 1) false) := by
        unfold FinDFA.Accepts at hacc1; unfold FinDFA.Accepts
        rw [<- hrun]; exact hacc1
      match (hd _).mpr hacc2 with
      | Exists.intro m (And.intro hm (Or.inl heq1)) =>
        have hlen := rep_true_false_eq_elim heq1
        omega
      | Exists.intro m (And.intro hm (Or.inr heq2)) =>
        cases m with
        | zero => omega
        | succ m' => cases heq2

private def ratWord (w : List Bool) : RatLang Bool :=
  { pred := fun u => u = w, reg := isRegular_word w }

private def ratUniv : RatLang Bool :=
  { pred := fun _ => Not False, reg := isRegular_compl (isRegular_empty Bool) }

private theorem ratWord_mul (u v : List Bool) :
    SemiringStr.mul (ratWord u) (ratWord v) = ratWord (u ++ v) :=
  RatLang.ext (fun _ => Iff.intro
    (fun h => match h with
      | Exists.intro (_, _) (And.intro hc (And.intro ha hb)) => by subst ha hb; exact hc.symm)
    (fun h => Exists.intro (u, v) (And.intro h.symm (And.intro rfl rfl))))

private theorem ratUniv_mul_ratUniv : SemiringStr.mul ratUniv ratUniv = ratUniv :=
  RatLang.ext (fun w => Iff.intro (fun _ => fun f => f)
    (fun _ => Exists.intro (w, []) (And.intro (List.append_nil w) (And.intro (fun f => f) (fun f => f)))))

/-- Exact union characterization of `SumOver (RatLang Bool)`. -/
theorem sumOver_ratLang_iff {alpha : Type} [CountableType alpha]
    (P : alpha -> Prop) (f : alpha -> RatLang Bool) (s : RatLang Bool) :
    SumOver (RatLang Bool) P f s <->
      (forall w : List Bool, s.pred w <-> Exists fun x : alpha => P x /\ (f x).pred w) := by
  refine Iff.trans (lubSumOp_eq_some_iff (ratLangOrder Bool) (familyOf P f) s)
    (Iff.trans (ratLang_isLUB_iff (familyOf P f) s) ?_)
  refine forall_congr' (fun _ => iff_congr Iff.rfl (Iff.intro (fun h => ?_) (fun h => ?_)))
  . match h with
    | Exists.intro n (Exists.intro v (And.intro hfn hvw)) =>
      match familyOf_eq_some_iff.mp hfn with
      | Exists.intro x (And.intro _ (And.intro hx heq)) =>
        rw [<- heq] at hvw; exact Exists.intro x (And.intro hx hvw)
  . match h with
    | Exists.intro x (And.intro hx hfx) =>
      exact Exists.intro (CountableType.encode x) (Exists.intro (f x)
        (And.intro (familyOf_eq_some_iff.mpr (Exists.intro x (And.intro rfl (And.intro hx rfl)))) hfx))

/-- Any predicate true of at most one index is trivially summable in any rationally additive semiring. -/
theorem sumOver_at_most_one {K alpha : Type} [RationallyAdditiveSemiring K] [CountableType alpha]
    (P : alpha -> Prop) (val : alpha -> K) (huniq : forall x y, P x -> P y -> x = y) :
    SummableOver K P val := by
  classical
  by_cases hx : Exists P
  . match hx with
    | Exists.intro x0 hx0 =>
      refine Exists.intro (val x0) ((sumOver_congr (fun x => Iff.intro
        (fun h => huniq x x0 h hx0) (fun h => by rw [h]; exact hx0)) (fun _ _ => rfl)).mpr ?_)
      exact sumOver_singleton x0 val
  . exact Exists.intro SemiringStr.zero (sumOver_allZero P val (fun x hpx => False.elim (hx (Exists.intro x hpx))))

/-- Additive integer weights `[3, -3, 1, -2, 3, -3]` for the 6-letter counterexample `ceF6`. -/
def ceLam6 (i : Fin 6) : Int :=
  match i.val with | 0 => 3 | 1 => -3 | 2 => 1 | 3 => -2 | 4 => 3 | _ => -3

/-- `RatLang Bool` weights for `ceF6`. -/
def cePi6 (i : Fin 6) : RatLang Bool :=
  match i.val with
  | 0 => ratWord [true] | 1 => ratWord [false]
  | 2 => ratUniv | 3 => ratUniv
  | 4 => ratWord [true] | _ => ratWord [false]

/-- Six-letter unambiguous prefix-code body `((0^*.4) + (1^*.5)) + (2 + 3)` for the Lemma 13 counterexample. -/
def ceF6 : KleeneRegex (Fin 6) :=
  .alt (.alt (.cat (.star (.atom 0)) (.atom 4)) (.cat (.star (.atom 1)) (.atom 5)))
    (.alt (.atom 2) (.atom 3))

private theorem rep_flatten {A : Type} (k : Nat) (a : A) :
    (List.replicate k [a]).flatten = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, ih]; rfl

private theorem mem_rep_eq {A : Type} {k : Nat} {x y : A}
    (h : Membership.mem (List.replicate k x) y) : y = x := by
  induction k with
  | zero => cases h
  | succ m ih => cases h with | head => rfl | tail _ ht => exact ih ht

/-- Exact language characterization of single-letter Kleene stars `(.star (.atom a)).Lang`. -/
theorem starAtom_lang {A : Type} (a : A) (z : List A) :
    (KleeneRegex.star (.atom a)).Lang z <-> Exists fun k : Nat => z = List.replicate k a := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . match h with
    | Exists.intro xs (And.intro hflat hxs) =>
      refine Exists.intro z.length ?_; rw [<- hflat]; clear hflat
      induction xs with
      | nil => rfl
      | cons u xs ih =>
        have hu : u = [a] := hxs u (List.Mem.head _)
        rw [List.flatten_cons, hu, List.singleton_append, List.length_cons, List.replicate_succ]
        exact congrArg (fun l => a :: l) (ih (fun v hv => hxs v (List.Mem.tail _ hv)))
  . match h with
    | Exists.intro k hk =>
      subst hk
      exact Exists.intro (List.replicate k [a]) (And.intro (rep_flatten k a) (fun _ hu => mem_rep_eq hu))

/-- Exact additive weight evaluation along repeated letters `List.replicate k a`. -/
theorem evalWord_rep_int {A : Type} (f : A -> Int) (k : Nat) (a : A) :
    evalWord f (List.replicate k a) = Int.ofNat k * f a := by
  induction k with
  | zero => change (0 : Int) = Int.ofNat 0 * f a; simp
  | succ m ih =>
    change f a + evalWord f (List.replicate m a) = Int.ofNat (m + 1) * f a
    have h1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    rw [ih, h1, Int.add_mul, Int.one_mul, Int.add_comm]

/-- Exact language characterization of `ceF6`. -/
theorem ceF6_lang_iff (u : List (Fin 6)) :
    ceF6.Lang u <->
      (Exists fun k : Nat => u = List.replicate k 0 ++ [4]) \/
      (Exists fun k : Nat => u = List.replicate k 1 ++ [5]) \/
      u = [2] \/ u = [3] := by
  simp only [ceF6, KleeneRegex.Lang]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . cases h with
    | inl hL =>
      cases hL with
      | inl h0 =>
        match h0 with
        | Exists.intro (p1, p2) (And.intro hc (And.intro hst h4)) =>
          have h4' : p2 = [4] := h4; dsimp only at hc
          match (starAtom_lang (0 : Fin 6) p1).mp hst with
          | Exists.intro k hk => rw [<- hc, hk, h4']; exact Or.inl (Exists.intro k rfl)
      | inr h1 =>
        match h1 with
        | Exists.intro (p1, p2) (And.intro hc (And.intro hst h5)) =>
          have h5' : p2 = [5] := h5; dsimp only at hc
          match (starAtom_lang (1 : Fin 6) p1).mp hst with
          | Exists.intro k hk => rw [<- hc, hk, h5']; exact Or.inr (Or.inl (Exists.intro k rfl))
    | inr hR =>
      cases hR with
      | inl h2 => exact Or.inr (Or.inr (Or.inl h2))
      | inr h3 => exact Or.inr (Or.inr (Or.inr h3))
  . cases h with
    | inl h0 =>
      match h0 with
      | Exists.intro k hk =>
        exact Or.inl (Or.inl (Exists.intro (List.replicate k 0, [4])
          (And.intro hk.symm (And.intro ((starAtom_lang (0 : Fin 6) _).mpr (Exists.intro k rfl)) rfl))))
    | inr hR =>
      cases hR with
      | inl h1 =>
        match h1 with
        | Exists.intro k hk =>
          exact Or.inl (Or.inr (Exists.intro (List.replicate k 1, [5])
            (And.intro hk.symm (And.intro ((starAtom_lang (1 : Fin 6) _).mpr (Exists.intro k rfl)) rfl))))
      | inr h23 =>
        cases h23 with
        | inl h2 => exact Or.inr (Or.inl h2)
        | inr h3 => exact Or.inr (Or.inr h3)

private theorem ceLam6_04 (k : Nat) : evalWord ceLam6 (List.replicate k 0 ++ [4]) = 3 * (Int.ofNat k + 1) := by
  rw [evalWord_append, evalWord_rep_int]
  have hl0 : ceLam6 0 = 3 := rfl
  have hl4 : evalWord ceLam6 [4] = 3 := rfl
  have hmul : MonoidStr.mul (Int.ofNat k * ceLam6 0) (evalWord ceLam6 [4]) = Int.ofNat k * 3 + 3 := by
    rw [hl0, hl4]; rfl
  rw [hmul]; omega

private theorem ceLam6_15 (k : Nat) :
    evalWord ceLam6 (List.replicate k 1 ++ [5]) = -(3 * (Int.ofNat k + 1)) := by
  rw [evalWord_append, evalWord_rep_int]
  have hl1 : ceLam6 1 = -3 := rfl
  have hl5 : evalWord ceLam6 [5] = -3 := rfl
  have hmul : MonoidStr.mul (Int.ofNat k * ceLam6 1) (evalWord ceLam6 [5]) = Int.ofNat k * (-3) + (-3) := by
    rw [hl1, hl5]; rfl
  rw [hmul]; omega

/-- Decomposition of words and `(Int, +)` weights in `ceF6`. -/
theorem ceF6_lam_val (u : List (Fin 6)) (hu : ceF6.Lang u) :
    (Exists fun k : Nat => u = List.replicate k 0 ++ [4] /\ evalWord ceLam6 u = 3 * (Int.ofNat k + 1)) \/
    (Exists fun k : Nat => u = List.replicate k 1 ++ [5] /\ evalWord ceLam6 u = -(3 * (Int.ofNat k + 1))) \/
    (u = [2] /\ evalWord ceLam6 u = 1) \/ (u = [3] /\ evalWord ceLam6 u = -2) := by
  cases (ceF6_lang_iff u).mp hu with
  | inl h0 =>
    match h0 with
    | Exists.intro k hk => exact Or.inl (Exists.intro k (And.intro hk (by rw [hk]; exact ceLam6_04 k)))
  | inr hR =>
    cases hR with
    | inl h1 =>
      match h1 with
      | Exists.intro k hk =>
        exact Or.inr (Or.inl (Exists.intro k (And.intro hk (by rw [hk]; exact ceLam6_15 k))))
    | inr h23 =>
      cases h23 with
      | inl h2 => exact Or.inr (Or.inr (Or.inl (And.intro h2 (by rw [h2]; rfl))))
      | inr h3 => exact Or.inr (Or.inr (Or.inr (And.intro h3 (by rw [h3]; rfl))))

private theorem cePi6_04 (k : Nat) :
    evalWordMult cePi6 (List.replicate k 0 ++ [4]) = ratWord (List.replicate (k + 1) true) := by
  induction k with
  | zero =>
    change SemiringStr.mul (cePi6 4) SemiringStr.one = ratWord [true]
    rw [SemiringStr.mul_one]; rfl
  | succ m ih =>
    have hm : evalWordMult cePi6 ((0 : Fin 6) :: (List.replicate m 0 ++ [4])) =
        SemiringStr.mul (cePi6 0) (evalWordMult cePi6 (List.replicate m 0 ++ [4])) := rfl
    rw [List.replicate_succ, List.cons_append, hm, ih]
    have h0 : cePi6 0 = ratWord [true] := rfl
    rw [h0, ratWord_mul]; simp [List.replicate_succ]

private theorem cePi6_15 (k : Nat) :
    evalWordMult cePi6 (List.replicate k 1 ++ [5]) = ratWord (List.replicate (k + 1) false) := by
  induction k with
  | zero =>
    change SemiringStr.mul (cePi6 5) SemiringStr.one = ratWord [false]
    rw [SemiringStr.mul_one]; rfl
  | succ m ih =>
    have hm : evalWordMult cePi6 ((1 : Fin 6) :: (List.replicate m 1 ++ [5])) =
        SemiringStr.mul (cePi6 1) (evalWordMult cePi6 (List.replicate m 1 ++ [5])) := rfl
    rw [List.replicate_succ, List.cons_append, hm, ih]
    have h1 : cePi6 1 = ratWord [false] := rfl
    rw [h1, ratWord_mul]; simp [List.replicate_succ]

private theorem cePi6_23 (w : List (Fin 6)) (hne : Not (w = []))
    (h23 : forall x, Membership.mem w x -> x = 2 \/ x = 3) :
    evalWordMult cePi6 w = ratUniv := by
  induction w with
  | nil => exact False.elim (hne rfl)
  | cons a ws ih =>
    have hpi : cePi6 a = ratUniv := by
      cases h23 a (List.Mem.head _) with | inl ha => rw [ha]; rfl | inr ha => rw [ha]; rfl
    cases ws with
    | nil =>
      change SemiringStr.mul (cePi6 a) SemiringStr.one = ratUniv
      rw [hpi, SemiringStr.mul_one]
    | cons b bs =>
      have hm : evalWordMult cePi6 (a :: b :: bs) = SemiringStr.mul (cePi6 a) (evalWordMult cePi6 (b :: bs)) := rfl
      rw [hm, hpi, ih (by simp) (fun y hy => h23 y (List.Mem.tail _ hy)), ratUniv_mul_ratUniv]

/-- Every `(Int, +)` fiber of `(.star ceF6)` sums to the full language `ratUniv` (`IsRegular`),
so `(.star ceF6)` itself has summable fibers at every `m : Int`. -/
theorem ceStarF6_fiber_summable (m : Int) :
    SummableOver (RatLang Bool)
      (fun u : List (Fin 6) => (KleeneRegex.star ceF6).Lang u /\ evalWord ceLam6 u = m)
      (evalWordMult cePi6) := by
  have h2 : ceF6.Lang [2] := (ceF6_lang_iff [2]).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h3 : ceF6.Lang [3] := (ceF6_lang_iff [3]).mpr (Or.inr (Or.inr (Or.inr rfl)))
  refine Exists.intro ratUniv ((sumOver_ratLang_iff _ _ ratUniv).mpr (fun w =>
    Iff.intro (fun _ => ?_) (fun _ f => False.elim f)))
  have hmk : Exists fun u : List (Fin 6) =>
      (KleeneRegex.star ceF6).Lang u /\ evalWord ceLam6 u = m /\
      Not (u = []) /\ (forall x, Membership.mem u x -> x = 2 \/ x = 3) := by
    cases m with
    | ofNat n =>
      cases n with
      | zero =>
        refine Exists.intro [2, 2, 3] (And.intro ?_ (And.intro rfl (And.intro (by simp) (fun x hx => ?_))))
        . refine Exists.intro [[2], [2], [3]] (And.intro rfl (fun u hu => ?_))
          cases hu with
          | head => exact h2
          | tail _ ht1 =>
            cases ht1 with
            | head => exact h2
            | tail _ ht2 => cases ht2 with | head => exact h3 | tail _ ht3 => cases ht3
        . cases hx with
          | head => exact Or.inl rfl
          | tail _ ht1 =>
            cases ht1 with
            | head => exact Or.inl rfl
            | tail _ ht2 => cases ht2 with | head => exact Or.inr rfl | tail _ ht3 => cases ht3
      | succ k =>
        refine Exists.intro (List.replicate (k + 1) 2)
          (And.intro ?_ (And.intro ?_ (And.intro (by simp [List.replicate_succ]) (fun x hx => ?_))))
        . exact Exists.intro (List.replicate (k + 1) [2])
            (And.intro (rep_flatten (k + 1) 2) (fun _ hu => by rw [mem_rep_eq hu]; exact h2))
        . rw [evalWord_rep_int]; have hl2 : ceLam6 2 = 1 := rfl; rw [hl2]; omega
        . exact Or.inl (mem_rep_eq hx)
    | negSucc k =>
      let u2 := List.replicate (k + 1) (2 : Fin 6)
      let u3 := List.replicate (k + 1) (3 : Fin 6)
      refine Exists.intro (u2 ++ u3)
        (And.intro ?_ (And.intro ?_ (And.intro (by simp [u2, List.replicate_succ]) (fun x hx => ?_))))
      . refine Exists.intro (List.replicate (k + 1) [2] ++ List.replicate (k + 1) [3]) (And.intro ?_ (fun u hu => ?_))
        . rw [List.flatten_append, rep_flatten (k + 1) 2, rep_flatten (k + 1) 3]
        . cases List.mem_append.mp hu with
          | inl hl => rw [mem_rep_eq hl]; exact h2
          | inr hr => rw [mem_rep_eq hr]; exact h3
      . rw [evalWord_append, evalWord_rep_int, evalWord_rep_int]
        have hl2 : ceLam6 2 = 1 := rfl; have hl3 : ceLam6 3 = -2 := rfl
        have hm : MonoidStr.mul (Int.ofNat (k + 1) * ceLam6 2) (Int.ofNat (k + 1) * ceLam6 3) =
            Int.ofNat (k + 1) * 1 + Int.ofNat (k + 1) * (-2) := by rw [hl2, hl3]; rfl
        have hnat : Int.ofNat (k + 1) = (k : Int) + 1 := rfl
        have hneg : Int.negSucc k = -((k : Int) + 1) := rfl
        rw [hm, hnat, hneg]; omega
      . cases List.mem_append.mp hx with
        | inl hl => exact Or.inl (mem_rep_eq hl)
        | inr hr => exact Or.inr (mem_rep_eq hr)
  match hmk with
  | Exists.intro u (And.intro hlang (And.intro hlam (And.intro hne h23))) =>
    exact Exists.intro u (And.intro (And.intro hlang hlam) (by rw [cePi6_23 u hne h23]; exact fun f => f))

private theorem int_ofNat_cast (n : Nat) : Int.ofNat n = (n : Int) := rfl

/-- At weight `0 : Int`, the 2-fold concatenation `ceF6 * ceF6` is NOT summable in `RatLang Bool`
because its fiber equals `{ true^k false^k | k >= 1 } union { false^k true^k | k >= 1 }`. -/
theorem ceF6_cat_zero_not_summable :
    Not (SummableOver (RatLang Bool)
      (fun u : List (Fin 6) => (KleeneRegex.cat ceF6 ceF6).Lang u /\ evalWord ceLam6 u = 0)
      (evalWordMult cePi6)) := by
  intro hsum
  match hsum with
  | Exists.intro s hs =>
    have hspec := (sumOver_ratLang_iff _ _ s).mp hs
    have heq : forall w : List Bool, s.pred w <->
        Exists fun k : Nat => 1 <= k /\
          (w = List.replicate k true ++ List.replicate k false \/
           w = List.replicate k false ++ List.replicate k true) := fun w => by
      rw [hspec w]
      refine Iff.intro (fun h => ?_) (fun h => ?_)
      . match h with
        | Exists.intro u (And.intro (And.intro (Exists.intro (u1, u2) (And.intro hc (And.intro h1 h2))) hlam) hw) =>
          dsimp only at hc; subst hc
          rw [evalWord_append] at hlam
          rw [evalWordMult_append] at hw
          have hadd : evalWord ceLam6 u1 + evalWord ceLam6 u2 = 0 := hlam
          cases ceF6_lam_val u1 h1 with
          | inl a1 =>
            match a1 with
            | Exists.intro k1 (And.intro hk1 hv1) =>
              rw [hv1, int_ofNat_cast] at hadd
              cases ceF6_lam_val u2 h2 with
              | inl a2 =>
                match a2 with
                | Exists.intro k2 (And.intro _ hv2) => rw [hv2, int_ofNat_cast] at hadd; omega
              | inr r2 =>
                cases r2 with
                | inl b2 =>
                  match b2 with
                  | Exists.intro k2 (And.intro hk2 hv2) =>
                    have hkeq : k1 = k2 := by rw [hv2, int_ofNat_cast] at hadd; omega
                    subst hkeq; rw [hk1, hk2, cePi6_04 k1, cePi6_15 k1, ratWord_mul] at hw
                    exact Exists.intro (k1 + 1) (And.intro (by omega) (Or.inl hw))
                | inr c2 =>
                  cases c2 with | inl p2 => rw [p2.2] at hadd; omega | inr p2 => rw [p2.2] at hadd; omega
          | inr r1 =>
            cases r1 with
            | inl b1 =>
              match b1 with
              | Exists.intro k1 (And.intro hk1 hv1) =>
                rw [hv1, int_ofNat_cast] at hadd
                cases ceF6_lam_val u2 h2 with
                | inl a2 =>
                  match a2 with
                  | Exists.intro k2 (And.intro hk2 hv2) =>
                    have hkeq : k1 = k2 := by rw [hv2, int_ofNat_cast] at hadd; omega
                    subst hkeq; rw [hk1, hk2, cePi6_15 k1, cePi6_04 k1, ratWord_mul] at hw
                    exact Exists.intro (k1 + 1) (And.intro (by omega) (Or.inr hw))
                | inr r2 =>
                  cases r2 with
                  | inl b2 =>
                    match b2 with
                    | Exists.intro k2 (And.intro _ hv2) => rw [hv2, int_ofNat_cast] at hadd; omega
                  | inr c2 =>
                    cases c2 with | inl p2 => rw [p2.2] at hadd; omega | inr p2 => rw [p2.2] at hadd; omega
            | inr c1 =>
              cases c1 with
              | inl p1 =>
                rw [p1.2] at hadd
                cases ceF6_lam_val u2 h2 with
                | inl a2 => match a2 with | Exists.intro _ (And.intro _ hv2) => rw [hv2] at hadd; omega
                | inr r2 => cases r2 with
                  | inl b2 => match b2 with | Exists.intro _ (And.intro _ hv2) => rw [hv2] at hadd; omega
                  | inr c2 =>
                    cases c2 with | inl p2 => rw [p2.2] at hadd; omega | inr p2 => rw [p2.2] at hadd; omega
              | inr p1 =>
                rw [p1.2] at hadd
                cases ceF6_lam_val u2 h2 with
                | inl a2 => match a2 with | Exists.intro _ (And.intro _ hv2) => rw [hv2] at hadd; omega
                | inr r2 => cases r2 with
                  | inl b2 => match b2 with | Exists.intro _ (And.intro _ hv2) => rw [hv2] at hadd; omega
                  | inr c2 =>
                    cases c2 with | inl p2 => rw [p2.2] at hadd; omega | inr p2 => rw [p2.2] at hadd; omega
      . match h with
        | Exists.intro k (And.intro hk hlr) =>
          cases k with
          | zero => omega
          | succ m =>
            cases hlr with
            | inl hl =>
              let u1 := List.replicate m (0 : Fin 6) ++ [4]
              let u2 := List.replicate m (1 : Fin 6) ++ [5]
              refine Exists.intro (u1 ++ u2) (And.intro (And.intro
                (Exists.intro (u1, u2) (And.intro rfl (And.intro
                  ((ceF6_lang_iff u1).mpr (Or.inl (Exists.intro m rfl)))
                  ((ceF6_lang_iff u2).mpr (Or.inr (Or.inl (Exists.intro m rfl))))))) ?_) ?_)
              . rw [evalWord_append]; change evalWord ceLam6 u1 + evalWord ceLam6 u2 = 0
                rw [ceLam6_04 m, ceLam6_15 m]; omega
              . rw [evalWordMult_append, cePi6_04, cePi6_15, ratWord_mul]; exact hl
            | inr hr =>
              let u1 := List.replicate m (1 : Fin 6) ++ [5]
              let u2 := List.replicate m (0 : Fin 6) ++ [4]
              refine Exists.intro (u1 ++ u2) (And.intro (And.intro
                (Exists.intro (u1, u2) (And.intro rfl (And.intro
                  ((ceF6_lang_iff u1).mpr (Or.inr (Or.inl (Exists.intro m rfl))))
                  ((ceF6_lang_iff u2).mpr (Or.inl (Exists.intro m rfl)))))) ?_) ?_)
              . rw [evalWord_append]; change evalWord ceLam6 u1 + evalWord ceLam6 u2 = 0
                rw [ceLam6_15 m, ceLam6_04 m]; omega
              . rw [evalWordMult_append, cePi6_15, cePi6_04, ratWord_mul]; exact hr
    exact not_isRegular_trueFalsePairs
      (match s.reg with | Exists.intro d hd => Exists.intro d (fun w => (heq w).symm.trans (hd w)))

private theorem ce_prefix_marker {A : Type} {m : A} {z1 z2 r : List A}
    (h1 : Not (Membership.mem z1 m)) (h2 : Not (Membership.mem z2 m))
    (heq : (z1 ++ [m]) ++ r = z2 ++ [m]) : z1 = z2 /\ r = [] := by
  have heq' : z1 ++ ([m] ++ r) = z2 ++ [m] := by simpa [List.append_assoc] using heq
  match append_prefix_case z1 ([m] ++ r) z2 [m] heq' with
  | Or.inl (Exists.intro s hs) =>
    cases s with
    | nil =>
      rw [List.append_nil] at hs; subst hs
      have htail : [m] ++ r = [m] := List.append_cancel_left heq'
      simp at htail; exact And.intro rfl htail
    | cons c cs =>
      have hcancel : [m] ++ r = (c :: cs) ++ [m] := by
        rw [<- hs, List.append_assoc] at heq'; exact List.append_cancel_left heq'
      simp only [List.cons_append] at hcancel; injection hcancel with hmc _
      have hmem : Membership.mem z2 m := by rw [<- hs, hmc]; simp
      exact False.elim (h2 hmem)
  | Or.inr (Exists.intro s hs) =>
    cases s with
    | nil =>
      rw [List.append_nil] at hs; subst hs
      have htail : [m] ++ r = [m] := List.append_cancel_left heq'
      simp at htail; exact And.intro rfl htail
    | cons c cs =>
      have hcancel : (c :: cs) ++ ([m] ++ r) = [m] := by
        rw [<- hs, List.append_assoc] at heq'; exact List.append_cancel_left heq'
      simp only [List.cons_append] at hcancel; injection hcancel with hmc _
      have hmem : Membership.mem z1 m := by rw [<- hs, hmc]; simp
      exact False.elim (h1 hmem)

private theorem ce_mem_rep_ne {A : Type} {a b : A} (hne : Not (a = b)) (k : Nat) :
    Not (Membership.mem (List.replicate k a) b) := by
  induction k with
  | zero => intro h; cases h
  | succ m ih => intro h; cases h with | head => exact hne rfl | tail _ ht => exact ih ht

private theorem ce_catStarAtom_unambig (a b : Fin 6) (hne : Not (a = b)) :
    IsUnambigRegex (.cat (.star (.atom a)) (.atom b)) := by
  have p : IsPrefixCode (KleeneRegex.atom a).Lang :=
    And.intro (fun _ hw => by rw [hw]; simp) (fun _ _ r hu hv hur => by rw [hu, hv] at hur; simp at hur; exact hur)
  refine IsUnambigRegex.cat (IsUnambigRegex.star (IsUnambigRegex.atom a) p) (IsUnambigRegex.atom b) ?_
  intro u1 v1 u2 v2 hu1 hv1 hu2 hv2 hcat
  match (starAtom_lang a u1).mp hu1, (starAtom_lang a u2).mp hu2 with
  | Exists.intro k1 hk1, Exists.intro k2 hk2 =>
    have hv1' : v1 = [b] := hv1; have hv2' : v2 = [b] := hv2
    rw [hk1, hk2, hv1', hv2'] at hcat
    have hp := ce_prefix_marker (ce_mem_rep_ne hne k1) (ce_mem_rep_ne hne k2) (by rw [List.append_nil]; exact hcat)
    exact And.intro (by rw [hk1, hk2, hp.1]) (by rw [hv1', hv2'])

/-- Unambiguity and prefix-code property of `ceF6` (`Baudru et al. 2022, Section 4` counterexample). -/
theorem ceF6_unambig_and_prefix : IsPrefixCode ceF6.Lang /\ IsUnambigRegex ceF6 := by
  have hdisjA : forall w, Not ((KleeneRegex.cat (.star (.atom (0 : Fin 6))) (.atom 4)).Lang w /\
      (KleeneRegex.cat (.star (.atom (1 : Fin 6))) (.atom 5)).Lang w) := fun w hc => by
    match hc.1, hc.2 with
    | Exists.intro (p1, p2) (And.intro h1 (And.intro h1a h1b)),
      Exists.intro (q1, q2) (And.intro h2 (And.intro h2a h2b)) =>
      dsimp only at h1 h2; have hb1 : p2 = [4] := h1b; have hb2 : q2 = [5] := h2b
      match (starAtom_lang (0 : Fin 6) p1).mp h1a, (starAtom_lang (1 : Fin 6) q1).mp h2a with
      | Exists.intro k1 hk1, Exists.intro k2 hk2 =>
        have heq : List.replicate k1 (0 : Fin 6) ++ [4] = List.replicate k2 1 ++ [5] := by
          rw [<- hk1, <- hb1, h1, <- hk2, <- hb2, h2]
        cases k1 <;> cases k2 <;> cases heq
  have hdisjB : forall w, Not ((KleeneRegex.alt (.cat (.star (.atom (0 : Fin 6))) (.atom 4))
      (.cat (.star (.atom (1 : Fin 6))) (.atom 5))).Lang w /\
      (KleeneRegex.alt (.atom (2 : Fin 6)) (.atom 3)).Lang w) := fun w hc => by
    have hlo : (Exists fun k => w = List.replicate k (0 : Fin 6) ++ [4]) \/
        (Exists fun k => w = List.replicate k (1 : Fin 6) ++ [5]) := by
      cases hc.1 with
      | inl hl =>
        match hl with
        | Exists.intro (p1, p2) (And.intro hp (And.intro hpa hpb)) =>
          have hpb' : p2 = [4] := hpb; dsimp only at hp
          match (starAtom_lang (0 : Fin 6) p1).mp hpa with
          | Exists.intro k hk => exact Or.inl (Exists.intro k (by rw [<- hp, hk, hpb']))
      | inr hr =>
        match hr with
        | Exists.intro (p1, p2) (And.intro hp (And.intro hpa hpb)) =>
          have hpb' : p2 = [5] := hpb; dsimp only at hp
          match (starAtom_lang (1 : Fin 6) p1).mp hpa with
          | Exists.intro k hk => exact Or.inr (Exists.intro k (by rw [<- hp, hk, hpb']))
    cases hlo with
    | inl h0 =>
      match h0 with
      | Exists.intro k hk =>
        cases hc.2 with
        | inl h2 => rw [h2] at hk; cases k <;> cases hk
        | inr h3 => rw [h3] at hk; cases k <;> cases hk
    | inr h1 =>
      match h1 with
      | Exists.intro k hk =>
        cases hc.2 with
        | inl h2 => rw [h2] at hk; cases k <;> cases hk
        | inr h3 => rw [h3] at hk; cases k <;> cases hk
  have hun : IsUnambigRegex ceF6 := IsUnambigRegex.alt
    (IsUnambigRegex.alt (ce_catStarAtom_unambig 0 4 (by decide)) (ce_catStarAtom_unambig 1 5 (by decide)) hdisjA)
    (IsUnambigRegex.alt (IsUnambigRegex.atom 2) (IsUnambigRegex.atom 3) (fun _ hc => by rw [hc.1] at hc; cases hc.2))
    hdisjB
  refine And.intro (And.intro (fun w hw => ?_) (fun u v r hu hv hur => ?_)) hun
  . cases (ceF6_lang_iff w).mp hw with
    | inl h => match h with | Exists.intro k hk => rw [hk]; cases k <;> simp
    | inr hR => cases hR with
      | inl h => match h with | Exists.intro k hk => rw [hk]; cases k <;> simp
      | inr h23 => cases h23 with | inl h2 => rw [h2]; simp | inr h3 => rw [h3]; simp
  . have h1 := ceF6_lam_val u hu; have h2 := ceF6_lam_val v hv
    cases h1 with
    | inl a1 =>
      match a1 with
      | Exists.intro k1 (And.intro hk1 _) =>
        cases h2 with
        | inl a2 =>
          match a2 with
          | Exists.intro k2 (And.intro hk2 _) =>
            rw [hk1, hk2] at hur
            exact (ce_prefix_marker (ce_mem_rep_ne (by decide : Not ((0 : Fin 6) = 4)) k1)
              (ce_mem_rep_ne (by decide : Not ((0 : Fin 6) = 4)) k2) hur).2
        | inr r2 =>
          cases r2 with
          | inl b2 =>
            match b2 with
            | Exists.intro k2 (And.intro hk2 _) => rw [hk1, hk2] at hur; cases k1 <;> cases k2 <;> cases hur
          | inr c2 =>
            cases c2 with
            | inl p2 => rw [hk1, p2.1] at hur; cases k1 <;> cases hur
            | inr p2 => rw [hk1, p2.1] at hur; cases k1 <;> cases hur
    | inr r1 =>
      cases r1 with
      | inl b1 =>
        match b1 with
        | Exists.intro k1 (And.intro hk1 _) =>
          cases h2 with
          | inl a2 =>
            match a2 with
            | Exists.intro k2 (And.intro hk2 _) => rw [hk1, hk2] at hur; cases k1 <;> cases k2 <;> cases hur
          | inr r2 =>
            cases r2 with
            | inl b2 =>
              match b2 with
              | Exists.intro k2 (And.intro hk2 _) =>
                rw [hk1, hk2] at hur
                exact (ce_prefix_marker (ce_mem_rep_ne (by decide : Not ((1 : Fin 6) = 5)) k1)
                  (ce_mem_rep_ne (by decide : Not ((1 : Fin 6) = 5)) k2) hur).2
            | inr c2 =>
              cases c2 with
              | inl p2 => rw [hk1, p2.1] at hur; cases k1 <;> cases hur
              | inr p2 => rw [hk1, p2.1] at hur; cases k1 <;> cases hur
      | inr c1 =>
        cases c1 with
        | inl p1 =>
          rw [p1.1] at hur
          cases h2 with
          | inl a2 => match a2 with | Exists.intro k2 (And.intro hk2 _) => rw [hk2] at hur; cases k2 <;> cases hur
          | inr r2 =>
            cases r2 with
            | inl b2 => match b2 with | Exists.intro k2 (And.intro hk2 _) => rw [hk2] at hur; cases k2 <;> cases hur
            | inr c2 =>
              cases c2 with | inl p2 => rw [p2.1] at hur; cases hur; rfl | inr p2 => rw [p2.1] at hur; cases hur
        | inr p1 =>
          rw [p1.1] at hur
          cases h2 with
          | inl a2 => match a2 with | Exists.intro k2 (And.intro hk2 _) => rw [hk2] at hur; cases k2 <;> cases hur
          | inr r2 =>
            cases r2 with
            | inl b2 => match b2 with | Exists.intro k2 (And.intro hk2 _) => rw [hk2] at hur; cases k2 <;> cases hur
            | inr c2 =>
              cases c2 with | inl p2 => rw [p2.1] at hur; cases hur | inr p2 => rw [p2.1] at hur; cases hur; rfl

/-! ## Section 3: Glushkov Position Functions and Language Equivalence for Linear Regexes -/

/-- Nullability predicate (`krNull r = true` iff `[] in r.Lang`). -/
def krNull {A : Type} : KleeneRegex A -> Bool
  | .empty => false
  | .eps => true
  | .atom _ => false
  | .alt F G => krNull F || krNull G
  | .cat F G => krNull F && krNull G
  | .star _ => true

/-- First-letter predicate for Glushkov construction. -/
def krFirst {A : Type} [DecidableEq A] : KleeneRegex A -> A -> Bool
  | .empty => fun _ => false
  | .eps => fun _ => false
  | .atom a => fun x => decide (x = a)
  | .alt F G => fun x => krFirst F x || krFirst G x
  | .cat F G => fun x => if krNull F then krFirst F x || krFirst G x else krFirst F x
  | .star F => krFirst F

/-- Last-letter predicate for Glushkov construction. -/
def krLast {A : Type} [DecidableEq A] : KleeneRegex A -> A -> Bool
  | .empty => fun _ => false
  | .eps => fun _ => false
  | .atom a => fun x => decide (x = a)
  | .alt F G => fun x => krLast F x || krLast G x
  | .cat F G => fun x => if krNull G then krLast F x || krLast G x else krLast G x
  | .star F => krLast F

/-- Adjacent-letter follower relation for Glushkov construction. -/
def krFollow {A : Type} [DecidableEq A] : KleeneRegex A -> A -> A -> Bool
  | .empty => fun _ _ => false
  | .eps => fun _ _ => false
  | .atom _ => fun _ _ => false
  | .alt F G => fun x y => krFollow F x y || krFollow G x y
  | .cat F G => fun x y => krFollow F x y || krFollow G x y || (krLast F x && krFirst G y)
  | .star F => fun x y => krFollow F x y || (krLast F x && krFirst F y)

/-- Syntactic atom occurrence inside a `KleeneRegex`. -/
def krAtomMem {A : Type} : KleeneRegex A -> A -> Prop
  | .empty => fun _ => False
  | .eps => fun _ => False
  | .atom a => fun x => x = a
  | .alt F G => fun x => krAtomMem F x \/ krAtomMem G x
  | .cat F G => fun x => krAtomMem F x \/ krAtomMem G x
  | .star F => krAtomMem F

/-- Syntactic linearity: all `alt` and `cat` subexpressions have disjoint atom alphabets. -/
def LinearRegex {A : Type} : KleeneRegex A -> Prop
  | .empty => True
  | .eps => True
  | .atom _ => True
  | .alt F G => LinearRegex F /\ LinearRegex G /\ (forall x, krAtomMem F x -> krAtomMem G x -> False)
  | .cat F G => LinearRegex F /\ LinearRegex G /\ (forall x, krAtomMem F x -> krAtomMem G x -> False)
  | .star F => LinearRegex F

/-- Any `krFirst` position belongs to the syntactic atoms of `r`. -/
theorem krFirst_mem {A : Type} [DecidableEq A] {r : KleeneRegex A} {x : A}
    (h : krFirst r x = true) : krAtomMem r x := by
  induction r with
  | empty => cases h
  | eps => cases h
  | atom a => exact (of_decide_eq_true h : x = a)
  | alt F G ihF ihG =>
    cases (Bool.or_eq_true _ _).mp h with | inl hF => exact Or.inl (ihF hF) | inr hG => exact Or.inr (ihG hG)
  | cat F G ihF ihG =>
    dsimp only [krFirst] at h; split at h
    . cases (Bool.or_eq_true _ _).mp h with | inl hF => exact Or.inl (ihF hF) | inr hG => exact Or.inr (ihG hG)
    . exact Or.inl (ihF h)
  | star F ihF => exact ihF h

/-- Any `krLast` position belongs to the syntactic atoms of `r`. -/
theorem krLast_mem {A : Type} [DecidableEq A] {r : KleeneRegex A} {x : A}
    (h : krLast r x = true) : krAtomMem r x := by
  induction r with
  | empty => cases h
  | eps => cases h
  | atom a => exact (of_decide_eq_true h : x = a)
  | alt F G ihF ihG =>
    cases (Bool.or_eq_true _ _).mp h with | inl hF => exact Or.inl (ihF hF) | inr hG => exact Or.inr (ihG hG)
  | cat F G ihF ihG =>
    dsimp only [krLast] at h; split at h
    . cases (Bool.or_eq_true _ _).mp h with | inl hF => exact Or.inl (ihF hF) | inr hG => exact Or.inr (ihG hG)
    . exact Or.inr (ihG h)
  | star F ihF => exact ihF h

/-- Any `krFollow` pair consists of syntactic atoms of `r`. -/
theorem krFollow_mem {A : Type} [DecidableEq A] {r : KleeneRegex A} {x y : A}
    (h : krFollow r x y = true) : krAtomMem r x /\ krAtomMem r y := by
  induction r with
  | empty => cases h
  | eps => cases h
  | atom _ => cases h
  | alt F G ihF ihG =>
    cases (Bool.or_eq_true _ _).mp h with
    | inl hF => have p := ihF hF; exact And.intro (Or.inl p.1) (Or.inl p.2)
    | inr hG => have p := ihG hG; exact And.intro (Or.inr p.1) (Or.inr p.2)
  | cat F G ihF ihG =>
    dsimp only [krFollow] at h
    cases (Bool.or_eq_true _ _).mp h with
    | inl h12 =>
      cases (Bool.or_eq_true _ _).mp h12 with
      | inl hF => have p := ihF hF; exact And.intro (Or.inl p.1) (Or.inl p.2)
      | inr hG => have p := ihG hG; exact And.intro (Or.inr p.1) (Or.inr p.2)
    | inr h3 =>
      have hb := (Bool.and_eq_true _ _).mp h3
      exact And.intro (Or.inl (krLast_mem hb.1)) (Or.inr (krFirst_mem hb.2))
  | star F ihF =>
    dsimp only [krFollow] at h
    cases (Bool.or_eq_true _ _).mp h with
    | inl hF => exact ihF hF
    | inr h3 =>
      have hb := (Bool.and_eq_true _ _).mp h3
      exact And.intro (krLast_mem hb.1) (krFirst_mem hb.2)

/-- Glushkov path tail starting after position `x`. -/
def GlushkovChain {A : Type} [DecidableEq A] (r : KleeneRegex A) (x : A) : List A -> Prop
  | [] => krLast r x = true
  | y :: ys => krFollow r x y = true /\ GlushkovChain r y ys

/-- Accepted Glushkov path for `r` over `A`. -/
def GlushkovPath {A : Type} [DecidableEq A] (r : KleeneRegex A) : List A -> Prop
  | [] => krNull r = true
  | x :: xs => krFirst r x = true /\ GlushkovChain r x xs

/-- Nullability equivalence `krNull r = true <-> r.Lang []`. -/
theorem krNull_iff_lang_nil {A : Type} (r : KleeneRegex A) : krNull r = true <-> r.Lang [] := by
  induction r with
  | empty => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | eps => exact Iff.intro (fun _ => rfl) (fun _ => rfl)
  | atom _ => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | alt F G ihF ihG =>
    dsimp only [krNull, KleeneRegex.Lang]
    exact (iff_of_eq (Bool.or_eq_true _ _)).trans (or_congr ihF ihG)
  | cat F G ihF ihG =>
    dsimp only [krNull, KleeneRegex.Lang]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . have hb := (Bool.and_eq_true _ _).mp h
      exact Exists.intro ([], []) (And.intro rfl (And.intro (ihF.mp hb.1) (ihG.mp hb.2)))
    . match h with
      | Exists.intro (u, v) (And.intro hc (And.intro hu hv)) =>
        cases u with
        | cons _ _ => cases hc
        | nil => cases v with
          | cons _ _ => cases hc
          | nil => exact (Bool.and_eq_true _ _).mpr (And.intro (ihF.mpr hu) (ihG.mpr hv))
  | star _ => exact Iff.intro (fun _ => Exists.intro [] (And.intro rfl (fun _ hm => by cases hm))) (fun _ => rfl)
