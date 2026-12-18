/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17LabeledSemiOutermostCore

/-!
# Counting Modules Core, Turing Machines, and `E_K TIME` (Kop & Simonsen 2017, Secs. 2.1, 2.3, 4.2)

Self-contained Lean 4 formalization of the complexity classes `E_K TIME`, deterministic
right-infinite-tape Turing machines, decision-problem acceptance/decidability by cons-free
applicative term rewriting systems (Definition 2.16), the signature-embedding and observational
equivalence (`AppEquiv`) engine, the `GoodTerm` cons-free rule builder, and the shared base
signature and `PreCountingModule` / `CountingModule` interface (Definition 4.1) from:
- Cynthia Kop and Jakob Grue Simonsen,
  *"Complexity Hierarchies and Higher-order Cons-free Term Rewriting"*,
  *Logical Methods in Computer Science* (LMCS), Vol. 13(3:8), 2017,
  `doi:10.23638/lmcs-13(3:8)2017`, `arXiv:1611.10334`.

## Contents

1. **Exponential Towers, Turing Machines, `E_K TIME`, and `DeciderATRS` (Secs. 2.1, 2.3):**
   - `exp2Tower`, `TMDirection`, `KopTM`, `TMConfig`, `tmStep`, `tmRun`, `InEKTime`,
     and `DeciderATRS` (`Accepts`, `Decides`, `DecidableByConsFreeATRS`, `AcceptableByConsFreeATRS`).
2. **Signature Embeddings, Disjoint Rule Extensions, Cons-Freeness & `AppEquiv` Engine:**
   - `SType.map`, `SigLift`, `ExtendsDisjoint`, `OnlyBaseCtors`, `EvalOnly`, `evalOnly_of_data`,
     `AppEquiv`, `appEquiv_of_matched_rule`, `appEquiv_of_var_rule`, and `appEquiv_of_bool_rule`.
3. **Shared Base Signature, Counting Module Interface & Reusable Rule Builders (Def. 4.1):**
   - `BaseSort`, `BaseCtor`, `BaseSym`, `mkBaseSig`, `encodeBitsBase`, `boolTermBase`, `bitSuffix`,
     `PreCountingModule`, `CountingModule`, `mkIfteRules`, `appEquiv_ifte`, `GoodTerm`,
     `appEquiv_of_ext_var_rule`, `appEquiv_of_ext_mkVars_rule`, `appEquiv_list_nil`,
     and `appEquiv_list_cons`.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Exponential Towers, Turing Machines, `E_K TIME`, and `DeciderATRS` -/

/-- Iterated base-2 exponential tower: `exp2Tower 0 n = n`, `exp2Tower (k+1) n = 2^(exp2Tower k n)`. -/
def exp2Tower : Nat -> Nat -> Nat
  | 0, n => n
  | k + 1, n => 2 ^ exp2Tower k n

/-- Base-2 exponential strictly dominates its exponent (`n < 2^n`). -/
theorem nat_lt_two_pow : forall n : Nat, n < 2 ^ n
  | 0 => Nat.zero_lt_one
  | k + 1 => by
    have h := Nat.add_lt_add_of_lt_of_le (nat_lt_two_pow k) (Nat.pow_pos (a := 2) (n := k) Nat.zero_lt_two)
    rw [Nat.pow_succ, Nat.mul_two]; exact h

/-- For `d >= 1`, `d <= 2^(d - 1)`. -/
theorem nat_le_two_pow_pred : forall d : Nat, 1 <= d -> d <= 2 ^ (d - 1)
  | 0, h => False.elim (Nat.not_succ_le_zero 0 h)
  | 1, _ => Nat.le_refl 1
  | k + 2, _ => by
    have ih : k + 1 <= 2 ^ k := nat_le_two_pow_pred (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have h := Nat.add_le_add ih (Nat.pow_pos (a := 2) (n := k) Nat.zero_lt_two)
    change k + 2 <= 2 ^ (k + 1); rw [Nat.pow_succ, Nat.mul_two]; exact h

/-- `exp2Tower (k + 1) n` is always at least `1`. -/
theorem exp2Tower_pos (k n : Nat) : 1 <= exp2Tower (k + 1) n := Nat.pow_pos Nat.zero_lt_two

/-- `exp2Tower` is monotone in its argument `n`. -/
theorem exp2Tower_mono : forall (k : Nat) {n1 n2 : Nat}, n1 <= n2 -> exp2Tower k n1 <= exp2Tower k n2
  | 0, _, _, h => h
  | k + 1, _, _, h => Nat.pow_le_pow_right Nat.zero_lt_two (exp2Tower_mono k h)

/-- `n <= exp2Tower k n` for all `k, n`. -/
theorem le_exp2Tower : forall (k n : Nat), n <= exp2Tower k n
  | 0, _ => Nat.le_refl _
  | k + 1, n => Nat.le_trans (le_exp2Tower k n) (Nat.le_of_lt (nat_lt_two_pow _))

/-- Helper: `u + y <= u * 2^y` for `u >= 1`. -/
theorem add_le_mul_two_pow {u : Nat} (hu : 1 <= u) : forall y : Nat, u + y <= u * 2 ^ y
  | 0 => by simp
  | y + 1 => by
    have ih := add_le_mul_two_pow hu y
    rw [Nat.pow_succ, <- Nat.mul_assoc, Nat.mul_two]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hu (Nat.le_add_right u y)) (u + y))
      (Nat.add_le_add ih ih)

/-- Additive lower bound `exp2Tower k x + y <= exp2Tower k (x + y)`. -/
theorem exp2Tower_add_le : forall (k x y : Nat), exp2Tower k x + y <= exp2Tower k (x + y)
  | 0, _, _ => Nat.le_refl _
  | k + 1, x, y => by
    have h2 : 2 ^ exp2Tower k x + y <= 2 ^ exp2Tower k x * 2 ^ y :=
      add_le_mul_two_pow (Nat.pow_pos Nat.zero_lt_two) y
    rw [<- Nat.pow_add] at h2
    exact Nat.le_trans h2 (Nat.pow_le_pow_right Nat.zero_lt_two (exp2Tower_add_le k x y))

/-- Multiplicative absorption: `c * exp2Tower (k+1) (a*n) + 1 <= exp2Tower (k+1) ((a+c+1)*(n+1))`. -/
theorem mul_exp2Tower_add_one_le (k c a n : Nat) :
    c * exp2Tower (k + 1) (a * n) + 1 <= exp2Tower (k + 1) ((a + c + 1) * (n + 1)) := by
  have h1 : c * exp2Tower (k + 1) (a * n) + 1 <= (c + 1) * exp2Tower (k + 1) (a * n) := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left (exp2Tower_pos k (a * n)) _
  have h2 : (c + 1) * exp2Tower (k + 1) (a * n) <= 2 ^ (c + 1) * 2 ^ exp2Tower k (a * n) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt (nat_lt_two_pow (c + 1)))
  rw [<- Nat.pow_add, Nat.add_comm (c + 1)] at h2
  have h4 : a * n + (c + 1) <= (a + c + 1) * (n + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (by rw [Nat.add_assoc]; exact Nat.le_add_left (c + 1) a)
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.pow_le_pow_right Nat.zero_lt_two
    (Nat.le_trans (exp2Tower_add_le k (a * n) (c + 1)) (exp2Tower_mono k h4))))

/-- Power absorption `(exp2Tower (k+1) x)^d <= exp2Tower (k+1) (d * x)` for `1 <= x` and `1 <= d`. -/
theorem exp2Tower_pow_le (k x d : Nat) (hx : 1 <= x) (hd : 1 <= d) :
    (exp2Tower (k + 1) x) ^ d <= exp2Tower (k + 1) (d * x) := by
  have hmul : forall m : Nat, d * exp2Tower m x <= exp2Tower m (d * x) := by
    intro m; induction m with
    | zero => exact Nat.le_refl _
    | succ m' ih =>
      have hge1 : 1 <= exp2Tower m' x := Nat.le_trans hx (le_exp2Tower m' x)
      have hle : d - 1 <= (d - 1) * exp2Tower m' x := by
        have h0 := Nat.mul_le_mul_left (d - 1) hge1; rw [Nat.mul_one] at h0; exact h0
      have h1 : d * 2 ^ exp2Tower m' x <= 2 ^ ((d - 1) * exp2Tower m' x) * 2 ^ exp2Tower m' x :=
        Nat.mul_le_mul_right _ (Nat.le_trans (nat_le_two_pow_pred d hd) (Nat.pow_le_pow_right Nat.zero_lt_two hle))
      rw [<- Nat.pow_add] at h1
      have hsum : (d - 1) * exp2Tower m' x + exp2Tower m' x = d * exp2Tower m' x := by
        cases d with | zero => exact False.elim (Nat.not_succ_le_zero 0 hd) | succ d' => simp [Nat.add_mul, Nat.one_mul]
      rw [hsum] at h1; exact Nat.le_trans h1 (Nat.pow_le_pow_right Nat.zero_lt_two ih)
  unfold exp2Tower; rw [<- Nat.pow_mul, Nat.mul_comm]
  exact Nat.pow_le_pow_right Nat.zero_lt_two (hmul k)

/-- Tape head movement direction for a single-tape Turing machine. -/
inductive TMDirection : Type where
  | L : TMDirection
  | R : TMDirection
  deriving DecidableEq, Repr

/-- Deterministic single right-infinite-tape Turing machine (Kop & Simonsen 2017, Section 2.1).
Tape symbols are `Fin numSyms` (`0 = blank`, `1 = bit0`, `2 = bit1`); states are `Fin numStates`
(`0 = start`, `1 = accept`, `2 = reject`). -/
structure KopTM where
  -- Number of tape symbols (`>= 3`: blank, 0, 1).
  numSyms : Nat
  -- Guarantee that blank, 0, and 1 exist.
  three_le_numSyms : 3 <= numSyms
  -- Number of control states (`>= 3`: start, accept, reject).
  numStates : Nat
  -- Guarantee that start, accept, and reject exist.
  three_le_numStates : 3 <= numStates
  -- Deterministic transition function `(state, read) -> (write, dir, nextState)`.
  delta : Fin numStates -> Fin numSyms -> Prod (Fin numSyms) (Prod TMDirection (Fin numStates))

/-- Blank tape symbol (`0`). -/
def KopTM.blankSym (M : KopTM) : Fin M.numSyms :=
  Fin.mk 0 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) M.three_le_numSyms)

/-- Tape symbol encoding input bit `0` (`1`). -/
def KopTM.sym0 (M : KopTM) : Fin M.numSyms :=
  Fin.mk 1 (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) M.three_le_numSyms)

/-- Tape symbol encoding input bit `1` (`2`). -/
def KopTM.sym1 (M : KopTM) : Fin M.numSyms :=
  Fin.mk 2 (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ Nat.zero_lt_one)) M.three_le_numSyms)

/-- Maps a `Bool` input symbol to its tape symbol (`false -> sym0`, `true -> sym1`). -/
def KopTM.bitSym (M : KopTM) : Bool -> Fin M.numSyms | false => M.sym0 | true => M.sym1

/-- Designated start state (`0`). -/
def KopTM.startState (M : KopTM) : Fin M.numStates :=
  Fin.mk 0 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) M.three_le_numStates)

/-- Designated accepting state (`1`). -/
def KopTM.acceptState (M : KopTM) : Fin M.numStates :=
  Fin.mk 1 (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) M.three_le_numStates)

/-- Designated rejecting state (`2`). -/
def KopTM.rejectState (M : KopTM) : Fin M.numStates :=
  Fin.mk 2 (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ Nat.zero_lt_one)) M.three_le_numStates)

/-- `acceptState` and `rejectState` are distinct. -/
theorem KopTM.accept_ne_reject (M : KopTM) : Not (M.acceptState = M.rejectState) := fun h => by
  have hv := congrArg Fin.val h; cases hv

/-- `sym0` and `sym1` are distinct. -/
theorem KopTM.sym0_ne_sym1 (M : KopTM) : Not (M.sym0 = M.sym1) := fun h => by
  have hv := congrArg Fin.val h; cases hv

/-- Instantaneous configuration `(tape, head, state)` of `M`. -/
structure TMConfig (M : KopTM) where
  -- Right-infinite tape contents indexed by cell position `Nat`.
  tape : Nat -> Fin M.numSyms
  -- Current tape head position.
  head : Nat
  -- Current control state.
  state : Fin M.numStates

/-- Initial tape `B x_1 ... x_n B B ...` for binary input `x` (Section 2.1). -/
def initTape (M : KopTM) (x : List Bool) : Nat -> Fin M.numSyms
  | 0 => M.blankSym
  | i + 1 => match x[i]? with | some b => M.bitSym b | none => M.blankSym

/-- Initial configuration `(initTape M x, 0, startState)` on input `x`. -/
def initConfig (M : KopTM) (x : List Bool) : TMConfig M :=
  { tape := initTape M x, head := 0, state := M.startState }

/-- One-step TM transition: stationary on `accept`/`reject`; `none` on moving `L` from cell `0`. -/
def tmStep (M : KopTM) (cfg : TMConfig M) : Option (TMConfig M) :=
  if cfg.state = M.acceptState \/ cfg.state = M.rejectState then some cfg
  else
    let tr := M.delta cfg.state (cfg.tape cfg.head)
    let tape' : Nat -> Fin M.numSyms := fun i => if i = cfg.head then tr.1 else cfg.tape i
    match tr.2.1 with
    | .R => some { tape := tape', head := cfg.head + 1, state := tr.2.2 }
    | .L => match cfg.head with | 0 => none | p + 1 => some { tape := tape', head := p, state := tr.2.2 }

/-- Iterated `t`-step execution of `M` from `cfg`. -/
def tmRun (M : KopTM) : Nat -> TMConfig M -> Option (TMConfig M)
  | 0, cfg => some cfg
  | t + 1, cfg => match tmRun M t cfg with | some cfg' => tmStep M cfg' | none => none

/-- Halting states (`accept` / `reject`) are stationary under `tmStep`. -/
theorem tmStep_halted (M : KopTM) {cfg : TMConfig M}
    (hh : cfg.state = M.acceptState \/ cfg.state = M.rejectState) : tmStep M cfg = some cfg := by
  unfold tmStep; exact ite_of_true hh

/-- Once halted at step `t`, `tmRun` remains in the same configuration at all `t' >= t`. -/
theorem tmRun_stationary (M : KopTM) {cfg cfgH : TMConfig M} {t : Nat}
    (hrun : tmRun M t cfg = some cfgH)
    (hh : cfgH.state = M.acceptState \/ cfgH.state = M.rejectState) :
    forall k : Nat, tmRun M (t + k) cfg = some cfgH
  | 0 => hrun
  | k + 1 => by
    rw [<- Nat.add_assoc]; unfold tmRun; rw [tmRun_stationary M hrun hh k]; dsimp only
    exact tmStep_halted M hh

/-- If `tmRun M T cfg = some cfgT`, then every prefix `t <= T` succeeds with some `cfg_t`. -/
theorem tmRun_prefix_some (M : KopTM) {cfg cfgT : TMConfig M} {T : Nat}
    (hrun : tmRun M T cfg = some cfgT) :
    forall t : Nat, t <= T -> Exists fun cfg_t => tmRun M t cfg = some cfg_t := by
  induction T generalizing cfgT with
  | zero => intro t ht; have ht0 := Nat.eq_zero_of_le_zero ht; subst ht0; exact Exists.intro cfg rfl
  | succ k ih =>
    intro t ht
    cases hprev : tmRun M k cfg with
    | none => unfold tmRun at hrun; rw [hprev] at hrun; cases hrun
    | some cfgK =>
      cases Nat.eq_or_lt_of_le ht with
      | inl heq => subst heq; exact Exists.intro cfgT hrun
      | inr hlt => exact ih hprev t (Nat.le_of_lt_succ hlt)

/-- Head position after `t` steps from `initConfig M x` is bounded by `t`. -/
theorem tmRun_head_le (M : KopTM) (x : List Bool) :
    forall (t : Nat) {cfg : TMConfig M}, tmRun M t (initConfig M x) = some cfg -> cfg.head <= t
  | 0, _, h => by cases Option.some.inj h; exact Nat.le_refl 0
  | k + 1, cfg, h => by
    unfold tmRun at h
    cases hprev : tmRun M k (initConfig M x) with
    | none => rw [hprev] at h; cases h
    | some cfgK =>
      rw [hprev] at h; dsimp only at h
      have ih := tmRun_head_le M x k hprev
      unfold tmStep at h
      by_cases hh : cfgK.state = M.acceptState \/ cfgK.state = M.rejectState
      . rw [ite_of_true hh] at h; cases Option.some.inj h; exact Nat.le_trans ih (Nat.le_succ k)
      . rw [ite_of_false hh] at h; dsimp only at h
        cases hdir : (M.delta cfgK.state (cfgK.tape cfgK.head)).2.1 with
        | R => rw [hdir] at h; cases Option.some.inj h; exact Nat.succ_le_succ ih
        | L =>
          rw [hdir] at h
          cases hhd : cfgK.head with
          | zero => rw [hhd] at h; cases h
          | succ p =>
            rw [hhd] at h; cases Option.some.inj h; rw [hhd] at ih
            exact Nat.le_trans (Nat.le_succ p) (Nat.le_trans ih (Nat.le_succ k))

/-- `M` decides binary language `L` on non-empty strings `{0,1}^+` within time bound `f`. -/
def KopTM.DecidesInTime (M : KopTM) (L : List Bool -> Prop) (f : Nat -> Nat) : Prop :=
  forall x : List Bool, 1 <= x.length ->
    Exists fun cfg : TMConfig M =>
      tmRun M (f x.length) (initConfig M x) = some cfg /\
      (L x -> cfg.state = M.acceptState) /\ (Not (L x) -> cfg.state = M.rejectState)

/-- Complexity class `E_K TIME = \bigcup_{a} TIME(exp_2^K(a * n))` for `K >= 1` (Section 2.1). -/
def InEKTime (K : Nat) (L : List Bool -> Prop) : Prop :=
  1 <= K /\ Exists fun M : KopTM => Exists fun a : Nat => Exists fun c : Nat =>
    M.DecidesInTime L (fun n => c * exp2Tower K (a * n))

/-- A finite ATRS packaged with its bitlist/boolean decision interface (Definition 2.16). -/
structure DeciderATRS where
  -- Underlying signature.
  sig : Sig
  -- Complete enumeration of sorts.
  allSorts : List sig.SortId
  -- Completeness proof for `allSorts`.
  allSorts_complete : forall s : sig.SortId, Membership.mem allSorts s
  -- Complete enumeration of symbols.
  allSyms : List sig.Sym
  -- Completeness proof for `allSyms`.
  allSyms_complete : forall f : sig.Sym, Membership.mem allSyms f
  -- Explicit finite rewrite rules.
  atrs : FinATRS sig
  -- Designated sorts `list`, `symb`, and `bool`.
  sortList : sig.SortId
  sortSymb : sig.SortId
  sortBool : sig.SortId
  -- Designated constructors `nil`, `cons`, `0`, `1`, `true`, `false`.
  cNil : sig.Sym
  cCons : sig.Sym
  cBit0 : sig.Sym
  cBit1 : sig.Sym
  cTrue : sig.Sym
  cFalse : sig.Sym
  -- Designated decision entry symbol `decide : list -> bool`.
  dDecide : sig.Sym
  -- Constructor and typing witnesses for the I/O interface.
  cNil_ctor : sig.isCtor cNil = true
  cNil_type : sig.symType cNil = .base sortList
  cCons_ctor : sig.isCtor cCons = true
  cCons_type : sig.symType cCons = .arr (.base sortSymb) (.arr (.base sortList) (.base sortList))
  cBit0_ctor : sig.isCtor cBit0 = true
  cBit0_type : sig.symType cBit0 = .base sortSymb
  cBit1_ctor : sig.isCtor cBit1 = true
  cBit1_type : sig.symType cBit1 = .base sortSymb
  cTrue_ctor : sig.isCtor cTrue = true
  cTrue_type : sig.symType cTrue = .base sortBool
  cFalse_ctor : sig.isCtor cFalse = true
  cFalse_type : sig.symType cFalse = .base sortBool
  cTrue_ne_cFalse : Not (cTrue = cFalse)
  cBit0_ne_cBit1 : Not (cBit0 = cBit1)
  dDecide_defn : sig.isCtor dDecide = false
  dDecide_type : sig.symType dDecide = .arr (.base sortList) (.base sortBool)

/-- Encodes a binary string `x : List Bool` as a `list`-sorted data term. -/
def DeciderATRS.encodeBits (D : DeciderATRS) : List Bool -> Term D.sig
  | [] => .sym D.cNil
  | b :: bs => .app (.app (.sym D.cCons) (.sym (if b then D.cBit1 else D.cBit0))) (D.encodeBits bs)

/-- `encodeBits` always has base sort `sortList`. -/
theorem DeciderATRS.encodeBits_hasType (D : DeciderATRS) :
    forall x : List Bool, HasType (D.encodeBits x) (.base D.sortList)
  | [] => by unfold DeciderATRS.encodeBits HasType Term.typeOf?; rw [D.cNil_type]
  | b :: bs => by
    have hbit : HasType (.sym (if b then D.cBit1 else D.cBit0)) (.base D.sortSymb) := by
      cases b <;> (unfold HasType Term.typeOf?; simp [D.cBit0_type, D.cBit1_type])
    have hcons : HasType (.sym D.cCons) (.arr (.base D.sortSymb) (.arr (.base D.sortList) (.base D.sortList))) := by
      unfold HasType Term.typeOf?; exact congrArg some D.cCons_type
    exact HasType.app (HasType.app hcons hbit) (D.encodeBits_hasType bs)

/-- `encodeBits` always produces a data term. -/
theorem DeciderATRS.encodeBits_isData (D : DeciderATRS) :
    forall x : List Bool, IsData (D.encodeBits x)
  | [] => And.intro (IsPattern.ctor D.cNil [] D.sortList D.cNil_ctor (D.encodeBits_hasType [])
      (fun _ h => False.elim (List.not_mem_nil h))) rfl
  | b :: bs => by
    have ih := D.encodeBits_isData bs
    have hbitP : IsPattern (.sym (if b then D.cBit1 else D.cBit0) : Term D.sig) := by
      cases b with
      | false =>
        exact IsPattern.ctor D.cBit0 [] D.sortSymb D.cBit0_ctor
          (by unfold HasType Term.typeOf?; exact congrArg some D.cBit0_type)
          (fun _ h => False.elim (List.not_mem_nil h))
      | true =>
        exact IsPattern.ctor D.cBit1 [] D.sortSymb D.cBit1_ctor
          (by unfold HasType Term.typeOf?; exact congrArg some D.cBit1_type)
          (fun _ h => False.elim (List.not_mem_nil h))
    refine And.intro ?_ (by unfold DeciderATRS.encodeBits Term.vars; rw [ih.2]; rfl)
    have heq : D.encodeBits (b :: bs) =
        Term.mkApps (.sym D.cCons) [.sym (if b then D.cBit1 else D.cBit0), D.encodeBits bs] := rfl
    rw [heq]; refine IsPattern.ctor D.cCons _ D.sortList D.cCons_ctor (D.encodeBits_hasType (b :: bs)) ?_
    intro a ha
    cases List.mem_cons.mp ha with
    | inl e => subst e; exact hbitP
    | inr hm =>
      cases List.mem_cons.mp hm with
      | inl e => subst e; exact ih.1
      | inr h => exact False.elim (List.not_mem_nil h)

/-- Type order of a `DeciderATRS`. -/
def DeciderATRS.order (D : DeciderATRS) : Nat := Sig.orderOfSyms D.allSyms

/-- `D` accepts `L` on `{0,1}^+` (Definition 2.16). -/
def DeciderATRS.Accepts (D : DeciderATRS) (L : List Bool -> Prop) : Prop :=
  forall x : List Bool, 1 <= x.length ->
    (RedStar (Step D.atrs.toRuleSet) (.app (.sym D.dDecide) (D.encodeBits x)) (.sym D.cTrue) <-> L x)

/-- `D` decides `L` on `{0,1}^+` (Definition 2.16). -/
def DeciderATRS.Decides (D : DeciderATRS) (L : List Bool -> Prop) : Prop :=
  D.Accepts L /\
  forall x : List Bool, 1 <= x.length ->
    (RedStar (Step D.atrs.toRuleSet) (.app (.sym D.dDecide) (D.encodeBits x)) (.sym D.cFalse) <-> Not (L x))

/-- Language `L` is accepted by a left-linear cons-free constructor ATRS of order `<= K`. -/
def AcceptableByConsFreeATRS (K : Nat) (L : List Bool -> Prop) : Prop :=
  Exists fun D : DeciderATRS => ValidConsFreeATRS D.atrs.toRuleSet /\ D.order <= K /\ D.Accepts L

/-- Language `L` is decided by a left-linear cons-free constructor ATRS of order `<= K`. -/
def DecidableByConsFreeATRS (K : Nat) (L : List Bool -> Prop) : Prop :=
  Exists fun D : DeciderATRS => ValidConsFreeATRS D.atrs.toRuleSet /\ D.order <= K /\ D.Decides L

/-- Every language decided by an order-`K` cons-free ATRS is also accepted by one. -/
theorem acceptable_of_decidable {K : Nat} {L : List Bool -> Prop}
    (h : DecidableByConsFreeATRS K L) : AcceptableByConsFreeATRS K L :=
  match h with | Exists.intro D (And.intro h1 (And.intro h2 h3)) => Exists.intro D (And.intro h1 (And.intro h2 h3.1))

/-! ## Section 2: Signature Embeddings, Disjoint Extensions, Cons-Freeness & `AppEquiv` Engine -/

/-- Functorial sort renaming on simple types. -/
def SType.map {S1 S2 : Type} (f : S1 -> S2) : SType S1 -> SType S2
  | .base s => .base (f s)
  | .arr a b => .arr (SType.map f a) (SType.map f b)

/-- `SType.map id` is the identity. -/
theorem SType.map_id {S : Type} : forall t : SType S, SType.map id t = t
  | .base _ => rfl | .arr a b => by simp [SType.map, SType.map_id a, SType.map_id b]

/-- `SType.map` respects function composition. -/
theorem SType.map_comp {S1 S2 S3 : Type} (g : S2 -> S3) (f : S1 -> S2) :
    forall t : SType S1, SType.map g (SType.map f t) = SType.map (fun x => g (f x)) t
  | .base _ => rfl | .arr a b => by simp [SType.map, SType.map_comp g f a, SType.map_comp g f b]

/-- `SType.map` preserves type order. -/
theorem SType.order_map {S1 S2 : Type} (f : S1 -> S2) :
    forall t : SType S1, (SType.map f t).order = t.order
  | .base _ => rfl | .arr a b => by simp [SType.map, SType.order, SType.order_map f a, SType.order_map f b]

/-- `SType.map` is injective whenever `f` is injective. -/
theorem SType.map_inj {S1 S2 : Type} {f : S1 -> S2} (hinj : forall x y, f x = f y -> x = y) :
    forall {t1 t2 : SType S1}, SType.map f t1 = SType.map f t2 -> t1 = t2
  | .base _, .base _, h => by injection h with hs; exact congrArg SType.base (hinj _ _ hs)
  | .base _, .arr _ _, h => nomatch h | .arr _ _, .base _, h => nomatch h
  | .arr _ _, .arr _ _, h => by
    injection h with ha hb
    rw [SType.map_inj hinj ha, SType.map_inj hinj hb]

/-- `SType.map` distributes over `mkArr`. -/
theorem SType.map_mkArr {S1 S2 : Type} (f : S1 -> S2) (as : List (SType S1)) (s : S1) :
    SType.map f (SType.mkArr as s) = SType.mkArr (as.map (SType.map f)) (f s) := by
  induction as with | nil => rfl | cons _ _ ih => simp [SType.mkArr, SType.map, ih]

/-- `SType.map` distributes over `foldr SType.arr`. -/
theorem SType.map_foldr_arr {S1 S2 : Type} (f : S1 -> S2) (as : List (SType S1)) (ty : SType S1) :
    SType.map f (as.foldr SType.arr ty) = (as.map (SType.map f)).foldr SType.arr (SType.map f ty) := by
  induction as with | nil => rfl | cons _ _ ih => simp [SType.map, ih]

/-- Order characterization of `as.foldr SType.arr ret`. -/
theorem SType.order_foldr_arr_le_iff {S : Type} {K : Nat} :
    forall {as : List (SType S)} {ret : SType S},
      (as.foldr SType.arr ret).order <= K <->
        ret.order <= K /\ (forall a, Membership.mem as a -> a.order + 1 <= K)
  | [], _ => by simp
  | a :: as, ret => by
    simp only [List.foldr_cons, SType.order, Nat.max_le]; rw [SType.order_foldr_arr_le_iff]
    exact Iff.intro
      (fun h => And.intro h.2.1 (fun x hx => match List.mem_cons.mp hx with
        | Or.inl e => by subst e; exact h.1 | Or.inr hm => h.2.2 x hm))
      (fun h => And.intro (h.2 a (List.mem_cons_self ..))
        (And.intro h.1 (fun x hx => h.2 x (List.mem_cons_of_mem a hx))))

/-- Injective, type- and constructor-preserving signature embedding `sig1 -> sig2`. -/
structure SigLift (sig1 sig2 : Sig) where
  -- Sort embedding.
  mapSort : sig1.SortId -> sig2.SortId
  -- Symbol embedding.
  mapSym : sig1.Sym -> sig2.Sym
  -- Injectivity on sorts.
  mapSort_inj : forall s1 s2, mapSort s1 = mapSort s2 -> s1 = s2
  -- Injectivity on symbols.
  mapSym_inj : forall f1 f2, mapSym f1 = mapSym f2 -> f1 = f2
  -- Type preservation.
  symType_map : forall f, sig2.symType (mapSym f) = SType.map mapSort (sig1.symType f)
  -- Constructor-partition preservation.
  isCtor_map : forall f, sig2.isCtor (mapSym f) = sig1.isCtor f

/-- Identity signature embedding. -/
def SigLift.id (sig : Sig) : SigLift sig sig where
  mapSort := _root_.id
  mapSym := _root_.id
  mapSort_inj := fun _ _ h => h
  mapSym_inj := fun _ _ h => h
  symType_map := fun f => (SType.map_id (sig.symType f)).symm
  isCtor_map := fun _ => rfl

/-- Composition of signature embeddings. -/
def SigLift.comp {sig1 sig2 sig3 : Sig} (e2 : SigLift sig2 sig3) (e1 : SigLift sig1 sig2) :
    SigLift sig1 sig3 where
  mapSort := fun s => e2.mapSort (e1.mapSort s)
  mapSym := fun f => e2.mapSym (e1.mapSym f)
  mapSort_inj := fun _ _ h => e1.mapSort_inj _ _ (e2.mapSort_inj _ _ h)
  mapSym_inj := fun _ _ h => e1.mapSym_inj _ _ (e2.mapSym_inj _ _ h)
  symType_map := fun f => by rw [e2.symType_map, e1.symType_map, SType.map_comp]
  isCtor_map := fun f => by rw [e2.isCtor_map, e1.isCtor_map]

/-- Maps a simple type along a `SigLift`. -/
def SigLift.mapType {sig1 sig2 : Sig} (e : SigLift sig1 sig2) (ty : SType sig1.SortId) :
    SType sig2.SortId := SType.map e.mapSort ty

/-- Maps a typed variable along a `SigLift`. -/
def SigLift.mapVar {sig1 sig2 : Sig} (e : SigLift sig1 sig2) (v : Var sig1) : Var sig2 :=
  (v.1, e.mapType v.2)

/-- `mapVar` is injective. -/
theorem SigLift.mapVar_inj {sig1 sig2 : Sig} (e : SigLift sig1 sig2) {v1 v2 : Var sig1}
    (h : e.mapVar v1 = e.mapVar v2) : v1 = v2 := by
  cases v1; cases v2; unfold SigLift.mapVar SigLift.mapType at h
  injection h with hn ht; exact Prod.ext hn (SType.map_inj e.mapSort_inj ht)

/-- Maps a term along a `SigLift`. -/
def SigLift.mapTerm {sig1 sig2 : Sig} (e : SigLift sig1 sig2) : Term sig1 -> Term sig2
  | .var v => .var (e.mapVar v)
  | .sym f => .sym (e.mapSym f)
  | .app s t => .app (e.mapTerm s) (e.mapTerm t)

/-- Maps a rewrite rule along a `SigLift`. -/
def SigLift.mapRule {sig1 sig2 : Sig} (e : SigLift sig1 sig2) (rl : Rule sig1) : Rule sig2 :=
  Rule.mk (e.mapTerm rl.lhs) (e.mapTerm rl.rhs)

/-- `mapTerm` is injective. -/
theorem SigLift.mapTerm_inj {sig1 sig2 : Sig} (e : SigLift sig1 sig2) :
    forall {s t : Term sig1}, e.mapTerm s = e.mapTerm t -> s = t
  | .var _, .var _, h => by injection h with hv; exact congrArg Term.var (e.mapVar_inj hv)
  | .sym _, .sym _, h => by injection h with hf; exact congrArg Term.sym (e.mapSym_inj _ _ hf)
  | .app _ _, .app _ _, h => by
    injection h with h1 h2; rw [e.mapTerm_inj h1, e.mapTerm_inj h2]
  | .var _, .sym _, h => nomatch h | .var _, .app _ _, h => nomatch h
  | .sym _, .var _, h => nomatch h | .sym _, .app _ _, h => nomatch h
  | .app _ _, .var _, h => nomatch h | .app _ _, .sym _, h => nomatch h

/-- `mapTerm` distributes over `mkApps`. -/
theorem SigLift.mapTerm_mkApps {sig1 sig2 : Sig} (e : SigLift sig1 sig2)
    (h : Term sig1) (args : List (Term sig1)) :
    e.mapTerm (Term.mkApps h args) = Term.mkApps (e.mapTerm h) (args.map e.mapTerm) := by
  induction args generalizing h with | nil => rfl | cons a _ ih => exact ih (.app h a)

/-- `mapTerm` commutes with `Term.head`. -/
theorem SigLift.head_mapTerm {sig1 sig2 : Sig} (e : SigLift sig1 sig2) :
    forall t : Term sig1, (e.mapTerm t).head = e.mapTerm t.head
  | .var _ => rfl | .sym _ => rfl | .app s _ => e.head_mapTerm s

/-- `mapTerm` commutes with `SigLift.comp`. -/
theorem SigLift.mapTerm_comp {sig1 sig2 sig3 : Sig} (e2 : SigLift sig2 sig3) (e1 : SigLift sig1 sig2) :
    forall t : Term sig1, e2.mapTerm (e1.mapTerm t) = (e2.comp e1).mapTerm t
  | .var v => congrArg Term.var (Prod.ext rfl (SType.map_comp e2.mapSort e1.mapSort v.2))
  | .sym _ => rfl
  | .app s t => by simp [SigLift.mapTerm, SigLift.mapTerm_comp e2 e1 s, SigLift.mapTerm_comp e2 e1 t]

/-- `mapRule` commutes with `SigLift.comp`. -/
theorem SigLift.mapRule_comp {sig1 sig2 sig3 : Sig} (e2 : SigLift sig2 sig3) (e1 : SigLift sig1 sig2)
    (rl : Rule sig1) : e2.mapRule (e1.mapRule rl) = (e2.comp e1).mapRule rl := by
  unfold SigLift.mapRule; rw [SigLift.mapTerm_comp, SigLift.mapTerm_comp]

/-- `mapTerm` commutes with `Term.typeOf?`. -/
theorem SigLift.typeOf?_mapTerm {sig1 sig2 : Sig} (e : SigLift sig1 sig2) :
    forall t : Term sig1, (e.mapTerm t).typeOf? = t.typeOf?.map e.mapType
  | .var _ => rfl
  | .sym f => by unfold SigLift.mapTerm Term.typeOf? SigLift.mapType; rw [e.symType_map]; rfl
  | .app s t => by
    simp only [SigLift.mapTerm, Term.typeOf?, e.typeOf?_mapTerm s, e.typeOf?_mapTerm t]
    cases s.typeOf? with
    | none => rfl
    | some tyS =>
      cases t.typeOf? with
      | none => cases tyS <;> rfl
      | some tyT =>
        cases tyS with
        | base _ => rfl
        | arr a b =>
          simp only [Option.map, SigLift.mapType, SType.map]
          by_cases heq : a = tyT
          . subst heq; simp
          . have hne : Not (SType.map e.mapSort a = SType.map e.mapSort tyT) :=
              fun h => heq (SType.map_inj e.mapSort_inj h)
            simp [heq, hne]

/-- `mapTerm` preserves `HasType`. -/
theorem SigLift.hasType_mapTerm {sig1 sig2 : Sig} (e : SigLift sig1 sig2) {t : Term sig1}
    {ty : SType sig1.SortId} (h : HasType t ty) : HasType (e.mapTerm t) (e.mapType ty) := by
  unfold HasType at *; rw [e.typeOf?_mapTerm, h]; rfl

/-- `mapTerm` commutes with `Term.vars`. -/
theorem SigLift.vars_mapTerm {sig1 sig2 : Sig} (e : SigLift sig1 sig2) :
    forall t : Term sig1, (e.mapTerm t).vars = t.vars.map e.mapVar
  | .var _ => rfl | .sym _ => rfl
  | .app s t => by simp [SigLift.mapTerm, Term.vars, e.vars_mapTerm s, e.vars_mapTerm t]

/-- `NoDup` is preserved by injective list mapping. -/
theorem noDup_map_of_inj {alpha beta : Type} {f : alpha -> beta}
    (hinj : forall x y, f x = f y -> x = y) :
    forall {xs : List alpha}, NoDup xs -> NoDup (xs.map f)
  | [], .nil => NoDup.nil
  | _ :: _, .cons hnot hnd =>
    NoDup.cons (fun hmem => match List.mem_map.mp hmem with
      | Exists.intro y (And.intro hy heq) => hnot (by rw [<- hinj _ _ heq]; exact hy)) (noDup_map_of_inj hinj hnd)

/-- `mapTerm` preserves `IsPattern`. -/
theorem SigLift.isPattern_mapTerm {sig1 sig2 : Sig} (e : SigLift sig1 sig2) {p : Term sig1}
    (hp : IsPattern p) : IsPattern (e.mapTerm p) := by
  induction hp with
  | var v => exact IsPattern.var (e.mapVar v)
  | ctor c args iota hc hty _ ih =>
    rw [e.mapTerm_mkApps]
    have hty' : HasType (Term.mkApps (.sym (e.mapSym c)) (args.map e.mapTerm)) (.base (e.mapSort iota)) := by
      have h0 := e.hasType_mapTerm hty; rw [e.mapTerm_mkApps] at h0; exact h0
    refine IsPattern.ctor (e.mapSym c) (args.map e.mapTerm) (e.mapSort iota)
      (by rw [e.isCtor_map]; exact hc) hty' ?_
    intro a ha; match List.mem_map.mp ha with | Exists.intro b (And.intro hb heq) => rw [<- heq]; exact ih b hb

/-- `mapTerm` preserves `IsData`. -/
theorem SigLift.isData_mapTerm {sig1 sig2 : Sig} (e : SigLift sig1 sig2) {d : Term sig1}
    (hd : IsData d) : IsData (e.mapTerm d) :=
  And.intro (e.isPattern_mapTerm hd.1) (by rw [e.vars_mapTerm, hd.2]; rfl)

/-- `mapTerm` preserves `StrictSubterm`. -/
theorem SigLift.strictSubterm_mapTerm {sig1 sig2 : Sig} (e : SigLift sig1 sig2) :
    forall {s t : Term sig1}, StrictSubterm s t -> StrictSubterm (e.mapTerm s) (e.mapTerm t)
  | .var _, _, h => False.elim h | .sym _, _, h => False.elim h
  | .app _ _, _, Or.inl h1 => Or.inl (e.strictSubterm_mapTerm h1)
  | .app _ _, _, Or.inr (Or.inl rfl) => Or.inr (Or.inl rfl)
  | .app _ _, _, Or.inr (Or.inr h2) => Or.inr (Or.inr (e.strictSubterm_mapTerm h2))

/-- Inverse of `StrictSubterm` under `mapTerm`. -/
theorem SigLift.strictSubterm_mapTerm_inv {sig1 sig2 : Sig} (e : SigLift sig1 sig2) :
    forall {s : Term sig1} {u : Term sig2},
      StrictSubterm (e.mapTerm s) u -> Exists fun t : Term sig1 => StrictSubterm s t /\ u = e.mapTerm t
  | .var _, _, h => False.elim h | .sym _, _, h => False.elim h
  | .app _ _, _, Or.inl h1 =>
    match e.strictSubterm_mapTerm_inv h1 with
    | Exists.intro t (And.intro ht heq) => Exists.intro t (And.intro (Or.inl ht) heq)
  | .app _ s2, _, Or.inr (Or.inl heq) => Exists.intro s2 (And.intro (Or.inr (Or.inl rfl)) heq.symm)
  | .app _ _, _, Or.inr (Or.inr h2) =>
    match e.strictSubterm_mapTerm_inv h2 with
    | Exists.intro t (And.intro ht heq) => Exists.intro t (And.intro (Or.inr (Or.inr ht)) heq)

/-- `mapRule` preserves all four components of `ValidConsFreeATRS`. -/
theorem SigLift.validConsFree_mapRule {sig1 sig2 : Sig} (e : SigLift sig1 sig2) {rl : Rule sig1}
    (h : rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree) :
    (e.mapRule rl).Valid /\ (e.mapRule rl).IsCtorRule /\
    (e.mapRule rl).IsLeftLinear /\ (e.mapRule rl).IsConsFree := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . refine And.intro ?_ ?_
    . cases h.1.1 with
      | intro ty hty =>
        exact Exists.intro (e.mapType ty) (And.intro (e.hasType_mapTerm hty.1) (e.hasType_mapTerm hty.2))
    . intro v hv
      unfold SigLift.mapRule at hv; unfold SigLift.mapRule
      simp only at hv; simp only
      rw [e.vars_mapTerm] at hv; rw [e.vars_mapTerm]
      match List.mem_map.mp hv with
      | Exists.intro w (And.intro hw heq) =>
        rw [<- heq]; exact List.mem_map.mpr (Exists.intro w (And.intro (h.1.2 w hw) rfl))
  . match h.2.1 with
    | Exists.intro f (Exists.intro pats (And.intro hf (And.intro hlhs hpat))) =>
      refine Exists.intro (e.mapSym f) (Exists.intro (pats.map e.mapTerm)
        (And.intro (by rw [e.isCtor_map]; exact hf)
          (And.intro (by unfold SigLift.mapRule; simp only [hlhs, e.mapTerm_mkApps]; rfl) ?_)))
      intro p hp
      match List.mem_map.mp hp with
      | Exists.intro q (And.intro hq heq) => rw [<- heq]; exact e.isPattern_mapTerm (hpat q hq)
  . unfold Rule.IsLeftLinear SigLift.mapRule; simp only [e.vars_mapTerm]
    exact noDup_map_of_inj (fun _ _ h => e.mapVar_inj h) h.2.2.1
  . intro s hs hch
    unfold SigLift.mapRule at hs; unfold SigLift.mapRule
    simp only at hs; simp only
    have hex : Exists fun t : Term sig1 => Subterm rl.rhs t /\ s = e.mapTerm t :=
      match hs with
      | Or.inl heq => Exists.intro rl.rhs (And.intro (Or.inl rfl) heq.symm)
      | Or.inr hstr => match e.strictSubterm_mapTerm_inv hstr with
        | Exists.intro t (And.intro ht heq) => Exists.intro t (And.intro (Or.inr ht) heq)
    match hex with
    | Exists.intro t (And.intro ht heq_s) =>
      have hch_t : HasCtorHead t :=
        match hch with
        | Exists.intro c (Exists.intro _ (And.intro hc heq_c)) => by
          have hhd := congrArg Term.head (heq_s.symm.trans heq_c)
          rw [e.head_mapTerm, Term.head_mkApps] at hhd; simp only [Term.head] at hhd
          cases hth : t.head with
          | var _ => rw [hth] at hhd; cases hhd
          | app a b => exact False.elim (Term.head_not_app t a b hth)
          | sym f =>
            rw [hth] at hhd; unfold SigLift.mapTerm at hhd; cases hhd
            have hfc : sig1.isCtor f = true := by rw [<- e.isCtor_map]; exact hc
            have hmk := Term.mkApps_head_args t; rw [hth] at hmk
            exact Exists.intro f (Exists.intro t.args (And.intro hfc hmk.symm))
      cases h.2.2.2 t ht hch_t with
      | inl hdata => left; rw [heq_s]; exact e.isData_mapTerm hdata
      | inr hstr => right; rw [heq_s]; exact e.strictSubterm_mapTerm hstr

/-- Predicate stating that every constructor occurring in a term has a base (nullary) type. -/
def OnlyBaseCtors {sig : Sig} : Term sig -> Prop
  | .var _ => True
  | .sym f => sig.isCtor f = true -> Exists fun s => sig.symType f = .base s
  | .app a b => OnlyBaseCtors a /\ OnlyBaseCtors b

/-- `OnlyBaseCtors` distributes over `mkApps`. -/
theorem onlyBaseCtors_mkApps_iff {sig : Sig} (h : Term sig) (args : List (Term sig)) :
    OnlyBaseCtors (Term.mkApps h args) <->
      OnlyBaseCtors h /\ (forall a, Membership.mem args a -> OnlyBaseCtors a) := by
  induction args generalizing h with
  | nil => simp [Term.mkApps]
  | cons a _ ih =>
    simp only [Term.mkApps_cons]; rw [ih (.app h a)]; simp only [OnlyBaseCtors]
    exact Iff.intro
      (fun h1 => And.intro h1.1.1 (fun x hx => match List.mem_cons.mp hx with
        | Or.inl e => by subst e; exact h1.1.2 | Or.inr hm => h1.2 x hm))
      (fun h1 => And.intro (And.intro h1.1 (h1.2 a (List.mem_cons_self ..)))
        (fun x hx => h1.2 x (List.mem_cons_of_mem a hx)))

/-- `OnlyBaseCtors` propagates to subterms. -/
theorem OnlyBaseCtors.of_subterm {sig : Sig} :
    forall {s t : Term sig}, OnlyBaseCtors s -> Subterm s t -> OnlyBaseCtors t
  | _, _, hs, Or.inl rfl => hs
  | .var _, _, _, Or.inr h => False.elim h | .sym _, _, _, Or.inr h => False.elim h
  | .app _ _, _, hs, Or.inr (Or.inl h1) => hs.1.of_subterm (Or.inr h1)
  | .app _ _, _, hs, Or.inr (Or.inr h2) => hs.2.of_subterm h2

/-- Any well-typed rule whose RHS uses only base-type constructors is automatically cons-free. -/
theorem isConsFree_of_onlyBaseCtors {sig : Sig} {rl : Rule sig}
    (hwt : WellTyped rl.rhs) (hbc : OnlyBaseCtors rl.rhs) : rl.IsConsFree := by
  intro s hs hch; left
  match hch with
  | Exists.intro c (Exists.intro cargs (And.intro hc heq)) =>
    have hbc_s := hbc.of_subterm hs; rw [heq, onlyBaseCtors_mkApps_iff] at hbc_s
    match hbc_s.1 hc with
    | Exists.intro iota hiota =>
      cases cargs with
      | nil =>
        rw [heq]; refine And.intro (IsPattern.ctor c [] iota hc ?_ (fun _ h => False.elim (List.not_mem_nil h))) rfl
        unfold HasType Term.mkApps Term.typeOf?; exact congrArg some hiota
      | cons a as =>
        match WellTyped.of_subterm hwt hs with
        | Exists.intro tys htys =>
          rw [heq, Term.mkApps_cons] at htys
          match HasType.mkApps_iff.mp htys with
          | Exists.intro _ (Exists.intro _ (And.intro happ _)) =>
            exact False.elim (HasType.not_app_of_base (by unfold HasType Term.typeOf?; exact congrArg some hiota) happ)

/-- A constructor-rule set has no constructor-headed rules. -/
theorem noCtorRules_of_isCtorRule {sig : Sig} {R : RuleSet sig}
    (hctor : forall rl, R rl -> rl.IsCtorRule) :
    forall c pats rhs, sig.isCtor c = true -> Not (R (Rule.mk (Term.mkApps (.sym c) pats) rhs)) := by
  intro c pats rhs hc hmem
  match hctor _ hmem with
  | Exists.intro f (Exists.intro _ (And.intro hf (And.intro hlhs _))) =>
    have hfc := (Term.mkApps_sym_inj hlhs).1; subst hfc; rw [hc] at hf; cases hf

/-- Disjoint rule-set extension along `emb : SigLift sig1 sig2`. -/
structure ExtendsDisjoint {sig1 sig2 : Sig} (emb : SigLift sig1 sig2)
    (R1 : RuleSet sig1) (R2 : RuleSet sig2) : Prop where
  -- Forward rule embedding.
  mem_map : forall rl, R1 rl -> R2 (emb.mapRule rl)
  -- Backward head inversion on embedded defined symbols.
  head_inv : forall (f : sig1.Sym) (pats : List (Term sig2)) (rhs : Term sig2),
    sig1.isCtor f = false ->
    R2 (Rule.mk (Term.mkApps (.sym (emb.mapSym f)) pats) rhs) ->
    Exists fun rl : Rule sig1 =>
      R1 rl /\ Rule.mk (Term.mkApps (.sym (emb.mapSym f)) pats) rhs = emb.mapRule rl
  -- The ambient rule set has no constructor-headed rules.
  no_ctor_rules : forall c pats rhs, sig2.isCtor c = true ->
    Not (R2 (Rule.mk (Term.mkApps (.sym c) pats) rhs))

/-- Reflexive disjoint extension for any constructor rule set. -/
theorem ExtendsDisjoint.id {sig : Sig} {R : RuleSet sig} (hctor : forall rl, R rl -> rl.IsCtorRule) :
    ExtendsDisjoint (SigLift.id sig) R R := by
  have hmap : forall t : Term sig, (SigLift.id sig).mapTerm t = t := by
    intro t; induction t with
    | var v => cases v; unfold SigLift.mapTerm SigLift.mapVar SigLift.mapType SigLift.id; simp [SType.map_id]
    | sym _ => rfl | app _ _ ih1 ih2 => simp [SigLift.mapTerm, ih1, ih2]
  exact {
    mem_map := fun rl hrl => by unfold SigLift.mapRule; rw [hmap, hmap]; exact hrl
    head_inv := fun f pats rhs _ hmem =>
      Exists.intro (Rule.mk (Term.mkApps (.sym f) pats) rhs)
        (And.intro hmem (by unfold SigLift.mapRule; rw [hmap, hmap]; rfl))
    no_ctor_rules := noCtorRules_of_isCtorRule hctor
  }

/-- Composition of disjoint rule-set extensions. -/
theorem ExtendsDisjoint.comp {sig1 sig2 sig3 : Sig}
    {e1 : SigLift sig1 sig2} {e2 : SigLift sig2 sig3}
    {R1 : RuleSet sig1} {R2 : RuleSet sig2} {R3 : RuleSet sig3}
    (h2 : ExtendsDisjoint e2 R2 R3) (h1 : ExtendsDisjoint e1 R1 R2) :
    ExtendsDisjoint (e2.comp e1) R1 R3 where
  mem_map := fun rl hrl => by rw [<- SigLift.mapRule_comp]; exact h2.mem_map _ (h1.mem_map rl hrl)
  head_inv := fun f pats rhs hf hmem => by
    have hf2 : sig2.isCtor (e1.mapSym f) = false := by rw [e1.isCtor_map]; exact hf
    match h2.head_inv (e1.mapSym f) pats rhs hf2 hmem with
    | Exists.intro rl2 (And.intro hrl2 heq2) =>
      have hlhs2 := congrArg Rule.lhs heq2
      simp only [SigLift.mapRule] at hlhs2
      have hhd := congrArg Term.head hlhs2
      rw [Term.head_mkApps, e2.head_mapTerm] at hhd; simp only [Term.head] at hhd
      have hlhs_hd : rl2.lhs.head = .sym (e1.mapSym f) := by
        cases hth : rl2.lhs.head with
        | var _ => rw [hth] at hhd; cases hhd
        | app a b => exact False.elim (Term.head_not_app rl2.lhs a b hth)
        | sym g =>
          rw [hth] at hhd; unfold SigLift.mapTerm at hhd; injection hhd with hg
          exact congrArg Term.sym (e2.mapSym_inj _ _ hg.symm)
      have hrl2_eq : rl2 = Rule.mk (Term.mkApps (.sym (e1.mapSym f)) rl2.lhs.args) rl2.rhs := by
        cases rl2 with | mk l r => have hmk := Term.mkApps_head_args l; rw [hlhs_hd] at hmk; rw [hmk]
      rw [hrl2_eq] at hrl2
      match h1.head_inv f rl2.lhs.args rl2.rhs hf hrl2 with
      | Exists.intro rl1 (And.intro hrl1 heq1) =>
        refine Exists.intro rl1 (And.intro hrl1 ?_)
        change Rule.mk (Term.mkApps (.sym (e2.mapSym (e1.mapSym f))) pats) rhs = (e2.comp e1).mapRule rl1
        rw [heq2, hrl2_eq, heq1, SigLift.mapRule_comp]
  no_ctor_rules := h2.no_ctor_rules

/-- Disjoint extension helper for appending rules whose LHS heads are disjoint from `emb`. -/
theorem extendsDisjoint_append_left {sig1 sig2 : Sig} (emb : SigLift sig1 sig2)
    (rs1 : List (Rule sig1)) (rsOwn : List (Rule sig2))
    (hctor2 : forall rl, Membership.mem (rs1.map emb.mapRule ++ rsOwn) rl -> rl.IsCtorRule)
    (hdisj : forall rl, Membership.mem rsOwn rl ->
      forall f, sig1.isCtor f = false -> Not (rl.lhs.head = .sym (emb.mapSym f))) :
    ExtendsDisjoint emb (FinATRS.mk rs1).toRuleSet (FinATRS.mk (rs1.map emb.mapRule ++ rsOwn)).toRuleSet where
  mem_map := fun rl hrl => List.mem_append_left _ (List.mem_map.mpr (Exists.intro rl (And.intro hrl rfl)))
  head_inv := fun f pats rhs hf hmem => by
    cases List.mem_append.mp hmem with
    | inl h1 =>
      match List.mem_map.mp h1 with
      | Exists.intro rl (And.intro hrl heq) => exact Exists.intro rl (And.intro hrl heq.symm)
    | inr h2 =>
      exact False.elim (hdisj _ h2 f hf (by simp [Term.head_mkApps, Term.head]))
  no_ctor_rules := noCtorRules_of_isCtorRule hctor2

/-- Exclusive semi-outermost data evaluation: `s` reduces semi-outermost to `d` and no other data. -/
def EvalOnly {sig : Sig} (R : RuleSet sig) (s d : Term sig) : Prop :=
  IsData d /\ forall u : Term sig, IsData u -> (SemiOutermost R s u <-> u = d)

/-- Applicative observational equivalence under `SemiOutermost`. -/
def AppEquiv {sig : Sig} (R : RuleSet sig) (s t : Term sig) : Prop :=
  forall (extra : List (Term sig)) (d : Term sig),
    IsData d -> (SemiOutermost R (Term.mkApps s extra) d <-> SemiOutermost R (Term.mkApps t extra) d)

/-- Reflexivity of `AppEquiv`. -/
theorem AppEquiv.refl {sig : Sig} (R : RuleSet sig) (s : Term sig) : AppEquiv R s s := fun _ _ _ => Iff.rfl

/-- Symmetry of `AppEquiv`. -/
theorem AppEquiv.symm {sig : Sig} {R : RuleSet sig} {s t : Term sig} (h : AppEquiv R s t) :
    AppEquiv R t s := fun extra d hd => (h extra d hd).symm

/-- Transitivity of `AppEquiv`. -/
theorem AppEquiv.trans {sig : Sig} {R : RuleSet sig} {s t u : Term sig}
    (h1 : AppEquiv R s t) (h2 : AppEquiv R t u) : AppEquiv R s u :=
  fun extra d hd => (h1 extra d hd).trans (h2 extra d hd)

/-- `AppEquiv` preserves `EvalOnly`. -/
theorem AppEquiv.evalOnly {sig : Sig} {R : RuleSet sig} {s t d : Term sig}
    (heq : AppEquiv R s t) (he : EvalOnly R t d) : EvalOnly R s d :=
  And.intro he.1 (fun u hu => (heq [] u hu).trans (he.2 u hu))

/-- `AppEquiv` lifts across `mkApps` on the left (fixed argument spine). -/
theorem AppEquiv.mkApps_left {sig : Sig} {R : RuleSet sig} {s t : Term sig}
    (args : List (Term sig)) (h : AppEquiv R s t) :
    AppEquiv R (Term.mkApps s args) (Term.mkApps t args) := by
  intro extra d hd; rw [<- Term.mkApps_append, <- Term.mkApps_append]; exact h (args ++ extra) d hd

/-- Any data term evaluates exclusively to itself under a rule set with no constructor-headed rules. -/
theorem evalOnly_of_data {sig : Sig} {R : RuleSet sig}
    (hnc : forall c pats rhs, sig.isCtor c = true ->
      Not (R (Rule.mk (Term.mkApps (.sym c) pats) rhs)))
    {d : Term sig} (hd : IsData d) : EvalOnly R d d := by
  refine And.intro hd (fun u _ =>
    Iff.intro (fun hso => ?_) (fun e => by subst e; exact SemiOutermost.refl hd))
  cases hso with
  | refl _ => rfl
  | @rule f pats rhs sArgs _ hmem _ _ _ _ _ _ _ _ =>
    match hd.1.inv with
    | Or.inl (Exists.intro v hv) =>
      exact False.elim (Term.mkApps_var_ne_sym v f [] sArgs hv.symm)
    | Or.inr (Exists.intro c (Exists.intro _ (Exists.intro _ (And.intro heq (And.intro hc _))))) =>
      have hfc := (Term.mkApps_sym_inj heq).1; subst hfc
      exact False.elim (hnc _ pats rhs hc hmem)

/-- A defined-headed `mkApps` term is never a data term. -/
theorem not_isData_of_defn {sig : Sig} {f : sig.Sym} (hf : sig.isCtor f = false)
    (args : List (Term sig)) (hd : IsData (Term.mkApps (.sym f) args)) : False :=
  match hd.1.inv with
  | Or.inl (Exists.intro v hv) => Term.mkApps_var_ne_sym v f [] args hv.symm
  | Or.inr (Exists.intro c (Exists.intro _ (Exists.intro _ (And.intro heq (And.intro hc _))))) => by
    have hfc := (Term.mkApps_sym_inj heq).1; subst hfc; rw [hf] at hc; cases hc

/-- General fixed-arity matched-rule `AppEquiv` engine. -/
theorem appEquiv_of_matched_rule {sig : Sig} {R : RuleSet sig}
    {f : sig.Sym} (hf : sig.isCtor f = false)
    {pats sArgs : List (Term sig)} {rhs : Term sig} {g : Subst sig}
    (hmem : R (Rule.mk (Term.mkApps (.sym f) pats) rhs))
    (hpat : forall p, Membership.mem pats p -> IsPattern p)
    (hlen : sArgs.length = pats.length)
    (hg : TypedSubst g)
    (hvar : forall i (hi : i < pats.length) (v : Var sig),
      pats[i]'hi = .var v -> sArgs[i]'(by rw [hlen]; exact hi) = g v)
    (hnonvar : forall i (hi : i < pats.length),
      Not (Exists fun v => pats[i]'hi = .var v) ->
      EvalOnly R (sArgs[i]'(by rw [hlen]; exact hi)) ((pats[i]'hi).subst g))
    (harity : forall pats' rhs', R (Rule.mk (Term.mkApps (.sym f) pats') rhs') -> pats'.length = pats.length)
    (huniq : forall pats' rhs' (g' : Subst sig) (hlp : pats'.length = pats.length),
      R (Rule.mk (Term.mkApps (.sym f) pats') rhs') -> TypedSubst g' ->
      (forall j (hj : j < pats'.length) (v : Var sig),
        pats'[j]'hj = .var v -> sArgs[j]'(by rw [hlen, <- hlp]; exact hj) = g' v) ->
      (forall j (hj : j < pats'.length),
        Not (Exists fun v => pats'[j]'hj = .var v) ->
        IsData ((pats'[j]'hj).subst g') /\
        SemiOutermost R (sArgs[j]'(by rw [hlen, <- hlp]; exact hj)) ((pats'[j]'hj).subst g')) ->
      rhs'.subst g' = rhs.subst g) :
    AppEquiv R (Term.mkApps (.sym f) sArgs) (rhs.subst g) := by
  intro extra d _
  rw [<- Term.mkApps_append]
  constructor
  . intro hso
    generalize ht0 : Term.mkApps (.sym f) (sArgs ++ extra) = t0 at hso
    cases hso with
    | refl hd_f => rw [<- ht0] at hd_f; exact False.elim (not_isData_of_defn hf (sArgs ++ extra) hd_f)
    | @rule f' pats' rhs' sArgs' _ hmem' _ _ g' hg' hvar' hnv' hargs' hcont' =>
      have hpair := Term.mkApps_sym_inj ht0
      cases hpair with
      | intro hf_eq ha_eq =>
        subst hf_eq; subst ha_eq
        have hlp := harity pats' rhs' hmem'
        have hdrop : (sArgs ++ extra).drop pats'.length = extra := by rw [hlp, <- hlen, List.drop_left]
        rw [hdrop] at hcont'
        have hrhs := huniq pats' rhs' g' hlp hmem' hg'
          (fun j hj v hv => by
            have h1 := hvar' j hj v hv
            rw [List.getElem_append_left (by rw [hlen, <- hlp]; exact hj)] at h1; exact h1)
          (fun j hj hnv => And.intro (hnv' j hj hnv) (by
            have h1 := hargs' j hj hnv
            rw [List.getElem_append_left (by rw [hlen, <- hlp]; exact hj)] at h1; exact h1))
        rw [<- hrhs]; exact hcont'
  . intro hcont
    have hle : pats.length <= (sArgs ++ extra).length := by rw [List.length_append, hlen]; exact Nat.le_add_right _ _
    have hdrop : (sArgs ++ extra).drop pats.length = extra := by rw [<- hlen, List.drop_left]
    refine SemiOutermost.rule hmem hpat hle g hg
      (fun i hi v hv => by rw [List.getElem_append_left (by rw [hlen]; exact hi)]; exact hvar i hi v hv)
      (fun i hi hnv => (hnonvar i hi hnv).1)
      (fun i hi hnv => by
        rw [List.getElem_append_left (by rw [hlen]; exact hi)]
        have hev := hnonvar i hi hnv; exact (hev.2 _ hev.1).mpr rfl)
      (by rw [hdrop]; exact hcont)

/-- Builds a list of distinct variables `[(start, ty_0), (start + 1, ty_1), ...]`. -/
def mkVars {S : Type} : Nat -> List (SType S) -> List (Prod Nat (SType S))
  | _, [] => [] | k, ty :: tys => (k, ty) :: mkVars (k + 1) tys

/-- Length of `mkVars k tys` equals `tys.length`. -/
theorem mkVars_length {S : Type} :
    forall (k : Nat) (tys : List (SType S)), (mkVars k tys).length = tys.length
  | _, [] => rfl | k, _ :: tys => congrArg Nat.succ (mkVars_length (k + 1) tys)

/-- Every variable in `mkVars k tys` has identifier `>= k`. -/
theorem mkVars_ge {S : Type} :
    forall {k : Nat} {tys : List (SType S)} {v : Prod Nat (SType S)},
      Membership.mem (mkVars k tys) v -> k <= v.1
  | _, [], _, h => False.elim (List.not_mem_nil h)
  | k, _ :: _, v, h => match List.mem_cons.mp h with
    | Or.inl e => by subst e; exact Nat.le_refl k
    | Or.inr hm => Nat.le_trans (Nat.le_succ k) (mkVars_ge hm)

/-- `mkVars k tys` is always duplicate-free. -/
theorem noDup_mkVars {S : Type} :
    forall (k : Nat) (tys : List (SType S)), NoDup (mkVars k tys)
  | _, [] => NoDup.nil
  | k, _ :: tys => NoDup.cons (fun hm => Nat.not_succ_le_self k (mkVars_ge hm)) (noDup_mkVars (k + 1) tys)

/-- Indexing into `mkVars k tys`. -/
theorem getElem_mkVars {S : Type} :
    forall (k : Nat) (tys : List (SType S)) (i : Nat) (hi : i < (mkVars k tys).length),
      (mkVars k tys)[i]'hi = (k + i, tys[i]'(by rw [<- mkVars_length k tys]; exact hi))
  | _, [], i, hi => False.elim (Nat.not_lt_zero i hi)
  | k, _ :: _, 0, _ => by simp [mkVars]
  | k, _ :: tys, j + 1, hi => by
    simp only [mkVars, List.getElem_cons_succ]
    rw [getElem_mkVars (k + 1) tys j (Nat.lt_of_succ_lt_succ hi)]
    exact Prod.ext (by rw [Nat.add_assoc, Nat.add_comm 1 j]) rfl

/-- Variables of `mkApps (.sym f) (vs.map Term.var)` equal `vs`. -/
theorem vars_mkApps_vars {sig : Sig} (f : sig.Sym) (vs : List (Var sig)) :
    (Term.mkApps (.sym f) (vs.map Term.var)).vars = vs := by
  rw [Term.vars_mkApps]; simp only [Term.vars, List.nil_append]
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons, List.flatten_cons, Term.vars, List.cons_append, List.nil_append, ih]

/-- Types of `mkVars k tys` equal `tys`. -/
theorem map_snd_mkVars {S : Type} :
    forall (k : Nat) (tys : List (SType S)), (mkVars k tys).map Prod.snd = tys
  | _, [] => rfl | k, _ :: tys => congrArg (List.cons _) (map_snd_mkVars (k + 1) tys)

/-- Typing helper for `mkApps (.sym f) (vs.map Term.var)`. -/
theorem hasType_mkApps_vars {sig : Sig} {f : sig.Sym} {vs : List (Var sig)} {ret : SType sig.SortId}
    (hf : sig.symType f = (vs.map Prod.snd).foldr SType.arr ret) :
    HasType (Term.mkApps (.sym f) (vs.map Term.var)) ret := by
  apply HasType.mkApps_iff.mpr
  refine Exists.intro (vs.map Prod.snd) (Exists.intro (by simp) (And.intro ?_ ?_))
  . unfold HasType Term.typeOf?; exact congrArg some hf
  . intro i hi; simp only [List.getElem_map]; rfl

/-- Substitution built from an explicit association list of `(var, term)` pairs. -/
def substOfPairs {sig : Sig} : List (Prod (Var sig) (Term sig)) -> Subst sig
  | [] => Subst.id sig | (v, t) :: rest => fun w => if w = v then t else substOfPairs rest w

/-- `substOfPairs` is type-preserving when every pair `(v, t)` has `HasType t v.2`. -/
theorem typedSubst_substOfPairs {sig : Sig} :
    forall {ps : List (Prod (Var sig) (Term sig))},
      (forall p, Membership.mem ps p -> HasType p.2 p.1.2) -> TypedSubst (substOfPairs ps)
  | [], _ => typedSubst_id sig
  | (v, t) :: _, hall => fun w => by
    unfold substOfPairs
    by_cases hwv : w = v
    . subst hwv; rw [ite_of_true rfl]; exact hall (w, t) (List.mem_cons_self ..)
    . rw [ite_of_false hwv]; exact typedSubst_substOfPairs (fun p hp => hall p (List.mem_cons_of_mem _ hp)) w

/-- Lookup in `substOfPairs` when keys are duplicate-free. -/
theorem substOfPairs_mem {sig : Sig} :
    forall {ps : List (Prod (Var sig) (Term sig))},
      NoDup (ps.map Prod.fst) ->
      forall {v : Var sig} {t : Term sig}, Membership.mem ps (v, t) -> substOfPairs ps v = t
  | [], _, _, _, h => False.elim (List.not_mem_nil h)
  | (v0, t0) :: _, hnd, v, t, hmem => by
    cases hnd with | cons hnot hnd' =>
    cases List.mem_cons.mp hmem with
    | inl heq => injection heq with hv ht; subst hv; subst ht; unfold substOfPairs; exact ite_of_true rfl
    | inr hrest =>
      have hne : Not (v = v0) := fun e => by
        subst e; exact hnot (List.mem_map.mpr (Exists.intro (v, t) (And.intro hrest rfl)))
      unfold substOfPairs; rw [ite_of_false hne]; exact substOfPairs_mem hnd' hrest

/-- Mapping `substOfPairs (vs.zip args)` over `vs` recovers `args`. -/
theorem map_substOfPairs_zip {sig : Sig} {vs : List (Var sig)} {args : List (Term sig)}
    (hnd : NoDup vs) (hlen : args.length = vs.length) :
    vs.map (substOfPairs (vs.zip args)) = args := by
  have hfst : forall {a b : Type} (xs : List a) (ys : List b), ys.length = xs.length ->
      (xs.zip ys).map Prod.fst = xs := by
    intro a b xs; induction xs with
    | nil => intro ys _; cases ys <;> rfl
    | cons _ _ ih => intro ys hl; cases ys with | nil => cases hl | cons _ _ => simp [ih _ (Nat.succ.inj hl)]
  refine List.ext_getElem (by simp [hlen]) (fun i hi1 hi2 => ?_)
  have hiv : i < vs.length := by rw [List.length_map] at hi1; exact hi1
  rw [List.getElem_map]
  refine substOfPairs_mem (by rw [hfst vs args hlen]; exact hnd) ?_
  have hz : i < (vs.zip args).length := by rw [List.length_zip, hlen, Nat.min_self]; exact hiv
  have hm := List.getElem_mem hz; rw [List.getElem_zip] at hm; exact hm

/-- Fixed-arity `AppEquiv` for a unique all-variable rule `f vs -> rhs`. -/
theorem appEquiv_of_var_rule {sig : Sig} {R : RuleSet sig}
    {f : sig.Sym} (hf : sig.isCtor f = false)
    {vs : List (Var sig)} {rhs : Term sig} {g : Subst sig}
    (hmem : R (Rule.mk (Term.mkApps (.sym f) (vs.map Term.var)) rhs))
    (huniq : forall pats' rhs', R (Rule.mk (Term.mkApps (.sym f) pats') rhs') ->
      pats' = vs.map Term.var /\ rhs' = rhs)
    (hvars : forall v, Membership.mem rhs.vars v -> Membership.mem vs v)
    (hg : TypedSubst g) :
    AppEquiv R (Term.mkApps (.sym f) (vs.map g)) (rhs.subst g) :=
  appEquiv_of_matched_rule hf hmem
    (fun p hp => match List.mem_map.mp hp with | Exists.intro v (And.intro _ e) => by rw [<- e]; exact IsPattern.var v)
    (by simp) hg
    (fun i hi v hv => by
      have hiv : i < vs.length := by rw [List.length_map] at hi; exact hi
      rw [List.getElem_map] at hv; injection hv with hvv; subst hvv; simp)
    (fun i hi hnv => False.elim (hnv
      (Exists.intro (vs[i]'(by rw [List.length_map] at hi; exact hi)) (List.getElem_map ..))))
    (fun pats' rhs' h => by rw [(huniq pats' rhs' h).1])
    (fun pats' rhs' g' _ hmem' _ hvar' _ => by
      match huniq pats' rhs' hmem' with
      | And.intro hp hr =>
        subst hp; subst hr
        refine Term.subst_congr (fun v hv => ?_)
        match List.mem_iff_getElem.mp (hvars v hv) with
        | Exists.intro i (Exists.intro hi heqv) =>
          have h1 := hvar' i (by rw [List.length_map]; exact hi) v (by rw [List.getElem_map, heqv])
          rw [List.getElem_map, heqv] at h1; exact h1.symm)

/-- Fixed-arity `AppEquiv` for a two-branch boolean rule `f (pre ++ [cMatch] ++ post) -> rhsM`. -/
theorem appEquiv_of_bool_rule {sig : Sig} {R : RuleSet sig}
    {f cMatch cOther : sig.Sym} {sBool : sig.SortId}
    (hf : sig.isCtor f = false)
    (hcM : sig.isCtor cMatch = true) (hTyM : HasType (.sym cMatch) (.base sBool))
    (hcO : sig.isCtor cOther = true) (hTyO : HasType (.sym cOther) (.base sBool))
    (hne : Not (cMatch = cOther))
    {preVs postVs : List (Var sig)} {rhsM rhsO : Term sig} {g : Subst sig}
    (hmemM : R (Rule.mk (Term.mkApps (.sym f) (preVs.map Term.var ++ .sym cMatch :: postVs.map Term.var)) rhsM))
    (huniq : forall pats' rhs', R (Rule.mk (Term.mkApps (.sym f) pats') rhs') ->
      (pats' = preVs.map Term.var ++ .sym cMatch :: postVs.map Term.var /\ rhs' = rhsM) \/
      (pats' = preVs.map Term.var ++ .sym cOther :: postVs.map Term.var /\ rhs' = rhsO))
    (hvarsM : forall v, Membership.mem rhsM.vars v -> Membership.mem preVs v \/ Membership.mem postVs v)
    (hg : TypedSubst g) {bTerm : Term sig} (hb : EvalOnly R bTerm (.sym cMatch)) :
    AppEquiv R (Term.mkApps (.sym f) (preVs.map g ++ bTerm :: postVs.map g)) (rhsM.subst g) := by
  have hcM_data : IsData (.sym cMatch) :=
    And.intro (IsPattern.ctor cMatch [] sBool hcM hTyM (fun _ h => False.elim (List.not_mem_nil h))) rfl
  have hcO_data : IsData (.sym cOther) :=
    And.intro (IsPattern.ctor cOther [] sBool hcO hTyO (fun _ h => False.elim (List.not_mem_nil h))) rfl
  let patsM := preVs.map Term.var ++ .sym cMatch :: postVs.map Term.var
  let sArgs := preVs.map g ++ bTerm :: postVs.map g
  have hget : forall (c : sig.Sym) (i : Nat) (hi : i < (preVs.map Term.var ++ .sym c :: postVs.map Term.var).length),
      (Exists fun hlt : i < preVs.length =>
        (preVs.map Term.var ++ .sym c :: postVs.map Term.var)[i]'hi = .var (preVs[i]'hlt) /\
        sArgs[i]'(by simp at hi; simp [sArgs]; exact hi) = g (preVs[i]'hlt)) \/
      (i = preVs.length /\
        (preVs.map Term.var ++ .sym c :: postVs.map Term.var)[i]'hi = .sym c /\
        sArgs[i]'(by simp at hi; simp [sArgs]; exact hi) = bTerm) \/
      (Exists fun j => Exists fun (hj : j < postVs.length) =>
        i = preVs.length + (j + 1) /\
        (preVs.map Term.var ++ .sym c :: postVs.map Term.var)[i]'hi = .var (postVs[j]'hj) /\
        sArgs[i]'(by simp at hi; simp [sArgs]; exact hi) = g (postVs[j]'hj)) := by
    intro c i hi
    by_cases hlt : i < preVs.length
    . exact Or.inl (Exists.intro hlt (And.intro (by simp [hlt]) (by simp [sArgs, hlt])))
    . have hge := Nat.le_of_not_lt hlt
      cases hsub : i - preVs.length with
      | zero =>
        have heq := Nat.le_antisymm (Nat.le_of_sub_eq_zero hsub) hge; subst heq
        exact Or.inr (Or.inl (And.intro rfl (And.intro (by simp) (by simp [sArgs]))))
      | succ j =>
        have hjeq : i = preVs.length + (j + 1) := by rw [<- hsub, Nat.add_sub_of_le hge]
        have hj : j < postVs.length := by
          simp only [List.length_append, List.length_map, List.length_cons] at hi
          rw [hjeq] at hi; exact Nat.lt_of_succ_lt_succ (Nat.lt_of_add_lt_add_left hi)
        refine Or.inr (Or.inr (Exists.intro j (Exists.intro hj (And.intro hjeq (And.intro ?_ ?_)))))
        . rw [List.getElem_append_right (by simp [hge])]; simp [hsub]
        . simp only [sArgs]; rw [List.getElem_append_right (by simp [hge])]; simp [hsub]
  refine appEquiv_of_matched_rule (pats := patsM) (sArgs := sArgs) hf hmemM ?_ (by simp [patsM, sArgs]) hg ?_ ?_ ?_ ?_
  . intro p hp
    cases List.mem_append.mp hp with
    | inl h1 => match List.mem_map.mp h1 with | Exists.intro v (And.intro _ e) => rw [<- e]; exact IsPattern.var v
    | inr h2 => cases List.mem_cons.mp h2 with
      | inl e => subst e; exact hcM_data.1
      | inr h3 => match List.mem_map.mp h3 with | Exists.intro v (And.intro _ e) => rw [<- e]; exact IsPattern.var v
  . intro i hi v hv
    cases hget cMatch i hi with
    | inl h1 =>
      match h1 with
      | Exists.intro _ (And.intro hp ha) => rw [hp] at hv; injection hv with e; subst e; exact ha
    | inr h2 => cases h2 with
      | inl hmid => rw [hmid.2.1] at hv; cases hv
      | inr h3 =>
        match h3 with
        | Exists.intro _ (Exists.intro _ (And.intro _ (And.intro hp ha))) =>
          rw [hp] at hv; injection hv with e; subst e; exact ha
  . intro i hi hnv
    cases hget cMatch i hi with
    | inl h1 => match h1 with | Exists.intro _ (And.intro hp _) => exact False.elim (hnv (Exists.intro _ hp))
    | inr h2 => cases h2 with
      | inl hmid => rw [hmid.2.1, hmid.2.2]; exact hb
      | inr h3 =>
        match h3 with
        | Exists.intro _ (Exists.intro _ (And.intro _ (And.intro hp _))) =>
          exact False.elim (hnv (Exists.intro _ hp))
  . intro pats' rhs' hmem'
    cases huniq pats' rhs' hmem' with
    | inl h => rw [h.1]
    | inr h => rw [h.1]; simp [patsM]
  . intro pats' rhs' g' _ hmem' _ hvar' hnv'
    cases huniq pats' rhs' hmem' with
    | inr hO =>
      cases hO with
      | intro hpO _ =>
        subst hpO
        have hk : preVs.length < (preVs.map Term.var ++ .sym cOther :: postVs.map Term.var).length := by simp
        have hpk : (preVs.map Term.var ++ .sym cOther :: postVs.map Term.var)[preVs.length]'hk = .sym cOther := by simp
        have hak : sArgs[preVs.length]'(by simp [sArgs]) = bTerm := by simp [sArgs]
        have hsoO := (hnv' preVs.length hk
          (fun hex => match hex with | Exists.intro _ hv => by rw [hpk] at hv; cases hv)).2
        rw [hpk, hak] at hsoO; simp only [Term.subst] at hsoO
        have heqC := (hb.2 (.sym cOther) hcO_data).mp hsoO
        injection heqC with hco; exact False.elim (hne hco.symm)
    | inl hM =>
      cases hM with
      | intro hpM hrM =>
        subst hpM; subst hrM
        refine Term.subst_congr (fun v hv => ?_)
        cases hvarsM v hv with
        | inl hpre =>
          match List.mem_iff_getElem.mp hpre with
          | Exists.intro i (Exists.intro hi heqv) =>
            have hpi : i < patsM.length := by
              simp only [patsM, List.length_append, List.length_map, List.length_cons]
              exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
            have h1 := hvar' i hpi v (by simp [patsM, hi, heqv])
            have ha : sArgs[i]'(by simp [patsM] at hpi; simp [sArgs]; exact hpi) = g v := by simp [sArgs, hi, heqv]
            rw [ha] at h1; exact h1.symm
        | inr hpost =>
          match List.mem_iff_getElem.mp hpost with
          | Exists.intro j (Exists.intro hj heqv) =>
            have hpi : preVs.length + (j + 1) < patsM.length := by
              simp only [patsM, List.length_append, List.length_map, List.length_cons]
              exact Nat.add_lt_add_left (Nat.succ_lt_succ hj) preVs.length
            have hp_i : patsM[preVs.length + (j + 1)]'hpi = .var v := by
              simp only [patsM]; rw [List.getElem_append_right (by simp)]; simp [Nat.add_sub_cancel_left, heqv]
            have h1 := hvar' (preVs.length + (j + 1)) hpi v hp_i
            have ha : sArgs[preVs.length + (j + 1)]'(by simp [patsM] at hpi; simp [sArgs]; exact hpi) = g v := by
              simp only [sArgs]; rw [List.getElem_append_right (by simp)]; simp [Nat.add_sub_cancel_left, heqv]
            rw [ha] at h1; exact h1.symm

/-! ## Section 3: Base Counting Signature, Counting Module Interface, and Figure 3 (`equal`, `succ`) -/

/-- The three shared base sorts for bitlist counting modules (`list`, `symb`, `bool`). -/
inductive BaseSort : Type where
  | list : BaseSort
  | symb : BaseSort
  | bool : BaseSort
  deriving DecidableEq, Repr

/-- The six shared base constructors (`nil`, `cons`, `0`, `1`, `true`, `false`). -/
inductive BaseCtor : Type where
  | cNil : BaseCtor | cCons : BaseCtor | cBit0 : BaseCtor | cBit1 : BaseCtor | cTrue : BaseCtor | cFalse : BaseCtor
  deriving DecidableEq, Repr

/-- Complete list of all base constructors. -/
def allBaseCtors : List BaseCtor := [.cNil, .cCons, .cBit0, .cBit1, .cTrue, .cFalse]

/-- Completeness of `allBaseCtors`. -/
theorem allBaseCtors_complete (c : BaseCtor) : Membership.mem allBaseCtors c := by cases c <;> simp [allBaseCtors]

/-- Types of the six base constructors. -/
def baseCtorType : BaseCtor -> SType BaseSort
  | .cNil => .base .list
  | .cCons => .arr (.base .symb) (.arr (.base .list) (.base .list))
  | .cBit0 => .base .symb | .cBit1 => .base .symb
  | .cTrue => .base .bool | .cFalse => .base .bool

/-- Symbol carrier combining the shared base constructors with a module's defined symbols `D`. -/
inductive BaseSym (D : Type) : Type where
  | ctor (c : BaseCtor) : BaseSym D
  | defn (d : D) : BaseSym D
  deriving DecidableEq

/-- Constructs a signature over `BaseSort` and `BaseSym D`. -/
abbrev mkBaseSig (D : Type) [DecidableEq D] (dType : D -> SType BaseSort) : Sig where
  SortId := BaseSort
  decSort := inferInstance
  Sym := BaseSym D
  decSym := inferInstance
  symType := fun | .ctor c => baseCtorType c | .defn d => dType d
  isCtor := fun | .ctor _ => true | .defn _ => false

/-- Every `mkBaseSig` has first-order constructors. -/
theorem firstOrderCtors_mkBaseSig {D : Type} [DecidableEq D] (dType : D -> SType BaseSort) :
    FirstOrderCtors (mkBaseSig D dType) := fun s hs => by
  cases s with | defn _ => cases hs | ctor c => cases c <;> simp [mkBaseSig, baseCtorType, SType.order]

/-- Lifts an injective type-preserving map on defined symbols into a `SigLift` on `mkBaseSig`. -/
def SigLift.ofDefMap {D1 D2 : Type} [DecidableEq D1] [DecidableEq D2]
    {t1 : D1 -> SType BaseSort} {t2 : D2 -> SType BaseSort}
    (f : D1 -> D2) (hinj : forall x y, f x = f y -> x = y) (htype : forall d, t2 (f d) = t1 d) :
    SigLift (mkBaseSig D1 t1) (mkBaseSig D2 t2) where
  mapSort := fun s => s
  mapSym := fun | .ctor c => .ctor c | .defn d => .defn (f d)
  mapSort_inj := fun _ _ h => h
  mapSym_inj := fun a b h => by
    cases a with
    | ctor c1 => cases b with | ctor c2 => cases h; rfl | defn _ => cases h
    | defn d1 =>
      cases b with
      | ctor _ => cases h
      | defn d2 => injection h with hd; exact congrArg BaseSym.defn (hinj _ _ hd)
  symType_map := fun s => by
    cases s with
    | ctor c => exact (SType.map_id (baseCtorType c)).symm
    | defn d => exact (htype d).trans (SType.map_id (t1 d)).symm
  isCtor_map := fun s => by cases s <;> rfl

/-- Encodes a binary list `x : List Bool` as a data term in `mkBaseSig D dType`. -/
def encodeBitsBase {D : Type} [DecidableEq D] {dType : D -> SType BaseSort} :
    List Bool -> Term (mkBaseSig D dType)
  | [] => .sym (.ctor .cNil)
  | b :: bs => .app (.app (.sym (.ctor .cCons)) (.sym (.ctor (if b then .cBit1 else .cBit0)))) (encodeBitsBase bs)

/-- Boolean constructor term in `mkBaseSig D dType`. -/
def boolTermBase {D : Type} [DecidableEq D] {dType : D -> SType BaseSort} (b : Bool) :
    Term (mkBaseSig D dType) := .sym (.ctor (if b then .cTrue else .cFalse))

/-- `encodeBitsBase` has base type `list`. -/
theorem encodeBitsBase_hasType {D : Type} [DecidableEq D] {dType : D -> SType BaseSort} :
    forall x : List Bool, HasType (encodeBitsBase (dType := dType) x) (.base .list)
  | [] => rfl
  | b :: bs => by
    have hb : HasType (.sym (.ctor (if b then .cBit1 else .cBit0)) : Term (mkBaseSig D dType)) (.base .symb) := by
      cases b <;> rfl
    exact HasType.app (HasType.app (rfl : HasType (.sym (BaseSym.ctor BaseCtor.cCons) : Term (mkBaseSig D dType)) _) hb)
      (encodeBitsBase_hasType bs)

/-- `encodeBitsBase` is always a data term. -/
theorem encodeBitsBase_isData {D : Type} [DecidableEq D] {dType : D -> SType BaseSort} :
    forall x : List Bool, IsData (encodeBitsBase (dType := dType) x)
  | [] =>
    And.intro (IsPattern.ctor (sig := mkBaseSig D dType) (BaseSym.ctor BaseCtor.cNil) [] BaseSort.list rfl rfl
      (fun _ h => False.elim (List.not_mem_nil h))) rfl
  | b :: bs => by
    have ih := encodeBitsBase_isData (dType := dType) bs
    have hb : IsPattern (.sym (.ctor (if b then .cBit1 else .cBit0)) : Term (mkBaseSig D dType)) := by
      cases b with
      | false =>
        exact IsPattern.ctor (sig := mkBaseSig D dType) (BaseSym.ctor BaseCtor.cBit0) [] BaseSort.symb rfl rfl
          (fun _ h => False.elim (List.not_mem_nil h))
      | true =>
        exact IsPattern.ctor (sig := mkBaseSig D dType) (BaseSym.ctor BaseCtor.cBit1) [] BaseSort.symb rfl rfl
          (fun _ h => False.elim (List.not_mem_nil h))
    refine And.intro ?_ (by unfold encodeBitsBase Term.vars; rw [ih.2]; rfl)
    have heq : encodeBitsBase (dType := dType) (b :: bs) =
        Term.mkApps (.sym (BaseSym.ctor BaseCtor.cCons))
          [.sym (BaseSym.ctor (if b then BaseCtor.cBit1 else BaseCtor.cBit0)),
            encodeBitsBase (dType := dType) bs] := rfl
    rw [heq]
    refine IsPattern.ctor (sig := mkBaseSig D dType) (.ctor .cCons) _ .list rfl (encodeBitsBase_hasType (b :: bs)) ?_
    intro a ha
    cases List.mem_cons.mp ha with
    | inl e => subst e; exact hb
    | inr hm =>
      cases List.mem_cons.mp hm with
      | inl e => subst e; exact ih.1
      | inr h => exact False.elim (List.not_mem_nil h)

/-- `boolTermBase b` is a data term of sort `bool`. -/
theorem boolTermBase_isData {D : Type} [DecidableEq D] {dType : D -> SType BaseSort} (b : Bool) :
    IsData (boolTermBase (dType := dType) b) := by
  cases b with
  | false =>
    exact And.intro (IsPattern.ctor (sig := mkBaseSig D dType) (.ctor .cFalse) [] BaseSort.bool rfl rfl
      (fun _ h => False.elim (List.not_mem_nil h))) rfl
  | true =>
    exact And.intro (IsPattern.ctor (sig := mkBaseSig D dType) (.ctor .cTrue) [] BaseSort.bool rfl rfl
      (fun _ h => False.elim (List.not_mem_nil h))) rfl

/-- `encodeBitsBase` commutes with `SigLift.ofDefMap`. -/
theorem mapTerm_encodeBitsBase {D1 D2 : Type} [DecidableEq D1] [DecidableEq D2]
    {t1 : D1 -> SType BaseSort} {t2 : D2 -> SType BaseSort}
    (f : D1 -> D2) (hinj : forall x y, f x = f y -> x = y) (ht : forall d, t2 (f d) = t1 d) :
    forall x : List Bool,
      (SigLift.ofDefMap (t1 := t1) (t2 := t2) f hinj ht).mapTerm (encodeBitsBase (dType := t1) x) =
        encodeBitsBase (dType := t2) x
  | [] => rfl
  | _ :: bs => congrArg (Term.app _) (mapTerm_encodeBitsBase f hinj ht bs)

/-- `boolTermBase` commutes with `SigLift.ofDefMap`. -/
theorem mapTerm_boolTermBase {D1 D2 : Type} [DecidableEq D1] [DecidableEq D2]
    {t1 : D1 -> SType BaseSort} {t2 : D2 -> SType BaseSort}
    (f : D1 -> D2) (hinj : forall x y, f x = f y -> x = y) (ht : forall d, t2 (f d) = t1 d)
    (b : Bool) :
    (SigLift.ofDefMap (t1 := t1) (t2 := t2) f hinj ht).mapTerm (boolTermBase (dType := t1) b) =
      boolTermBase (dType := t2) b := rfl

/-- Suffix of `cs` of length `m` (valid for `m <= cs.length`): `cs.drop (cs.length - m)`. -/
def bitSuffix (cs : List Bool) (m : Nat) : List Bool := cs.drop (cs.length - m)

/-- `bitSuffix cs cs.length = cs`. -/
theorem bitSuffix_length (cs : List Bool) : bitSuffix cs cs.length = cs := by
  unfold bitSuffix; rw [Nat.sub_self]; rfl

/-- `bitSuffix cs 0 = []`. -/
theorem bitSuffix_zero (cs : List Bool) : bitSuffix cs 0 = [] := by
  unfold bitSuffix; rw [Nat.sub_zero, List.drop_length]

/-- Length of `bitSuffix cs m` is `m` whenever `m <= cs.length`. -/
theorem bitSuffix_len {cs : List Bool} {m : Nat} (hm : m <= cs.length) :
    (bitSuffix cs m).length = m := by unfold bitSuffix; rw [List.length_drop]; exact Nat.sub_sub_self hm

/-- Cons decomposition of `bitSuffix cs (m + 1)` when `m + 1 <= cs.length`. -/
theorem bitSuffix_succ {cs : List Bool} {m : Nat} (hm : m + 1 <= cs.length) :
    Exists fun b : Bool => bitSuffix cs (m + 1) = b :: bitSuffix cs m := by
  unfold bitSuffix
  have hlt : cs.length - (m + 1) < cs.length :=
    Nat.sub_lt (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le m)) hm) (Nat.zero_lt_succ m)
  refine Exists.intro (cs[cs.length - (m + 1)]'hlt) ?_
  have hstep : cs.length - (m + 1) + 1 = cs.length - m := by
    rw [<- Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hm))]
  rw [<- hstep, List.drop_eq_getElem_cons hlt]

/-- A pre-counting module (Definition 4.1 without `succ`, which Figure 3 derives generically). -/
structure PreCountingModule where
  -- Defined symbol carrier.
  Def : Type
  -- Decidable equality on defined symbols.
  decDef : DecidableEq Def
  -- Complete finite enumeration of defined symbols.
  allDefs : List Def
  -- Completeness proof for `allDefs`.
  allDefs_complete : forall d : Def, Membership.mem allDefs d
  -- Type assignment for defined symbols.
  defType : Def -> SType BaseSort
  -- Explicit finite list of cons-free rewrite rules.
  rules : List (Rule (mkBaseSig Def defType))
  -- Cons-free left-linear constructor validity of `rules`.
  validCF : ValidConsFreeATRS (FinATRS.mk rules).toRuleSet
  -- Tuple of types representing a number.
  argTys : List (SType BaseSort)
  -- Counting capacity function `P : Nat -> Nat` (represents `{0, ..., P(|cs|) - 1}`).
  P : Nat -> Nat
  -- Capacity is always positive.
  P_pos : forall n, 1 <= P n
  -- Order bound `K >= 1`.
  orderBound : Nat
  -- Order bound is at least `1`.
  orderBound_pos : 1 <= orderBound
  -- Every defined symbol has order `<= orderBound`.
  defType_order_le : forall d : Def, (defType d).order <= orderBound
  -- Every representation component type has order `< orderBound`.
  argTys_order_lt : forall ty, Membership.mem argTys ty -> ty.order + 1 <= orderBound
  -- Designated `seed^i : list -> ty_i` symbols.
  seedSym : Fin argTys.length -> Def
  -- Designated `zero : list -> ty_1 -> ... -> ty_a -> bool` symbol.
  zeroSym : Def
  -- Designated `pred^i : list -> ty_1 -> ... -> ty_a -> ty_i` symbols.
  predSym : Fin argTys.length -> Def
  -- Type of `seedSym i`.
  seedSym_type : forall i : Fin argTys.length, defType (seedSym i) = .arr (.base .list) (argTys[i.1]'i.2)
  -- Type of `zeroSym`.
  zeroSym_type : defType zeroSym = SType.mkArr (.base .list :: argTys) .bool
  -- Type of `predSym i`.
  predSym_type : forall i : Fin argTys.length,
    defType (predSym i) = (.base .list :: argTys).foldr SType.arr (argTys[i.1]'i.2)
  -- Semantic representation predicate valid in ANY disjoint extension `(sigBig, RBig)` of `rules`.
  Rep : forall {sigBig : Sig} (emb : SigLift (mkBaseSig Def defType) sigBig) (RBig : RuleSet sigBig),
    ExtendsDisjoint emb (FinATRS.mk rules).toRuleSet RBig ->
    List Bool -> List (Term sigBig) -> Nat -> Prop
  -- Every represented tuple has length `argTys.length`.
  rep_len : forall {sigBig : Sig} {emb : SigLift (mkBaseSig Def defType) sigBig}
    {RBig : RuleSet sigBig} {hExt : ExtendsDisjoint emb (FinATRS.mk rules).toRuleSet RBig}
    {cs : List Bool} {vec : List (Term sigBig)} {m : Nat},
    Rep emb RBig hExt cs vec m -> vec.length = argTys.length
  -- Every represented value is `< P |cs|`.
  rep_lt : forall {sigBig : Sig} {emb : SigLift (mkBaseSig Def defType) sigBig}
    {RBig : RuleSet sigBig} {hExt : ExtendsDisjoint emb (FinATRS.mk rules).toRuleSet RBig}
    {cs : List Bool} {vec : List (Term sigBig)} {m : Nat},
    Rep emb RBig hExt cs vec m -> m < P cs.length
  -- Every component of a represented tuple has the lifted component type.
  rep_typed : forall {sigBig : Sig} {emb : SigLift (mkBaseSig Def defType) sigBig}
    {RBig : RuleSet sigBig} {hExt : ExtendsDisjoint emb (FinATRS.mk rules).toRuleSet RBig}
    {cs : List Bool} {vec : List (Term sigBig)} {m : Nat}
    (hrep : Rep emb RBig hExt cs vec m) (i : Nat) (hi : i < argTys.length),
    HasType (vec[i]'(by rw [rep_len hrep]; exact hi)) (emb.mapType (argTys[i]'hi))
  -- Representation is preserved by pointwise `AppEquiv` preserving types.
  rep_appEquiv : forall {sigBig : Sig} {emb : SigLift (mkBaseSig Def defType) sigBig}
    {RBig : RuleSet sigBig} {hExt : ExtendsDisjoint emb (FinATRS.mk rules).toRuleSet RBig}
    {cs : List Bool} {vec vec' : List (Term sigBig)} {m : Nat},
    (hrep : Rep emb RBig hExt cs vec m) -> (hlen : vec'.length = argTys.length) ->
    (forall i (hi : i < argTys.length),
      AppEquiv RBig (vec'[i]'(by rw [hlen]; exact hi)) (vec[i]'(by rw [rep_len hrep]; exact hi))) ->
    (forall i (hi : i < argTys.length),
      HasType (vec'[i]'(by rw [hlen]; exact hi)) (emb.mapType (argTys[i]'hi))) ->
    Rep emb RBig hExt cs vec' m
  -- `seed cs` represents `P |cs| - 1`.
  rep_seed : forall {sigBig : Sig} (emb : SigLift (mkBaseSig Def defType) sigBig)
    (RBig : RuleSet sigBig) (hExt : ExtendsDisjoint emb (FinATRS.mk rules).toRuleSet RBig) (cs : List Bool),
    Rep emb RBig hExt cs
      (List.ofFn fun i : Fin argTys.length =>
        .app (.sym (emb.mapSym (.defn (seedSym i)))) (emb.mapTerm (encodeBitsBase cs)))
      (P cs.length - 1)
  -- `zero cs vec` evaluates exclusively to `true` iff `m = 0` and `false` iff `m > 0`.
  rep_zero : forall {sigBig : Sig} {emb : SigLift (mkBaseSig Def defType) sigBig}
    {RBig : RuleSet sigBig} {hExt : ExtendsDisjoint emb (FinATRS.mk rules).toRuleSet RBig}
    {cs : List Bool} {vec : List (Term sigBig)} {m : Nat},
    Rep emb RBig hExt cs vec m ->
    EvalOnly RBig
      (Term.mkApps (.sym (emb.mapSym (.defn zeroSym))) (emb.mapTerm (encodeBitsBase cs) :: vec))
      (emb.mapTerm (boolTermBase (decide (m = 0))))
  -- `pred cs vec` represents `m - 1` (saturating at `0`).
  rep_pred : forall {sigBig : Sig} {emb : SigLift (mkBaseSig Def defType) sigBig}
    {RBig : RuleSet sigBig} {hExt : ExtendsDisjoint emb (FinATRS.mk rules).toRuleSet RBig}
    {cs : List Bool} {vec : List (Term sigBig)} {m : Nat},
    Rep emb RBig hExt cs vec m ->
    Rep emb RBig hExt cs
      (List.ofFn fun i : Fin argTys.length =>
        Term.mkApps (.sym (emb.mapSym (.defn (predSym i)))) (emb.mapTerm (encodeBitsBase cs) :: vec))
      (m - 1)

attribute [instance] PreCountingModule.decDef

/-- Full counting module (Definition 4.1 + Figure 3 `equal` and `succ`). -/
structure CountingModule extends PreCountingModule where
  -- Designated equality test `equal : list -> vec -> vec -> bool`.
  equalSym : Def
  -- Designated `succ^i : list -> vec -> ty_i` symbols.
  succSym : Fin argTys.length -> Def
  -- Type of `equalSym`.
  equalSym_type : defType equalSym = SType.mkArr (.base .list :: (argTys ++ argTys)) .bool
  -- Type of `succSym i`.
  succSym_type : forall i : Fin argTys.length,
    defType (succSym i) = (.base .list :: argTys).foldr SType.arr (argTys[i.1]'i.2)
  -- `equal cs u v` evaluates exclusively to `true` iff `n = m`.
  rep_equal : forall {sigBig : Sig} {emb : SigLift (mkBaseSig Def defType) sigBig}
    {RBig : RuleSet sigBig} {hExt : ExtendsDisjoint emb (FinATRS.mk rules).toRuleSet RBig}
    {cs : List Bool} {u v : List (Term sigBig)} {n m : Nat},
    Rep emb RBig hExt cs u n -> Rep emb RBig hExt cs v m ->
    EvalOnly RBig
      (Term.mkApps (.sym (emb.mapSym (.defn equalSym))) (emb.mapTerm (encodeBitsBase cs) :: (u ++ v)))
      (emb.mapTerm (boolTermBase (decide (n = m))))
  -- `succ cs vec` represents `min(m + 1, P |cs| - 1)`.
  rep_succ : forall {sigBig : Sig} {emb : SigLift (mkBaseSig Def defType) sigBig}
    {RBig : RuleSet sigBig} {hExt : ExtendsDisjoint emb (FinATRS.mk rules).toRuleSet RBig}
    {cs : List Bool} {vec : List (Term sigBig)} {m : Nat},
    Rep emb RBig hExt cs vec m ->
    Rep emb RBig hExt cs
      (List.ofFn fun i : Fin argTys.length =>
        Term.mkApps (.sym (emb.mapSym (.defn (succSym i)))) (emb.mapTerm (encodeBitsBase cs) :: vec))
      (Nat.min (m + 1) (P cs.length - 1))

/-! ### Reusable Rule-Validity, `ifte`, and Typing Helpers -/

/-- Builds a `ValidConsFreeATRS` witness for an all-variable rule with only base constructors on RHS. -/
theorem validCF_varRule {sig : Sig} {f : sig.Sym} (hf : sig.isCtor f = false)
    {vs : List (Var sig)} {rhs : Term sig} {ret : SType sig.SortId}
    (htf : sig.symType f = (vs.map Prod.snd).foldr SType.arr ret)
    (hrhs : HasType rhs ret)
    (hvars : forall v, Membership.mem rhs.vars v -> Membership.mem vs v)
    (hnd : NoDup vs) (hbc : OnlyBaseCtors rhs) :
    let rl := Rule.mk (Term.mkApps (.sym f) (vs.map Term.var)) rhs
    rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree := by
  refine And.intro (And.intro (Exists.intro ret (And.intro (hasType_mkApps_vars htf) hrhs)) ?_)
    (And.intro (Exists.intro f (Exists.intro (vs.map Term.var) (And.intro hf (And.intro rfl ?_))))
      (And.intro ?_ (isConsFree_of_onlyBaseCtors (Exists.intro ret hrhs) hbc)))
  . intro v hv; simp only [vars_mkApps_vars]; exact hvars v hv
  . intro p hp; match List.mem_map.mp hp with | Exists.intro v (And.intro _ e) => rw [<- e]; exact IsPattern.var v
  . unfold Rule.IsLeftLinear; simp only [vars_mkApps_vars]; exact hnd

/-- Builds a `ValidConsFreeATRS` witness for a constructor-discriminated rule `f (pre ++ c :: post) -> rhs`. -/
theorem validCF_ctorRule {sig : Sig} {f c : sig.Sym} {sC : sig.SortId}
    (hf : sig.isCtor f = false) (hc : sig.isCtor c = true) (hcty : sig.symType c = .base sC)
    {preVs postVs : List (Var sig)} {rhs : Term sig} {ret : SType sig.SortId}
    (htf : sig.symType f = (preVs.map Prod.snd ++ .base sC :: postVs.map Prod.snd).foldr SType.arr ret)
    (hrhs : HasType rhs ret)
    (hvars : forall v, Membership.mem rhs.vars v -> Membership.mem (preVs ++ postVs) v)
    (hnd : NoDup (preVs ++ postVs)) (hbc : OnlyBaseCtors rhs) :
    let rl := Rule.mk (Term.mkApps (.sym f) (preVs.map Term.var ++ .sym c :: postVs.map Term.var)) rhs
    rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree := by
  have hvs_eq : (Term.mkApps (.sym f) (preVs.map Term.var ++ .sym c :: postVs.map Term.var)).vars =
      preVs ++ postVs := by
    rw [Term.vars_mkApps]; simp only [Term.vars, List.nil_append, List.map_append, List.map_cons,
      List.flatten_append, List.flatten_cons, List.nil_append]
    have hfl : forall l : List (Var sig), ((l.map Term.var).map Term.vars).flatten = l := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.flatten_cons, Term.vars, List.cons_append, List.nil_append, ih]
    rw [hfl preVs, hfl postVs]
  have htyL : HasType (Term.mkApps (.sym f) (preVs.map Term.var ++ .sym c :: postVs.map Term.var)) ret := by
    apply HasType.mkApps_iff.mpr
    refine Exists.intro (preVs.map Prod.snd ++ .base sC :: postVs.map Prod.snd)
      (Exists.intro (by simp) (And.intro (by unfold HasType Term.typeOf?; exact congrArg some htf) ?_))
    intro i hi
    by_cases hlt : i < preVs.length
    . simp [hlt]; rfl
    . have hge := Nat.le_of_not_lt hlt
      cases hsub : i - preVs.length with
      | zero =>
        have heq := Nat.le_antisymm (Nat.le_of_sub_eq_zero hsub) hge; subst heq
        rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
        simp only [List.length_map, Nat.sub_self, List.getElem_cons_zero]
        unfold HasType Term.typeOf?; exact congrArg some hcty
      | succ j =>
        rw [List.getElem_append_right (by simp [hge]), List.getElem_append_right (by simp [hge])]
        simp [hsub]; rfl
  refine And.intro (And.intro (Exists.intro ret (And.intro htyL hrhs)) ?_)
    (And.intro (Exists.intro f (Exists.intro _ (And.intro hf (And.intro rfl ?_))))
      (And.intro (by unfold Rule.IsLeftLinear; simp only [hvs_eq]; exact hnd)
        (isConsFree_of_onlyBaseCtors (Exists.intro ret hrhs) hbc)))
  . intro v hv; simp only [hvs_eq]; exact hvars v hv
  . intro p hp
    cases List.mem_append.mp hp with
    | inl h1 => match List.mem_map.mp h1 with | Exists.intro v (And.intro _ e) => rw [<- e]; exact IsPattern.var v
    | inr h2 =>
      cases List.mem_cons.mp h2 with
      | inl e =>
        subst e
        exact IsPattern.ctor c [] sC hc (by unfold HasType Term.mkApps Term.typeOf?; exact congrArg some hcty)
          (fun _ h => False.elim (List.not_mem_nil h))
      | inr h3 => match List.mem_map.mp h3 with | Exists.intro v (And.intro _ e) => rw [<- e]; exact IsPattern.var v

/-- Standard two-rule `ifte` list: `f true y z -> y` and `f false y z -> z`. -/
def mkIfteRules {D : Type} [DecidableEq D] {dType : D -> SType BaseSort}
    (f : D) (ty : SType BaseSort) : List (Rule (mkBaseSig D dType)) :=
  [ Rule.mk (Term.mkApps (.sym (.defn f)) [.sym (.ctor .cTrue), .var (0, ty), .var (1, ty)]) (.var (0, ty)),
    Rule.mk (Term.mkApps (.sym (.defn f)) [.sym (.ctor .cFalse), .var (0, ty), .var (1, ty)]) (.var (1, ty)) ]

/-- Cons-free validity for both rules of `mkIfteRules`. -/
theorem validCF_mkIfteRules {D : Type} [DecidableEq D] {dType : D -> SType BaseSort}
    {f : D} {ty : SType BaseSort}
    (hf : dType f = .arr (.base .bool) (.arr ty (.arr ty ty))) :
    forall rl, Membership.mem (mkIfteRules (dType := dType) f ty) rl ->
      rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree := by
  intro rl hrl
  have hnd : NoDup ([(0, ty), (1, ty)] : List (Var (mkBaseSig D dType))) :=
    NoDup.cons (fun h => by cases List.mem_cons.mp h with | inl e => cases e | inr hn => exact List.not_mem_nil hn)
      (NoDup.cons (fun h => List.not_mem_nil h) NoDup.nil)
  cases List.mem_cons.mp hrl with
  | inl e =>
    subst e
    exact validCF_ctorRule (sig := mkBaseSig D dType) (f := .defn f) (c := .ctor .cTrue) (sC := .bool)
      rfl rfl rfl (preVs := []) (postVs := [(0, ty), (1, ty)]) (rhs := .var (0, ty)) (ret := ty)
      hf rfl (fun v hv => by
        cases List.mem_cons.mp hv with
        | inl h => subst h; exact List.mem_cons_self ..
        | inr hn => exact False.elim (List.not_mem_nil hn))
      hnd True.intro
  | inr h2 =>
    cases List.mem_cons.mp h2 with
    | inl e =>
      subst e
      exact validCF_ctorRule (sig := mkBaseSig D dType) (f := .defn f) (c := .ctor .cFalse) (sC := .bool)
        rfl rfl rfl (preVs := []) (postVs := [(0, ty), (1, ty)]) (rhs := .var (1, ty)) (ret := ty)
        hf rfl (fun v hv => by
          cases List.mem_cons.mp hv with
          | inl h => subst h; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          | inr hn => exact False.elim (List.not_mem_nil hn))
        hnd True.intro
    | inr hn => exact False.elim (List.not_mem_nil hn)

/-- Generic `AppEquiv` for any embedded `mkIfteRules` symbol on an exclusively-evaluated boolean `b`. -/
theorem appEquiv_ifte {D : Type} [DecidableEq D] {dType : D -> SType BaseSort}
    {sigBig : Sig} {emb : SigLift (mkBaseSig D dType) sigBig} {RBig : RuleSet sigBig}
    {f : D} {ty : SType BaseSort}
    (hmemT : RBig (emb.mapRule (Rule.mk
      (Term.mkApps (.sym (.defn f)) [.sym (.ctor .cTrue), .var (0, ty), .var (1, ty)]) (.var (0, ty)))))
    (hmemF : RBig (emb.mapRule (Rule.mk
      (Term.mkApps (.sym (.defn f)) [.sym (.ctor .cFalse), .var (0, ty), .var (1, ty)]) (.var (1, ty)))))
    (huniq : forall pats' rhs', RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (.defn f))) pats') rhs') ->
      (pats' = [.sym (emb.mapSym (.ctor .cTrue)), .var (0, emb.mapType ty), .var (1, emb.mapType ty)] /\
        rhs' = .var (0, emb.mapType ty)) \/
      (pats' = [.sym (emb.mapSym (.ctor .cFalse)), .var (0, emb.mapType ty), .var (1, emb.mapType ty)] /\
        rhs' = .var (1, emb.mapType ty)))
    {b y z : Term sigBig} {bv : Bool}
    (hy : HasType y (emb.mapType ty)) (hz : HasType z (emb.mapType ty))
    (hb : EvalOnly RBig b (emb.mapTerm (boolTermBase (dType := dType) bv))) :
    AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (.defn f))) [b, y, z]) (if bv then y else z) := by
  let v0 : Var sigBig := (0, emb.mapType ty)
  let v1 : Var sigBig := (1, emb.mapType ty)
  let g : Subst sigBig := substOfPairs [(v0, y), (v1, z)]
  have hnd : NoDup ([(v0, y), (v1, z)].map Prod.fst) :=
    NoDup.cons (fun h => by
      cases List.mem_cons.mp h with
      | inl e => have h0 := congrArg Prod.fst e; cases h0
      | inr hn => exact List.not_mem_nil hn)
      (NoDup.cons (fun h => List.not_mem_nil h) NoDup.nil)
  have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
    cases List.mem_cons.mp hp with
    | inl e => subst e; exact hy
    | inr h2 =>
      cases List.mem_cons.mp h2 with
      | inl e => subst e; exact hz | inr hn => exact False.elim (List.not_mem_nil hn))
  have hg0 : g v0 = y := substOfPairs_mem (ps := [(v0, y), (v1, z)]) hnd (List.mem_cons_self ..)
  have hg1 : g v1 = z :=
    substOfPairs_mem (ps := [(v0, y), (v1, z)]) hnd (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hcT_ty : HasType (.sym (emb.mapSym (.ctor .cTrue))) (.base (emb.mapSort .bool)) :=
    emb.hasType_mapTerm (t := .sym (.ctor .cTrue)) (ty := .base .bool) rfl
  have hcF_ty : HasType (.sym (emb.mapSym (.ctor .cFalse))) (.base (emb.mapSort .bool)) :=
    emb.hasType_mapTerm (t := .sym (.ctor .cFalse)) (ty := .base .bool) rfl
  have hne : Not (emb.mapSym (.ctor .cTrue) = emb.mapSym (.ctor .cFalse)) := fun h => by
    have h0 := emb.mapSym_inj _ _ h; cases h0
  cases bv with
  | true =>
    have h := appEquiv_of_bool_rule (sig := sigBig) (R := RBig)
      (f := emb.mapSym (.defn f)) (cMatch := emb.mapSym (.ctor .cTrue)) (cOther := emb.mapSym (.ctor .cFalse))
      (sBool := emb.mapSort .bool) (preVs := []) (postVs := [v0, v1]) (rhsM := .var v0) (rhsO := .var v1)
      (emb.isCtor_map (.defn f)) (emb.isCtor_map (.ctor .cTrue)) hcT_ty (emb.isCtor_map (.ctor .cFalse)) hcF_ty
      hne hmemT huniq
      (fun v hv => Or.inr (by
        cases List.mem_cons.mp hv with
        | inl e => subst e; exact List.mem_cons_self ..
        | inr hn => exact False.elim (List.not_mem_nil hn)))
      hg hb
    simp only [List.map_nil, List.nil_append, List.map_cons, Term.subst, hg0, hg1] at h
    exact h
  | false =>
    have h := appEquiv_of_bool_rule (sig := sigBig) (R := RBig)
      (f := emb.mapSym (.defn f)) (cMatch := emb.mapSym (.ctor .cFalse)) (cOther := emb.mapSym (.ctor .cTrue))
      (sBool := emb.mapSort .bool) (preVs := []) (postVs := [v0, v1]) (rhsM := .var v1) (rhsO := .var v0)
      (emb.isCtor_map (.defn f)) (emb.isCtor_map (.ctor .cFalse)) hcF_ty (emb.isCtor_map (.ctor .cTrue)) hcT_ty
      (fun h => hne h.symm) hmemF
      (fun p r hr => match huniq p r hr with | Or.inl a => Or.inr a | Or.inr b => Or.inl b)
      (fun v hv => Or.inr (by
        cases List.mem_cons.mp hv with
        | inl e => subst e; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        | inr hn => exact False.elim (List.not_mem_nil hn)))
      hg hb
    simp only [List.map_nil, List.nil_append, List.map_cons, Term.subst, hg0, hg1] at h
    exact h

/-- Helper: `HasType` of `seedSym i cs` in any signature embedding `emb`. -/
theorem PreCountingModule.hasType_seed (M : PreCountingModule) {sigBig : Sig}
    (emb : SigLift (mkBaseSig M.Def M.defType) sigBig) (cs : List Bool) (i : Fin M.argTys.length) :
    HasType (.app (.sym (emb.mapSym (.defn (M.seedSym i)))) (emb.mapTerm (encodeBitsBase cs)))
      (emb.mapType (M.argTys[i.1]'i.2)) := by
  have hs : HasType (.sym (emb.mapSym (.defn (M.seedSym i))))
      (.arr (.base (emb.mapSort .list)) (emb.mapType (M.argTys[i.1]'i.2))) := by
    have h0 := emb.hasType_mapTerm (t := .sym (.defn (M.seedSym i)))
      (ty := .arr (.base .list) (M.argTys[i.1]'i.2))
      (by unfold HasType Term.typeOf?; exact congrArg some (M.seedSym_type i))
    exact h0
  exact HasType.app hs (emb.hasType_mapTerm (encodeBitsBase_hasType cs))

/-- Helper: `HasType` of `mkApps (.sym (emb.mapSym (.defn d))) (cs :: vec)` for `d : list -> argTys -> ret`. -/
theorem hasType_emb_mkApps {D : Type} [DecidableEq D] {dType : D -> SType BaseSort}
    {sigBig : Sig} (emb : SigLift (mkBaseSig D dType) sigBig)
    {d : D} {tys : List (SType BaseSort)} {ret : SType BaseSort}
    (hd : dType d = tys.foldr SType.arr ret)
    {args : List (Term sigBig)} (hlen : args.length = tys.length)
    (htys : forall i (hi : i < tys.length), HasType (args[i]'(by rw [hlen]; exact hi)) (emb.mapType (tys[i]'hi))) :
    HasType (Term.mkApps (.sym (emb.mapSym (.defn d))) args) (emb.mapType ret) := by
  apply HasType.mkApps_iff.mpr
  refine Exists.intro (tys.map emb.mapType)
    (Exists.intro ((List.length_map emb.mapType).trans hlen.symm) (And.intro ?_ ?_))
  . unfold HasType Term.typeOf?
    apply congrArg some
    have hst := emb.symType_map (.defn d)
    rw [hst]
    change SType.map emb.mapSort (dType d) =
      (tys.map (SType.map emb.mapSort)).foldr SType.arr (SType.map emb.mapSort ret)
    rw [hd]; exact SType.map_foldr_arr emb.mapSort tys ret
  . intro i hi
    have hit : i < tys.length := by rw [<- hlen]; exact hi
    rw [List.getElem_map]; exact htys i hit

/-- Extracts rule equality from `ExtendsDisjoint` on an explicit `FinATRS` rule list. -/
theorem ExtendsDisjoint.head_inv_fin {sig1 sig2 : Sig} {emb : SigLift sig1 sig2}
    {rs : List (Rule sig1)} {R2 : RuleSet sig2}
    (hExt : ExtendsDisjoint emb (FinATRS.mk rs).toRuleSet R2)
    {f : sig1.Sym} (hf : sig1.isCtor f = false) {pats : List (Term sig2)} {rhs : Term sig2}
    (hmem : R2 (Rule.mk (Term.mkApps (.sym (emb.mapSym f)) pats) rhs)) :
    Exists fun rl : Rule sig1 =>
      Membership.mem rs rl /\
      Term.mkApps (.sym (emb.mapSym f)) pats = emb.mapTerm rl.lhs /\
      rhs = emb.mapTerm rl.rhs := by
  match hExt.head_inv f pats rhs hf hmem with
  | Exists.intro rl (And.intro hrl heq) =>
    exact Exists.intro rl (And.intro hrl (And.intro (congrArg Rule.lhs heq) (congrArg Rule.rhs heq)))


/-- `mkVars` distributes over list append. -/
theorem mkVars_append {S : Type} :
    forall (k : Nat) (as bs : List (SType S)),
      mkVars k (as ++ bs) = mkVars k as ++ mkVars (k + as.length) bs
  | _, [], _ => by simp [mkVars]
  | k, a :: as, bs => by
    simp only [List.cons_append, mkVars, List.length_cons]
    rw [mkVars_append (k + 1) as bs, Nat.add_assoc, Nat.add_comm 1 as.length]

/-- Concise `HasType` constructor for `Term.mkApps h args`. -/
theorem hasType_mkApps_of_foldr {sig : Sig} {h : Term sig} {args : List (Term sig)}
    {tys : List (SType sig.SortId)} {ret : SType sig.SortId}
    (hh : HasType h (tys.foldr SType.arr ret)) (hlen : tys.length = args.length)
    (hargs : forall i (hi : i < args.length), HasType (args[i]'hi) (tys[i]'(by rw [hlen]; exact hi))) :
    HasType (Term.mkApps h args) ret :=
  HasType.mkApps_iff.mpr (Exists.intro tys (Exists.intro hlen (And.intro hh hargs)))

/-- Membership in `(Term.mkApps h args).vars`. -/
theorem mem_vars_mkApps_iff {sig : Sig} {h : Term sig} {args : List (Term sig)} {v : Var sig} :
    Membership.mem (Term.mkApps h args).vars v <->
      Membership.mem h.vars v \/ Exists fun a => Membership.mem args a /\ Membership.mem a.vars v := by
  rw [Term.vars_mkApps, List.mem_append, List.mem_flatten]
  constructor
  . intro h0; cases h0 with
    | inl h1 => exact Or.inl h1
    | inr hex =>
      match hex with
      | Exists.intro vs (And.intro hvs hmv) =>
        match List.mem_map.mp hvs with
        | Exists.intro a (And.intro ha e) => exact Or.inr (Exists.intro a (And.intro ha (by rw [e]; exact hmv)))
  . intro h0; cases h0 with
    | inl h1 => exact Or.inl h1
    | inr hex =>
      match hex with
      | Exists.intro a (And.intro ha hmv) =>
        exact Or.inr (Exists.intro a.vars (And.intro (List.mem_map.mpr (Exists.intro a (And.intro ha rfl))) hmv))

/-- `OnlyBaseCtors` for defined-headed `mkApps`. -/
theorem onlyBaseCtors_defn_mkApps {sig : Sig} {f : sig.Sym} (hf : sig.isCtor f = false)
    {args : List (Term sig)} (hargs : forall a, Membership.mem args a -> OnlyBaseCtors a) :
    OnlyBaseCtors (Term.mkApps (.sym f) args) :=
  (onlyBaseCtors_mkApps_iff (.sym f) args).mpr (And.intro (fun hc => by rw [hf] at hc; cases hc) hargs)

/-- `OnlyBaseCtors` for a variable-list map `vs.map Term.var`. -/
theorem onlyBaseCtors_var_map {sig : Sig} (vs : List (Var sig)) :
    forall a, Membership.mem (vs.map Term.var) a -> OnlyBaseCtors a := fun a ha =>
  match List.mem_map.mp ha with | Exists.intro _ (And.intro _ e) => by rw [<- e]; exact True.intro


/-- Combined well-typedness, variable-containment, and base-constructor-only invariant for rule RHSs. -/
def GoodTerm {sig : Sig} (vs : List (Var sig)) (t : Term sig) (ty : SType sig.SortId) : Prop :=
  HasType t ty /\ (forall v, Membership.mem t.vars v -> Membership.mem vs v) /\ OnlyBaseCtors t

/-- A variable in `vs` is a `GoodTerm`. -/
theorem GoodTerm.var {sig : Sig} {vs : List (Var sig)} {v : Var sig} (hv : Membership.mem vs v) :
    GoodTerm vs (.var v) v.2 :=
  And.intro rfl (And.intro (fun _ hw => by
    cases List.mem_cons.mp hw with
    | inl e => subst e; exact hv
    | inr hn => exact False.elim (List.not_mem_nil hn)) True.intro)

/-- A defined symbol is a `GoodTerm` at its declared type. -/
theorem GoodTerm.sym_defn {sig : Sig} {vs : List (Var sig)} {f : sig.Sym}
    (hf : sig.isCtor f = false) {ty : SType sig.SortId} (ht : sig.symType f = ty) :
    GoodTerm vs (.sym f) ty :=
  And.intro (by unfold HasType Term.typeOf?; exact congrArg some ht)
    (And.intro (fun _ h => False.elim (List.not_mem_nil h)) (fun hc => by rw [hf] at hc; cases hc))

/-- A nullary (base-sorted) constructor is a `GoodTerm`. -/
theorem GoodTerm.sym_baseCtor {sig : Sig} {vs : List (Var sig)} {c : sig.Sym} {s : sig.SortId}
    (ht : sig.symType c = .base s) : GoodTerm vs (.sym c) (.base s) :=
  And.intro (by unfold HasType Term.typeOf?; exact congrArg some ht)
    (And.intro (fun _ h => False.elim (List.not_mem_nil h)) (fun _ => Exists.intro s ht))

/-- Application preserves `GoodTerm`. -/
theorem GoodTerm.app {sig : Sig} {vs : List (Var sig)} {s t : Term sig} {a b : SType sig.SortId}
    (h1 : GoodTerm vs s (.arr a b)) (h2 : GoodTerm vs t a) : GoodTerm vs (.app s t) b :=
  And.intro (HasType.app h1.1 h2.1)
    (And.intro (fun v hv => match List.mem_append.mp hv with
      | Or.inl h => h1.2.1 v h | Or.inr h => h2.2.1 v h) (And.intro h1.2.2 h2.2.2))

/-- Iterated application `mkApps` preserves `GoodTerm`. -/
theorem GoodTerm.mkApps {sig : Sig} {vs : List (Var sig)} {h : Term sig} {args : List (Term sig)}
    {tys : List (SType sig.SortId)} {ret : SType sig.SortId}
    (hh : GoodTerm vs h (tys.foldr SType.arr ret)) (hlen : tys.length = args.length)
    (ha : forall i (hi : i < args.length), GoodTerm vs (args[i]'hi) (tys[i]'(by rw [hlen]; exact hi))) :
    GoodTerm vs (Term.mkApps h args) ret :=
  And.intro (hasType_mkApps_of_foldr hh.1 hlen (fun i hi => (ha i hi).1))
    (And.intro (fun v hv => match mem_vars_mkApps_iff.mp hv with
      | Or.inl h1 => hh.2.1 v h1
      | Or.inr (Exists.intro a (And.intro hm hva)) =>
        match List.mem_iff_getElem.mp hm with
        | Exists.intro i (Exists.intro hi e) => (ha i hi).2.1 v (by rw [e]; exact hva))
      ((onlyBaseCtors_mkApps_iff h args).mpr (And.intro hh.2.2 (fun a hm =>
        match List.mem_iff_getElem.mp hm with
        | Exists.intro i (Exists.intro hi e) => by rw [<- e]; exact (ha i hi).2.2))))

/-- Lifts a `GoodTerm` RHS into a full `ValidConsFreeATRS` witness for an all-variable rule. -/
theorem GoodTerm.toValidCF_varRule {sig : Sig} {f : sig.Sym} (hf : sig.isCtor f = false)
    {vs : List (Var sig)} {rhs : Term sig} {ret : SType sig.SortId}
    (htf : sig.symType f = (vs.map Prod.snd).foldr SType.arr ret)
    (hnd : NoDup vs) (hg : GoodTerm vs rhs ret) :
    let rl := Rule.mk (Term.mkApps (.sym f) (vs.map Term.var)) rhs
    rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree :=
  validCF_varRule hf htf hg.1 hg.2.1 hnd hg.2.2

/-- Lifts a `GoodTerm` RHS into a full `ValidConsFreeATRS` witness for a constructor-discriminated rule. -/
theorem GoodTerm.toValidCF_ctorRule {sig : Sig} {f c : sig.Sym} {sC : sig.SortId}
    (hf : sig.isCtor f = false) (hc : sig.isCtor c = true) (hcty : sig.symType c = .base sC)
    {preVs postVs : List (Var sig)} {rhs : Term sig} {ret : SType sig.SortId}
    (htf : sig.symType f = (preVs.map Prod.snd ++ .base sC :: postVs.map Prod.snd).foldr SType.arr ret)
    (hnd : NoDup (preVs ++ postVs)) (hg : GoodTerm (preVs ++ postVs) rhs ret) :
    let rl := Rule.mk (Term.mkApps (.sym f) (preVs.map Term.var ++ .sym c :: postVs.map Term.var)) rhs
    rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree :=
  validCF_ctorRule hf hc hcty htf hg.1 hg.2.1 hnd hg.2.2


/-- `SigLift.mapTerm` maps variable-spine applications `mkApps (.sym f) (vs.map Term.var)`. -/
theorem mapTerm_mkApps_vars {sig1 sig2 : Sig} (e : SigLift sig1 sig2)
    (f : sig1.Sym) (vs : List (Var sig1)) :
    e.mapTerm (Term.mkApps (.sym f) (vs.map Term.var)) =
      Term.mkApps (.sym (e.mapSym f)) ((vs.map e.mapVar).map Term.var) := by
  rw [e.mapTerm_mkApps]; apply congrArg (Term.mkApps _)
  induction vs with | nil => rfl | cons _ _ ih => simp [SigLift.mapTerm, ih]

/-- Distributivity of substitution over embedded `mkApps`. -/
theorem subst_mapTerm_mkApps {sig1 sig2 : Sig} (e : SigLift sig1 sig2) (g : Subst sig2)
    (h : Term sig1) (args : List (Term sig1)) :
    (e.mapTerm (Term.mkApps h args)).subst g =
      Term.mkApps ((e.mapTerm h).subst g) (args.map fun a => (e.mapTerm a).subst g) := by
  rw [e.mapTerm_mkApps, Term.subst_mkApps, List.map_map]; rfl

/-- Mapping `substOfPairs ((vs.map emb.mapVar).zip args)` composed with `emb.mapVar` recovers `args`. -/
theorem map_substOfPairs_zip_emb {sig1 sig2 : Sig} (emb : SigLift sig1 sig2)
    {vs : List (Var sig1)} {args : List (Term sig2)}
    (hnd : NoDup vs) (hlen : args.length = vs.length) :
    vs.map (fun v => substOfPairs ((vs.map emb.mapVar).zip args) (emb.mapVar v)) = args := by
  have h1 := map_substOfPairs_zip (vs := vs.map emb.mapVar) (args := args)
    (noDup_map_of_inj (fun _ _ h => emb.mapVar_inj h) hnd) (by rw [List.length_map]; exact hlen)
  rw [List.map_map] at h1; exact h1

/-- Reusable `AppEquiv` step for any unique embedded all-variable rule `f vs -> rhs`. -/
theorem appEquiv_of_ext_var_rule {sig1 sig2 : Sig} (emb : SigLift sig1 sig2)
    {RBig : RuleSet sig2} {f : sig1.Sym} (hf : sig1.isCtor f = false)
    {vs : List (Var sig1)} {rl : Rule sig1} (hnd : NoDup vs)
    (hlhs : rl.lhs = Term.mkApps (.sym f) (vs.map Term.var))
    (hmem : RBig (emb.mapRule rl))
    (hvars : forall v, Membership.mem rl.rhs.vars v -> Membership.mem rl.lhs.vars v)
    (huniq : forall pats' rhs',
      RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym f)) pats') rhs') ->
      Term.mkApps (.sym (emb.mapSym f)) pats' = emb.mapTerm rl.lhs /\ rhs' = emb.mapTerm rl.rhs)
    {args : List (Term sig2)} (hlen : args.length = vs.length)
    (htys : forall i (hi : i < vs.length),
      HasType (args[i]'(by rw [hlen]; exact hi)) (emb.mapType (vs[i]'hi).2)) :
    AppEquiv RBig (Term.mkApps (.sym (emb.mapSym f)) args)
      ((emb.mapTerm rl.rhs).subst (substOfPairs ((vs.map emb.mapVar).zip args))) := by
  let vsB := vs.map emb.mapVar
  let g := substOfPairs (vsB.zip args)
  have hlenB : args.length = vsB.length := by rw [List.length_map]; exact hlen
  have hndB : NoDup vsB := noDup_map_of_inj (fun _ _ h => emb.mapVar_inj h) hnd
  have hlB : emb.mapTerm rl.lhs = Term.mkApps (.sym (emb.mapSym f)) (vsB.map Term.var) := by
    rw [hlhs, mapTerm_mkApps_vars]
  have hmemB : RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym f)) (vsB.map Term.var))
      (emb.mapTerm rl.rhs)) := by
    unfold SigLift.mapRule at hmem; rw [hlB] at hmem; exact hmem
  have hg : TypedSubst g := by
    refine typedSubst_substOfPairs (fun p hp => ?_)
    match List.mem_iff_getElem.mp hp with
    | Exists.intro idx (Exists.intro hidx ep) =>
      have hi : idx < vs.length := by
        rw [List.length_zip, hlenB, Nat.min_self, List.length_map] at hidx; exact hidx
      rw [<- ep, List.getElem_zip]
      simp only [vsB, List.getElem_map]
      exact htys idx hi
  have hstep := appEquiv_of_var_rule (R := RBig) (f := emb.mapSym f)
    (by rw [emb.isCtor_map]; exact hf) (vs := vsB) (rhs := emb.mapTerm rl.rhs) hmemB
    (fun pats' rhs' hm' => by
      match huniq pats' rhs' hm' with
      | And.intro hl hr => rw [hlB] at hl; exact And.intro (Term.mkApps_sym_inj hl).2 hr)
    (fun v hv => by
      rw [emb.vars_mapTerm] at hv
      match List.mem_map.mp hv with
      | Exists.intro w (And.intro hw ew) =>
        have hwL := hvars w hw
        rw [hlhs, vars_mkApps_vars] at hwL
        rw [<- ew]; exact List.mem_map.mpr (Exists.intro w (And.intro hwL rfl)))
    hg
  rw [map_substOfPairs_zip hndB hlenB] at hstep
  exact hstep

/-- Specialization of `appEquiv_of_ext_var_rule` when `vs = mkVars 0 tys`. -/
theorem appEquiv_of_ext_mkVars_rule {sig1 sig2 : Sig} (emb : SigLift sig1 sig2)
    {RBig : RuleSet sig2} {f : sig1.Sym} (hf : sig1.isCtor f = false)
    {tys : List (SType sig1.SortId)} {rl : Rule sig1}
    (hlhs : rl.lhs = Term.mkApps (.sym f) ((mkVars 0 tys).map Term.var))
    (hmem : RBig (emb.mapRule rl))
    (hvars : forall v, Membership.mem rl.rhs.vars v -> Membership.mem rl.lhs.vars v)
    (huniq : forall pats' rhs',
      RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym f)) pats') rhs') ->
      Term.mkApps (.sym (emb.mapSym f)) pats' = emb.mapTerm rl.lhs /\ rhs' = emb.mapTerm rl.rhs)
    {args : List (Term sig2)} (hlen : args.length = tys.length)
    (htys : forall i (hi : i < tys.length),
      HasType (args[i]'(by rw [hlen]; exact hi)) (emb.mapType (tys[i]'hi))) :
    AppEquiv RBig (Term.mkApps (.sym (emb.mapSym f)) args)
      ((emb.mapTerm rl.rhs).subst (substOfPairs (((mkVars 0 tys).map emb.mapVar).zip args))) :=
  appEquiv_of_ext_var_rule emb hf (noDup_mkVars 0 tys) hlhs hmem hvars huniq
    (by rw [mkVars_length]; exact hlen) (fun i hi => by
      have hit : i < tys.length := by rw [mkVars_length] at hi; exact hi
      have hsnd : ((mkVars 0 tys)[i]'hi).2 = tys[i]'hit :=
        congrArg Prod.snd (getElem_mkVars 0 tys i hi)
      rw [hsnd]; exact htys i hit)

/-- Helper: three key-value pairs whose variable IDs are `0`, `1`, `2` have duplicate-free keys. -/
theorem noDup_three_vars {sig : Sig} {ty0 ty1 ty2 : SType sig.SortId} {a b c : Term sig} :
    NoDup ([((0, ty0), a), ((1, ty1), b), ((2, ty2), c)].map Prod.fst) :=
  NoDup.cons (fun h => by
    rcases List.mem_cons.mp h with e | h2
    . exact nomatch (congrArg Prod.fst e)
    . rcases List.mem_cons.mp h2 with e | hn
      . exact nomatch (congrArg Prod.fst e)
      . exact List.not_mem_nil hn)
    (NoDup.cons (fun h => by
      rcases List.mem_cons.mp h with e | hn
      . exact nomatch (congrArg Prod.fst e)
      . exact List.not_mem_nil hn)
      (NoDup.cons (fun h => List.not_mem_nil h) NoDup.nil))

/-- Reusable `AppEquiv` for a two-branch bitlist-discriminating rule in the `nil` case. -/
theorem appEquiv_list_nil {D : Type} [DecidableEq D] {dType : D -> SType BaseSort}
    {sigBig : Sig} (emb : SigLift (mkBaseSig D dType) sigBig) {RBig : RuleSet sigBig}
    {d : D} {rhsNil rhsCons : Term (mkBaseSig D dType)}
    (hmemNil : RBig (emb.mapRule (Rule.mk
      (Term.mkApps (.sym (.defn d)) [.var (0, .base .list), .sym (.ctor .cNil)]) rhsNil)))
    (huniq : forall pats' rhs',
      RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (.defn d))) pats') rhs') ->
      (Term.mkApps (.sym (emb.mapSym (.defn d))) pats' =
        emb.mapTerm (Term.mkApps (.sym (.defn d)) [.var (0, .base .list), .sym (.ctor .cNil)]) /\
        rhs' = emb.mapTerm rhsNil) \/
      (Term.mkApps (.sym (emb.mapSym (.defn d))) pats' =
        emb.mapTerm (Term.mkApps (.sym (.defn d))
          [.var (0, .base .list),
            Term.mkApps (.sym (.ctor .cCons)) [.var (1, .base .symb), .var (2, .base .list)]]) /\
        rhs' = emb.mapTerm rhsCons))
    (hvarsNil : forall v, Membership.mem rhsNil.vars v -> v = (0, .base .list))
    {csT s0 : Term sigBig} (hcs : HasType csT (.base (emb.mapSort .list)))
    (hev : EvalOnly RBig s0 (emb.mapTerm (encodeBitsBase (dType := dType) []))) :
    AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (.defn d))) [csT, s0])
      ((emb.mapTerm rhsNil).subst (substOfPairs [(emb.mapVar (0, .base .list), csT)])) := by
  let v0B : Var sigBig := emb.mapVar (0, .base .list)
  let g := substOfPairs [(v0B, csT)]
  have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
    cases List.mem_cons.mp hp with
    | inl e => subst e; exact hcs | inr hn => exact False.elim (List.not_mem_nil hn))
  have hg0 : g v0B = csT :=
    substOfPairs_mem (ps := [(v0B, csT)]) (NoDup.cons (fun h => List.not_mem_nil h) NoDup.nil)
      (List.mem_cons_self ..)
  have hnilData : IsData (.sym (emb.mapSym (.ctor .cNil))) :=
    emb.isData_mapTerm (encodeBitsBase_isData (dType := dType) [])
  refine appEquiv_of_matched_rule (R := RBig) (f := emb.mapSym (.defn d))
    (emb.isCtor_map (.defn d))
    (pats := [.var v0B, .sym (emb.mapSym (.ctor .cNil))]) (sArgs := [csT, s0])
    (rhs := emb.mapTerm rhsNil) hmemNil
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | h2
      . exact IsPattern.var v0B
      . rcases List.mem_cons.mp h2 with rfl | hn
        . exact hnilData.1
        . exact False.elim (List.not_mem_nil hn))
    rfl hg
    (fun i hi v hv => match i, hi, hv with
      | 0, _, hv => by injection hv with e; subst e; exact hg0.symm
      | 1, _, hv => nomatch hv
      | _ + 2, hi, _ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))))
    (fun i hi hnv => match i, hi with
      | 0, _ => False.elim (hnv (Exists.intro v0B rfl))
      | 1, _ => hev
      | _ + 2, hi => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))))
    (fun pats' rhs' hm' => by
      cases huniq pats' rhs' hm' with
      | inl h => have hl := h.1; rw [emb.mapTerm_mkApps] at hl; rw [(Term.mkApps_sym_inj hl).2]; rfl
      | inr h => have hl := h.1; rw [emb.mapTerm_mkApps] at hl; rw [(Term.mkApps_sym_inj hl).2]; rfl)
    (fun pats' rhs' g' _ hm' _ hvar' hnv' => by
      cases huniq pats' rhs' hm' with
      | inl h =>
        have hl := h.1; rw [emb.mapTerm_mkApps] at hl
        have hp := (Term.mkApps_sym_inj hl).2; subst hp; rw [h.2]
        refine Term.subst_congr (fun v hv => ?_)
        rw [emb.vars_mapTerm] at hv
        match List.mem_map.mp hv with
        | Exists.intro w (And.intro hw ew) =>
          have hw0 := hvarsNil w hw; subst hw0; rw [<- ew]
          change g' v0B = g v0B; rw [hg0]; exact (hvar' 0 (Nat.zero_lt_succ 1) v0B rfl).symm
      | inr h =>
        have hl := h.1; rw [emb.mapTerm_mkApps] at hl
        have hp := (Term.mkApps_sym_inj hl).2; subst hp
        have hso := hnv' 1 (Nat.succ_lt_succ Nat.zero_lt_one)
          (fun hex => match hex with | Exists.intro _ e => nomatch e)
        have heq := (hev.2 _ hso.1).mp hso.2; cases heq)

/-- Reusable `AppEquiv` for a two-branch bitlist-discriminating rule in the `cons` case. -/
theorem appEquiv_list_cons {D : Type} [DecidableEq D] {dType : D -> SType BaseSort}
    {sigBig : Sig} (emb : SigLift (mkBaseSig D dType) sigBig) {RBig : RuleSet sigBig}
    {d : D} {rhsNil rhsCons : Term (mkBaseSig D dType)}
    (hmemCons : RBig (emb.mapRule (Rule.mk
      (Term.mkApps (.sym (.defn d))
        [.var (0, .base .list),
          Term.mkApps (.sym (.ctor .cCons)) [.var (1, .base .symb), .var (2, .base .list)]])
      rhsCons)))
    (huniq : forall pats' rhs',
      RBig (Rule.mk (Term.mkApps (.sym (emb.mapSym (.defn d))) pats') rhs') ->
      (Term.mkApps (.sym (emb.mapSym (.defn d))) pats' =
        emb.mapTerm (Term.mkApps (.sym (.defn d)) [.var (0, .base .list), .sym (.ctor .cNil)]) /\
        rhs' = emb.mapTerm rhsNil) \/
      (Term.mkApps (.sym (emb.mapSym (.defn d))) pats' =
        emb.mapTerm (Term.mkApps (.sym (.defn d))
          [.var (0, .base .list),
            Term.mkApps (.sym (.ctor .cCons)) [.var (1, .base .symb), .var (2, .base .list)]]) /\
        rhs' = emb.mapTerm rhsCons))
    (hvarsCons : forall v, Membership.mem rhsCons.vars v ->
      v = (0, .base .list) \/ v = (1, .base .symb) \/ v = (2, .base .list))
    {csT s0 : Term sigBig} (hcs : HasType csT (.base (emb.mapSort .list)))
    {b : Bool} {tl : List Bool}
    (hev : EvalOnly RBig s0 (emb.mapTerm (encodeBitsBase (dType := dType) (b :: tl)))) :
    AppEquiv RBig (Term.mkApps (.sym (emb.mapSym (.defn d))) [csT, s0])
      ((emb.mapTerm rhsCons).subst (substOfPairs
        [(emb.mapVar (0, .base .list), csT),
         (emb.mapVar (1, .base .symb),
          emb.mapTerm (.sym (.ctor (if b then .cBit1 else .cBit0)) : Term (mkBaseSig D dType))),
         (emb.mapVar (2, .base .list), emb.mapTerm (encodeBitsBase (dType := dType) tl))])) := by
  let S := mkBaseSig D dType
  let v0B := emb.mapVar (0, .base .list)
  let v1B := emb.mapVar (1, .base .symb)
  let v2B := emb.mapVar (2, .base .list)
  let bT := emb.mapTerm (.sym (.ctor (if b then .cBit1 else .cBit0)) : Term S)
  let tlT := emb.mapTerm (encodeBitsBase (dType := dType) tl)
  let ps : List (Prod (Var sigBig) (Term sigBig)) := [(v0B, csT), (v1B, bT), (v2B, tlT)]
  let g := substOfPairs ps
  have hnd3 : NoDup (ps.map Prod.fst) := noDup_three_vars
  have hg : TypedSubst g := typedSubst_substOfPairs (fun p hp => by
    rcases List.mem_cons.mp hp with rfl | h2
    . exact hcs
    . rcases List.mem_cons.mp h2 with rfl | h3
      . exact emb.hasType_mapTerm (ty := .base .symb) (by cases b <;> rfl)
      . rcases List.mem_cons.mp h3 with rfl | hn
        . exact emb.hasType_mapTerm (encodeBitsBase_hasType tl)
        . exact False.elim (List.not_mem_nil hn))
  have hg0 : g v0B = csT := substOfPairs_mem (ps := ps) hnd3 (List.mem_cons_self ..)
  have hg1 : g v1B = bT := substOfPairs_mem (ps := ps) hnd3 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hg2 : g v2B = tlT :=
    substOfPairs_mem (ps := ps) hnd3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hconsPatB : IsPattern (Term.mkApps (.sym (emb.mapSym (.ctor .cCons))) [.var v1B, .var v2B]) :=
    emb.isPattern_mapTerm
      (p := Term.mkApps (.sym (.ctor .cCons)) [.var (1, .base .symb), .var (2, .base .list)])
      (IsPattern.ctor (sig := S) (.ctor .cCons) _ .list rfl rfl (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | h2
        . exact IsPattern.var _
        . rcases List.mem_cons.mp h2 with rfl | hn
          . exact IsPattern.var _
          . exact False.elim (List.not_mem_nil hn)))
  refine appEquiv_of_matched_rule (R := RBig) (f := emb.mapSym (.defn d))
    (emb.isCtor_map (.defn d))
    (pats := [.var v0B, Term.mkApps (.sym (emb.mapSym (.ctor .cCons))) [.var v1B, .var v2B]])
    (sArgs := [csT, s0]) (rhs := emb.mapTerm rhsCons) hmemCons
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | h2
      . exact IsPattern.var v0B
      . rcases List.mem_cons.mp h2 with rfl | hn
        . exact hconsPatB
        . exact False.elim (List.not_mem_nil hn))
    rfl hg
    (fun i hi v hv => match i, hi, hv with
      | 0, _, hv => by injection hv with e; subst e; exact hg0.symm
      | 1, _, hv => nomatch hv
      | _ + 2, hi, _ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))))
    (fun i hi hnv => match i, hi with
      | 0, _ => False.elim (hnv (Exists.intro v0B rfl))
      | 1, _ => by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        have hsub :
            (Term.mkApps (.sym (emb.mapSym (.ctor .cCons))) [.var v1B, .var v2B]).subst g =
            emb.mapTerm (encodeBitsBase (dType := dType) (b :: tl)) := by
          simp [Term.mkApps, Term.subst, hg1, hg2, encodeBitsBase, SigLift.mapTerm, bT, tlT]
        change EvalOnly RBig s0 ((Term.mkApps (.sym (emb.mapSym (.ctor .cCons))) [.var v1B, .var v2B]).subst g)
        rw [hsub]; exact hev
      | _ + 2, hi => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))))
    (fun pats' rhs' hm' => by
      cases huniq pats' rhs' hm' with
      | inl h => have hl := h.1; rw [emb.mapTerm_mkApps] at hl; rw [(Term.mkApps_sym_inj hl).2]; rfl
      | inr h => have hl := h.1; rw [emb.mapTerm_mkApps] at hl; rw [(Term.mkApps_sym_inj hl).2]; rfl)
    (fun pats' rhs' g' _ hm' _ hvar' hnv' => by
      cases huniq pats' rhs' hm' with
      | inl h =>
        have hl := h.1; rw [emb.mapTerm_mkApps] at hl
        have hp := (Term.mkApps_sym_inj hl).2; subst hp
        have hso := hnv' 1 (Nat.succ_lt_succ Nat.zero_lt_one)
          (fun hex => match hex with | Exists.intro _ e => nomatch e)
        have heq := (hev.2 _ hso.1).mp hso.2; cases heq
      | inr h =>
        have hl := h.1; rw [emb.mapTerm_mkApps] at hl
        have hp := (Term.mkApps_sym_inj hl).2; subst hp; rw [h.2]
        have hso := hnv' 1 (Nat.succ_lt_succ Nat.zero_lt_one)
          (fun hex => match hex with | Exists.intro _ e => nomatch e)
        have heq := (hev.2 _ hso.1).mp hso.2
        simp only [Term.mkApps, encodeBitsBase, SigLift.mapTerm] at heq
        injection heq with heq1 heq2; injection heq1 with _ heq1b
        refine Term.subst_congr (fun v hv => ?_)
        rw [emb.vars_mapTerm] at hv
        match List.mem_map.mp hv with
        | Exists.intro w (And.intro hw ew) =>
          rw [<- ew]
          rcases hvarsCons w hw with rfl | rfl | rfl
          . change g' v0B = g v0B; rw [hg0]; exact (hvar' 0 (Nat.zero_lt_succ 1) v0B rfl).symm
          . change g' v1B = g v1B; rw [hg1]; exact heq1b
          . change g' v2B = g v2B; rw [hg2]; exact heq2)


end PNP.KopS17
