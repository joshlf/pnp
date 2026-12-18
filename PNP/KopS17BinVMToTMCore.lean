/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17CountingModulesCore

/-!
# Six-Stack Binary Machine and Single-Tape `KopTM` Compiler

Self-contained core-Lean, choice-free formalization of polynomial absorption for `exp2Tower`,
binary-tree values `Val` with prefix-free bit encoding, a 6-stack binary machine (`BinVM`),
and a verified 6-track compiler `vmToKopTM` into single-tape `KopTM` with `O(T * (n + T))`
step simulation.

## Contents

1. **Exponential-Tower Polynomial Absorption (`exp2Tower_poly_absorb`, `inEKTime_of_poly_exp2Tower`):**
   - Absorbs arbitrary polynomial factors `C * (exp2Tower K (a * n) + n + 1) ^ p` into
     `c' * exp2Tower K (a' * n)` for all `1 <= K` and `1 <= n`.
2. **Binary Tree Values `Val` and Prefix-Free Bit Encoding (`Val.bits`, `encBool`, `encBitList`):**
   - Prefix-free preorder bit encoding with exact length `Val.size`.
3. **6-Stack Binary Stack Machine (`BinVM`, `vmRun`, `SliceAt`):**
   - Three-instruction stack machine (`push`, `popBranch`, `halt`) with exact stack-growth
     and slice-composition invariants.
4. **6-Track Single-Tape `KopTM` Compiler (`vmToKopTM`, `tm_init_phase`, `kopTM_sim_vmRun`):**
   - Compiles any `BinVM` program into a `KopTM` with `O(T * (n + T))` step simulation.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Exponential-Tower Polynomial Absorption -/

/-- For `1 <= K`, `exp2Tower K (a * n) + n + 1 <= 3 * exp2Tower K ((a + 1) * n)`. -/
theorem base_sum_le_mul_exp2Tower {K a n : Nat} (hK : 1 <= K) :
    exp2Tower K (a * n) + n + 1 <= 3 * exp2Tower K ((a + 1) * n) := by
  have h1 : exp2Tower K (a * n) <= exp2Tower K ((a + 1) * n) :=
    exp2Tower_mono K (Nat.mul_le_mul_right n (Nat.le_succ a))
  have h2 : n <= exp2Tower K ((a + 1) * n) :=
    Nat.le_trans (by
      have hm := Nat.mul_le_mul_right n (Nat.succ_le_succ (Nat.zero_le a))
      rw [Nat.one_mul] at hm; exact hm) (le_exp2Tower K ((a + 1) * n))
  have h3 : 1 <= exp2Tower K ((a + 1) * n) := by
    cases hKeq : K with
    | zero => rw [hKeq] at hK; exact False.elim (Nat.not_succ_le_zero 0 hK)
    | succ k' => exact exp2Tower_pos k' _
  have hsum : exp2Tower K (a * n) + n + 1 <=
      exp2Tower K ((a + 1) * n) + exp2Tower K ((a + 1) * n) + exp2Tower K ((a + 1) * n) :=
    Nat.add_le_add (Nat.add_le_add h1 h2) h3
  have h3m : forall x : Nat, x + x + x = 3 * x := fun x => by
    have h2x : 2 * x = x + x := Nat.two_mul x
    change x + x + x = (2 + 1) * x
    rw [Nat.add_mul, Nat.one_mul, h2x]
  rw [h3m] at hsum; exact hsum

/-- Polynomial absorption into `exp2Tower K`: for `1 <= K`, any `C * (exp2Tower K (a * n) + n + 1) ^ p`
is bounded by `c' * exp2Tower K (a' * n)` for all `1 <= n`. -/
theorem exp2Tower_poly_absorb (K a C p : Nat) (hK : 1 <= K) :
    Exists fun a' : Nat => Exists fun c' : Nat =>
      forall n : Nat, 1 <= n -> C * (exp2Tower K (a * n) + n + 1) ^ p <= c' * exp2Tower K (a' * n) := by
  cases hKeq : K with
  | zero => rw [hKeq] at hK; exact False.elim (Nat.not_succ_le_zero 0 hK)
  | succ k' =>
    refine Exists.intro ((p + 1) * (a + 1)) (Exists.intro (C * 3 ^ p) (fun n hn => ?_))
    have hbase := base_sum_le_mul_exp2Tower (K := k' + 1) (a := a) (n := n) (Nat.succ_le_succ (Nat.zero_le k'))
    have hpow := Nat.pow_le_pow_left hbase p
    rw [Nat.mul_pow] at hpow
    have hmul := Nat.mul_le_mul_left C hpow
    rw [<- Nat.mul_assoc] at hmul
    have hx : 1 <= (a + 1) * n := Nat.mul_pos (Nat.zero_lt_succ a) hn
    have hp1 : (exp2Tower (k' + 1) ((a + 1) * n)) ^ p <= (exp2Tower (k' + 1) ((a + 1) * n)) ^ (p + 1) :=
      Nat.pow_le_pow_right (exp2Tower_pos k' _) (Nat.le_succ p)
    have hp2 := exp2Tower_pow_le k' ((a + 1) * n) (p + 1) hx (Nat.zero_lt_succ p)
    rw [<- Nat.mul_assoc] at hp2
    exact Nat.le_trans hmul (Nat.mul_le_mul_left (C * 3 ^ p) (Nat.le_trans hp1 hp2))

/-- Lifting a polynomial-in-`exp2Tower K` `KopTM` time bound directly into `InEKTime K L`. -/
theorem inEKTime_of_poly_exp2Tower {K a C p : Nat} {L : List Bool -> Prop} {M : KopTM}
    (hK : 1 <= K)
    (hdec : forall x : List Bool, 1 <= x.length ->
      Exists fun t : Nat => Exists fun cfg : TMConfig M =>
        t <= C * (exp2Tower K (a * x.length) + x.length + 1) ^ p /\
        tmRun M t (initConfig M x) = some cfg /\
        (L x -> cfg.state = M.acceptState) /\
        (Not (L x) -> cfg.state = M.rejectState) /\
        (cfg.state = M.acceptState \/ cfg.state = M.rejectState)) :
    InEKTime K L := by
  match exp2Tower_poly_absorb K a C p hK with
  | Exists.intro a' (Exists.intro c' habs) =>
    refine And.intro hK (Exists.intro M (Exists.intro a' (Exists.intro c' (fun x hx => ?_))))
    match hdec x hx with
    | Exists.intro t (Exists.intro cfg (And.intro ht (And.intro hrun (And.intro hL (And.intro hNL hhalt))))) =>
      have hle : t <= c' * exp2Tower K (a' * x.length) := Nat.le_trans ht (habs x.length hx)
      have hsub : t + (c' * exp2Tower K (a' * x.length) - t) = c' * exp2Tower K (a' * x.length) :=
        Nat.add_sub_cancel' hle
      refine Exists.intro cfg (And.intro ?_ (And.intro hL hNL))
      dsimp only; rw [<- hsub]
      exact tmRun_stationary M hrun hhalt _

/-! ## Section 2: Binary Tree Values `Val` and Prefix-Free Bit Encoding -/

/-- Binary-tree values manipulated by the first-order recursive DSL `FExpr`. -/
inductive Val : Type where
  | nil : Val
  | pair (a b : Val) : Val
  deriving DecidableEq, Repr

/-- Number of nodes (and encoded bits) in a `Val`. -/
def Val.size : Val -> Nat
  | .nil => 1
  | .pair a b => a.size + b.size + 1

/-- Every `Val` has positive size. -/
theorem Val.size_pos : forall v : Val, 1 <= v.size
  | .nil => Nat.le_refl 1
  | .pair _ _ => Nat.succ_le_succ (Nat.zero_le _)

/-- Prefix-free preorder bit encoding of a `Val`: `nil -> [false]`, `pair a b -> true :: bits a ++ bits b`. -/
def Val.bits : Val -> List Bool
  | .nil => [false]
  | .pair a b => true :: (a.bits ++ b.bits)

/-- The bit-encoding length of `v` equals `v.size`. -/
theorem Val.bits_length : forall v : Val, v.bits.length = v.size
  | .nil => rfl
  | .pair a b => by
    simp only [Val.bits, Val.size, List.length_cons, List.length_append, Val.bits_length a, Val.bits_length b]

/-- Encodes a list of `Val`s as their concatenated prefix-free bitstrings (head on top). -/
def encValStack : List Val -> List Bool
  | [] => []
  | v :: vs => v.bits ++ encValStack vs

/-- Encodes a `Bool` into `Val` (`false -> nil`, `true -> pair nil nil`). -/
def encBool : Bool -> Val
  | false => .nil
  | true => .pair .nil .nil

/-- Size of `encBool b` is at most `3`. -/
theorem encBool_size_le : forall b : Bool, (encBool b).size <= 3
  | false => Nat.le_succ_of_le (Nat.le_succ 1)
  | true => Nat.le_refl 3

/-- Encodes a `List Bool` into `Val` as a cons-list of `encBool` values. -/
def encBitList : List Bool -> Val
  | [] => .nil
  | b :: bs => .pair (encBool b) (encBitList bs)

/-- Linear size bound on `encBitList x`: `(encBitList x).size <= 4 * x.length + 1`. -/
theorem encBitList_size_le : forall x : List Bool, (encBitList x).size <= 4 * x.length + 1
  | [] => Nat.le_refl 1
  | b :: bs => by
    simp only [encBitList, Val.size, List.length_cons]
    have h3 : (encBool b).size + (encBitList bs).size + 1 <= 3 + (4 * bs.length + 1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add (encBool_size_le b) (encBitList_size_le bs)) 1
    have h4 : 3 + (4 * bs.length + 1) + 1 = 4 * (bs.length + 1) + 1 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm 3 (4 * bs.length + 1),
        Nat.add_assoc (4 * bs.length) 1 3]
    rw [h4] at h3; exact h3

/-! ## Section 3: Six-Stack Binary Machine `BinVM` -/

/-- Named identifiers for the 6 bit-stacks of `BinVM`. -/
inductive StackId : Type where
  | val | env | ret | tmp | cnt | hold
  deriving DecidableEq, Repr

/-- Elementary instructions of the 6-stack binary machine `BinVM`. -/
inductive BinInstr : Type where
  | push (s : StackId) (b : Bool) (next : Nat) : BinInstr
  | popBranch (s : StackId) (onEmpty onFalse onTrue : Nat) : BinInstr
  | halt (accept : Bool) : BinInstr
  deriving DecidableEq, Repr

/-- Contents of the 6 bit-stacks (head of each list is top of stack). -/
structure VMStacks where
  -- Operand value stack.
  val : List Bool
  -- Environment binding stack.
  env : List Bool
  -- Return-site tag stack.
  ret : List Bool
  -- Temporary bit-reversal stack.
  tmp : List Bool
  -- Unary depth-counter stack.
  cnt : List Bool
  -- Temporary value-holding stack.
  hold : List Bool
  deriving DecidableEq

/-- Reads stack `s` from `VMStacks`. -/
def VMStacks.get (st : VMStacks) : StackId -> List Bool
  | .val => st.val | .env => st.env | .ret => st.ret
  | .tmp => st.tmp | .cnt => st.cnt | .hold => st.hold

/-- Updates stack `s` in `VMStacks`. -/
def VMStacks.set (st : VMStacks) (s : StackId) (bs : List Bool) : VMStacks :=
  match s with
  | .val => { st with val := bs } | .env => { st with env := bs } | .ret => { st with ret := bs }
  | .tmp => { st with tmp := bs } | .cnt => { st with cnt := bs } | .hold => { st with hold := bs }

/-- Reading back an updated stack at the same index returns the written list. -/
@[simp] theorem VMStacks.get_set_same (st : VMStacks) (s : StackId) (bs : List Bool) :
    (st.set s bs).get s = bs := by cases s <;> rfl

/-- Reading an updated stack at a different index returns the previous list. -/
theorem VMStacks.get_set_other (st : VMStacks) {s k : StackId} (hne : Not (k = s)) (bs : List Bool) :
    (st.set s bs).get k = st.get k := by
  cases s <;> cases k <;> first | rfl | exact False.elim (hne rfl)

/-- Extensionality for `VMStacks`. -/
theorem VMStacks.ext {s1 s2 : VMStacks} (h : forall k : StackId, s1.get k = s2.get k) : s1 = s2 := by
  cases s1; cases s2
  have hv := h .val; have he := h .env; have hr := h .ret
  have ht := h .tmp; have hc := h .cnt; have hh := h .hold
  dsimp only [VMStacks.get] at hv he hr ht hc hh
  rw [hv, he, hr, ht, hc, hh]

/-- Maximum length across all 6 stacks. -/
def VMStacks.maxLen (st : VMStacks) : Nat :=
  Nat.max st.val.length (Nat.max st.env.length (Nat.max st.ret.length
    (Nat.max st.tmp.length (Nat.max st.cnt.length st.hold.length))))

/-- Every individual stack length is bounded by `VMStacks.maxLen`. -/
theorem VMStacks.len_le_maxLen (st : VMStacks) : forall s : StackId, (st.get s).length <= st.maxLen
  | .val => Nat.le_max_left _ _
  | .env => Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  | .ret => Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .tmp => Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .cnt => Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  | .hold => Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))

/-- Upper bound for `VMStacks.maxLen` when every stack is bounded by `B`. -/
theorem VMStacks.maxLen_le {st : VMStacks} {B : Nat} (h : forall s : StackId, (st.get s).length <= B) :
    st.maxLen <= B :=
  Nat.max_le.mpr (And.intro (h .val) (Nat.max_le.mpr (And.intro (h .env) (Nat.max_le.mpr (And.intro (h .ret)
    (Nat.max_le.mpr (And.intro (h .tmp) (Nat.max_le.mpr (And.intro (h .cnt) (h .hold))))))))))

/-- Instantaneous configuration of `BinVM`. -/
structure VMConfig where
  -- Program counter.
  pc : Nat
  -- Current contents of the 6 bit-stacks.
  stacks : VMStacks
  -- Halting outcome (`none` while running, `some accept` once halted).
  halted : Option Bool

/-- One execution step of `BinVM` on instruction list `code`. -/
def vmStep (code : List BinInstr) (cfg : VMConfig) : VMConfig :=
  match cfg.halted with
  | some _ => cfg
  | none =>
    match code[cfg.pc]? with
    | none => { cfg with halted := some false }
    | some (.halt acc) => { cfg with halted := some acc }
    | some (.push s b next) =>
      { pc := next, stacks := cfg.stacks.set s (b :: cfg.stacks.get s), halted := none }
    | some (.popBranch s onEmpty onFalse onTrue) =>
      match cfg.stacks.get s with
      | [] => { pc := onEmpty, stacks := cfg.stacks, halted := none }
      | false :: rest => { pc := onFalse, stacks := cfg.stacks.set s rest, halted := none }
      | true :: rest => { pc := onTrue, stacks := cfg.stacks.set s rest, halted := none }

/-- Iterated `k`-step execution of `BinVM`. -/
def vmRun (code : List BinInstr) : Nat -> VMConfig -> VMConfig
  | 0, cfg => cfg
  | k + 1, cfg => vmRun code k (vmStep code cfg)

/-- Additivity of `vmRun`. -/
theorem vmRun_add (code : List BinInstr) :
    forall (k1 k2 : Nat) (cfg : VMConfig),
      vmRun code (k1 + k2) cfg = vmRun code k2 (vmRun code k1 cfg)
  | 0, _, _ => by rw [Nat.zero_add]; rfl
  | k1 + 1, k2, cfg => by
    rw [Nat.succ_add]; exact vmRun_add code k1 k2 (vmStep code cfg)

/-- One `vmStep` increases `maxLen` by at most `1`. -/
theorem vmStep_maxLen_le (code : List BinInstr) (cfg : VMConfig) :
    (vmStep code cfg).stacks.maxLen <= cfg.stacks.maxLen + 1 := by
  unfold vmStep
  cases cfg.halted with
  | some _ => exact Nat.le_succ _
  | none =>
    cases code[cfg.pc]? with
    | none => exact Nat.le_succ _
    | some instr =>
      cases instr with
      | halt _ => exact Nat.le_succ _
      | push s b next =>
        dsimp only
        refine VMStacks.maxLen_le (fun k => ?_)
        cases hd : decide (k = s) with
        | true =>
          have e := of_decide_eq_true hd; subst e
          rw [VMStacks.get_set_same, List.length_cons]
          exact Nat.succ_le_succ (cfg.stacks.len_le_maxLen k)
        | false =>
          rw [VMStacks.get_set_other _ (of_decide_eq_false hd)]
          exact Nat.le_trans (cfg.stacks.len_le_maxLen k) (Nat.le_succ _)
      | popBranch s _ _ _ =>
        dsimp only
        cases hst : cfg.stacks.get s with
        | nil => exact Nat.le_succ _
        | cons b rest =>
          cases b <;> (
            dsimp only
            refine VMStacks.maxLen_le (fun k => ?_)
            cases hd : decide (k = s) with
            | true =>
              have e := of_decide_eq_true hd; subst e
              rw [VMStacks.get_set_same]
              have hl := cfg.stacks.len_le_maxLen k; rw [hst, List.length_cons] at hl
              exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) hl) (Nat.le_succ _)
            | false =>
              rw [VMStacks.get_set_other _ (of_decide_eq_false hd)]
              exact Nat.le_trans (cfg.stacks.len_le_maxLen k) (Nat.le_succ _))

/-- Code-slice containment predicate for modular bytecode proofs. -/
def SliceAt (code : List BinInstr) (base : Nat) (blk : List BinInstr) : Prop :=
  forall (i : Nat) (hi : i < blk.length), code[base + i]? = some (blk[i]'hi)

/-- Reflexivity of `SliceAt`. -/
theorem SliceAt.refl (blk : List BinInstr) : SliceAt blk 0 blk := by
  intro i hi; rw [Nat.zero_add, List.getElem?_eq_getElem hi]

/-- Left-extension monotonicity of `SliceAt`. -/
theorem SliceAt.append_left {c1 c2 blk : List BinInstr} {base : Nat}
    (h : SliceAt c1 base blk) : SliceAt (c1 ++ c2) base blk := by
  intro i hi
  have h1 := h i hi
  have hlt : base + i < c1.length := by
    cases hd : decide (base + i < c1.length) with
    | true => exact of_decide_eq_true hd
    | false =>
      rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hd))] at h1; cases h1
  rw [List.getElem?_append_left hlt]; exact h1

/-- Right-extension monotonicity of `SliceAt`. -/
theorem SliceAt.append_right {c1 c2 blk : List BinInstr} {base : Nat}
    (h : SliceAt c2 base blk) : SliceAt (c1 ++ c2) (c1.length + base) blk := by
  intro i hi
  rw [Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right c1.length _), Nat.add_sub_cancel_left]
  exact h i hi

/-- Splits `SliceAt code base (b1 ++ b2)` with an explicit length equality `b1.length = n`. -/
theorem SliceAt.split {code b1 b2 : List BinInstr} {base n : Nat}
    (h : SliceAt code base (b1 ++ b2)) (hn : b1.length = n) :
    SliceAt code base b1 /\ SliceAt code (base + n) b2 := by
  subst hn
  refine And.intro (fun i hi => ?_) (fun i hi => ?_)
  . have h1 := h i (Nat.lt_of_lt_of_le hi (by rw [List.length_append]; exact Nat.le_add_right _ _))
    simp only [List.getElem_append_left hi] at h1; exact h1
  . have hi' : b1.length + i < (b1 ++ b2).length := by rw [List.length_append]; exact Nat.add_lt_add_left hi _
    have h1 := h (b1.length + i) hi'
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
    rw [Nat.add_assoc]; exact h1

/-- Extracts a single instruction lookup from `SliceAt`. -/
theorem SliceAt.get {code blk : List BinInstr} {base i : Nat} (h : SliceAt code base blk) (hi : i < blk.length) :
    code[base + i]? = some (blk[i]'hi) := h i hi

/-! ## Section 4: Six-Track Single-Tape `KopTM` Compiler for `BinVM` -/

/-- Encodes a single track cell (`Option Bool`) in base 3. -/
def optBoolToNat : Option Bool -> Nat
  | none => 0 | some false => 1 | some true => 2

/-- Decodes a base-3 track digit back to `Option Bool`. -/
def natToOptBool : Nat -> Option Bool
  | 0 => none | 1 => some false | _ => some true

/-- Roundtrip `natToOptBool (optBoolToNat x) = x`. -/
theorem natToOptBool_optBoolToNat : forall x : Option Bool, natToOptBool (optBoolToNat x) = x
  | none => rfl | some false => rfl | some true => rfl

/-- `optBoolToNat x < 3`. -/
theorem optBoolToNat_lt : forall x : Option Bool, optBoolToNat x < 3
  | none => Nat.zero_lt_succ 2
  | some false => Nat.succ_lt_succ (Nat.zero_lt_succ 1)
  | some true => Nat.succ_lt_succ (Nat.succ_lt_succ Nat.zero_lt_one)

/-- Packs a 6-track cell into `0 .. 728` (`3^6 - 1`). -/
def packTracks (t : StackId -> Option Bool) : Nat :=
  optBoolToNat (t .val) + 3 * (optBoolToNat (t .env) + 3 * (optBoolToNat (t .ret) +
    3 * (optBoolToNat (t .tmp) + 3 * (optBoolToNat (t .cnt) + 3 * optBoolToNat (t .hold)))))

/-- Unpacks a base-3 code `0 .. 728` into a 6-track cell. -/
def unpackTracks (c : Nat) : StackId -> Option Bool
  | .val => natToOptBool (c % 3) | .env => natToOptBool ((c / 3) % 3)
  | .ret => natToOptBool ((c / 9) % 3) | .tmp => natToOptBool ((c / 27) % 3)
  | .cnt => natToOptBool ((c / 81) % 3) | .hold => natToOptBool ((c / 243) % 3)

/-- `packTracks t < 729`. -/
theorem packTracks_lt (t : StackId -> Option Bool) : packTracks t < 729 := by
  have h0 := Nat.le_of_lt_succ (optBoolToNat_lt (t .val))
  have h1 := Nat.le_of_lt_succ (optBoolToNat_lt (t .env))
  have h2 := Nat.le_of_lt_succ (optBoolToNat_lt (t .ret))
  have h3 := Nat.le_of_lt_succ (optBoolToNat_lt (t .tmp))
  have h4 := Nat.le_of_lt_succ (optBoolToNat_lt (t .cnt))
  have h5 := Nat.le_of_lt_succ (optBoolToNat_lt (t .hold))
  have s5 : optBoolToNat (t .cnt) + 3 * optBoolToNat (t .hold) <= 8 := Nat.add_le_add h4 (Nat.mul_le_mul_left 3 h5)
  have s4 := Nat.add_le_add h3 (Nat.mul_le_mul_left 3 s5)
  have s3 := Nat.add_le_add h2 (Nat.mul_le_mul_left 3 s4)
  have s2 := Nat.add_le_add h1 (Nat.mul_le_mul_left 3 s3)
  exact Nat.lt_succ_of_le (Nat.add_le_add h0 (Nat.mul_le_mul_left 3 s2))

private theorem mod_div_three {a b : Nat} (ha : a < 3) : (a + 3 * b) % 3 = a /\ (a + 3 * b) / 3 = b :=
  And.intro (by rw [Nat.add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ha])
    (by rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_succ 2), Nat.div_eq_of_lt ha, Nat.zero_add])

/-- Roundtrip `unpackTracks (packTracks t) k = t k`. -/
theorem unpackTracks_packTracks (t : StackId -> Option Bool) (k : StackId) :
    unpackTracks (packTracks t) k = t k := by
  have h0 := mod_div_three (optBoolToNat_lt (t .val)) (b := optBoolToNat (t .env) + 3 * (optBoolToNat (t .ret) +
    3 * (optBoolToNat (t .tmp) + 3 * (optBoolToNat (t .cnt) + 3 * optBoolToNat (t .hold)))))
  have h1 := mod_div_three (optBoolToNat_lt (t .env)) (b := optBoolToNat (t .ret) +
    3 * (optBoolToNat (t .tmp) + 3 * (optBoolToNat (t .cnt) + 3 * optBoolToNat (t .hold))))
  have h2 := mod_div_three (optBoolToNat_lt (t .ret)) (b := optBoolToNat (t .tmp) +
    3 * (optBoolToNat (t .cnt) + 3 * optBoolToNat (t .hold)))
  have h3 := mod_div_three (optBoolToNat_lt (t .tmp)) (b := optBoolToNat (t .cnt) + 3 * optBoolToNat (t .hold))
  have h4 := mod_div_three (optBoolToNat_lt (t .cnt)) (b := optBoolToNat (t .hold))
  have h5 : optBoolToNat (t .hold) % 3 = optBoolToNat (t .hold) := Nat.mod_eq_of_lt (optBoolToNat_lt (t .hold))
  have d9 : forall x, x / 9 = (x / 3) / 3 := fun x => (Nat.div_div_eq_div_mul x 3 3).symm
  have d27 : forall x, x / 27 = (x / 9) / 3 := fun x => (Nat.div_div_eq_div_mul x 9 3).symm
  have d81 : forall x, x / 81 = (x / 27) / 3 := fun x => (Nat.div_div_eq_div_mul x 27 3).symm
  have d243 : forall x, x / 243 = (x / 81) / 3 := fun x => (Nat.div_div_eq_div_mul x 81 3).symm
  cases k with
  | val => unfold unpackTracks packTracks; rw [h0.1]; exact natToOptBool_optBoolToNat _
  | env => unfold unpackTracks packTracks; rw [h0.2, h1.1]; exact natToOptBool_optBoolToNat _
  | ret => unfold unpackTracks packTracks; rw [d9, h0.2, h1.2, h2.1]; exact natToOptBool_optBoolToNat _
  | tmp => unfold unpackTracks packTracks; rw [d27, d9, h0.2, h1.2, h2.2, h3.1]; exact natToOptBool_optBoolToNat _
  | cnt =>
    unfold unpackTracks packTracks
    rw [d81, d27, d9, h0.2, h1.2, h2.2, h3.2, h4.1]; exact natToOptBool_optBoolToNat _
  | hold =>
    unfold unpackTracks packTracks
    rw [d243, d81, d27, d9, h0.2, h1.2, h2.2, h3.2, h4.2, h5]; exact natToOptBool_optBoolToNat _

/-- `packTracks t = 0` iff every track is `none`. -/
theorem packTracks_eq_zero_iff (t : StackId -> Option Bool) :
    packTracks t = 0 <-> (forall k : StackId, t k = none) := by
  constructor
  . intro h0 k; have hu := unpackTracks_packTracks t k; rw [h0] at hu; cases k <;> exact hu.symm
  . intro hall; unfold packTracks; rw [hall .val, hall .env, hall .ret, hall .tmp, hall .cnt, hall .hold]; rfl

/-- Total tape alphabet size for the 6-track `KopTM`. -/
def vmNumSyms : Nat := 731

/-- Encodes a 6-track cell as a `KopTM` tape symbol in `Fin 731` (mapping all-`none` to `0 = blankSym`). -/
def encodeCell (t : StackId -> Option Bool) : Fin vmNumSyms :=
  let c := packTracks t
  if c = 0 then Fin.mk 0 (Nat.zero_lt_succ 730)
  else Fin.mk (c + 2) (Nat.add_lt_add_right (packTracks_lt t) 2)

/-- Decodes a `Fin 731` tape symbol into a 6-track cell (`0` decodes to all-`none`). -/
def decodeCell (sym : Fin vmNumSyms) : StackId -> Option Bool :=
  if sym.val < 3 then fun _ => none else unpackTracks (sym.val - 2)

/-- Roundtrip `decodeCell (encodeCell t) = t`. -/
theorem decodeCell_encodeCell (t : StackId -> Option Bool) : decodeCell (encodeCell t) = t := by
  unfold encodeCell decodeCell
  cases h : decide (packTracks t = 0) with
  | true =>
    have h0 := of_decide_eq_true h
    rw [ite_of_true h0]; dsimp only
    funext k; exact ((packTracks_eq_zero_iff t).mp h0 k).symm
  | false =>
    have hne := of_decide_eq_false h
    rw [ite_of_false hne]; dsimp only
    have hge3 : Not (packTracks t + 2 < 3) := fun hlt => hne (Nat.lt_one_iff.mp (Nat.lt_of_add_lt_add_right hlt))
    rw [ite_of_false hge3, Nat.add_sub_cancel]
    funext k; exact unpackTracks_packTracks t k

/-- `encodeCell t` equals blank (`0`) iff all 6 tracks are `none`. -/
theorem encodeCell_eq_zero_iff (t : StackId -> Option Bool) :
    (encodeCell t).val = 0 <-> (forall k : StackId, t k = none) := by
  unfold encodeCell
  cases h : decide (packTracks t = 0) with
  | true =>
    have h0 := of_decide_eq_true h; rw [ite_of_true h0]
    exact Iff.intro (fun _ => (packTracks_eq_zero_iff t).mp h0) (fun _ => rfl)
  | false =>
    have hne := of_decide_eq_false h; rw [ite_of_false hne]
    exact Iff.intro (fun hc => nomatch hc) (fun hall => False.elim (hne ((packTracks_eq_zero_iff t).mpr hall)))

/-- Updates track `s` of a 6-track cell to `v`. -/
def setTrack (t : StackId -> Option Bool) (s : StackId) (v : Option Bool) : StackId -> Option Bool :=
  fun k => if k = s then v else t k

/-- Track value of stack `bs` at 0-based tape offset `i`. -/
def stackTrackAt (bs : List Bool) (i : Nat) : Option Bool := bs.reverse[i]?

/-- `stackTrackAt (b :: bs)` adds `some b` at offset `bs.length` and preserves all other offsets. -/
theorem stackTrackAt_cons (b : Bool) (bs : List Bool) (i : Nat) :
    stackTrackAt (b :: bs) i = if i = bs.length then some b else stackTrackAt bs i := by
  unfold stackTrackAt; rw [List.reverse_cons]
  cases hd : decide (i = bs.length) with
  | true =>
    have e := of_decide_eq_true hd; subst e
    rw [ite_of_true rfl, List.getElem?_append_right (by rw [List.length_reverse]; exact Nat.le_refl _),
      List.length_reverse, Nat.sub_self]; rfl
  | false =>
    have hne := of_decide_eq_false hd; rw [ite_of_false hne]
    cases hlt : decide (i < bs.length) with
    | true => rw [List.getElem?_append_left (by rw [List.length_reverse]; exact of_decide_eq_true hlt)]
    | false =>
      have hge := Nat.le_of_not_lt (of_decide_eq_false hlt)
      have hgt : bs.length < i := Nat.lt_of_le_of_ne hge (fun e => hne e.symm)
      rw [List.getElem?_eq_none (by rw [List.length_append, List.length_reverse, List.length_singleton]; exact hgt),
        List.getElem?_eq_none (by rw [List.length_reverse]; exact hge)]

/-- `stackTrackAt bs i = none` iff `bs.length <= i`. -/
theorem stackTrackAt_eq_none_iff (bs : List Bool) (i : Nat) :
    stackTrackAt bs i = none <-> bs.length <= i := by
  unfold stackTrackAt; rw [List.getElem?_eq_none_iff, List.length_reverse]

/-- Number of TM control states for `vmToKopTM code`: `4 + 4 * (code.length + 1)`. -/
def vmNumStates (code : List BinInstr) : Nat := 4 + 4 * (code.length + 1)

private theorem vmState_lt (code : List BinInstr) {pc sub : Nat} (hpc : pc <= code.length) (hsub : sub < 4) :
    4 + 4 * pc + sub < vmNumStates code := by
  unfold vmNumStates
  have h1 : 4 * pc + sub < 4 * (pc + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_left hsub (4 * pc)
  rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hpc))) 4

/-- Normalizes out-of-bounds PCs to `code.length`. -/
def clampPC (code : List BinInstr) (pc : Nat) : Nat := if pc < code.length then pc else code.length

/-- `clampPC code pc <= code.length`. -/
theorem clampPC_le (code : List BinInstr) (pc : Nat) : clampPC code pc <= code.length := by
  unfold clampPC
  cases hd : decide (pc < code.length) with
  | true => rw [ite_of_true (of_decide_eq_true hd)]; exact Nat.le_of_lt (of_decide_eq_true hd)
  | false => rw [ite_of_false (of_decide_eq_false hd)]; exact Nat.le_refl _

/-- TM control state for `BinVM` instruction dispatch at `pc` (head at cell `1`). -/
def vmPCState (code : List BinInstr) (pc : Nat) : Fin (vmNumStates code) :=
  Fin.mk (4 + 4 * clampPC code pc + 0) (vmState_lt code (clampPC_le code pc) (Nat.zero_lt_succ 3))

/-- TM state scanning right during `popBranch`. -/
def vmPopScanState (code : List BinInstr) (pc : Nat) : Fin (vmNumStates code) :=
  Fin.mk (4 + 4 * clampPC code pc + 1) (vmState_lt code (clampPC_le code pc) (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))

/-- TM state clearing the top bit during `popBranch`. -/
def vmPopDoState (code : List BinInstr) (pc : Nat) : Fin (vmNumStates code) :=
  Fin.mk (4 + 4 * clampPC code pc + 2)
    (vmState_lt code (clampPC_le code pc) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))

/-- TM state rewinding left to cell `0` and bouncing right to `vmPCState code next`. -/
def vmRewindState (code : List BinInstr) (next : Nat) : Fin (vmNumStates code) :=
  Fin.mk (4 + 4 * clampPC code next + 3)
    (vmState_lt code (clampPC_le code next) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ Nat.zero_lt_one))))

/-- Initial right-scan state converting raw input symbols onto track `.env`. -/
def vmInitScanState (code : List BinInstr) : Fin (vmNumStates code) :=
  Fin.mk 3 (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ Nat.zero_lt_one)))
    (Nat.le_add_right 4 _))

/-- Transition function of the 6-track single-tape `KopTM` compiling `code`. -/
def vmTMDelta (code : List BinInstr) (st : Fin (vmNumStates code)) (sym : Fin vmNumSyms) :
    Prod (Fin vmNumSyms) (Prod TMDirection (Fin (vmNumStates code))) :=
  let stAcc : Fin (vmNumStates code) :=
    Fin.mk 1 (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) (Nat.le_add_right 4 _))
  let stRej : Fin (vmNumStates code) :=
    Fin.mk 2 (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) (Nat.le_add_right 4 _))
  if st.val = 0 then (sym, (.R, vmInitScanState code))
  else if st.val = 1 then (sym, (.R, stAcc))
  else if st.val = 2 then (sym, (.R, stRej))
  else if st.val = 3 then
    if sym.val = 1 then (encodeCell (setTrack (fun _ => none) .env (some false)), (.R, vmInitScanState code))
    else if sym.val = 2 then (encodeCell (setTrack (fun _ => none) .env (some true)), (.R, vmInitScanState code))
    else (sym, (.L, vmRewindState code 0))
  else
    let pc := (st.val - 4) / 4
    let sub := (st.val - 4) % 4
    let tr := decodeCell sym
    if sub = 3 then
      if sym.val = 0 then (sym, (.R, vmPCState code pc)) else (sym, (.L, st))
    else
      match code[pc]? with
      | none => (sym, (.R, stRej))
      | some (.halt acc) => (sym, (.R, if acc then stAcc else stRej))
      | some (.push s b next) =>
        match tr s with
        | some _ => (sym, (.R, st))
        | none => (encodeCell (setTrack tr s (some b)), (.L, vmRewindState code next))
      | some (.popBranch s onEmpty onFalse onTrue) =>
        if sub = 0 then
          match tr s with
          | none => (sym, (.L, vmRewindState code onEmpty))
          | some _ => (sym, (.R, vmPopScanState code pc))
        else if sub = 1 then
          match tr s with
          | some _ => (sym, (.R, st))
          | none => (sym, (.L, vmPopDoState code pc))
        else
          let cleared := encodeCell (setTrack tr s none)
          match tr s with
          | some false => (cleared, (.L, vmRewindState code onFalse))
          | some true => (cleared, (.L, vmRewindState code onTrue))
          | none => (sym, (.R, stRej))

/-- Compiles a `BinVM` bytecode program into a single-tape `KopTM`. -/
def vmToKopTM (code : List BinInstr) : KopTM where
  numSyms := vmNumSyms
  three_le_numSyms := Nat.le_add_right 3 728
  numStates := vmNumStates code
  three_le_numStates := Nat.le_trans (Nat.le_succ 3) (Nat.le_add_right 4 _)
  delta := vmTMDelta code

/-- Exact tape image of `VMStacks` on `vmToKopTM code`. -/
def vmTape (st : VMStacks) : Nat -> Fin vmNumSyms
  | 0 => Fin.mk 0 (Nat.zero_lt_succ 730)
  | i + 1 => encodeCell (fun k => stackTrackAt (st.get k) i)

/-- One-step reduction of `tmRun M 1`. -/
theorem tmRun_one (M : KopTM) (cfg : TMConfig M) : tmRun M 1 cfg = tmStep M cfg := rfl

/-- Composition law for `tmRun`. -/
theorem tmRun_add (M : KopTM) :
    forall (t1 t2 : Nat) {cfg cfg1 : TMConfig M},
      tmRun M t1 cfg = some cfg1 -> tmRun M (t1 + t2) cfg = tmRun M t2 cfg1
  | _, 0, _, _, h => by rw [Nat.add_zero]; exact h
  | t1, t2 + 1, cfg, cfg1, h => by rw [<- Nat.add_assoc]; unfold tmRun; rw [tmRun_add M t1 t2 h]

private theorem tapeWrite_self (tp : Nat -> Fin vmNumSyms) (h : Nat) :
    (fun i => if i = h then tp h else tp i) = tp := by
  funext i
  cases hd : decide (i = h) with
  | true => rw [of_decide_eq_true hd, ite_of_true rfl]
  | false => rw [ite_of_false (of_decide_eq_false hd)]

private theorem tmStep_of_ge3 (code : List BinInstr) (cfg : TMConfig (vmToKopTM code)) (hge : 3 <= cfg.state.val) :
    tmStep (vmToKopTM code) cfg =
      let tr := vmTMDelta code cfg.state (cfg.tape cfg.head)
      let tape' : Nat -> Fin vmNumSyms := fun i => if i = cfg.head then tr.1 else cfg.tape i
      match tr.2.1 with
      | .R => some { tape := tape', head := cfg.head + 1, state := tr.2.2 }
      | .L => match cfg.head with | 0 => none | p + 1 => some { tape := tape', head := p, state := tr.2.2 } := by
  unfold tmStep
  have hne : Not (cfg.state = (vmToKopTM code).acceptState \/ cfg.state = (vmToKopTM code).rejectState) := by
    intro h; cases h with
    | inl ha =>
      have hv := congrArg Fin.val ha; rw [hv] at hge
      change 3 <= 1 at hge; exact Nat.not_le_of_gt (by decide) hge
    | inr hr =>
      have hv := congrArg Fin.val hr; rw [hv] at hge
      change 3 <= 2 at hge; exact Nat.not_le_of_gt (by decide) hge
  rw [ite_of_false hne]; rfl

private theorem vmState_div_mod (p r : Nat) (hr : r < 4) :
    (4 + 4 * p + r - 4) / 4 = p /\ (4 + 4 * p + r - 4) % 4 = r := by
  have heq : 4 + 4 * p + r - 4 = r + 4 * p := by rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm]
  rw [heq]
  exact And.intro (by rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_succ 3), Nat.div_eq_of_lt hr, Nat.zero_add])
    (by rw [Nat.add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr])

private theorem vmTMDelta_ge4 (code : List BinInstr) {p r : Nat} (hp : p <= code.length) (hr : r < 4)
    (sym : Fin vmNumSyms) :
    let st : Fin (vmNumStates code) := Fin.mk (4 + 4 * p + r) (vmState_lt code hp hr)
    let tr := decodeCell sym
    vmTMDelta code st sym =
      if r = 3 then (if sym.val = 0 then (sym, (.R, vmPCState code p)) else (sym, (.L, st)))
      else match code[p]? with
        | none => (sym, (.R, (vmToKopTM code).rejectState))
        | some (.halt acc) => (sym, (.R, if acc then (vmToKopTM code).acceptState else (vmToKopTM code).rejectState))
        | some (.push s b next) =>
          match tr s with
          | some _ => (sym, (.R, st))
          | none => (encodeCell (setTrack tr s (some b)), (.L, vmRewindState code next))
        | some (.popBranch s onEmpty onFalse onTrue) =>
          if r = 0 then
            match tr s with
            | none => (sym, (.L, vmRewindState code onEmpty))
            | some _ => (sym, (.R, vmPopScanState code p))
          else if r = 1 then
            match tr s with
            | some _ => (sym, (.R, st))
            | none => (sym, (.L, vmPopDoState code p))
          else
            let cleared := encodeCell (setTrack tr s none)
            match tr s with
            | some false => (cleared, (.L, vmRewindState code onFalse))
            | some true => (cleared, (.L, vmRewindState code onTrue))
            | none => (sym, (.R, (vmToKopTM code).rejectState)) := by
  intro st tr
  have h4 : 4 <= st.val := Nat.le_trans (Nat.le_add_right 4 _) (Nat.le_add_right _ _)
  have hne0 : Not (st.val = 0) := fun hc => by rw [hc] at h4; exact Nat.not_le_of_gt (by decide) h4
  have hne1 : Not (st.val = 1) := fun hc => by rw [hc] at h4; exact Nat.not_le_of_gt (by decide) h4
  have hne2 : Not (st.val = 2) := fun hc => by rw [hc] at h4; exact Nat.not_le_of_gt (by decide) h4
  have hne3 : Not (st.val = 3) := fun hc => by rw [hc] at h4; exact Nat.not_le_of_gt (by decide) h4
  have hdm := vmState_div_mod p r hr
  unfold vmTMDelta
  rw [ite_of_false hne0, ite_of_false hne1, ite_of_false hne2, ite_of_false hne3]
  change (if (4 + 4 * p + r - 4) % 4 = 3 then _ else _) = _
  rw [hdm.1, hdm.2]; rfl

private theorem clampPC_idem (code : List BinInstr) (pc : Nat) : clampPC code (clampPC code pc) = clampPC code pc := by
  unfold clampPC
  cases hd : decide (pc < code.length) with
  | true => rw [ite_of_true (of_decide_eq_true hd), ite_of_true (of_decide_eq_true hd)]
  | false => rw [ite_of_false (of_decide_eq_false hd), ite_of_false (Nat.lt_irrefl _)]

private theorem tm_rewind_spec (code : List BinInstr) (target : Nat) (tp : Nat -> Fin vmNumSyms)
    (htp0 : (tp 0).val = 0) :
    forall (h : Nat), (forall j, 1 <= j -> j <= h -> Not ((tp j).val = 0)) ->
      tmRun (vmToKopTM code) (h + 1) { tape := tp, head := h, state := vmRewindState code target } =
        some { tape := tp, head := 1, state := vmPCState code target }
  | 0, _ => by
    have hge : 3 <= (vmRewindState code target).val :=
      Nat.le_trans (Nat.le_succ 3) (Nat.le_trans (Nat.le_add_right 4 _) (Nat.le_add_right _ _))
    rw [tmRun_one, tmStep_of_ge3 code _ hge]
    have hdel := vmTMDelta_ge4 code (p := clampPC code target) (r := 3) (clampPC_le code target) (by decide) (tp 0)
    dsimp only at hdel; rw [ite_of_true rfl, ite_of_true htp0] at hdel
    have hpc : vmPCState code (clampPC code target) = vmPCState code target :=
      Fin.ext (by unfold vmPCState; dsimp only; rw [clampPC_idem])
    rw [hpc] at hdel
    have hst : vmRewindState code target = Fin.mk (4 + 4 * clampPC code target + 3)
        (vmState_lt code (clampPC_le code target) (by decide)) := rfl
    dsimp only; rw [hst, hdel]; dsimp only; rw [tapeWrite_self]
  | k + 1, hnz => by
    have hstep1 : tmRun (vmToKopTM code) 1 { tape := tp, head := k + 1, state := vmRewindState code target } =
        some { tape := tp, head := k, state := vmRewindState code target } := by
      have hge : 3 <= (vmRewindState code target).val :=
        Nat.le_trans (Nat.le_succ 3) (Nat.le_trans (Nat.le_add_right 4 _) (Nat.le_add_right _ _))
      rw [tmRun_one, tmStep_of_ge3 code _ hge]
      have hdel :=
        vmTMDelta_ge4 code (p := clampPC code target) (r := 3) (clampPC_le code target) (by decide) (tp (k + 1))
      dsimp only at hdel; rw [ite_of_true rfl, ite_of_false (hnz (k + 1) (Nat.zero_lt_succ k) (Nat.le_refl _))] at hdel
      have hst : vmRewindState code target = Fin.mk (4 + 4 * clampPC code target + 3)
          (vmState_lt code (clampPC_le code target) (by decide)) := rfl
      dsimp only; rw [hst, hdel]; dsimp only; rw [tapeWrite_self]
    have hsum : 1 + (k + 1) = k + 1 + 1 := Nat.add_comm 1 (k + 1)
    rw [<- hsum, tmRun_add _ 1 (k + 1) hstep1]
    exact tm_rewind_spec code target tp htp0 k (fun j hj1 hjk => hnz j hj1 (Nat.le_trans hjk (Nat.le_succ k)))

/-- Initial input-conversion phase: in `2 * x.length + 3` steps reaches `head = 1`, `vmPCState code 0`,
with `.env = x.reverse` and all other stacks empty. -/
theorem tm_init_phase (code : List BinInstr) (x : List Bool) :
    let initSt : VMStacks := { val := [], env := x.reverse, ret := [], tmp := [], cnt := [], hold := [] }
    tmRun (vmToKopTM code) (2 * x.length + 3) (initConfig (vmToKopTM code) x) =
      some { tape := vmTape initSt, head := 1, state := vmPCState code 0 } := by
  intro initSt
  let M := vmToKopTM code
  let prefixTape : Nat -> Nat -> Fin M.numSyms := fun m i =>
    if i = 0 then M.blankSym
    else if i <= m then
      match x[i - 1]? with
      | some b => encodeCell (setTrack (fun _ => none) .env (some b))
      | none => M.blankSym
    else initTape M x i
  have hstep0 : tmRun M 1 (initConfig M x) =
      some { tape := prefixTape 0, head := 1, state := vmInitScanState code } := by
    rw [tmRun_one]; unfold tmStep initConfig
    have hne : Not (M.startState = M.acceptState \/ M.startState = M.rejectState) := by
      intro h; cases h with
      | inl ha => cases congrArg Fin.val ha
      | inr hr => cases congrArg Fin.val hr
    rw [ite_of_false hne]
    have hdel : M.delta M.startState (initTape M x 0) = (initTape M x 0, (.R, vmInitScanState code)) := rfl
    dsimp only; rw [hdel]; dsimp only
    congr 1; congr 1; funext i
    cases i with
    | zero => rfl
    | succ j =>
      dsimp only [prefixTape]
      rw [ite_of_false (Nat.succ_ne_zero j), ite_of_false (Nat.succ_ne_zero j),
        ite_of_false (show Not (j + 1 <= 0) from Nat.not_succ_le_zero j)]
  have hscan : forall m, m <= x.length ->
      tmRun M m { tape := prefixTape 0, head := 1, state := vmInitScanState code } =
        some { tape := prefixTape m, head := m + 1, state := vmInitScanState code } := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ k ih =>
      intro hkl
      rw [tmRun_add M k 1 (ih (Nat.le_of_lt hkl)), tmRun_one, tmStep_of_ge3 code _ (Nat.le_refl 3)]
      have hcur : prefixTape k (k + 1) = M.bitSym (x[k]'hkl) := by
        dsimp only [prefixTape]
        rw [ite_of_false (Nat.succ_ne_zero k), ite_of_false (show Not (k + 1 <= k) from Nat.not_succ_le_self k)]
        unfold initTape; dsimp only; rw [List.getElem?_eq_getElem hkl]
      have hdel : vmTMDelta code (vmInitScanState code) (prefixTape k (k + 1)) =
          (encodeCell (setTrack (fun _ => none) .env (some (x[k]'hkl))), (.R, vmInitScanState code)) := by
        rw [hcur]; cases x[k]'hkl <;> rfl
      dsimp only; rw [hdel]; dsimp only
      have htpNext : (fun i => if i = k + 1 then
            encodeCell (setTrack (fun _ => none) .env (some (x[k]'hkl))) else prefixTape k i) =
          prefixTape (k + 1) := by
        funext i
        cases hd : decide (i = k + 1) with
        | true =>
          have ei := of_decide_eq_true hd; subst ei
          dsimp only [prefixTape, M, vmToKopTM]
          rw [ite_of_true rfl, ite_of_false (Nat.succ_ne_zero k), ite_of_true (Nat.le_refl (k + 1)),
            Nat.succ_sub_one, List.getElem?_eq_getElem hkl]
        | false =>
          have hne := of_decide_eq_false hd
          dsimp only [prefixTape, M, vmToKopTM]
          rw [ite_of_false hne]
          cases hi0 : decide (i = 0) with
          | true =>
            have e0 := of_decide_eq_true hi0
            rw [ite_of_true e0, ite_of_true e0]
          | false =>
            have hne0 := of_decide_eq_false hi0
            rw [ite_of_false hne0, ite_of_false hne0]
            cases hik : decide (i <= k) with
            | true =>
              have hle := of_decide_eq_true hik
              rw [ite_of_true hle, ite_of_true (Nat.le_trans hle (Nat.le_succ k))]
            | false =>
              have hgt := Nat.lt_of_not_le (of_decide_eq_false hik)
              rw [ite_of_false (of_decide_eq_false hik), ite_of_false (fun hle => hne (Nat.le_antisymm hle hgt))]
      rw [htpNext]
  have htpEq : prefixTape x.length = vmTape initSt := by
    funext i; cases i with
    | zero => rfl
    | succ j =>
      dsimp only [prefixTape, vmTape]; rw [ite_of_false (Nat.succ_ne_zero j)]
      cases hj : decide (j < x.length) with
      | true =>
        have hlt := of_decide_eq_true hj
        rw [ite_of_true (show j + 1 <= x.length from hlt), Nat.succ_sub_one, List.getElem?_eq_getElem hlt]
        dsimp only; congr 1; funext k; cases k <;> try rfl
        unfold setTrack initSt VMStacks.get stackTrackAt
        rw [ite_of_true rfl, List.reverse_reverse, List.getElem?_eq_getElem hlt]
      | false =>
        have hge := Nat.le_of_not_lt (of_decide_eq_false hj)
        rw [ite_of_false (show Not (j + 1 <= x.length) from Nat.not_le_of_gt (Nat.lt_succ_of_le hge))]
        unfold initTape; dsimp only; rw [List.getElem?_eq_none hge]
        refine Fin.ext ((encodeCell_eq_zero_iff _).mpr (fun k => ?_)).symm
        cases k <;> try rfl
        unfold initSt VMStacks.get stackTrackAt; rw [List.reverse_reverse, List.getElem?_eq_none hge]
  have hturn : tmRun M 1 { tape := vmTape initSt, head := x.length + 1, state := vmInitScanState code } =
      some { tape := vmTape initSt, head := x.length, state := vmRewindState code 0 } := by
    rw [tmRun_one, tmStep_of_ge3 code _ (Nat.le_refl 3)]
    have hblank : (vmTape initSt (x.length + 1)).val = 0 := by
      unfold vmTape; refine (encodeCell_eq_zero_iff _).mpr (fun k => ?_)
      cases k <;> try rfl
      unfold initSt VMStacks.get stackTrackAt; rw [List.reverse_reverse, List.getElem?_eq_none (Nat.le_refl _)]
    have hdel : vmTMDelta code (vmInitScanState code) (vmTape initSt (x.length + 1)) =
        (vmTape initSt (x.length + 1), (.L, vmRewindState code 0)) := by
      simp only [vmTMDelta, vmInitScanState, hblank, ite_true]
      rfl
    dsimp only; rw [hdel]; dsimp only; rw [tapeWrite_self]
  have hrew : tmRun M (x.length + 1) { tape := vmTape initSt, head := x.length, state := vmRewindState code 0 } =
      some { tape := vmTape initSt, head := 1, state := vmPCState code 0 } := by
    refine tm_rewind_spec code 0 (vmTape initSt) rfl x.length (fun j hj1 hjl => ?_)
    cases j with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hj1)
    | succ j' =>
      intro h0
      have hall := (encodeCell_eq_zero_iff _).mp h0 .env
      unfold initSt VMStacks.get stackTrackAt at hall
      rw [List.reverse_reverse, List.getElem?_eq_getElem (Nat.lt_of_succ_le hjl)] at hall; cases hall
  have h123 : tmRun M (1 + x.length + 1) (initConfig M x) =
      some { tape := vmTape initSt, head := x.length, state := vmRewindState code 0 } := by
    rw [tmRun_add M (1 + x.length) 1 (by rw [tmRun_add M 1 x.length hstep0, hscan x.length (Nat.le_refl _), htpEq])]
    exact hturn
  have htot : 1 + x.length + 1 + (x.length + 1) = 2 * x.length + 3 := by
    have h2 : 2 * x.length = x.length + x.length := Nat.two_mul x.length
    rw [h2, Nat.add_comm 1 x.length, Nat.add_assoc x.length 1 1, Nat.add_assoc x.length 2 (x.length + 1),
      Nat.add_comm 2 (x.length + 1), <- Nat.add_assoc x.length (x.length + 1) 2,
      <- Nat.add_assoc x.length x.length 1, Nat.add_assoc (x.length + x.length) 1 2]
  rw [<- htot, tmRun_add M (1 + x.length + 1) (x.length + 1) h123]; exact hrew

private theorem vmTape_push_eq (st : VMStacks) (s : StackId) (b : Bool) :
    (fun i => if i = (st.get s).length + 1 then
      encodeCell (setTrack (fun k => stackTrackAt (st.get k) (st.get s).length) s (some b)) else vmTape st i) =
    vmTape (st.set s (b :: st.get s)) := by
  funext i; cases i with
  | zero => rw [ite_of_false (fun h => nomatch h)]; rfl
  | succ j =>
    cases hd : decide (j = (st.get s).length) with
    | true =>
      have e := of_decide_eq_true hd; subst e; rw [ite_of_true rfl]
      change encodeCell _ = encodeCell _; congr 1; funext k; unfold setTrack
      cases hk : decide (k = s) with
      | true =>
        have ek := of_decide_eq_true hk; subst ek
        rw [ite_of_true rfl, VMStacks.get_set_same, stackTrackAt_cons, ite_of_true rfl]
      | false => rw [ite_of_false (of_decide_eq_false hk), VMStacks.get_set_other _ (of_decide_eq_false hk)]
    | false =>
      have hne := of_decide_eq_false hd
      rw [ite_of_false (fun h => hne (Nat.succ.inj h))]
      change encodeCell _ = encodeCell _; congr 1; funext k
      cases hk : decide (k = s) with
      | true =>
        have ek := of_decide_eq_true hk; subst ek
        rw [VMStacks.get_set_same, stackTrackAt_cons, ite_of_false hne]
      | false => rw [VMStacks.get_set_other _ (of_decide_eq_false hk)]

private theorem vmTape_pop_eq (st : VMStacks) (s : StackId) (b : Bool) (rest : List Bool) (hs : st.get s = b :: rest) :
    (fun i => if i = rest.length + 1 then
      encodeCell (setTrack (fun k => stackTrackAt (st.get k) rest.length) s none) else vmTape st i) =
    vmTape (st.set s rest) := by
  funext i; cases i with
  | zero => rw [ite_of_false (fun h => nomatch h)]; rfl
  | succ j =>
    cases hd : decide (j = rest.length) with
    | true =>
      have e := of_decide_eq_true hd; subst e; rw [ite_of_true rfl]
      change encodeCell _ = encodeCell _; congr 1; funext k; unfold setTrack
      cases hk : decide (k = s) with
      | true =>
        have ek := of_decide_eq_true hk; subst ek
        rw [ite_of_true rfl, VMStacks.get_set_same]
        exact ((stackTrackAt_eq_none_iff rest rest.length).mpr (Nat.le_refl _)).symm
      | false => rw [ite_of_false (of_decide_eq_false hk), VMStacks.get_set_other _ (of_decide_eq_false hk)]
    | false =>
      have hne := of_decide_eq_false hd
      rw [ite_of_false (fun h => hne (Nat.succ.inj h))]
      change encodeCell _ = encodeCell _; congr 1; funext k
      cases hk : decide (k = s) with
      | true =>
        have ek := of_decide_eq_true hk; subst ek
        rw [VMStacks.get_set_same, hs, stackTrackAt_cons, ite_of_false hne]
      | false => rw [VMStacks.get_set_other _ (of_decide_eq_false hk)]

private theorem kopTM_sim_push (code : List BinInstr) {pc : Nat} (hlt : pc < code.length)
    (st : VMStacks) (s : StackId) (b : Bool) (next : Nat)
    (hget : code[pc]? = some (.push s b next)) :
    Exists fun steps : Nat =>
      steps <= 2 * st.maxLen + 3 /\
      tmRun (vmToKopTM code) steps { tape := vmTape st, head := 1, state := vmPCState code pc } =
        some { tape := vmTape (st.set s (b :: st.get s)), head := 1, state := vmPCState code next } := by
  let M := vmToKopTM code
  have hgePC : 3 <= (vmPCState code pc).val := Nat.le_trans (Nat.le_succ 3) (Nat.le_add_right 4 _)
  have hcl : clampPC code pc = pc := ite_of_true hlt
  have hstPC : vmPCState code pc = Fin.mk (4 + 4 * pc + 0)
      (vmState_lt code (Nat.le_of_lt hlt) (by decide)) :=
    Fin.ext (by unfold vmPCState; dsimp only; rw [hcl])
  let L := (st.get s).length
  have hscan : forall m, m <= L ->
      tmRun M m { tape := vmTape st, head := 1, state := vmPCState code pc } =
        some { tape := vmTape st, head := m + 1, state := vmPCState code pc } := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ k ih =>
      intro hkl
      rw [tmRun_add M k 1 (ih (Nat.le_of_lt hkl)), tmRun_one, tmStep_of_ge3 code _ hgePC]
      have hdel := vmTMDelta_ge4 code (p := pc) (r := 0) (Nat.le_of_lt hlt) (by decide) (vmTape st (k + 1))
      dsimp only at hdel; rw [ite_of_false (by decide), hget] at hdel; dsimp only at hdel
      have hk' : k < (st.get s).reverse.length := by rw [List.length_reverse]; exact hkl
      have htr : decodeCell (vmTape st (k + 1)) s = some ((st.get s).reverse[k]'hk') := by
        unfold vmTape; rw [decodeCell_encodeCell]; exact List.getElem?_eq_getElem hk'
      rw [htr] at hdel
      dsimp only; rw [hstPC, hdel]; dsimp only; rw [tapeWrite_self, <- hstPC]
  have hwrite : tmRun M 1 { tape := vmTape st, head := L + 1, state := vmPCState code pc } =
      some { tape := vmTape (st.set s (b :: st.get s)), head := L, state := vmRewindState code next } := by
    rw [tmRun_one, tmStep_of_ge3 code _ hgePC]
    have hdel := vmTMDelta_ge4 code (p := pc) (r := 0) (Nat.le_of_lt hlt) (by decide) (vmTape st (L + 1))
    dsimp only at hdel; rw [ite_of_false (by decide), hget] at hdel; dsimp only at hdel
    have htr : decodeCell (vmTape st (L + 1)) = fun k => stackTrackAt (st.get k) L := by
      unfold vmTape; exact decodeCell_encodeCell _
    have hnone : stackTrackAt (st.get s) L = none := (stackTrackAt_eq_none_iff (st.get s) L).mpr (Nat.le_refl _)
    rw [htr] at hdel; dsimp only at hdel; rw [hnone] at hdel
    dsimp only; rw [hstPC, hdel]; dsimp only; congr 1; congr 1; exact vmTape_push_eq st s b
  have hrew : tmRun M (L + 1)
      { tape := vmTape (st.set s (b :: st.get s)), head := L, state := vmRewindState code next } =
      some { tape := vmTape (st.set s (b :: st.get s)), head := 1, state := vmPCState code next } := by
    refine tm_rewind_spec code next (vmTape (st.set s (b :: st.get s))) rfl L (fun j hj1 hjL => ?_)
    cases j with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hj1)
    | succ j' =>
      intro h0
      have hs0 := (encodeCell_eq_zero_iff _).mp h0 s
      rw [VMStacks.get_set_same, stackTrackAt_eq_none_iff, List.length_cons] at hs0
      exact Nat.not_lt_of_ge hs0 (Nat.lt_succ_of_lt (Nat.lt_of_succ_le hjL))
  refine Exists.intro (L + 1 + (L + 1)) (And.intro ?_ ?_)
  . have heq : L + 1 + (L + 1) = 2 * L + 2 := by
      have h2 : 2 * L = L + L := Nat.two_mul L
      rw [h2, Nat.add_assoc L 1 (L + 1), Nat.add_comm 1 (L + 1), <- Nat.add_assoc L (L + 1) 1,
        <- Nat.add_assoc L L 1, Nat.add_assoc (L + L) 1 1]
    rw [heq]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (st.len_le_maxLen s)) 2) (Nat.le_succ _)
  . rw [tmRun_add M (L + 1) (L + 1) (by rw [tmRun_add M L 1 (hscan L (Nat.le_refl _))]; exact hwrite)]; exact hrew

private theorem kopTM_sim_popBranch_cons (code : List BinInstr) {pc : Nat} (hlt : pc < code.length)
    (st : VMStacks) (s : StackId) (onEmpty onFalse onTrue : Nat) (b : Bool) (rest : List Bool)
    (hget : code[pc]? = some (.popBranch s onEmpty onFalse onTrue)) (hst : st.get s = b :: rest) :
    let target := if b then onTrue else onFalse
    Exists fun steps : Nat =>
      steps <= 2 * st.maxLen + 3 /\
      tmRun (vmToKopTM code) steps { tape := vmTape st, head := 1, state := vmPCState code pc } =
        some { tape := vmTape (st.set s rest), head := 1, state := vmPCState code target } := by
  intro target
  let M := vmToKopTM code
  let cfg0 : TMConfig M := { tape := vmTape st, head := 1, state := vmPCState code pc }
  have hcl : clampPC code pc = pc := ite_of_true hlt
  have hgePC : 3 <= (vmPCState code pc).val := Nat.le_trans (Nat.le_succ 3) (Nat.le_add_right 4 _)
  have hgePS : 3 <= (vmPopScanState code pc).val :=
    Nat.le_trans (Nat.le_succ 3) (Nat.le_trans (Nat.le_add_right 4 _) (Nat.le_add_right _ _))
  have hgePD : 3 <= (vmPopDoState code pc).val :=
    Nat.le_trans (Nat.le_succ 3) (Nat.le_trans (Nat.le_add_right 4 _) (Nat.le_add_right _ _))
  have hstPC : vmPCState code pc = Fin.mk (4 + 4 * pc + 0) (vmState_lt code (Nat.le_of_lt hlt) (by decide)) :=
    Fin.ext (by unfold vmPCState; dsimp only; rw [hcl])
  have hstPS : vmPopScanState code pc = Fin.mk (4 + 4 * pc + 1) (vmState_lt code (Nat.le_of_lt hlt) (by decide)) :=
    Fin.ext (by unfold vmPopScanState; dsimp only; rw [hcl])
  have hstPD : vmPopDoState code pc = Fin.mk (4 + 4 * pc + 2) (vmState_lt code (Nat.le_of_lt hlt) (by decide)) :=
    Fin.ext (by unfold vmPopDoState; dsimp only; rw [hcl])
  have hstep0 : tmRun M 1 cfg0 = some { tape := vmTape st, head := 2, state := vmPopScanState code pc } := by
    rw [tmRun_one, tmStep_of_ge3 code _ hgePC]
    have hdel := vmTMDelta_ge4 code (p := pc) (r := 0) (Nat.le_of_lt hlt) (by decide) (vmTape st 1)
    dsimp only at hdel; rw [ite_of_false (by decide), hget] at hdel
    dsimp only at hdel; rw [ite_of_true rfl] at hdel
    have h0lt : 0 < (b :: rest).reverse.length := by rw [List.length_reverse]; exact Nat.zero_lt_succ _
    have htr : decodeCell (vmTape st 1) s = some ((b :: rest).reverse[0]'h0lt) := by
      unfold vmTape; rw [decodeCell_encodeCell, hst]; exact List.getElem?_eq_getElem h0lt
    rw [htr] at hdel; dsimp only [cfg0]; rw [hstPC, hdel]; dsimp only; rw [tapeWrite_self]
  have hscan : forall m, m <= rest.length ->
      tmRun M m { tape := vmTape st, head := 2, state := vmPopScanState code pc } =
        some { tape := vmTape st, head := m + 2, state := vmPopScanState code pc } := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ k ih =>
      intro hkl
      rw [tmRun_add M k 1 (ih (Nat.le_of_lt hkl)), tmRun_one, tmStep_of_ge3 code _ hgePS]
      have hdel := vmTMDelta_ge4 code (p := pc) (r := 1) (Nat.le_of_lt hlt) (by decide) (vmTape st (k + 2))
      dsimp only at hdel; rw [ite_of_false (by decide), hget] at hdel
      dsimp only at hdel; rw [ite_of_false (by decide), ite_of_true rfl] at hdel
      have hk' : k + 1 < (b :: rest).reverse.length := by
        rw [List.length_reverse, List.length_cons]; exact Nat.succ_lt_succ hkl
      have htr : decodeCell (vmTape st (k + 2)) s = some ((b :: rest).reverse[k + 1]'hk') := by
        unfold vmTape; rw [decodeCell_encodeCell, hst]; exact List.getElem?_eq_getElem hk'
      rw [htr] at hdel; dsimp only; rw [hstPS, hdel]; dsimp only; rw [tapeWrite_self, <- hstPS]
  have hturn : tmRun M 1 { tape := vmTape st, head := rest.length + 2, state := vmPopScanState code pc } =
      some { tape := vmTape st, head := rest.length + 1, state := vmPopDoState code pc } := by
    rw [tmRun_one, tmStep_of_ge3 code _ hgePS]
    have hdel := vmTMDelta_ge4 code (p := pc) (r := 1) (Nat.le_of_lt hlt) (by decide) (vmTape st (rest.length + 2))
    dsimp only at hdel; rw [ite_of_false (by decide), hget] at hdel
    dsimp only at hdel; rw [ite_of_false (by decide), ite_of_true rfl] at hdel
    have htr : decodeCell (vmTape st (rest.length + 2)) s = none := by
      unfold vmTape; rw [decodeCell_encodeCell, hst, stackTrackAt_eq_none_iff]; exact Nat.le_refl _
    rw [htr] at hdel; dsimp only; rw [hstPS, hdel]; dsimp only; rw [tapeWrite_self]
  have hpop : tmRun M 1 { tape := vmTape st, head := rest.length + 1, state := vmPopDoState code pc } =
      some { tape := vmTape (st.set s rest), head := rest.length, state := vmRewindState code target } := by
    rw [tmRun_one, tmStep_of_ge3 code _ hgePD]
    have hdel := vmTMDelta_ge4 code (p := pc) (r := 2) (Nat.le_of_lt hlt) (by decide) (vmTape st (rest.length + 1))
    dsimp only at hdel; rw [ite_of_false (by decide), hget] at hdel
    dsimp only at hdel; rw [ite_of_false (by decide), ite_of_false (by decide)] at hdel
    have htr : decodeCell (vmTape st (rest.length + 1)) = fun k => stackTrackAt (st.get k) rest.length := by
      unfold vmTape; exact decodeCell_encodeCell _
    have hts : stackTrackAt (st.get s) rest.length = some b := by rw [hst, stackTrackAt_cons, ite_of_true rfl]
    rw [htr] at hdel; dsimp only at hdel; rw [hts] at hdel
    have hdel' : vmTMDelta code (vmPopDoState code pc) (vmTape st (rest.length + 1)) =
        (encodeCell (setTrack (fun k => stackTrackAt (st.get k) rest.length) s none),
          (.L, vmRewindState code target)) := by
      rw [hstPD, hdel]; dsimp only [target]; cases b <;> rfl
    dsimp only; rw [hdel']; dsimp only; congr 1; congr 1; exact vmTape_pop_eq st s b rest hst
  have hrew : tmRun M (rest.length + 1)
      { tape := vmTape (st.set s rest), head := rest.length, state := vmRewindState code target } =
      some { tape := vmTape (st.set s rest), head := 1, state := vmPCState code target } := by
    refine tm_rewind_spec code target (vmTape (st.set s rest)) rfl rest.length (fun j hj1 hjl => ?_)
    cases j with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hj1)
    | succ j' =>
      intro h0; have hs0 := (encodeCell_eq_zero_iff _).mp h0 s
      rw [VMStacks.get_set_same, stackTrackAt_eq_none_iff] at hs0
      exact Nat.not_lt_of_ge hs0 (Nat.lt_of_succ_le hjl)
  have h1234 : tmRun M (1 + rest.length + 1 + 1) cfg0 =
      some { tape := vmTape (st.set s rest), head := rest.length, state := vmRewindState code target } := by
    rw [tmRun_add M (1 + rest.length + 1) 1 (by
      rw [tmRun_add M (1 + rest.length) 1 (by
        rw [tmRun_add M 1 rest.length hstep0]; exact hscan rest.length (Nat.le_refl _))]
      exact hturn)]
    exact hpop
  refine Exists.intro (1 + rest.length + 1 + 1 + (rest.length + 1)) (And.intro ?_ ?_)
  . have hLm : rest.length + 1 <= st.maxLen := by
      have hm := st.len_le_maxLen s; rw [hst, List.length_cons] at hm; exact hm
    have hle1 : 1 + rest.length + 1 + 1 + (rest.length + 1) = 2 * (rest.length + 1) + 2 := by
      have h2 : 2 * (rest.length + 1) = (rest.length + 1) + (rest.length + 1) := Nat.two_mul _
      rw [h2, Nat.add_comm 1 rest.length, Nat.add_assoc (rest.length + 1) 1 1,
        Nat.add_assoc (rest.length + 1) 2 (rest.length + 1), Nat.add_comm 2 (rest.length + 1),
        <- Nat.add_assoc (rest.length + 1) (rest.length + 1) 2]
    rw [hle1]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hLm) 2) (Nat.le_succ _)
  . rw [tmRun_add M (1 + rest.length + 1 + 1) (rest.length + 1) h1234]; exact hrew

/-- Simulates one `BinVM` step on `vmToKopTM code` in at most `2 * st.maxLen + 3` TM steps. -/
theorem kopTM_sim_one_step (code : List BinInstr) (pc : Nat) (st : VMStacks) :
    let cfg0 : TMConfig (vmToKopTM code) := { tape := vmTape st, head := 1, state := vmPCState code pc }
    let nextVM := vmStep code { pc := pc, stacks := st, halted := none }
    Exists fun steps : Nat =>
      steps <= 2 * st.maxLen + 3 /\
      match nextVM.halted with
      | some acc =>
        Exists fun cfg1 =>
          tmRun (vmToKopTM code) steps cfg0 = some cfg1 /\
          cfg1.state = if acc then (vmToKopTM code).acceptState else (vmToKopTM code).rejectState
      | none =>
        tmRun (vmToKopTM code) steps cfg0 =
          some { tape := vmTape nextVM.stacks, head := 1, state := vmPCState code nextVM.pc } := by
  intro cfg0 nextVM
  let M := vmToKopTM code
  have hgePC : 3 <= (vmPCState code pc).val := Nat.le_trans (Nat.le_succ 3) (Nat.le_add_right 4 _)
  cases hpc : decide (pc < code.length) with
  | false =>
    have hnone : code[pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hpc))
    have hcl : clampPC code pc = code.length := ite_of_false (of_decide_eq_false hpc)
    have hstPC : vmPCState code pc = Fin.mk (4 + 4 * code.length + 0)
        (vmState_lt code (Nat.le_refl _) (by decide)) :=
      Fin.ext (by unfold vmPCState; dsimp only; rw [hcl])
    have hnext : nextVM = { pc := pc, stacks := st, halted := some false } := by
      dsimp only [nextVM]; unfold vmStep; rw [hnone]
    rw [hnext]; dsimp only
    refine Exists.intro 1 (And.intro (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _)) ?_)
    have hstep : tmRun M 1 cfg0 = some { tape := vmTape st, head := 2, state := M.rejectState } := by
      rw [tmRun_one, tmStep_of_ge3 code _ hgePC]
      have hdel := vmTMDelta_ge4 code (p := code.length) (r := 0) (Nat.le_refl _) (by decide) (vmTape st 1)
      dsimp only at hdel; rw [ite_of_false (by decide), List.getElem?_eq_none (Nat.le_refl _)] at hdel
      dsimp only [cfg0]; rw [hstPC, hdel]; dsimp only; rw [tapeWrite_self]
    exact Exists.intro _ (And.intro hstep rfl)
  | true =>
    have hlt := of_decide_eq_true hpc
    have hcl : clampPC code pc = pc := ite_of_true hlt
    have hget : code[pc]? = some (code[pc]'hlt) := List.getElem?_eq_getElem hlt
    have hstPC : vmPCState code pc = Fin.mk (4 + 4 * pc + 0) (vmState_lt code (Nat.le_of_lt hlt) (by decide)) :=
      Fin.ext (by unfold vmPCState; dsimp only; rw [hcl])
    cases hinstr : code[pc]'hlt with
    | halt acc =>
      have hnext : nextVM = { pc := pc, stacks := st, halted := some acc } := by
        dsimp only [nextVM]; unfold vmStep; rw [hget, hinstr]
      rw [hnext]; dsimp only
      refine Exists.intro 1 (And.intro (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _)) ?_)
      have hstep : tmRun M 1 cfg0 =
          some { tape := vmTape st, head := 2, state := if acc then M.acceptState else M.rejectState } := by
        rw [tmRun_one, tmStep_of_ge3 code _ hgePC]
        have hdel := vmTMDelta_ge4 code (p := pc) (r := 0) (Nat.le_of_lt hlt) (by decide) (vmTape st 1)
        dsimp only at hdel; rw [ite_of_false (by decide), hget, hinstr] at hdel
        dsimp only [cfg0]; rw [hstPC, hdel]; dsimp only; rw [tapeWrite_self]; cases acc <;> rfl
      exact Exists.intro _ (And.intro hstep rfl)
    | push s b next =>
      have hnext : nextVM = { pc := next, stacks := st.set s (b :: st.get s), halted := none } := by
        dsimp only [nextVM]; unfold vmStep; rw [hget, hinstr]
      rw [hnext]; dsimp only
      exact kopTM_sim_push code hlt st s b next (by rw [hget, hinstr])
    | popBranch s onEmpty onFalse onTrue =>
      cases hst : st.get s with
      | nil =>
        have hnext : nextVM = { pc := onEmpty, stacks := st, halted := none } := by
          dsimp only [nextVM]; unfold vmStep; rw [hget, hinstr]; dsimp only; rw [hst]
        rw [hnext]; dsimp only
        have h1 : tmRun M 1 cfg0 = some { tape := vmTape st, head := 0, state := vmRewindState code onEmpty } := by
          rw [tmRun_one, tmStep_of_ge3 code _ hgePC]
          have hdel := vmTMDelta_ge4 code (p := pc) (r := 0) (Nat.le_of_lt hlt) (by decide) (vmTape st 1)
          dsimp only at hdel; rw [ite_of_false (by decide), hget, hinstr] at hdel
          dsimp only at hdel; rw [ite_of_true rfl] at hdel
          have htr : decodeCell (vmTape st 1) s = none := by unfold vmTape; rw [decodeCell_encodeCell, hst]; rfl
          rw [htr] at hdel; dsimp only [cfg0]; rw [hstPC, hdel]; dsimp only; rw [tapeWrite_self]
        refine Exists.intro 2 (And.intro (Nat.le_trans (Nat.le_succ 2) (Nat.le_add_left 3 _)) ?_)
        rw [tmRun_add M 1 1 h1]
        exact tm_rewind_spec code onEmpty (vmTape st) rfl 0
          (fun j hj1 hj0 => False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans hj1 hj0)))
      | cons b rest =>
        let target := if b then onTrue else onFalse
        have hnext : nextVM = { pc := target, stacks := st.set s rest, halted := none } := by
          dsimp only [nextVM, target]; unfold vmStep; rw [hget, hinstr]; dsimp only; rw [hst]; cases b <;> rfl
        rw [hnext]; dsimp only
        exact kopTM_sim_popBranch_cons code hlt st s onEmpty onFalse onTrue b rest (by rw [hget, hinstr]) hst

/-- Multi-step `BinVM` -> `KopTM` simulation: `T` steps reaching `halted = some acc`
simulate in `<= T * (2 * (st.maxLen + T) + 3)` `KopTM` steps. -/
theorem kopTM_sim_vmRun (code : List BinInstr) :
    forall (T : Nat) (pc : Nat) (st : VMStacks) (acc : Bool),
      (vmRun code T { pc := pc, stacks := st, halted := none }).halted = some acc ->
      Exists fun steps : Nat => Exists fun cfg1 : TMConfig (vmToKopTM code) =>
        steps <= T * (2 * (st.maxLen + T) + 3) /\
        tmRun (vmToKopTM code) steps { tape := vmTape st, head := 1, state := vmPCState code pc } = some cfg1 /\
        cfg1.state = if acc then (vmToKopTM code).acceptState else (vmToKopTM code).rejectState
  | 0, _, _, _, h => False.elim (nomatch h)
  | k + 1, pc, st, acc, h => by
    unfold vmRun at h
    match kopTM_sim_one_step code pc st with
    | Exists.intro s1 (And.intro hs1 hsim1) =>
      generalize hmid : vmStep code { pc := pc, stacks := st, halted := none } = cfgMid at h hsim1
      cases hh : cfgMid.halted with
      | some acc1 =>
        rw [hh] at hsim1
        have hstat : forall m cfg, cfg.halted = some acc1 -> (vmRun code m cfg).halted = some acc1 := by
          intro m; induction m with
          | zero => intro _ hc; exact hc
          | succ m' ihm => intro cfg hc; unfold vmRun vmStep; rw [hc]; exact ihm cfg hc
        have heq := Option.some.inj ((hstat k cfgMid hh).symm.trans h)
        subst heq
        match hsim1 with
        | Exists.intro cfg1 (And.intro hr1 hst1) =>
          refine Exists.intro s1 (Exists.intro cfg1 (And.intro ?_ (And.intro hr1 hst1)))
          have h1 : 2 * st.maxLen + 3 <= 2 * (st.maxLen + (k + 1)) + 3 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) 3
          have h2 : 2 * (st.maxLen + (k + 1)) + 3 <= (k + 1) * (2 * (st.maxLen + (k + 1)) + 3) := by
            have hm := Nat.mul_le_mul_right (2 * (st.maxLen + (k + 1)) + 3) (Nat.zero_lt_succ k)
            rw [Nat.one_mul] at hm; exact hm
          exact Nat.le_trans hs1 (Nat.le_trans h1 h2)
      | none =>
        rw [hh] at hsim1
        have hmid_eq : cfgMid = { pc := cfgMid.pc, stacks := cfgMid.stacks, halted := none } := by
          cases cfgMid; cases hh; rfl
        rw [hmid_eq] at h
        match kopTM_sim_vmRun code k cfgMid.pc cfgMid.stacks acc h with
        | Exists.intro s2 (Exists.intro cfg1 (And.intro hs2 (And.intro hr2 hst2))) =>
          refine Exists.intro (s1 + s2) (Exists.intro cfg1 (And.intro ?_ (And.intro ?_ hst2)))
          . have hml : cfgMid.stacks.maxLen <= st.maxLen + 1 := by rw [<- hmid]; exact vmStep_maxLen_le code _
            have hml2 : cfgMid.stacks.maxLen + k <= st.maxLen + (k + 1) := by
              rw [Nat.add_comm k 1, <- Nat.add_assoc]; exact Nat.add_le_add_right hml k
            have hle1 : s1 <= 2 * (st.maxLen + (k + 1)) + 3 :=
              Nat.le_trans hs1 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) 3)
            have hle2 : s2 <= k * (2 * (st.maxLen + (k + 1)) + 3) :=
              Nat.le_trans hs2 (Nat.mul_le_mul_left k (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hml2) 3))
            rw [Nat.succ_mul, Nat.add_comm (k * _)]; exact Nat.add_le_add hle1 hle2
          . rw [tmRun_add _ s1 s2 hsim1]; exact hr2


end PNP.KopS17
