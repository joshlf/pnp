/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17UpperBoundMemoCore
import PNP.KopS17TMCompilerCore

/-!
# Verified `FExpr` Value Encodings and Core List Library (Kop & Simonsen 2017, Sec. 5.2)

Self-contained core-Lean, choice-free library of value encodings (`encNat`, `encOpt`, `encList`),
constant-value emitters (`valConst`), scaled `FRuns` cost combinators, and verified first-order
`FExpr` primitives (`prog[1..8]`: `valEq`, `listAppend`, `listMem`, `listDedup`, `listIdxOf`,
`listNthDef`, `listLookupDef`, `listLen`) together with the full 19-function `stdLibFns` layout.

## Contents

1. **Polynomial Induction Helpers and `Val` Encodings (`pow_add_le_pow_succ`, `encNat`, `encList`):**
   - Uniform polynomial step bounds and injective encodings into `Val` with exact size bounds.
2. **Scaled `FRuns` Combinators (`envSize`, `FRuns.varX`, `FRuns.matchPairX`, `FRuns.callX`):**
   - Uniform linear overhead bounds on `dropCost`, `moveCost`, `copyCost`, and `varCost`.
3. **Pure `Val` Operations and Standard `FExpr` Library Layout (`stdLibFns`, `HasStdLib`):**
   - Exact correspondence between `Val` operations and `KopS17SemSpaceAndCardCore` primitives.
4. **Correctness and Polynomial Cost Bounds for `prog[1..8]`:**
   - Verified `FRuns` bounds for `valEq`, `listAppend`, `listMem`, `listDedup`, `listIdxOf`,
     `listNthDef`, `listLookupDef`, and `listLen`.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Arithmetic Helpers, Value Encodings, and `valConst` -/

/-- Monotonic step lemma: if `A + 1 <= B`, then `A ^ (k + 1) + B ^ k <= B ^ (k + 1)`. -/
theorem pow_add_le_pow_succ {A B : Nat} (k : Nat) (h : A + 1 <= B) :
    A ^ (k + 1) + B ^ k <= B ^ (k + 1) := by
  have hle : A <= B := Nat.le_trans (Nat.le_succ A) h
  have hpow : A ^ (k + 1) <= B ^ k * A := by
    rw [Nat.pow_succ]; exact Nat.mul_le_mul_right A (Nat.pow_le_pow_left hle k)
  have hsum : A ^ (k + 1) + B ^ k <= B ^ k * (A + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_le_add_right hpow (B ^ k)
  rw [Nat.pow_succ]
  exact Nat.le_trans hsum (Nat.mul_le_mul_left (B ^ k) h)

/-- Binary-branch quadratic step lemma: `a + b + 1 <= c -> a ^ 2 + b ^ 2 + c <= c ^ 2`. -/
theorem sq_add_sq_add_le_sq {a b c : Nat} (h : a + b + 1 <= c) :
    a ^ 2 + b ^ 2 + c <= c ^ 2 := by
  have hsq : a ^ 2 + b ^ 2 <= (a + b) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two, Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.add_mul]
    rw [Nat.add_assoc (a * a) (b * a) (a * b + b * b), <- Nat.add_assoc (b * a) (a * b) (b * b)]
    rw [Nat.add_comm (b * a + a * b) (b * b), <- Nat.add_assoc (a * a) (b * b)]
    exact Nat.le_add_right _ _
  have h1 := pow_add_le_pow_succ (A := a + b) (B := c) 1 h
  rw [Nat.pow_one] at h1
  exact Nat.le_trans (Nat.add_le_add_right hsq c) h1

/-- Constant-factor absorption for single-recursion polynomial cost bounds. -/
theorem step_poly_bound {K A B c1 c2 : Nat} (k : Nat) (h : A + 1 <= B)
    (h1 : c1 <= K * A ^ (k + 1)) (h2 : c2 <= K * B ^ k) :
    c1 + c2 <= K * B ^ (k + 1) :=
  Nat.le_trans (Nat.add_le_add h1 h2) (by rw [<- Nat.mul_add]; exact Nat.mul_le_mul_left K (pow_add_le_pow_succ k h))

/-- Linear combination bound for two summands scaled by `X`. -/
theorem lin_add_le {a b c1 c2 X : Nat} (h1 : a <= c1 * X) (h2 : b <= c2 * X) :
    a + b <= (c1 + c2) * X := by
  rw [Nat.add_mul]; exact Nat.add_le_add h1 h2

/-- Constant absorption into `c * X` when `1 <= X`. -/
theorem const_le_mul_of_pos {c X : Nat} (hX : 1 <= X) : c <= c * X := by
  have h := Nat.mul_le_mul_left c hX; rw [Nat.mul_one] at h; exact h

/-- Power monotonicity in the exponent for `1 <= X`. -/
theorem le_pow_of_pos {X : Nat} (hX : 1 <= X) (k : Nat) (hk : 1 <= k) : X <= X ^ k := by
  have h1 : X ^ 1 <= X ^ k := Nat.pow_le_pow_right hX hk
  rw [Nat.pow_one] at h1; exact h1

/-- Unary encoding of a natural number into `Val`: `0 -> nil`, `n + 1 -> pair nil (encNat n)`. -/
def encNat : Nat -> Val
  | 0 => .nil
  | n + 1 => .pair .nil (encNat n)

/-- Exact size of `encNat n`: `(encNat n).size = 2 * n + 1`. -/
theorem encNat_size : forall n : Nat, (encNat n).size = 2 * n + 1
  | 0 => rfl
  | k + 1 => by
    simp only [encNat, Val.size, encNat_size k]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm 1 (2 * k + 1), Nat.add_assoc (2 * k) 1 1]

/-- Injectivity of `encNat`. -/
theorem encNat_inj : forall {a b : Nat}, encNat a = encNat b -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => by injection h with _ h2; exact congrArg Nat.succ (encNat_inj h2)

/-- Injectivity of `encBool`. -/
theorem encBool_inj : forall {a b : Bool}, encBool a = encBool b -> a = b
  | false, false, _ => rfl
  | false, true, h => nomatch h
  | true, false, h => nomatch h
  | true, true, _ => rfl

/-- Encoding of `Option alpha` into `Val`: `none -> nil`, `some a -> pair nil (f a)`. -/
def encOpt {alpha : Type} (f : alpha -> Val) : Option alpha -> Val
  | none => .nil
  | some a => .pair .nil (f a)

/-- Injectivity of `encOpt f` whenever `f` is injective. -/
theorem encOpt_inj {alpha : Type} {f : alpha -> Val} (hf : forall {x y}, f x = f y -> x = y) :
    forall {a b : Option alpha}, encOpt f a = encOpt f b -> a = b
  | none, none, _ => rfl
  | none, some _, h => nomatch h
  | some _, none, h => nomatch h
  | some _, some _, h => by injection h with _ h2; exact congrArg some (hf h2)

/-- Encoding of `List alpha` into `Val`: `[] -> nil`, `x :: xs -> pair (f x) (encList f xs)`. -/
def encList {alpha : Type} (f : alpha -> Val) : List alpha -> Val
  | [] => .nil
  | x :: xs => .pair (f x) (encList f xs)

/-- Injectivity of `encList f` whenever `f` is injective. -/
theorem encList_inj {alpha : Type} {f : alpha -> Val} (hf : forall {x y}, f x = f y -> x = y) :
    forall {xs ys : List alpha}, encList f xs = encList f ys -> xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: _, _ :: _, h => by
    injection h with h1 h2; rw [hf h1, encList_inj hf h2]

/-- Size bound for `encList f xs` when every encoded element has size at most `B`. -/
theorem encList_size_le {alpha : Type} (f : alpha -> Val) (B : Nat) :
    forall xs : List alpha,
      (forall x, Membership.mem xs x -> (f x).size <= B) ->
      (encList f xs).size <= xs.length * (B + 1) + 1
  | [], _ => by simp [encList, Val.size]
  | x :: xs, hall => by
    simp only [encList, Val.size, List.length_cons]
    have hx := hall x (List.mem_cons_self ..)
    have hxs := encList_size_le f B xs (fun y hy => hall y (List.mem_cons_of_mem x hy))
    have hsum : (f x).size + (encList f xs).size + 1 <= B + (xs.length * (B + 1) + 1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add hx hxs) 1
    have heq : B + (xs.length * (B + 1) + 1) + 1 = (xs.length + 1) * (B + 1) + 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm B (xs.length * (B + 1) + 1),
        Nat.add_assoc (xs.length * (B + 1)) 1 B, Nat.add_comm 1 B]
    rw [heq] at hsum; exact hsum

/-- Emits a constant `FExpr` constructing any fixed `Val`. -/
def valConst : Val -> FExpr
  | .nil => .nil
  | .pair a b => .pair (valConst a) (valConst b)

/-- `valConst v` evaluates to `v` in exact cost `v.size`. -/
theorem valConst_exec (prog : List FExpr) (env : List Val) :
    forall v : Val, FExec prog env (valConst v) v v.size
  | .nil => FExec.nil
  | .pair a b => by
    have ha := valConst_exec prog env a
    have hb := valConst_exec prog env b
    have h := FExec.pair hb ha
    rw [Nat.add_comm b.size a.size] at h; exact h

/-! ## Section 2: Scaled `FRuns` Combinators and Derived Sugar -/

/-- Sum of `Val.size` across all values in an environment `env`. -/
def envSize : List Val -> Nat
  | [] => 0
  | v :: vs => v.size + envSize vs

/-- Linear upper bound on `dropCost`. -/
theorem dropCost_le (v : Val) : dropCost v <= 6 * v.size := by
  unfold dropCost
  have h2 : 2 <= 2 * v.size := const_le_mul_of_pos v.size_pos
  have hsum := Nat.add_le_add_left h2 (4 * v.size)
  rw [<- Nat.add_mul] at hsum; exact hsum

/-- Linear upper bound on `moveCost`. -/
theorem moveCost_le (v : Val) : moveCost v <= 10 * v.size := by
  unfold moveCost
  have h3 : 3 <= 3 * v.size := const_le_mul_of_pos v.size_pos
  have hsum := Nat.add_le_add_left h3 (7 * v.size)
  rw [<- Nat.add_mul] at hsum; exact hsum

/-- Linear upper bound on `copyCost`. -/
theorem copyCost_le (v : Val) : copyCost v <= 11 * v.size := by
  unfold copyCost
  have h3 : 3 <= 3 * v.size := const_le_mul_of_pos v.size_pos
  have hsum := Nat.add_le_add_left h3 (8 * v.size)
  rw [<- Nat.add_mul] at hsum; exact hsum

/-- Uniform linear upper bound on `varCost env idx`: at most `20 * envSize env`. -/
theorem varCost_le : forall (env : List Val) (idx : Nat), varCost env idx <= 20 * envSize env
  | [], _ => Nat.le_refl 0
  | v :: vs, 0 => by
    unfold varCost envSize
    exact Nat.le_trans (copyCost_le v)
      (Nat.le_trans (Nat.mul_le_mul_right v.size (by decide : 11 <= 20))
        (Nat.mul_le_mul_left 20 (Nat.le_add_right v.size (envSize vs))))
  | v :: vs, k + 1 => by
    unfold varCost envSize
    have hm := moveCost_le v
    have ih := varCost_le vs k
    have h1 : moveCost v + varCost vs k + moveCost v <= 10 * v.size + 20 * envSize vs + 10 * v.size :=
      Nat.add_le_add (Nat.add_le_add hm ih) hm
    have h2 : 10 * v.size + 20 * envSize vs + 10 * v.size = 20 * (v.size + envSize vs) := by
      rw [Nat.add_comm (10 * v.size) (20 * envSize vs), Nat.add_assoc (20 * envSize vs) (10 * v.size) (10 * v.size),
        <- Nat.add_mul 10 10 v.size, Nat.add_comm (20 * envSize vs) (20 * v.size), <- Nat.mul_add]
    rw [h2] at h1; exact h1

/-- `FRuns` introduction rule for `.nil`. -/
theorem FRuns.nil {prog : List FExpr} {env : List Val} : FRuns prog env .nil .nil 1 :=
  Exists.intro 1 (And.intro (Nat.le_refl 1) FExec.nil)

/-- `FRuns` introduction rule for `valConst v`. -/
theorem FRuns.valConst {prog : List FExpr} {env : List Val} (v : Val) :
    FRuns prog env (KopS17.valConst v) v v.size :=
  Exists.intro v.size (And.intro (Nat.le_refl _) (valConst_exec prog env v))

/-- `FRuns` introduction rule for `.pair`. -/
theorem FRuns.pair {prog env a b va vb ca cb}
    (hb : FRuns prog env b vb cb) (ha : FRuns prog env a va ca) :
    FRuns prog env (.pair a b) (.pair va vb) (cb + ca + 1) :=
  match hb, ha with
  | Exists.intro kb (And.intro hkb heb), Exists.intro ka (And.intro hka hea) =>
    Exists.intro (kb + ka + 1) (And.intro (Nat.add_le_add_right (Nat.add_le_add hkb hka) 1) (FExec.pair heb hea))

/-- `FRuns` introduction rule for `.var` via `env[idx]? = some v`. -/
theorem FRuns.var {prog : List FExpr} {env : List Val} {idx : Nat} {v : Val}
    (h : env[idx]? = some v) :
    FRuns prog env (.var idx) v (20 * envSize env) := by
  have hlt : idx < env.length := by
    cases hd : decide (idx < env.length) with
    | true => exact of_decide_eq_true hd
    | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hd))] at h; cases h
  have heq : env[idx]'hlt = v := by rw [List.getElem?_eq_getElem hlt] at h; exact Option.some.inj h
  rw [<- heq]
  exact Exists.intro (varCost env idx) (And.intro (varCost_le env idx) (FExec.var hlt))

/-- `FRuns` introduction rule for `.letE`. -/
theorem FRuns.letE {prog env rhs body v res c1 c2}
    (h1 : FRuns prog env rhs v c1) (h2 : FRuns prog (v :: env) body res c2) :
    FRuns prog env (.letE rhs body) res (c1 + c2 + 16 * v.size) :=
  match h1, h2 with
  | Exists.intro k1 (And.intro hk1 he1), Exists.intro k2 (And.intro hk2 he2) =>
    Exists.intro (k1 + moveCost v + k2 + dropCost v) (And.intro (by
      have hm := moveCost_le v; have hd := dropCost_le v
      have hs : k1 + moveCost v + k2 + dropCost v <= c1 + 10 * v.size + c2 + 6 * v.size :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hk1 hm) hk2) hd
      have heq : c1 + 10 * v.size + c2 + 6 * v.size = c1 + c2 + 16 * v.size := by
        rw [Nat.add_assoc c1 (10 * v.size) c2, Nat.add_comm (10 * v.size) c2,
          <- Nat.add_assoc c1 c2 (10 * v.size), Nat.add_assoc (c1 + c2) (10 * v.size) (6 * v.size),
          <- Nat.add_mul 10 6 v.size]
      rw [heq] at hs; exact hs) (FExec.letE he1 he2))

/-- `FRuns` introduction rule for `.matchPair` taking the `.nil` branch. -/
theorem FRuns.matchNil {prog env s n p res c1 c2}
    (h1 : FRuns prog env s .nil c1) (h2 : FRuns prog env n res c2) :
    FRuns prog env (.matchPair s n p) res (c1 + c2 + 1) :=
  match h1, h2 with
  | Exists.intro k1 (And.intro hk1 he1), Exists.intro k2 (And.intro hk2 he2) =>
    Exists.intro (k1 + 1 + k2) (And.intro (by
      rw [Nat.add_assoc k1 1 k2, Nat.add_comm 1 k2, <- Nat.add_assoc k1 k2 1]
      exact Nat.add_le_add_right (Nat.add_le_add hk1 hk2) 1) (FExec.matchNil he1 he2))

/-- `FRuns` introduction rule for `.matchPair` taking the `.pair` branch. -/
theorem FRuns.matchPair {prog env s n p v1 v2 res c1 c2}
    (h1 : FRuns prog env s (.pair v1 v2) c1) (h2 : FRuns prog (v1 :: v2 :: env) p res c2) :
    FRuns prog env (.matchPair s n p) res (c1 + c2 + 26 * (Val.pair v1 v2).size) :=
  match h1, h2 with
  | Exists.intro k1 (And.intro hk1 he1), Exists.intro k2 (And.intro hk2 he2) =>
    Exists.intro (k1 + 1 + moveCost v1 + moveCost v2 + moveCost v1 + k2 + dropCost v1 + dropCost v2)
      (And.intro (by
        have hm1 := moveCost_le v1; have hm2 := moveCost_le v2
        have hd1 := dropCost_le v1; have hd2 := dropCost_le v2
        have hs : k1 + 1 + moveCost v1 + moveCost v2 + moveCost v1 + k2 + dropCost v1 + dropCost v2 <=
            c1 + 1 + 10 * v1.size + 10 * v2.size + 10 * v1.size + c2 + 6 * v1.size + 6 * v2.size :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hk1 1) hm1) hm2) hm1) hk2) hd1) hd2
        have heq1 : c1 + 1 + 10 * v1.size + 10 * v2.size + 10 * v1.size + c2 + 6 * v1.size + 6 * v2.size =
            c1 + c2 + (26 * v1.size + 16 * v2.size + 1) := by
          have ha : 10 * v1.size + 10 * v2.size + 10 * v1.size = 20 * v1.size + 10 * v2.size := by
            rw [Nat.add_comm (10 * v1.size) (10 * v2.size), Nat.add_assoc, <- Nat.add_mul 10 10, Nat.add_comm]
          have hb : c1 + 1 + 10 * v1.size + 10 * v2.size + 10 * v1.size =
              c1 + (20 * v1.size + 10 * v2.size + 1) := by
            rw [Nat.add_assoc c1 1, Nat.add_assoc c1, Nat.add_assoc c1, Nat.add_assoc 1, Nat.add_assoc 1]
            rw [ha, Nat.add_comm 1]
          rw [hb, Nat.add_assoc c1 _ c2, Nat.add_comm (20 * v1.size + 10 * v2.size + 1) c2,
            <- Nat.add_assoc c1 c2, Nat.add_assoc (c1 + c2), Nat.add_assoc (c1 + c2)]
          congr 1
          rw [Nat.add_assoc (20 * v1.size + 10 * v2.size) 1 (6 * v1.size), Nat.add_comm 1 (6 * v1.size),
            <- Nat.add_assoc (20 * v1.size + 10 * v2.size) (6 * v1.size) 1,
            Nat.add_assoc (20 * v1.size) (10 * v2.size) (6 * v1.size),
            Nat.add_comm (10 * v2.size) (6 * v1.size), <- Nat.add_assoc (20 * v1.size) (6 * v1.size) (10 * v2.size),
            <- Nat.add_mul 20 6 v1.size,
            Nat.add_assoc (26 * v1.size + 10 * v2.size) 1 (6 * v2.size), Nat.add_comm 1 (6 * v2.size),
            <- Nat.add_assoc (26 * v1.size + 10 * v2.size) (6 * v2.size) 1,
            Nat.add_assoc (26 * v1.size) (10 * v2.size) (6 * v2.size), <- Nat.add_mul 10 6 v2.size]
        have hle2 : 26 * v1.size + 16 * v2.size + 1 <= 26 * (Val.pair v1 v2).size := by
          simp only [Val.size, Nat.mul_add, Nat.mul_one]
          exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right v2.size (by decide : 16 <= 26)) _)
            (by decide : 1 <= 26)
        rw [heq1] at hs; exact Nat.le_trans hs (Nat.add_le_add_left hle2 (c1 + c2))) (FExec.matchPair he1 he2))

/-- `FRuns` introduction rule for `.call` via `prog[fn]? = some body`. -/
theorem FRuns.call? {prog : List FExpr} {env : List Val} {fn : Nat} {arg : FExpr}
    {v res : Val} {c1 c2 : Nat} {body : FExpr}
    (hget : prog[fn]? = some body)
    (h1 : FRuns prog env arg v c1) (h2 : FRuns prog [v] body res c2) :
    FRuns prog env (.call fn arg) res (c1 + c2 + 16 * v.size + 2 * progRetTags prog) := by
  have hfn : fn < prog.length := by
    cases hd : decide (fn < prog.length) with
    | true => exact of_decide_eq_true hd
    | false => rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hd))] at hget; cases hget
  have hbody : prog[fn]'hfn = body := by rw [List.getElem?_eq_getElem hfn] at hget; exact Option.some.inj hget
  match h1, h2 with
  | Exists.intro k1 (And.intro hk1 he1), Exists.intro k2 (And.intro hk2 he2) =>
    refine Exists.intro (k1 + moveCost v + progRetTags prog + k2 + progRetTags prog + dropCost v) (And.intro ?_ ?_)
    . have hm := moveCost_le v; have hd := dropCost_le v
      have hs : k1 + moveCost v + progRetTags prog + k2 + progRetTags prog + dropCost v <=
          c1 + 10 * v.size + progRetTags prog + c2 + progRetTags prog + 6 * v.size :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hk1 hm) _) hk2) _) hd
      have h2r : progRetTags prog + progRetTags prog = 2 * progRetTags prog := (Nat.two_mul _).symm
      have heq : c1 + 10 * v.size + progRetTags prog + c2 + progRetTags prog + 6 * v.size =
          c1 + c2 + 16 * v.size + 2 * progRetTags prog := by
        rw [Nat.add_assoc (c1 + 10 * v.size) (progRetTags prog) c2, Nat.add_comm (progRetTags prog) c2,
          <- Nat.add_assoc (c1 + 10 * v.size) c2 (progRetTags prog),
          Nat.add_assoc c1 (10 * v.size) c2, Nat.add_comm (10 * v.size) c2, <- Nat.add_assoc c1 c2 (10 * v.size),
          Nat.add_assoc (c1 + c2 + 10 * v.size) (progRetTags prog) (progRetTags prog), h2r,
          Nat.add_assoc (c1 + c2 + 10 * v.size) (2 * progRetTags prog) (6 * v.size),
          Nat.add_comm (2 * progRetTags prog) (6 * v.size),
          <- Nat.add_assoc (c1 + c2 + 10 * v.size) (6 * v.size) (2 * progRetTags prog),
          Nat.add_assoc (c1 + c2) (10 * v.size) (6 * v.size), <- Nat.add_mul 10 6 v.size]
      rw [heq] at hs; exact hs
    . rw [<- hbody] at he2; exact FExec.call hfn he1 he2

/-- Helper for combining two `(r + k * X)` budgets with an extra `e * X` overhead. -/
private theorem add_rk_le (r1 r2 k1 k2 e X : Nat) :
    (r1 + k1 * X) + (r2 + k2 * X) + e * X = (r1 + r2) + (k1 + k2 + e) * X := by
  rw [Nat.add_assoc r1 (k1 * X) (r2 + k2 * X), <- Nat.add_assoc (k1 * X) r2 (k2 * X),
    Nat.add_comm (k1 * X) r2, Nat.add_assoc r2 (k1 * X) (k2 * X), <- Nat.add_assoc r1 r2,
    Nat.add_assoc (r1 + r2), <- Nat.add_mul k1 k2 X, <- Nat.add_mul (k1 + k2) e X]

/-- Scaled `FRuns` rule for `.nil` in `(r + k * X)` form. -/
theorem FRuns.nilX {prog : List FExpr} {env : List Val} {X : Nat} (hX : 1 <= X) :
    FRuns prog env .nil .nil (0 + 1 * X) :=
  FRuns.nil.mono (by rw [Nat.zero_add, Nat.one_mul]; exact hX)

/-- Scaled `FRuns` rule for `valConst v` in `(r + k * X)` form. -/
theorem FRuns.valConstX {prog : List FExpr} {env : List Val} {v : Val} {d X : Nat}
    (hv : v.size <= d * X) : FRuns prog env (KopS17.valConst v) v (0 + d * X) :=
  (FRuns.valConst v).mono (by rw [Nat.zero_add]; exact hv)

/-- Scaled `FRuns` rule for `.var idx` in `(r + k * X)` form. -/
theorem FRuns.varX {prog : List FExpr} {env : List Val} (idx : Nat) {v : Val} {k X : Nat}
    (h : env[idx]? = some v) (he : envSize env <= k * X) :
    FRuns prog env (.var idx) v (0 + (20 * k) * X) :=
  (FRuns.var h).mono (by rw [Nat.zero_add, Nat.mul_assoc]; exact Nat.mul_le_mul_left 20 he)

/-- Scaled `FRuns` rule for `.pair` in `(r + k * X)` form. -/
theorem FRuns.pairX {prog env a b va vb r1 r2 k1 k2 X}
    (hb : FRuns prog env b vb (r1 + k1 * X)) (ha : FRuns prog env a va (r2 + k2 * X)) (hX : 1 <= X) :
    FRuns prog env (.pair a b) (.pair va vb) ((r1 + r2) + (k1 + k2 + 1) * X) :=
  (FRuns.pair hb ha).mono (by
    rw [<- add_rk_le r1 r2 k1 k2 1 X, Nat.one_mul]; exact Nat.add_le_add_left hX _)

/-- Scaled `FRuns` rule for `.letE` in `(r + k * X)` form. -/
theorem FRuns.letEX {prog env rhs body v res r1 r2 k1 k2 d X}
    (h1 : FRuns prog env rhs v (r1 + k1 * X)) (h2 : FRuns prog (v :: env) body res (r2 + k2 * X))
    (hv : v.size <= d * X) :
    FRuns prog env (.letE rhs body) res ((r1 + r2) + (k1 + k2 + 16 * d) * X) :=
  (FRuns.letE h1 h2).mono (by
    rw [<- add_rk_le r1 r2 k1 k2 (16 * d) X, Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 16 hv) _)

/-- Scaled `FRuns` rule for `.matchPair` `.nil` branch in `(r + k * X)` form. -/
theorem FRuns.matchNilX {prog env s n p res r1 r2 k1 k2 X}
    (h1 : FRuns prog env s .nil (r1 + k1 * X)) (h2 : FRuns prog env n res (r2 + k2 * X)) (hX : 1 <= X) :
    FRuns prog env (.matchPair s n p) res ((r1 + r2) + (k1 + k2 + 1) * X) :=
  (FRuns.matchNil h1 h2).mono (by
    rw [<- add_rk_le r1 r2 k1 k2 1 X, Nat.one_mul]; exact Nat.add_le_add_left hX _)

/-- Scaled `FRuns` rule for `.matchPair` `.pair` branch in `(r + k * X)` form. -/
theorem FRuns.matchPairX {prog env s n p v1 v2 res r1 r2 k1 k2 d X}
    (h1 : FRuns prog env s (.pair v1 v2) (r1 + k1 * X))
    (h2 : FRuns prog (v1 :: v2 :: env) p res (r2 + k2 * X))
    (hv : (Val.pair v1 v2).size <= d * X) :
    FRuns prog env (.matchPair s n p) res ((r1 + r2) + (k1 + k2 + 26 * d) * X) :=
  (FRuns.matchPair h1 h2).mono (by
    rw [<- add_rk_le r1 r2 k1 k2 (26 * d) X, Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 26 hv) _)

/-- Scaled `FRuns` rule for `.call` in `(r + k * X)` form. -/
theorem FRuns.callX {prog : List FExpr} {env : List Val} {fn : Nat} {arg : FExpr}
    {v res : Val} {r1 r2 k1 d X : Nat} {body : FExpr}
    (hget : prog[fn]? = some body)
    (h1 : FRuns prog env arg v (r1 + k1 * X)) (h2 : FRuns prog [v] body res r2)
    (hv : v.size <= d * X) (hR : progRetTags prog <= X) :
    FRuns prog env (.call fn arg) res ((r1 + r2) + (k1 + 16 * d + 2) * X) :=
  (FRuns.call? hget h1 h2).mono (by
    have h0 : (r1 + k1 * X) + r2 + 16 * v.size + 2 * progRetTags prog <=
        (r1 + k1 * X) + (r2 + 0 * X) + (16 * d + 2) * X := by
      rw [Nat.zero_mul, Nat.add_zero, Nat.add_assoc ((r1 + k1 * X) + r2), Nat.add_mul, Nat.mul_assoc]
      exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left 16 hv) (Nat.mul_le_mul_left 2 hR)) _
    have heq := add_rk_le r1 r2 k1 0 (16 * d + 2) X
    rw [Nat.add_zero k1, <- Nat.add_assoc k1 (16 * d) 2] at heq
    rw [<- heq]; exact h0)

/-- `FExpr` encoding of Boolean `false` (`nil`). -/
def fFalse : FExpr := .nil
/-- `FExpr` encoding of Boolean `true` (`pair nil nil`). -/
def fTrue : FExpr := .pair .nil .nil
/-- `FExpr` encoding of `none` / `0` / `[]` (`nil`). -/
def fZero : FExpr := .nil
/-- `FExpr` encoding of `some e` / `e + 1` (`pair nil e`). -/
def fSucc (e : FExpr) : FExpr := .pair .nil e
/-- `FExpr` first projection on pairs (`nil` on non-pair). -/
def fFst (e : FExpr) : FExpr := .matchPair e .nil (.var 0)
/-- `FExpr` second projection on pairs (`nil` on non-pair). -/
def fSnd (e : FExpr) : FExpr := .matchPair e .nil (.var 1)
/-- `FExpr` short-circuit Boolean disjunction with zero environment shift on `b`. -/
def fOr (a b : FExpr) : FExpr := .matchPair a b fTrue

/-- Scaled `FRuns` rule for `fFalse`. -/
theorem FRuns.fFalseX {prog env X} (hX : 1 <= X) :
    FRuns prog env KopS17.fFalse (encBool false) (0 + 1 * X) := FRuns.nilX hX

/-- Scaled `FRuns` rule for `fTrue`. -/
theorem FRuns.fTrueX {prog env X} (hX : 1 <= X) :
    FRuns prog env KopS17.fTrue (encBool true) (0 + 3 * X) :=
  FRuns.pairX (FRuns.nilX hX) (FRuns.nilX hX) hX

/-- Scaled `FRuns` rule for `fSucc`. -/
theorem FRuns.fSuccX {prog env e v r k X}
    (h : FRuns prog env e v (r + k * X)) (hX : 1 <= X) :
    FRuns prog env (KopS17.fSucc e) (.pair .nil v) (r + (k + 2) * X) :=
  (FRuns.pairX h (FRuns.nilX hX) hX).mono (by rw [Nat.add_zero]; exact Nat.le_refl _)

/-- Scaled `FRuns` rule for `fFst`. -/
theorem FRuns.fFstX {prog env e v1 v2 r k de dv X}
    (h : FRuns prog env e (.pair v1 v2) (r + k * X))
    (he : envSize (v1 :: v2 :: env) <= de * X) (hv : (Val.pair v1 v2).size <= dv * X) :
    FRuns prog env (KopS17.fFst e) v1 (r + (k + 20 * de + 26 * dv) * X) :=
  (FRuns.matchPairX h (FRuns.varX 0 rfl he) hv).mono (by rw [Nat.add_zero]; exact Nat.le_refl _)

/-- Scaled `FRuns` rule for `fSnd`. -/
theorem FRuns.fSndX {prog env e v1 v2 r k de dv X}
    (h : FRuns prog env e (.pair v1 v2) (r + k * X))
    (he : envSize (v1 :: v2 :: env) <= de * X) (hv : (Val.pair v1 v2).size <= dv * X) :
    FRuns prog env (KopS17.fSnd e) v2 (r + (k + 20 * de + 26 * dv) * X) :=
  (FRuns.matchPairX h (FRuns.varX 1 rfl he) hv).mono (by rw [Nat.add_zero]; exact Nat.le_refl _)

/-- Scaled `FRuns` rule for `fOr`. -/
theorem FRuns.fOrX {prog env a b ba bb r1 r2 k1 k2 X}
    (ha : FRuns prog env a (encBool ba) (r1 + k1 * X))
    (hb : ba = false -> FRuns prog env b (encBool bb) (r2 + k2 * X))
    (hX : 1 <= X) :
    FRuns prog env (KopS17.fOr a b) (encBool (ba || bb)) ((r1 + r2) + (k1 + k2 + 81) * X) := by
  cases ba with
  | false =>
    exact (FRuns.matchNilX ha (hb rfl) hX).mono (Nat.add_le_add_left
      (Nat.mul_le_mul_right X (Nat.add_le_add_left (by decide : 1 <= 81) (k1 + k2))) (r1 + r2))
  | true =>
    have hbool : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos (c := 3) hX
    refine (FRuns.matchPairX ha (FRuns.fTrueX hX) hbool).mono ?_
    rw [Nat.add_zero]
    exact Nat.add_le_add (Nat.le_add_right r1 r2) (Nat.mul_le_mul_right X (by
      change k1 + 3 + 78 <= k1 + k2 + 81
      rw [Nat.add_assoc k1 3 78]
      exact Nat.add_le_add_right (Nat.le_add_right k1 k2) 81))

/-- Helper: `envSize (v :: env) <= (a + b) * X` from `v.size <= a * X` and `envSize env <= b * X`. -/
theorem envSize_cons_le {v : Val} {env : List Val} {a b X : Nat}
    (hv : v.size <= a * X) (he : envSize env <= b * X) : envSize (v :: env) <= (a + b) * X :=
  lin_add_le hv he

/-- Helper: `envSize [v] <= a * X` from `v.size <= a * X`. -/
theorem envSize_single_le {v : Val} {a X : Nat} (hv : v.size <= a * X) : envSize [v] <= a * X := by
  simp only [envSize, Nat.add_zero]; exact hv

/-- Helper: `(Val.pair a b).size <= (ca + cb + 1) * X` from component bounds. -/
theorem pair_size_le_X {a b : Val} {ca cb X : Nat}
    (ha : a.size <= ca * X) (hb : b.size <= cb * X) (hX : 1 <= X) :
    (Val.pair a b).size <= (ca + cb + 1) * X :=
  lin_add_le (lin_add_le ha hb) (by rw [Nat.one_mul]; exact hX)

/-! ## Section 3: Pure `Val` Operations and Standard `FExpr` Library (`prog[1..19]`) -/

/-- Pure `Val` list append matching `encList f (xs ++ ys)`. -/
def valAppend : Val -> Val -> Val
  | .nil, ys => ys
  | .pair x xs, ys => .pair x (valAppend xs ys)

/-- `valAppend` commutes with `encList`. -/
theorem valAppend_encList {alpha : Type} (f : alpha -> Val) :
    forall xs ys : List alpha, valAppend (encList f xs) (encList f ys) = encList f (xs ++ ys)
  | [], _ => rfl
  | x :: xs, ys => congrArg (Val.pair (f x)) (valAppend_encList f xs ys)

/-- Size of `valAppend xs ys` is bounded by `xs.size + ys.size`. -/
theorem valAppend_size_le : forall xs ys : Val, (valAppend xs ys).size <= xs.size + ys.size
  | .nil, ys => Nat.le_add_left ys.size 1
  | .pair x xs, ys => by
    simp only [valAppend, Val.size]
    have h1 := Nat.add_le_add_right (Nat.add_le_add_left (valAppend_size_le xs ys) x.size) 1
    rw [<- Nat.add_assoc x.size xs.size ys.size, Nat.add_assoc (x.size + xs.size) ys.size 1,
      Nat.add_comm ys.size 1, <- Nat.add_assoc (x.size + xs.size) 1 ys.size] at h1
    exact h1

/-- Pure `Val` list membership test. -/
def valMem (x : Val) : Val -> Bool
  | .nil => false
  | .pair y ys => decide (x = y) || valMem x ys

/-- `valMem` coincides with `memBool` under any injective encoding `f`. -/
theorem valMem_encList {alpha : Type} [DecidableEq alpha] {f : alpha -> Val}
    (hf : forall {a b}, f a = f b -> a = b) (x : alpha) :
    forall xs : List alpha, valMem (f x) (encList f xs) = memBool x xs
  | [] => rfl
  | y :: ys => by
    simp only [encList, valMem, memBool, valMem_encList hf x ys]
    congr 1
    cases hd : decide (x = y) with
    | true => rw [of_decide_eq_true hd]; exact decide_eq_true rfl
    | false => exact decide_eq_false (fun h => of_decide_eq_false hd (hf h))

/-- Pure `Val` list deduplication preserving last occurrences. -/
def valDedup : Val -> Val
  | .nil => .nil
  | .pair x xs => let r := valDedup xs; if valMem x r then r else .pair x r

/-- `valDedup` coincides with `dedupList` under any injective encoding `f`. -/
theorem valDedup_encList {alpha : Type} [DecidableEq alpha] {f : alpha -> Val}
    (hf : forall {a b}, f a = f b -> a = b) :
    forall xs : List alpha, valDedup (encList f xs) = encList f (dedupList xs)
  | [] => rfl
  | x :: xs => by
    simp only [encList, valDedup, dedupList, valDedup_encList hf xs, valMem_encList hf]
    cases memBool x (dedupList xs) <;> rfl

/-- Size of `valDedup xs` is at most `xs.size`. -/
theorem valDedup_size_le : forall xs : Val, (valDedup xs).size <= xs.size
  | .nil => Nat.le_refl 1
  | .pair x xs => by
    unfold valDedup; dsimp only
    have ih := valDedup_size_le xs
    cases valMem x (valDedup xs) with
    | true =>
      simp only [ite_true, Val.size]
      exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))
    | false =>
      simp only [Bool.false_eq_true, ite_false, Val.size]
      exact Nat.add_le_add_right (Nat.add_le_add_left ih x.size) 1

/-- Pure `Val` index lookup returning `Option Nat`. -/
def valIdxOf (x : Val) : Val -> Option Nat
  | .nil => none
  | .pair y ys => if x = y then some 0 else match valIdxOf x ys with | some j => some (j + 1) | none => none

/-- `valIdxOf` coincides with `idxOf?` under any injective encoding `f`. -/
theorem valIdxOf_encList {alpha : Type} [DecidableEq alpha] {f : alpha -> Val}
    (hf : forall {a b}, f a = f b -> a = b) (x : alpha) :
    forall xs : List alpha, valIdxOf (f x) (encList f xs) = idxOf? x xs
  | [] => rfl
  | y :: ys => by
    simp only [encList, valIdxOf, idxOf?, valIdxOf_encList hf x ys]
    cases hd : decide (x = y) with
    | true =>
      have e := of_decide_eq_true hd
      rw [ite_of_true (congrArg f e), ite_of_true e]
    | false =>
      have hne := of_decide_eq_false hd
      rw [ite_of_false (fun h => hne (hf h)), ite_of_false hne]
      rfl

/-- Any index returned by `valIdxOf x xs` is strictly below `xs.size`. -/
theorem valIdxOf_some_lt (x : Val) :
    forall {xs : Val} {j : Nat}, valIdxOf x xs = some j -> j < xs.size
  | .nil, _, h => nomatch h
  | .pair y ys, j, h => by
    unfold valIdxOf at h
    cases hd : decide (x = y) with
    | true =>
      rw [ite_of_true (of_decide_eq_true hd)] at h; cases Option.some.inj h; exact Val.size_pos _
    | false =>
      rw [ite_of_false (of_decide_eq_false hd)] at h
      cases hs : valIdxOf x ys with
      | none => rw [hs] at h; cases h
      | some k =>
        rw [hs] at h; cases Option.some.inj h
        simp only [Val.size]
        exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le (valIdxOf_some_lt x hs) (Nat.le_add_left ys.size y.size))

/-- Pure `Val` nth element with default `defVal`. -/
def valNthDef (defVal : Val) : Val -> Nat -> Val
  | .nil, _ => defVal
  | .pair x _, 0 => x
  | .pair _ xs, n + 1 => valNthDef defVal xs n

/-- `valNthDef` coincides with `List.getD` under `encList`. -/
theorem valNthDef_encList {alpha : Type} (f : alpha -> Val) (d : alpha) :
    forall (xs : List alpha) (n : Nat), valNthDef (f d) (encList f xs) n = f (xs.getD n d)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => valNthDef_encList f d xs n

/-- Pure `Val` association-list lookup with default `defVal`. -/
def valLookupDef (k defVal : Val) : Val -> Val
  | .nil => defVal
  | .pair (.pair k0 v0) rest => if k = k0 then v0 else valLookupDef k defVal rest
  | .pair .nil rest => valLookupDef k defVal rest

/-- Pure `Val` list length. -/
def valLen : Val -> Nat
  | .nil => 0
  | .pair _ xs => valLen xs + 1

/-- `valLen` equals `List.length` on `encList`. -/
theorem valLen_encList {alpha : Type} (f : alpha -> Val) :
    forall xs : List alpha, valLen (encList f xs) = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (valLen_encList f xs)

/-- `valLen xs < xs.size` for every `xs : Val`. -/
theorem valLen_lt_size : forall xs : Val, valLen xs < xs.size
  | .nil => Nat.zero_lt_one
  | .pair x xs => by
    simp only [valLen, Val.size]
    exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le (valLen_lt_size xs) (Nat.le_add_left xs.size x.size))

/-- Pure `Val` mapping of `Val.pair x` over a list `xss`. -/
def valMapCons (x : Val) : Val -> Val
  | .nil => .nil
  | .pair hd tl => .pair (.pair x hd) (valMapCons x tl)

/-- `valMapCons` commutes with `encList`. -/
theorem valMapCons_encList {alpha : Type} (f : alpha -> Val) (x : alpha) :
    forall xss : List (List alpha),
      valMapCons (f x) (encList (encList f) xss) = encList (encList f) (xss.map (fun xs => x :: xs))
  | [] => rfl
  | xs :: xss => congrArg (Val.pair (Val.pair (f x) (encList f xs))) (valMapCons_encList f x xss)

/-- Size bound on `valMapCons x xss`. -/
theorem valMapCons_size_le (x : Val) :
    forall xss : Val, (valMapCons x xss).size <= (x.size + 1) * xss.size
  | .nil => by simp only [valMapCons, Val.size, Nat.mul_one]; exact Nat.le_add_left 1 x.size
  | .pair hd tl => by
    simp only [valMapCons, Val.size]
    have ih := valMapCons_size_le x tl
    have h1 : (x.size + hd.size + 1) + (valMapCons x tl).size + 1 <=
        (x.size + hd.size + 1) + (x.size + 1) * tl.size + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_left ih _) 1
    have h2 : x.size + hd.size + 1 + 1 <= (x.size + 1) * (hd.size + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
      have hxh : x.size <= x.size * hd.size := const_le_mul_of_pos hd.size_pos
      have hsum := Nat.add_le_add_right (Nat.add_le_add_right hxh hd.size) (x.size + 1)
      have heq : x.size + hd.size + 1 + 1 <= x.size + hd.size + (x.size + 1) := by
        rw [Nat.add_assoc (x.size + hd.size) 1 1]
        exact Nat.add_le_add_left (Nat.add_le_add_right x.size_pos 1) _
      exact Nat.le_trans heq hsum
    have h3 : (x.size + hd.size + 1) + (x.size + 1) * tl.size + 1 =
        (x.size + hd.size + 1 + 1) + (x.size + 1) * tl.size := by
      rw [Nat.add_assoc (x.size + hd.size + 1), Nat.add_comm ((x.size + 1) * tl.size) 1,
        <- Nat.add_assoc (x.size + hd.size + 1) 1]
    have h4 : (x.size + 1) * (hd.size + 1) + (x.size + 1) * tl.size =
        (x.size + 1) * (hd.size + tl.size + 1) := by
      rw [<- Nat.mul_add, Nat.add_assoc hd.size 1 tl.size, Nat.add_comm 1 tl.size, <- Nat.add_assoc hd.size tl.size 1]
    rw [h3] at h1
    exact Nat.le_trans h1 (by rw [<- h4]; exact Nat.add_le_add_right h2 _)

/-- Pure `Val` range flatMap matching `enumRange`. -/
def valEnumRange (sub : Val) : Nat -> Nat -> Val
  | _, 0 => .nil
  | cur, rem + 1 => valAppend (valMapCons (encNat cur) sub) (valEnumRange sub (cur + 1) rem)

/-- `valEnumRange` coincides with `(List.range rem).flatMap` shifted by `cur`. -/
theorem valEnumRange_encList (sub : List (List Nat)) :
    forall (rem cur : Nat),
      valEnumRange (encList (encList encNat) sub) cur rem =
        encList (encList encNat) ((List.range rem).flatMap (fun k => sub.map (fun xs => (cur + k) :: xs)))
  | 0, _ => rfl
  | r + 1, cur => by
    unfold valEnumRange
    rw [valMapCons_encList, valEnumRange_encList sub r (cur + 1), valAppend_encList]
    have hr : List.range (r + 1) = 0 :: (List.range r).map Nat.succ := by
      have haux : forall n, List.range (n + 1) = 0 :: (List.range n).map Nat.succ := by
        intro n; induction n with
        | zero => rfl
        | succ m ih =>
          conv => lhs; rw [List.range_succ, ih]
          conv => rhs; rw [List.range_succ, List.map_append, List.map_singleton]
          rfl
      exact haux r
    rw [hr, List.flatMap_cons, List.flatMap_map]
    have hfun : (fun k => sub.map (fun xs => (cur + 1 + k) :: xs)) =
        (fun a => sub.map (fun xs => (cur + a.succ) :: xs)) := by
      funext k; simp only [Nat.add_succ, Nat.succ_add]
    have h0 : (fun xs => cur :: xs) = (fun xs => (cur + 0) :: xs) := by
      funext xs; simp only [Nat.add_zero]
    rw [hfun, h0]

/-- Size bound on `valEnumRange sub cur rem`. -/
theorem valEnumRange_size_le (sub : Val) :
    forall (rem cur : Nat),
      (valEnumRange sub cur rem).size <= rem * ((2 * (cur + rem) + 2) * sub.size) + 1
  | 0, _ => by simp [valEnumRange, Val.size]
  | r + 1, cur => by
    unfold valEnumRange
    let W := (2 * (cur + (r + 1)) + 2) * sub.size
    have h1 := valAppend_size_le (valMapCons (encNat cur) sub) (valEnumRange sub (cur + 1) r)
    have h2 : (valMapCons (encNat cur) sub).size <= W := by
      refine Nat.le_trans (valMapCons_size_le (encNat cur) sub) (Nat.mul_le_mul_right sub.size ?_)
      rw [encNat_size]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right cur (r + 1))) 2
    have h3 := valEnumRange_size_le sub r (cur + 1)
    have hsum : cur + 1 + r = cur + (r + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 r]
    rw [hsum] at h3
    change (valAppend (valMapCons (encNat cur) sub) (valEnumRange sub (cur + 1) r)).size <= (r + 1) * W + 1
    have h4 : W + (r * W + 1) = (r + 1) * W + 1 := by
      rw [<- Nat.add_assoc, Nat.add_comm W (r * W), <- Nat.succ_mul]
    exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add h2 h3) (Nat.le_of_eq h4))

/-- Function `1`: structural equality `valEq(pair a b) = encBool (decide (a = b))`. -/
def bodyValEq : FExpr :=
  .matchPair (.var 0) fFalse
    (.matchPair (.var 0)
      (.matchPair (.var 1) fTrue fFalse)
      (.matchPair (.var 3)
        fFalse
        (.matchPair (.call 1 (.pair (.var 2) (.var 0)))
          fFalse
          (.call 1 (.pair (.var 5) (.var 3))))))

/-- Function `2`: list append `listAppend(pair xs ys) = valAppend xs ys`. -/
def bodyListAppend : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 0)
      (.var 1)
      (.pair (.var 0) (.call 2 (.pair (.var 1) (.var 3)))))

/-- Function `3`: list membership `listMem(pair x xs) = encBool (valMem x xs)`. -/
def bodyListMem : FExpr :=
  .matchPair (.var 0) fFalse
    (.matchPair (.var 1)
      fFalse
      (fOr (.call 1 (.pair (.var 2) (.var 0)))
           (.call 3 (.pair (.var 2) (.var 1)))))

/-- Function `4`: list deduplication `listDedup(xs) = valDedup xs`. -/
def bodyListDedup : FExpr :=
  .matchPair (.var 0)
    .nil
    (.letE (.call 4 (.var 1))
      (.matchPair (.call 3 (.pair (.var 1) (.var 0)))
        (.pair (.var 1) (.var 0))
        (.var 2)))

/-- Function `5`: 0-based index lookup `listIdxOf(pair x xs) = encOpt encNat (valIdxOf x xs)`. -/
def bodyListIdxOf : FExpr :=
  .matchPair (.var 0) fZero
    (.matchPair (.var 1)
      fZero
      (.matchPair (.call 1 (.pair (.var 2) (.var 0)))
        (.matchPair (.call 5 (.pair (.var 2) (.var 1)))
          fZero
          (fSucc (fSucc (.var 1))))
        (fSucc fZero)))

/-- Function `6`: nth element with default `listNthDef(pair xs (pair n defVal))`. -/
def bodyListNthDef : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 1) .nil
      (.matchPair (.var 2)
        (.var 1)
        (.matchPair (.var 2)
          (.var 0)
          (.call 6 (.pair (.var 3) (.pair (.var 1) (.var 5)))))))

/-- Function `7`: association lookup `listLookupDef(pair k (pair kvs defVal))`. -/
def bodyListLookupDef : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 1) .nil
      (.matchPair (.var 0)
        (.var 1)
        (.matchPair (.var 0)
          (.call 7 (.pair (.var 4) (.pair (.var 1) (.var 3))))
          (.matchPair (.call 1 (.pair (.var 6) (.var 0)))
            (.call 7 (.pair (.var 6) (.pair (.var 3) (.var 5))))
            (.var 3)))))

/-- Function `8`: list length `listLen(xs) = encNat (valLen xs)`. -/
def bodyListLen : FExpr :=
  .matchPair (.var 0) fZero (fSucc (.call 8 (.var 1)))

/-- Function `9`: unary addition `natAdd(pair (encNat a) (encNat b)) = encNat (a + b)`. -/
def bodyNatAdd : FExpr :=
  .matchPair (.var 0) fZero
    (.matchPair (.var 0)
      (.var 1)
      (fSucc (.call 9 (.pair (.var 1) (.var 3)))))

/-- Function `10`: unary multiplication `natMul(pair (encNat a) (encNat b)) = encNat (a * b)`. -/
def bodyNatMul : FExpr :=
  .matchPair (.var 0) fZero
    (.matchPair (.var 0)
      fZero
      (.call 9 (.pair (.var 3) (.call 10 (.pair (.var 1) (.var 3))))))

/-- Function `11`: unary exponentiation `natPow(pair (encNat b) (encNat e)) = encNat (b ^ e)`. -/
def bodyNatPow : FExpr :=
  .matchPair (.var 0) (fSucc fZero)
    (.matchPair (.var 1)
      (fSucc fZero)
      (.call 10 (.pair (.var 2) (.call 11 (.pair (.var 2) (.var 1))))))

/-- Function `12`: unary strict comparison `natLt(pair (encNat a) (encNat b))`. -/
def bodyNatLt : FExpr :=
  .matchPair (.var 0) fFalse
    (.matchPair (.var 1)
      fFalse
      (.matchPair (.var 2)
        fTrue
        (.call 12 (.pair (.var 1) (.var 3)))))

/-- Function `13`: unary saturating subtraction `natSub(pair (encNat a) (encNat b))`. -/
def bodyNatSub : FExpr :=
  .matchPair (.var 0) fZero
    (.matchPair (.var 1)
      (.var 0)
      (.matchPair (.var 2)
        fZero
        (.call 13 (.pair (.var 1) (.var 3)))))

/-- Function `14`: unary division-modulo `natDivMod(pair a b) = pair (a / b) (a % b)`. -/
def bodyNatDivMod : FExpr :=
  .matchPair (.var 0) (.pair fZero fZero)
    (.matchPair (.var 1)
      (.pair fZero (.var 0))
      (.matchPair (.call 12 (.pair (.var 2) (.var 3)))
        (.letE (.call 14 (.pair (.call 13 (.pair (.var 2) (.var 3))) (.var 3)))
          (.matchPair (.var 0) (.pair fZero fZero)
            (.pair (fSucc (.var 0)) (.var 1))))
        (.pair fZero (.var 4))))

/-- Function `15`: repeated division `divPow(pair code (pair base j)) = code / base ^ j`. -/
def bodyDivPow : FExpr :=
  .matchPair (.var 0) fZero
    (.matchPair (.var 1) fZero
      (.matchPair (.var 1)
        (.var 2)
        (.call 15 (.pair (fFst (.call 14 (.pair (.var 4) (.var 2))))
                         (.pair (.var 2) (.var 1))))))

/-- Function `16`: base-`b` digit extraction `getDigit(pair base (pair code j))`. -/
def bodyGetDigit : FExpr :=
  .matchPair (.var 0) fZero
    (.matchPair (.var 1) fZero
      (fSnd (.call 14 (.pair (.call 15 (.pair (.var 0) (.pair (.var 2) (.var 1)))) (.var 2)))))

/-- Function `17`: cons `x` onto every list in `xss`. -/
def bodyMapCons : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 1)
      .nil
      (.pair (.pair (.var 2) (.var 0)) (.call 17 (.pair (.var 2) (.var 1)))))

/-- Function `18`: range flatMap `enumRange(pair cur (pair rem sub))`. -/
def bodyEnumRange : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 1) .nil
      (.matchPair (.var 0)
        .nil
        (.call 2 (.pair (.call 17 (.pair (.var 4) (.var 3)))
                        (.call 18 (.pair (fSucc (.var 4)) (.pair (.var 1) (.var 3))))))))

/-- Function `19`: Cartesian product enumeration `enumNatList(bounds)`. -/
def bodyEnumNatList : FExpr :=
  .matchPair (.var 0)
    (.pair .nil .nil)
    (.call 18 (.pair fZero (.pair (.var 0) (.call 19 (.var 1)))))

/-- The 19 standard library `FExpr` function bodies placed at indices `1..19`. -/
def stdLibFns : List FExpr :=
  [ bodyValEq, bodyListAppend, bodyListMem, bodyListDedup, bodyListIdxOf,
    bodyListNthDef, bodyListLookupDef, bodyListLen, bodyNatAdd, bodyNatMul,
    bodyNatPow, bodyNatLt, bodyNatSub, bodyNatDivMod, bodyDivPow,
    bodyGetDigit, bodyMapCons, bodyEnumRange, bodyEnumNatList ]

/-- Predicate certifying that `prog` hosts all 19 standard library functions at indices `1..19`. -/
structure HasStdLib (prog : List FExpr) : Prop where
  -- Slot 1: `bodyValEq`.
  h1 : prog[1]? = some bodyValEq
  -- Slot 2: `bodyListAppend`.
  h2 : prog[2]? = some bodyListAppend
  -- Slot 3: `bodyListMem`.
  h3 : prog[3]? = some bodyListMem
  -- Slot 4: `bodyListDedup`.
  h4 : prog[4]? = some bodyListDedup
  -- Slot 5: `bodyListIdxOf`.
  h5 : prog[5]? = some bodyListIdxOf
  -- Slot 6: `bodyListNthDef`.
  h6 : prog[6]? = some bodyListNthDef
  -- Slot 7: `bodyListLookupDef`.
  h7 : prog[7]? = some bodyListLookupDef
  -- Slot 8: `bodyListLen`.
  h8 : prog[8]? = some bodyListLen
  -- Slot 9: `bodyNatAdd`.
  h9 : prog[9]? = some bodyNatAdd
  -- Slot 10: `bodyNatMul`.
  h10 : prog[10]? = some bodyNatMul
  -- Slot 11: `bodyNatPow`.
  h11 : prog[11]? = some bodyNatPow
  -- Slot 12: `bodyNatLt`.
  h12 : prog[12]? = some bodyNatLt
  -- Slot 13: `bodyNatSub`.
  h13 : prog[13]? = some bodyNatSub
  -- Slot 14: `bodyNatDivMod`.
  h14 : prog[14]? = some bodyNatDivMod
  -- Slot 15: `bodyDivPow`.
  h15 : prog[15]? = some bodyDivPow
  -- Slot 16: `bodyGetDigit`.
  h16 : prog[16]? = some bodyGetDigit
  -- Slot 17: `bodyMapCons`.
  h17 : prog[17]? = some bodyMapCons
  -- Slot 18: `bodyEnumRange`.
  h18 : prog[18]? = some bodyEnumRange
  -- Slot 19: `bodyEnumNatList`.
  h19 : prog[19]? = some bodyEnumNatList

/-- Any program of the form `entry :: stdLibFns ++ extra` satisfies `HasStdLib`. -/
theorem hasStdLib_of_prefix (entry : FExpr) (extra : List FExpr) :
    HasStdLib (entry :: stdLibFns ++ extra) :=
  { h1 := rfl, h2 := rfl, h3 := rfl, h4 := rfl, h5 := rfl,
    h6 := rfl, h7 := rfl, h8 := rfl, h9 := rfl, h10 := rfl,
    h11 := rfl, h12 := rfl, h13 := rfl, h14 := rfl, h15 := rfl,
    h16 := rfl, h17 := rfl, h18 := rfl, h19 := rfl }

/-- Scale factor `P = progRetTags prog + 1` (always `>= 1`). -/
def retScale (prog : List FExpr) : Nat := progRetTags prog + 1

/-- `1 <= retScale prog`. -/
theorem one_le_retScale (prog : List FExpr) : 1 <= retScale prog := Nat.succ_le_succ (Nat.zero_le _)

/-- `progRetTags prog <= retScale prog`. -/
theorem progRetTags_le_retScale (prog : List FExpr) : progRetTags prog <= retScale prog := Nat.le_succ _

/-- Lifts `v <= k * S` to `v <= k * (retScale prog * S)`. -/
theorem lift_X (prog : List FExpr) {v S k : Nat} (h : v <= k * S) :
    v <= k * (retScale prog * S) := by
  have h1 : S <= retScale prog * S := by
    rw [Nat.mul_comm]; exact const_le_mul_of_pos (one_le_retScale prog)
  exact Nat.le_trans h (Nat.mul_le_mul_left k h1)

/-- Lifts `c * (P * S)` to `K * P * S ^ d` when `c <= K`, `1 <= S`, `1 <= d`. -/
theorem lin_to_poly {c K P S d : Nat} (hc : c <= K) (hS : 1 <= S) (hd : 1 <= d) :
    c * (P * S) <= K * P * S ^ d := by
  rw [<- Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right P hc) (le_pow_of_pos hS d hd)

/-- Finishes a `0 + c * (P * S) <= K * P * S ^ d` goal. -/
theorem close_base {c K P S d : Nat} (hc : c <= K) (hS : 1 <= S) (hd : 1 <= d) :
    0 + c * (P * S) <= K * P * S ^ d := by
  rw [Nat.zero_add]; exact lin_to_poly hc hS hd

/-- Finishes a `r + c * (P * B) <= K * P * B ^ (k + 1)` goal via `step_poly_bound`. -/
theorem close_step1 {r c K P A B k : Nat} (hAB : A + 1 <= B) (hB : 1 <= B) (hk : 1 <= k)
    (hr : r <= K * P * A ^ (k + 1)) (hc : c <= K) :
    r + c * (P * B) <= K * P * B ^ (k + 1) :=
  step_poly_bound (K := K * P) k hAB hr (lin_to_poly hc hB hk)

/-- Finishes a `r1 + r2 + c * (P * B) <= K * P * B ^ (k + 1)` goal with one recursive call and one subcall. -/
theorem close_step2 {r1 r2 c K K2 P A B k : Nat} (hAB : A + 1 <= B) (hB : 1 <= B) (hk : 1 <= k)
    (hr1 : r1 <= K * P * A ^ (k + 1)) (hr2 : r2 <= K2 * P * B ^ k) (hc : K2 + c <= K) :
    r1 + r2 + c * (P * B) <= K * P * B ^ (k + 1) := by
  rw [Nat.add_assoc]
  refine step_poly_bound (K := K * P) k hAB hr1 ?_
  have h1 := Nat.add_le_add hr2 (lin_to_poly (c := c) (K := c) (P := P) (S := B) (d := k) (Nat.le_refl c) hB hk)
  refine Nat.le_trans h1 ?_
  rw [<- Nat.add_mul, <- Nat.add_mul]
  exact Nat.mul_le_mul_right (B ^ k) (Nat.mul_le_mul_right P hc)

/-- Helper: `(encNat n).size <= 2 * S` whenever `n + 1 <= S`. -/
theorem encNat_size_le_two {n S : Nat} (h : n + 1 <= S) : (encNat n).size <= 2 * S := by
  rw [encNat_size]
  have h1 : 2 * (n + 1) <= 2 * S := Nat.mul_le_mul_left 2 h
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.le_trans (Nat.add_le_add_left (by decide : 1 <= 2) (2 * n)) h1

/-! ## Section 4: Correctness and Polynomial Cost Bounds for `prog[1..8]` -/

/-- Correctness and quadratic cost bound for `bodyValEq` (`prog[1]`). -/
theorem valEq_runs {prog : List FExpr} (hlib : HasStdLib prog) :
    forall a b : Val,
      FRuns prog [.pair a b] bodyValEq (encBool (decide (a = b)))
        (2000 * retScale prog * (a.size + b.size) ^ 2) := by
  let P := retScale prog
  have hP : 1 <= P := one_le_retScale prog
  intro a
  induction a with
  | nil =>
    intro b
    let S := Val.nil.size + b.size; let X := P * S
    have hS : 1 <= S := Nat.le_trans (Nat.le_refl 1) (Nat.le_add_right 1 b.size)
    have hX : 1 <= X := Nat.mul_pos hP hS
    have ha : Val.nil.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_right _ _)
    have hb : b.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_left _ _)
    have hp0 : (Val.pair .nil b).size <= 3 * X := pair_size_le_X ha hb hX
    have he0 : envSize [.pair .nil b] <= 3 * X := envSize_single_le hp0
    have he1 : envSize [.nil, b, .pair .nil b] <= 5 * X := envSize_cons_le ha (envSize_cons_le hb he0)
    cases b with
    | nil =>
      exact (FRuns.matchPairX (FRuns.varX 0 rfl he0)
        (FRuns.matchNilX (FRuns.varX 0 rfl he1)
          (FRuns.matchNilX (FRuns.varX 1 rfl he1) (FRuns.fTrueX hX) hX) hX) hp0).mono
        (close_base (d := 2) (by decide) hS (by decide))
    | pair b1 b2 =>
      exact (FRuns.matchPairX (FRuns.varX 0 rfl he0)
        (FRuns.matchNilX (FRuns.varX 0 rfl he1)
          (FRuns.matchPairX (FRuns.varX 1 rfl he1) (FRuns.fFalseX hX) hb) hX) hp0).mono
        (close_base (d := 2) (by decide) hS (by decide))
  | pair a1 a2 ih1 ih2 =>
    intro b
    let S := (Val.pair a1 a2).size + b.size; let X := P * S
    have hS : 1 <= S := Nat.le_trans (Val.size_pos _) (Nat.le_add_right _ _)
    have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have ha : (Val.pair a1 a2).size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_right _ _)
    have ha1 : a1.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) ha
    have ha2 : a2.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) ha
    have hb : b.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_left _ _)
    have hp0 : (Val.pair (.pair a1 a2) b).size <= 3 * X := pair_size_le_X ha hb hX
    have he0 : envSize [.pair (.pair a1 a2) b] <= 3 * X := envSize_single_le hp0
    have he1 : envSize [.pair a1 a2, b, .pair (.pair a1 a2) b] <= 5 * X :=
      envSize_cons_le ha (envSize_cons_le hb he0)
    have he2 : envSize [a1, a2, .pair a1 a2, b, .pair (.pair a1 a2) b] <= 7 * X :=
      envSize_cons_le ha1 (envSize_cons_le ha2 he1)
    cases b with
    | nil =>
      exact (FRuns.matchPairX (FRuns.varX 0 rfl he0)
        (FRuns.matchPairX (FRuns.varX 0 rfl he1)
          (FRuns.matchNilX (FRuns.varX 3 rfl he2) (FRuns.fFalseX hX) hX) ha) hp0).mono
        (close_base (d := 2) (by decide) hS (by decide))
    | pair b1 b2 =>
      let S1 := a1.size + b1.size; let S2 := a2.size + b2.size
      have hS_split : S1 + S2 + 1 <= S := by
        dsimp only [S1, S2, S, Val.size]
        have heq : (a1.size + b1.size) + (a2.size + b2.size) + 2 =
            (a1.size + a2.size + 1) + (b1.size + b2.size + 1) := by
          rw [Nat.add_assoc a1.size b1.size (a2.size + b2.size), <- Nat.add_assoc b1.size a2.size b2.size,
            Nat.add_comm b1.size a2.size, Nat.add_assoc a2.size b1.size b2.size,
            <- Nat.add_assoc a1.size a2.size (b1.size + b2.size),
            Nat.add_assoc (a1.size + a2.size) (b1.size + b2.size) 2]
          change a1.size + a2.size + (b1.size + b2.size + (1 + 1)) = _
          rw [<- Nat.add_assoc (b1.size + b2.size) 1 1, Nat.add_comm (b1.size + b2.size + 1) 1,
            <- Nat.add_assoc (a1.size + a2.size) 1 (b1.size + b2.size + 1)]
        rw [<- heq]; exact Nat.le_succ _
      have hb1 : b1.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) hb
      have hb2 : b2.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hb
      have he3 : envSize [b1, b2, a1, a2, .pair a1 a2, .pair b1 b2, .pair (.pair a1 a2) (.pair b1 b2)] <= 9 * X :=
        envSize_cons_le hb1 (envSize_cons_le hb2 he2)
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have he4 : envSize [.nil, .nil, b1, b2, a1, a2, .pair a1 a2, .pair b1 b2,
          .pair (.pair a1 a2) (.pair b1 b2)] <= 11 * X := envSize_cons_le hnil (envSize_cons_le hnil he3)
      have hp1 : (Val.pair a1 b1).size <= 1 * X := lift_X prog (by
        rw [Nat.one_mul]; exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right S1 S2) 1) hS_split)
      have hp2 : (Val.pair a2 b2).size <= 1 * X := lift_X prog (by
        rw [Nat.one_mul]; exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left S2 S1) 1) hS_split)
      have hbool : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos (c := 3) hX
      have hc1 := FRuns.callX hlib.h1 (FRuns.pairX (FRuns.varX 0 rfl he3) (FRuns.varX 2 rfl he3) hX) (ih1 b1) hp1 hR
      cases h1 : decide (a1 = b1) with
      | false =>
        have hne : decide (Val.pair a1 a2 = Val.pair b1 b2) = false :=
          decide_eq_false (fun e => by injection e with e1 _; exact of_decide_eq_false h1 e1)
        rw [hne]; rw [h1] at hc1
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
          (FRuns.matchPairX (FRuns.varX 3 rfl he2) (FRuns.matchNilX hc1 (FRuns.fFalseX hX) hX) hb) ha) hp0).mono ?_
        simp only [Nat.zero_add, Nat.add_zero]
        have hlin : (60 + (100 + (140 + (180 + 180 + 1 + 16 * 1 + 2 + 1 + 1) + 26 * 1) + 26 * 1) + 26 * 3) * X <=
            2000 * P * S := by
          rw [Nat.mul_assoc 2000 P S]; exact Nat.mul_le_mul_right X (by decide)
        exact Nat.le_trans (Nat.add_le_add_left hlin _) (by
          rw [<- Nat.mul_add]
          exact Nat.mul_le_mul_left (2000 * P) (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ (S2 ^ 2)) S)
            (sq_add_sq_add_le_sq hS_split)))
      | true =>
        have heq1 := of_decide_eq_true h1
        have hdec : decide (Val.pair a1 a2 = Val.pair b1 b2) = decide (a2 = b2) := by
          subst heq1
          cases hd2 : decide (a2 = b2) with
          | true => rw [of_decide_eq_true hd2]; exact decide_eq_true rfl
          | false => exact decide_eq_false (fun e => by injection e with _ e2; exact of_decide_eq_false hd2 e2)
        rw [hdec]; rw [h1] at hc1
        have hc2 := FRuns.callX hlib.h1 (FRuns.pairX (FRuns.varX 3 rfl he4) (FRuns.varX 5 rfl he4) hX) (ih2 b2) hp2 hR
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
          (FRuns.matchPairX (FRuns.varX 3 rfl he2) (FRuns.matchPairX hc1 hc2 hbool) hb) ha) hp0).mono ?_
        simp only [Nat.zero_add, Nat.add_zero]
        have hlin : (60 + (100 + (140 + (180 + 180 + 1 + 16 * 1 + 2 + (220 + 220 + 1 + 16 * 1 + 2) + 26 * 3) +
            26 * 1) + 26 * 1) + 26 * 3) * X <= 2000 * P * S := by
          rw [Nat.mul_assoc 2000 P S]; exact Nat.mul_le_mul_right X (by decide)
        exact Nat.le_trans (Nat.add_le_add_left hlin _) (by
          rw [<- Nat.mul_add, <- Nat.mul_add]
          exact Nat.mul_le_mul_left (2000 * P) (sq_add_sq_add_le_sq hS_split))

/-- Correctness and quadratic cost bound for `bodyListAppend` (`prog[2]`). -/
theorem listAppend_runs {prog : List FExpr} (hlib : HasStdLib prog) :
    forall xs ys : Val,
      FRuns prog [.pair xs ys] bodyListAppend (valAppend xs ys)
        (2000 * retScale prog * (xs.size + ys.size) ^ 2) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro xs
  induction xs with
  | nil =>
    intro ys
    let S := Val.nil.size + ys.size; let X := P * S
    have hS : 1 <= S := Nat.le_trans (Nat.le_refl 1) (Nat.le_add_right 1 ys.size)
    have hX : 1 <= X := Nat.mul_pos hP hS
    have hx : Val.nil.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_right _ _)
    have hy : ys.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_left _ _)
    have hp0 : (Val.pair .nil ys).size <= 3 * X := pair_size_le_X hx hy hX
    have he0 : envSize [.pair .nil ys] <= 3 * X := envSize_single_le hp0
    have he1 : envSize [.nil, ys, .pair .nil ys] <= 5 * X := envSize_cons_le hx (envSize_cons_le hy he0)
    exact (FRuns.matchPairX (FRuns.varX 0 rfl he0)
      (FRuns.matchNilX (FRuns.varX 0 rfl he1) (FRuns.varX 1 rfl he1) hX) hp0).mono
      (close_base (d := 2) (by decide) hS (by decide))
  | pair x xs' _ ih =>
    intro ys
    let S := (Val.pair x xs').size + ys.size; let S' := xs'.size + ys.size; let X := P * S
    have hS : 1 <= S := Nat.le_trans (Val.size_pos _) (Nat.le_add_right _ _)
    have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have hstep : S' + 1 <= S := by
      dsimp only [S', S, Val.size]
      rw [Nat.add_assoc x.size xs'.size 1, Nat.add_comm x.size (xs'.size + 1),
        Nat.add_assoc (xs'.size + 1) x.size ys.size, Nat.add_comm x.size ys.size,
        <- Nat.add_assoc (xs'.size + 1) ys.size x.size, Nat.add_assoc xs'.size 1 ys.size,
        Nat.add_comm 1 ys.size, <- Nat.add_assoc xs'.size ys.size 1]
      exact Nat.le_add_right _ _
    have hxs : (Val.pair x xs').size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_right _ _)
    have hx : x.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) hxs
    have hxs' : xs'.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hxs
    have hy : ys.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_left _ _)
    have hp0 : (Val.pair (.pair x xs') ys).size <= 3 * X := pair_size_le_X hxs hy hX
    have he0 : envSize [.pair (.pair x xs') ys] <= 3 * X := envSize_single_le hp0
    have he1 : envSize [.pair x xs', ys, .pair (.pair x xs') ys] <= 5 * X :=
      envSize_cons_le hxs (envSize_cons_le hy he0)
    have he2 : envSize [x, xs', .pair x xs', ys, .pair (.pair x xs') ys] <= 7 * X :=
      envSize_cons_le hx (envSize_cons_le hxs' he1)
    have hp1 : (Val.pair xs' ys).size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact hstep)
    have hc := FRuns.callX hlib.h2 (FRuns.pairX (FRuns.varX 3 rfl he2) (FRuns.varX 1 rfl he2) hX) (ih ys) hp1 hR
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0)
      (FRuns.matchPairX (FRuns.varX 0 rfl he1) (FRuns.pairX hc (FRuns.varX 0 rfl he2) hX) hxs) hp0).mono ?_
    simp only [Nat.zero_add, Nat.add_zero]
    exact close_step1 hstep hS (Nat.le_refl 1) (Nat.le_refl _) (by decide)

/-- Correctness and cubic cost bound for `bodyListMem` (`prog[3]`). -/
theorem listMem_runs {prog : List FExpr} (hlib : HasStdLib prog) (x : Val) :
    forall xs : Val,
      FRuns prog [.pair x xs] bodyListMem (encBool (valMem x xs))
        (4000 * retScale prog * (x.size + xs.size) ^ 3) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro xs
  induction xs with
  | nil =>
    let S := x.size + Val.nil.size; let X := P * S
    have hS : 1 <= S := Nat.le_trans (Val.size_pos x) (Nat.le_add_right _ _)
    have hX : 1 <= X := Nat.mul_pos hP hS
    have hx : x.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_right _ _)
    have hxs : Val.nil.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_left _ _)
    have hp0 : (Val.pair x .nil).size <= 3 * X := pair_size_le_X hx hxs hX
    have he0 : envSize [.pair x .nil] <= 3 * X := envSize_single_le hp0
    have he1 : envSize [x, .nil, .pair x .nil] <= 5 * X := envSize_cons_le hx (envSize_cons_le hxs he0)
    exact (FRuns.matchPairX (FRuns.varX 0 rfl he0)
      (FRuns.matchNilX (FRuns.varX 1 rfl he1) (FRuns.fFalseX hX) hX) hp0).mono
      (close_base (d := 3) (by decide) hS (by decide))
  | pair y ys _ ih =>
    let S := x.size + (Val.pair y ys).size; let S' := x.size + ys.size; let X := P * S
    have hS : 1 <= S := Nat.le_trans (Val.size_pos x) (Nat.le_add_right _ _)
    have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have hstep : S' + 1 <= S := by
      dsimp only [S', S, Val.size]
      rw [Nat.add_assoc x.size ys.size 1]
      exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_left ys.size y.size) 1) x.size
    have hxy : x.size + y.size <= S := Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) x.size
    have hx : x.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_right _ _)
    have hxs : (Val.pair y ys).size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_left _ _)
    have hy : y.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) hxs
    have hys : ys.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hxs
    have hp0 : (Val.pair x (.pair y ys)).size <= 3 * X := pair_size_le_X hx hxs hX
    have he0 : envSize [.pair x (.pair y ys)] <= 3 * X := envSize_single_le hp0
    have he1 : envSize [x, .pair y ys, .pair x (.pair y ys)] <= 5 * X := envSize_cons_le hx (envSize_cons_le hxs he0)
    have he2 : envSize [y, ys, x, .pair y ys, .pair x (.pair y ys)] <= 7 * X :=
      envSize_cons_le hy (envSize_cons_le hys he1)
    have hp1 : (Val.pair x y).size <= 3 * X := pair_size_le_X hx hy hX
    have hp2 : (Val.pair x ys).size <= 3 * X := pair_size_le_X hx hys hX
    have hc1 := FRuns.callX hlib.h1 (FRuns.pairX (FRuns.varX 0 rfl he2) (FRuns.varX 2 rfl he2) hX)
      (valEq_runs hlib x y) hp1 hR
    have hc2 := FRuns.callX hlib.h3 (FRuns.pairX (FRuns.varX 1 rfl he2) (FRuns.varX 2 rfl he2) hX) ih hp2 hR
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0)
      (FRuns.matchPairX (FRuns.varX 1 rfl he1) (FRuns.fOrX hc1 (fun _ => hc2) hX) hxs) hp0).mono ?_
    simp only [Nat.zero_add, Nat.add_zero]
    rw [Nat.add_comm (2000 * P * (x.size + y.size) ^ 2)]
    exact close_step2 hstep hS (by decide) (Nat.le_refl _)
      (Nat.mul_le_mul_left (2000 * P) (Nat.pow_le_pow_left hxy 2)) (by decide)

/-- Correctness and quartic cost bound for `bodyListDedup` (`prog[4]`). -/
theorem listDedup_runs {prog : List FExpr} (hlib : HasStdLib prog) :
    forall xs : Val,
      FRuns prog [xs] bodyListDedup (valDedup xs) (6000 * retScale prog * xs.size ^ 4) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro xs
  induction xs with
  | nil =>
    let S := Val.nil.size; let X := P * S
    have hS : 1 <= S := Nat.le_refl 1; have hX : 1 <= X := Nat.mul_pos hP hS
    have he0 : envSize [.nil] <= 1 * X := envSize_single_le (lift_X prog (by rw [Nat.one_mul]; exact Nat.le_refl _))
    exact (FRuns.matchNilX (FRuns.varX 0 rfl he0) (FRuns.nilX hX) hX).mono
      (close_base (d := 4) (by decide) hS (by decide))
  | pair x xs' _ ih =>
    let S := (Val.pair x xs').size; let S' := xs'.size; let X := P * S
    have hS : 1 <= S := Val.size_pos _; have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have hstep : S' + 1 <= S := Nat.add_le_add_right (Nat.le_add_left xs'.size x.size) 1
    let r := valDedup xs'
    have hr_sz : r.size <= S' := valDedup_size_le xs'
    have hxr_sz : x.size + r.size <= S := Nat.le_trans (Nat.add_le_add_left hr_sz x.size) (Nat.le_succ _)
    have hxs : (Val.pair x xs').size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_refl _)
    have hx : x.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) hxs
    have hxs' : xs'.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hxs
    have hr : r.size <= 1 * X := Nat.le_trans hr_sz hxs'
    have he0 : envSize [.pair x xs'] <= 1 * X := envSize_single_le hxs
    have he1 : envSize [x, xs', .pair x xs'] <= 3 * X := envSize_cons_le hx (envSize_cons_le hxs' he0)
    have he2 : envSize [r, x, xs', .pair x xs'] <= 4 * X := envSize_cons_le hr he1
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have he3 : envSize [.nil, .nil, r, x, xs', .pair x xs'] <= 6 * X := envSize_cons_le hnil (envSize_cons_le hnil he2)
    have hpr : (Val.pair x r).size <= 3 * X := pair_size_le_X hx hr hX
    have hbool : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos (c := 3) hX
    have hc1 := FRuns.callX hlib.h4 (FRuns.varX 1 rfl he1) ih hxs' hR
    have hc2 := FRuns.callX hlib.h3 (FRuns.pairX (FRuns.varX 0 rfl he2) (FRuns.varX 1 rfl he2) hX)
      (listMem_runs hlib x r) hpr hR
    unfold valDedup; dsimp only
    cases hm : valMem x r with
    | false =>
      simp only [Bool.false_eq_true, ite_false]; rw [hm] at hc2
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0)
        (FRuns.letEX hc1
          (FRuns.matchNilX hc2 (FRuns.pairX (FRuns.varX 0 rfl he2) (FRuns.varX 1 rfl he2) hX) hX) hr) hxs).mono ?_
      simp only [Nat.zero_add, Nat.add_zero]
      exact close_step2 hstep hS (by decide) (Nat.le_refl _)
        (Nat.mul_le_mul_left (4000 * P) (Nat.pow_le_pow_left hxr_sz 3)) (by decide)
    | true =>
      simp only [ite_true]; rw [hm] at hc2
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0)
        (FRuns.letEX hc1 (FRuns.matchPairX hc2 (FRuns.varX 2 rfl he3) hbool) hr) hxs).mono ?_
      simp only [Nat.zero_add, Nat.add_zero]
      exact close_step2 hstep hS (by decide) (Nat.le_refl _)
        (Nat.mul_le_mul_left (4000 * P) (Nat.pow_le_pow_left hxr_sz 3)) (by decide)

/-- Correctness and cubic cost bound for `bodyListIdxOf` (`prog[5]`). -/
theorem listIdxOf_runs {prog : List FExpr} (hlib : HasStdLib prog) (x : Val) :
    forall xs : Val,
      FRuns prog [.pair x xs] bodyListIdxOf (encOpt encNat (valIdxOf x xs))
        (4000 * retScale prog * (x.size + xs.size) ^ 3) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro xs
  induction xs with
  | nil =>
    let S := x.size + Val.nil.size; let X := P * S
    have hS : 1 <= S := Nat.le_trans (Val.size_pos x) (Nat.le_add_right _ _)
    have hX : 1 <= X := Nat.mul_pos hP hS
    have hx : x.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_right _ _)
    have hxs : Val.nil.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_left _ _)
    have hp0 : (Val.pair x .nil).size <= 3 * X := pair_size_le_X hx hxs hX
    have he0 : envSize [.pair x .nil] <= 3 * X := envSize_single_le hp0
    have he1 : envSize [x, .nil, .pair x .nil] <= 5 * X := envSize_cons_le hx (envSize_cons_le hxs he0)
    exact (FRuns.matchPairX (FRuns.varX 0 rfl he0)
      (FRuns.matchNilX (FRuns.varX 1 rfl he1) (FRuns.nilX hX) hX) hp0).mono
      (close_base (d := 3) (by decide) hS (by decide))
  | pair y ys _ ih =>
    let S := x.size + (Val.pair y ys).size; let S' := x.size + ys.size; let X := P * S
    have hS : 1 <= S := Nat.le_trans (Val.size_pos x) (Nat.le_add_right _ _)
    have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have hstep : S' + 1 <= S := by
      dsimp only [S', S, Val.size]
      rw [Nat.add_assoc x.size ys.size 1]
      exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_left ys.size y.size) 1) x.size
    have hxy : x.size + y.size <= S := Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) x.size
    have hx : x.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_right _ _)
    have hxs : (Val.pair y ys).size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_left _ _)
    have hy : y.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) hxs
    have hys : ys.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hxs
    have hp0 : (Val.pair x (.pair y ys)).size <= 3 * X := pair_size_le_X hx hxs hX
    have he0 : envSize [.pair x (.pair y ys)] <= 3 * X := envSize_single_le hp0
    have he1 : envSize [x, .pair y ys, .pair x (.pair y ys)] <= 5 * X := envSize_cons_le hx (envSize_cons_le hxs he0)
    have he2 : envSize [y, ys, x, .pair y ys, .pair x (.pair y ys)] <= 7 * X :=
      envSize_cons_le hy (envSize_cons_le hys he1)
    have hp1 : (Val.pair x y).size <= 3 * X := pair_size_le_X hx hy hX
    have hp2 : (Val.pair x ys).size <= 3 * X := pair_size_le_X hx hys hX
    have hbool : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos (c := 3) hX
    have hc1 := FRuns.callX hlib.h1 (FRuns.pairX (FRuns.varX 0 rfl he2) (FRuns.varX 2 rfl he2) hX)
      (valEq_runs hlib x y) hp1 hR
    unfold valIdxOf
    cases hd : decide (x = y) with
    | true =>
      rw [ite_of_true (of_decide_eq_true hd)]; rw [hd] at hc1
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchPairX hc1 (FRuns.fSuccX (FRuns.nilX hX) hX) hbool) hxs) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero]
      have h1 : 2000 * P * (x.size + y.size) ^ 2 <= 2000 * P * S ^ 3 :=
        Nat.le_trans (Nat.mul_le_mul_left (2000 * P) (Nat.pow_le_pow_left hxy 2))
          (Nat.mul_le_mul_left (2000 * P) (Nat.pow_le_pow_right hS (by decide : 2 <= 3)))
      refine Nat.le_trans (Nat.add_le_add h1 (lin_to_poly (K := 2000) (d := 3) (by decide) hS (by decide))) ?_
      rw [<- Nat.add_mul, <- Nat.add_mul]; exact Nat.le_refl _
    | false =>
      rw [ite_of_false (of_decide_eq_false hd)]; rw [hd] at hc1
      have hc2 := FRuns.callX hlib.h5 (FRuns.pairX (FRuns.varX 1 rfl he2) (FRuns.varX 2 rfl he2) hX) ih hp2 hR
      cases hsub : valIdxOf x ys with
      | none =>
        rw [hsub] at hc2
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
          (FRuns.matchNilX hc1 (FRuns.matchNilX hc2 (FRuns.nilX hX) hX) hX) hxs) hp0).mono ?_
        simp only [Nat.zero_add, Nat.add_zero]
        rw [Nat.add_comm (2000 * P * (x.size + y.size) ^ 2)]
        exact close_step2 hstep hS (by decide) (Nat.le_refl _)
          (Nat.mul_le_mul_left (2000 * P) (Nat.pow_le_pow_left hxy 2)) (by decide)
      | some j =>
        rw [hsub] at hc2
        have hjlt : j < ys.size := valIdxOf_some_lt x hsub
        have hj : (encNat j).size <= 3 * X := lift_X prog (by
          rw [encNat_size]
          have h1 : 2 * j + 1 <= 2 * ys.size + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_of_lt hjlt)) 1
          have h2 : 2 * ys.size + 1 <= 3 * S := by
            have ha : 2 * ys.size <= 2 * S := Nat.mul_le_mul_left 2
              (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) (Nat.le_add_left _ _))
            change 2 * ys.size + 1 <= (2 + 1) * S
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add ha hS
          exact Nat.le_trans h1 h2)
        have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
        have hopt : (Val.pair .nil (encNat j)).size <= 5 * X := pair_size_le_X hnil hj hX
        have he3 : envSize [.nil, encNat j, y, ys, x, .pair y ys, .pair x (.pair y ys)] <= 11 * X :=
          envSize_cons_le hnil (envSize_cons_le hj he2)
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
          (FRuns.matchNilX hc1
            (FRuns.matchPairX hc2 (FRuns.fSuccX (FRuns.fSuccX (FRuns.varX 1 rfl he3) hX) hX) hopt) hX)
          hxs) hp0).mono ?_
        simp only [Nat.zero_add, Nat.add_zero]
        rw [Nat.add_comm (2000 * P * (x.size + y.size) ^ 2)]
        exact close_step2 hstep hS (by decide) (Nat.le_refl _)
          (Nat.mul_le_mul_left (2000 * P) (Nat.pow_le_pow_left hxy 2)) (by decide)

/-- Correctness and quadratic cost bound for `bodyListNthDef` (`prog[6]`). -/
theorem listNthDef_runs {prog : List FExpr} (hlib : HasStdLib prog) (defVal : Val) :
    forall (xs : Val) (n : Nat),
      FRuns prog [.pair xs (.pair (encNat n) defVal)] bodyListNthDef (valNthDef defVal xs n)
        (3000 * retScale prog * (xs.size + (encNat n).size + defVal.size) ^ 2) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro xs
  induction xs with
  | nil =>
    intro n
    let S := Val.nil.size + (encNat n).size + defVal.size; let X := P * S
    have hS : 1 <= S := Nat.le_trans (Nat.le_refl 1) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hX : 1 <= X := Nat.mul_pos hP hS
    have hxs : Val.nil.size <= 1 * X := lift_X prog (by
      rw [Nat.one_mul]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hn : (encNat n).size <= 1 * X := lift_X prog (by
      rw [Nat.one_mul]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    have hd : defVal.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_left _ _)
    have hnd : (Val.pair (encNat n) defVal).size <= 3 * X := pair_size_le_X hn hd hX
    have hp0 : (Val.pair .nil (.pair (encNat n) defVal)).size <= 5 * X := pair_size_le_X hxs hnd hX
    have he0 : envSize [.pair .nil (.pair (encNat n) defVal)] <= 5 * X := envSize_single_le hp0
    have he1 : envSize [.nil, .pair (encNat n) defVal, .pair .nil (.pair (encNat n) defVal)] <= 9 * X :=
      envSize_cons_le hxs (envSize_cons_le hnd he0)
    have he2 : envSize [encNat n, defVal, .nil, .pair (encNat n) defVal,
        .pair .nil (.pair (encNat n) defVal)] <= 11 * X :=
      envSize_cons_le hn (envSize_cons_le hd he1)
    exact (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
      (FRuns.matchNilX (FRuns.varX 2 rfl he2) (FRuns.varX 1 rfl he2) hX) hnd) hp0).mono
      (close_base (d := 2) (by decide) hS (by decide))
  | pair x xs' _ ih =>
    intro n
    let S := (Val.pair x xs').size + (encNat n).size + defVal.size; let X := P * S
    have hS : 1 <= S := Nat.le_trans (Val.size_pos _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have hxs : (Val.pair x xs').size <= 1 * X := lift_X prog (by
      rw [Nat.one_mul]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hx : x.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) hxs
    have hxs' : xs'.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hxs
    have hn : (encNat n).size <= 1 * X := lift_X prog (by
      rw [Nat.one_mul]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    have hd : defVal.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_left _ _)
    have hnd : (Val.pair (encNat n) defVal).size <= 3 * X := pair_size_le_X hn hd hX
    have hp0 : (Val.pair (.pair x xs') (.pair (encNat n) defVal)).size <= 5 * X := pair_size_le_X hxs hnd hX
    have he0 : envSize [.pair (.pair x xs') (.pair (encNat n) defVal)] <= 5 * X := envSize_single_le hp0
    have he1 : envSize [.pair x xs', .pair (encNat n) defVal, .pair (.pair x xs') (.pair (encNat n) defVal)] <= 9 * X :=
      envSize_cons_le hxs (envSize_cons_le hnd he0)
    have he2 : envSize [encNat n, defVal, .pair x xs', .pair (encNat n) defVal,
        .pair (.pair x xs') (.pair (encNat n) defVal)] <= 11 * X := envSize_cons_le hn (envSize_cons_le hd he1)
    have he3 : envSize [x, xs', encNat n, defVal, .pair x xs', .pair (encNat n) defVal,
        .pair (.pair x xs') (.pair (encNat n) defVal)] <= 13 * X := envSize_cons_le hx (envSize_cons_le hxs' he2)
    cases n with
    | zero =>
      exact (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchPairX (FRuns.varX 2 rfl he2)
          (FRuns.matchNilX (FRuns.varX 2 rfl he3) (FRuns.varX 0 rfl he3) hX) hxs) hnd) hp0).mono
        (close_base (d := 2) (by decide) hS (by decide))
    | succ k =>
      let S' := xs'.size + (encNat k).size + defVal.size
      have hstep : S' + 1 <= S := by
        have h1 : xs'.size + 1 <= (Val.pair x xs').size := Nat.add_le_add_right (Nat.le_add_left _ _) 1
        have h2 : (encNat k).size <= (encNat (k + 1)).size := by
          simp only [encNat, Val.size]; exact Nat.le_trans (Nat.le_add_left _ 1) (Nat.le_succ _)
        dsimp only [S', S]
        have h3 := Nat.add_le_add_right (Nat.add_le_add h1 h2) defVal.size
        rw [Nat.add_assoc xs'.size 1 (encNat k).size, Nat.add_comm 1 (encNat k).size,
          <- Nat.add_assoc xs'.size (encNat k).size 1, Nat.add_assoc (xs'.size + (encNat k).size) 1 defVal.size,
          Nat.add_comm 1 defVal.size, <- Nat.add_assoc (xs'.size + (encNat k).size) defVal.size 1] at h3
        exact h3
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hk : (encNat k).size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hn
      have he4 : envSize [.nil, encNat k, x, xs', encNat (k + 1), defVal, .pair x xs',
          .pair (encNat (k + 1)) defVal, .pair (.pair x xs') (.pair (encNat (k + 1)) defVal)] <= 15 * X :=
        envSize_cons_le hnil (envSize_cons_le hk he3)
      have harg : (Val.pair xs' (.pair (encNat k) defVal)).size <= 5 * X :=
        pair_size_le_X hxs' (pair_size_le_X hk hd hX) hX
      have hc := FRuns.callX hlib.h6
        (FRuns.pairX (FRuns.pairX (FRuns.varX 5 rfl he4) (FRuns.varX 1 rfl he4) hX) (FRuns.varX 3 rfl he4) hX)
        (ih k) harg hR
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchPairX (FRuns.varX 2 rfl he2) (FRuns.matchPairX (FRuns.varX 2 rfl he3) hc hn) hxs) hnd) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero]
      exact close_step1 hstep hS (Nat.le_refl 1) (Nat.le_refl _) (by decide)

/-- Correctness and cubic cost bound for `bodyListLookupDef` (`prog[7]`). -/
theorem listLookupDef_runs {prog : List FExpr} (hlib : HasStdLib prog) (k defVal : Val) :
    forall kvs : Val,
      FRuns prog [.pair k (.pair kvs defVal)] bodyListLookupDef (valLookupDef k defVal kvs)
        (6000 * retScale prog * (k.size + kvs.size + defVal.size) ^ 3) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro kvs
  induction kvs with
  | nil =>
    let S := k.size + Val.nil.size + defVal.size; let X := P * S
    have hS : 1 <= S := Nat.le_trans (Val.size_pos k) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hX : 1 <= X := Nat.mul_pos hP hS
    have hk : k.size <= 1 * X := lift_X prog (by
      rw [Nat.one_mul]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hkv : Val.nil.size <= 1 * X := lift_X prog (by
      rw [Nat.one_mul]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    have hd : defVal.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_left _ _)
    have hkd : (Val.pair .nil defVal).size <= 3 * X := pair_size_le_X hkv hd hX
    have hp0 : (Val.pair k (.pair .nil defVal)).size <= 5 * X := pair_size_le_X hk hkd hX
    have he0 : envSize [.pair k (.pair .nil defVal)] <= 5 * X := envSize_single_le hp0
    have he1 : envSize [k, .pair .nil defVal, .pair k (.pair .nil defVal)] <= 9 * X :=
      envSize_cons_le hk (envSize_cons_le hkd he0)
    have he2 : envSize [.nil, defVal, k, .pair .nil defVal, .pair k (.pair .nil defVal)] <= 11 * X :=
      envSize_cons_le hkv (envSize_cons_le hd he1)
    exact (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
      (FRuns.matchNilX (FRuns.varX 0 rfl he2) (FRuns.varX 1 rfl he2) hX) hkd) hp0).mono
      (close_base (d := 3) (by decide) hS (by decide))
  | pair hd rest _ ih =>
    let S := k.size + (Val.pair hd rest).size + defVal.size
    let S' := k.size + rest.size + defVal.size; let X := P * S
    have hS : 1 <= S := Nat.le_trans (Val.size_pos k) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have hstep : S' + 1 <= S := by
      have h1 : rest.size + 1 <= (Val.pair hd rest).size := Nat.add_le_add_right (Nat.le_add_left _ _) 1
      have h2 := Nat.add_le_add_right (Nat.add_le_add_left h1 k.size) defVal.size
      dsimp only [S', S]
      rw [<- Nat.add_assoc k.size rest.size 1, Nat.add_assoc (k.size + rest.size) 1 defVal.size,
        Nat.add_comm 1 defVal.size, <- Nat.add_assoc (k.size + rest.size) defVal.size 1] at h2
      exact h2
    have hk : k.size <= 1 * X := lift_X prog (by
      rw [Nat.one_mul]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hkv : (Val.pair hd rest).size <= 1 * X := lift_X prog (by
      rw [Nat.one_mul]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    have hhd : hd.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) hkv
    have hrest : rest.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hkv
    have hdef : defVal.size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_add_left _ _)
    have hkd : (Val.pair (.pair hd rest) defVal).size <= 3 * X := pair_size_le_X hkv hdef hX
    have hp0 : (Val.pair k (.pair (.pair hd rest) defVal)).size <= 5 * X := pair_size_le_X hk hkd hX
    have he0 : envSize [.pair k (.pair (.pair hd rest) defVal)] <= 5 * X := envSize_single_le hp0
    have he1 : envSize [k, .pair (.pair hd rest) defVal, .pair k (.pair (.pair hd rest) defVal)] <= 9 * X :=
      envSize_cons_le hk (envSize_cons_le hkd he0)
    have he2 : envSize [.pair hd rest, defVal, k, .pair (.pair hd rest) defVal,
        .pair k (.pair (.pair hd rest) defVal)] <= 11 * X := envSize_cons_le hkv (envSize_cons_le hdef he1)
    have he3 : envSize [hd, rest, .pair hd rest, defVal, k, .pair (.pair hd rest) defVal,
        .pair k (.pair (.pair hd rest) defVal)] <= 13 * X := envSize_cons_le hhd (envSize_cons_le hrest he2)
    have harg : (Val.pair k (.pair rest defVal)).size <= 5 * X := pair_size_le_X hk (pair_size_le_X hrest hdef hX) hX
    cases hd with
    | nil =>
      have hc := FRuns.callX hlib.h7
        (FRuns.pairX (FRuns.pairX (FRuns.varX 3 rfl he3) (FRuns.varX 1 rfl he3) hX) (FRuns.varX 4 rfl he3) hX)
        ih harg hR
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchNilX (FRuns.varX 0 rfl he3) hc hX) hkv) hkd) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero]
      exact close_step1 hstep hS (by decide) (Nat.le_refl _) (by decide)
    | pair k0 v0 =>
      have hk0 : k0.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) hhd
      have hv0 : v0.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hhd
      have hkk0 : k.size + k0.size <= S := Nat.le_trans (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))) k.size) (Nat.le_add_right _ _)
      have he4 : envSize [k0, v0, .pair k0 v0, rest, .pair (.pair k0 v0) rest, defVal, k,
          .pair (.pair (.pair k0 v0) rest) defVal, .pair k (.pair (.pair (.pair k0 v0) rest) defVal)] <= 15 * X :=
        envSize_cons_le hk0 (envSize_cons_le hv0 he3)
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have he5 : envSize [.nil, .nil, k0, v0, .pair k0 v0, rest, .pair (.pair k0 v0) rest, defVal, k,
          .pair (.pair (.pair k0 v0) rest) defVal, .pair k (.pair (.pair (.pair k0 v0) rest) defVal)] <= 17 * X :=
        envSize_cons_le hnil (envSize_cons_le hnil he4)
      have hp1 : (Val.pair k k0).size <= 3 * X := pair_size_le_X hk hk0 hX
      have hbool : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos (c := 3) hX
      have hc1 := FRuns.callX hlib.h1 (FRuns.pairX (FRuns.varX 0 rfl he4) (FRuns.varX 6 rfl he4) hX)
        (valEq_runs hlib k k0) hp1 hR
      unfold valLookupDef
      cases hdec : decide (k = k0) with
      | true =>
        rw [ite_of_true (of_decide_eq_true hdec)]; rw [hdec] at hc1
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
          (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchPairX (FRuns.varX 0 rfl he3)
            (FRuns.matchPairX hc1 (FRuns.varX 3 rfl he5) hbool) hhd) hkv) hkd) hp0).mono ?_
        simp only [Nat.zero_add, Nat.add_zero]
        have h1 : 2000 * P * (k.size + k0.size) ^ 2 <= 2000 * P * S ^ 3 :=
          Nat.le_trans (Nat.mul_le_mul_left (2000 * P) (Nat.pow_le_pow_left hkk0 2))
            (Nat.mul_le_mul_left (2000 * P) (Nat.pow_le_pow_right hS (by decide : 2 <= 3)))
        refine Nat.le_trans (Nat.add_le_add h1 (lin_to_poly (K := 4000) (d := 3) (by decide) hS (by decide))) ?_
        rw [<- Nat.add_mul, <- Nat.add_mul]; exact Nat.le_refl _
      | false =>
        rw [ite_of_false (of_decide_eq_false hdec)]; rw [hdec] at hc1
        have hc2 := FRuns.callX hlib.h7
          (FRuns.pairX (FRuns.pairX (FRuns.varX 5 rfl he4) (FRuns.varX 3 rfl he4) hX) (FRuns.varX 6 rfl he4) hX)
          ih harg hR
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
          (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchPairX (FRuns.varX 0 rfl he3)
            (FRuns.matchNilX hc1 hc2 hX) hhd) hkv) hkd) hp0).mono ?_
        simp only [Nat.zero_add, Nat.add_zero]
        rw [Nat.add_comm (2000 * P * (k.size + k0.size) ^ 2)]
        exact close_step2 hstep hS (by decide) (Nat.le_refl _)
          (Nat.mul_le_mul_left (2000 * P) (Nat.pow_le_pow_left hkk0 2)) (by decide)

/-- Correctness and quadratic cost bound for `bodyListLen` (`prog[8]`). -/
theorem listLen_runs {prog : List FExpr} (hlib : HasStdLib prog) :
    forall xs : Val, FRuns prog [xs] bodyListLen (encNat (valLen xs)) (2000 * retScale prog * xs.size ^ 2) := by
  let P := retScale prog; have hP : 1 <= P := one_le_retScale prog
  intro xs
  induction xs with
  | nil =>
    let X := P * Val.nil.size
    have hX : 1 <= X := Nat.mul_pos hP (Nat.le_refl 1)
    have he0 : envSize [.nil] <= 1 * X := envSize_single_le (lift_X prog (by rw [Nat.one_mul]; exact Nat.le_refl _))
    exact (FRuns.matchNilX (FRuns.varX 0 rfl he0) (FRuns.nilX hX) hX).mono
      (close_base (d := 2) (by decide) (Nat.le_refl 1) (by decide))
  | pair x xs' _ ih =>
    let S := (Val.pair x xs').size; let S' := xs'.size; let X := P * S
    have hS : 1 <= S := Val.size_pos _; have hX : 1 <= X := Nat.mul_pos hP hS
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hS)
    have hstep : S' + 1 <= S := Nat.add_le_add_right (Nat.le_add_left xs'.size x.size) 1
    have hxs : (Val.pair x xs').size <= 1 * X := lift_X prog (by rw [Nat.one_mul]; exact Nat.le_refl _)
    have hx : x.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) hxs
    have hxs' : xs'.size <= 1 * X := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hxs
    have he0 : envSize [.pair x xs'] <= 1 * X := envSize_single_le hxs
    have he1 : envSize [x, xs', .pair x xs'] <= 3 * X := envSize_cons_le hx (envSize_cons_le hxs' he0)
    have hc := FRuns.callX hlib.h8 (FRuns.varX 1 rfl he1) ih hxs' hR
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.fSuccX hc hX) hxs).mono ?_
    simp only [Nat.zero_add]
    exact close_step1 hstep hS (Nat.le_refl 1) (Nat.le_refl _) (by decide)

end PNP.KopS17
