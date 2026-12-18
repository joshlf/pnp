/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17UpperBoundProgCore

/-!
# Verified `FExpr` Implementation of Algorithm 5.2 (Kop & Simonsen 2017, Sec. 5.2)

Self-contained core-Lean, choice-free compilation of the bottom-up higher-order memoization
procedure (`algDecide`) into the first-order recursive DSL `FExpr` on top of the 19-function
standard library `stdLibFns` (`prog[1..19]`), together with uniform polynomial `FRuns` cost
bounds parameterized by a master value-size bound `M`.

## Contents

1. **Polynomial Cost Helpers and Value Encodings (`sortId`, `symId`, `encSType`, `encTerm`):**
   - Uniform polynomial combination and loop-induction lemmas (`poly_bump`, `poly_scale_pow`,
     `poly_combine`, `poly_loop_cons`, `poly_loop_close`).
   - Injective encodings of sorts, symbols, simple types, variables, terms, bindings, statement
     keys, buckets, and base-sort cardinalities into `Val`.
2. **Closure-Free Pure Specification (`inputBucketPure`, `packCurryByTy`, `NFPlan`, `iterConfList`):**
   - Exact input-bucket construction, direct type-directed currying, static `NFPlan` evaluator,
     streaming pattern-binding search (`anyMatchBindings`), and exact-step fixpoint table iteration.
3. **`FExpr` Program Slots (`prog[20..39]` and Entry `prog[0]`) and Verified `FRuns` Bounds:**
   - Complete 40-function `algDecideProg D` (`entry :: stdLibFns ++ algExtraFns D`) and
     verified polynomial `FRuns` correctness/cost theorems for every slot under `AlgBounds`.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Polynomial Cost Helpers and Injective `Val` Encodings -/

/-- Monotonicity in exponent for `C * P * M ^ e` bounds when `1 <= M`. -/
theorem poly_bump {r C e e' P M : Nat} (hM : 1 <= M) (he : e <= e') (h : r <= C * P * M ^ e) :
    r <= C * P * M ^ e' :=
  Nat.le_trans h (Nat.mul_le_mul_left (C * P) (Nat.pow_le_pow_right hM he))

/-- Lifts a linear `c * (P * M)` overhead into `c * P * M ^ e` when `1 <= M` and `1 <= e`. -/
theorem poly_lin {c P M e : Nat} (hM : 1 <= M) (he : 1 <= e) :
    c * (P * M) <= c * P * M ^ e := by
  rw [<- Nat.mul_assoc]
  exact Nat.mul_le_mul_left (c * P) (le_pow_of_pos hM e he)

/-- Absorbs a scaled base `S <= k * M` into `(C * k ^ e) * P * M ^ e`. -/
theorem poly_scale_pow {C P S k M e : Nat} (hS : S <= k * M) :
    C * P * S ^ e <= (C * k ^ e) * P * M ^ e := by
  have hp : S ^ e <= k ^ e * M ^ e := by
    rw [<- Nat.mul_pow]; exact Nat.pow_le_pow_left hS e
  have h1 := Nat.mul_le_mul_left (C * P) hp
  have heq : C * P * (k ^ e * M ^ e) = C * k ^ e * P * M ^ e := by
    rw [<- Nat.mul_assoc (C * P) (k ^ e) (M ^ e), Nat.mul_assoc C P (k ^ e),
      Nat.mul_comm P (k ^ e), <- Nat.mul_assoc C (k ^ e) P]
  rw [heq] at h1; exact h1

/-- Adds two polynomial bounds with identical exponent `e`. -/
theorem poly_add_le {r1 r2 C1 C2 e P M : Nat}
    (h1 : r1 <= C1 * P * M ^ e) (h2 : r2 <= C2 * P * M ^ e) :
    r1 + r2 <= (C1 + C2) * P * M ^ e := by
  rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add h1 h2

/-- Adds two polynomial bounds of possibly different exponents plus linear overhead. -/
theorem poly_combine2 {r1 r2 C1 C2 c e1 e2 P M : Nat} (hM : 1 <= M)
    (h1 : r1 <= C1 * P * M ^ e1) (h2 : r2 <= C2 * P * M ^ e2) :
    r1 + r2 + c * (P * M) <= (C1 + C2 + c) * P * M ^ (Nat.max (Nat.max e1 e2) 1) := by
  let e := Nat.max (Nat.max e1 e2) 1
  have he1 : e1 <= e := Nat.le_trans (Nat.le_max_left e1 e2) (Nat.le_max_left _ 1)
  have he2 : e2 <= e := Nat.le_trans (Nat.le_max_right e1 e2) (Nat.le_max_left _ 1)
  have h1e : 1 <= e := Nat.le_max_right _ 1
  exact poly_add_le (poly_add_le (poly_bump hM he1 h1) (poly_bump hM he2 h2)) (poly_lin hM h1e)

/-- Adds one polynomial bound plus linear overhead. -/
theorem poly_combine1 {r1 C1 c e1 P M : Nat} (hM : 1 <= M) (h1 : r1 <= C1 * P * M ^ e1) :
    r1 + c * (P * M) <= (C1 + c) * P * M ^ (Nat.max e1 1) :=
  poly_add_le (poly_bump hM (Nat.le_max_left e1 1) h1) (poly_lin hM (Nat.le_max_right e1 1))

/-- Loop induction step for uniform linear iteration bounds. -/
theorem poly_loop_cons {n r1 r2 C1 C2 e P M : Nat}
    (h1 : r1 <= n * (C1 * P * M ^ e)) (h2 : r2 <= C2 * P * M ^ e) (hle : C2 <= C1) :
    r1 + r2 <= (n + 1) * (C1 * P * M ^ e) := by
  rw [Nat.succ_mul]
  exact Nat.add_le_add h1 (Nat.le_trans h2 (Nat.mul_le_mul_right (M ^ e) (Nat.mul_le_mul_right P hle)))

/-- Closes a loop bound `n * (C * P * M ^ e)` when `n <= K * M`. -/
theorem poly_loop_close {n r C K e P M : Nat}
    (hn : n <= K * M) (h : r <= n * (C * P * M ^ e)) :
    r <= (K * C) * P * M ^ (e + 1) := by
  have h1 : n * (C * P * M ^ e) <= K * M * (C * P * M ^ e) := Nat.mul_le_mul_right _ hn
  have heq : K * M * (C * P * M ^ e) = K * C * P * M ^ (e + 1) := by
    rw [Nat.pow_succ, Nat.mul_assoc K M (C * P * M ^ e), Nat.mul_comm M (C * P * M ^ e),
      Nat.mul_assoc (C * P) (M ^ e) M, <- Nat.mul_assoc K (C * P) (M ^ e * M), <- Nat.mul_assoc K C P]
  exact Nat.le_trans h (by rw [<- heq]; exact h1)

/-- Injective `Nat` identifier for sorts in `D.allSorts`. -/
def sortId (D : DeciderATRS) (s : D.sig.SortId) : Nat := (idxOf? s D.allSorts).getD 0

/-- `sortId D s` is strictly bounded by `D.allSorts.length`. -/
theorem sortId_lt (D : DeciderATRS) (s : D.sig.SortId) : sortId D s < D.allSorts.length := by
  match idxOf?_of_mem (D.allSorts_complete s) with
  | Exists.intro j (Exists.intro hj (And.intro hidx _)) =>
    unfold sortId; rw [hidx]; exact hj

/-- `sortId D` is injective. -/
theorem sortId_inj (D : DeciderATRS) {s1 s2 : D.sig.SortId} (h : sortId D s1 = sortId D s2) : s1 = s2 := by
  match idxOf?_of_mem (D.allSorts_complete s1), idxOf?_of_mem (D.allSorts_complete s2) with
  | Exists.intro j1 (Exists.intro hj1 (And.intro h1 e1)), Exists.intro j2 (Exists.intro hj2 (And.intro h2 e2)) =>
    unfold sortId at h; rw [h1, h2] at h; dsimp only [Option.getD] at h
    subst h; exact e1.symm.trans e2

/-- Injective `Nat` identifier for symbols in `D.allSyms`. -/
def symId (D : DeciderATRS) (f : D.sig.Sym) : Nat := (idxOf? f D.allSyms).getD 0

/-- `symId D f` is strictly bounded by `D.allSyms.length`. -/
theorem symId_lt (D : DeciderATRS) (f : D.sig.Sym) : symId D f < D.allSyms.length := by
  match idxOf?_of_mem (D.allSyms_complete f) with
  | Exists.intro j (Exists.intro hj (And.intro hidx _)) =>
    unfold symId; rw [hidx]; exact hj

/-- `symId D` is injective. -/
theorem symId_inj (D : DeciderATRS) {f1 f2 : D.sig.Sym} (h : symId D f1 = symId D f2) : f1 = f2 := by
  match idxOf?_of_mem (D.allSyms_complete f1), idxOf?_of_mem (D.allSyms_complete f2) with
  | Exists.intro j1 (Exists.intro hj1 (And.intro h1 e1)), Exists.intro j2 (Exists.intro hj2 (And.intro h2 e2)) =>
    unfold symId at h; rw [h1, h2] at h; dsimp only [Option.getD] at h
    subst h; exact e1.symm.trans e2

/-- Encodes a simple type `SType D.sig.SortId` into `Val`. -/
def encSType (D : DeciderATRS) : SType D.sig.SortId -> Val
  | .base s => .pair .nil (encNat (sortId D s))
  | .arr a b => .pair (.pair .nil .nil) (.pair (encSType D a) (encSType D b))

/-- `encSType D` is injective. -/
theorem encSType_inj (D : DeciderATRS) :
    forall {t1 t2 : SType D.sig.SortId}, encSType D t1 = encSType D t2 -> t1 = t2
  | .base _, .base _, h => by injection h with _ h2; exact congrArg SType.base (sortId_inj D (encNat_inj h2))
  | .base _, .arr _ _, h => nomatch h
  | .arr _ _, .base _, h => nomatch h
  | .arr _ _, .arr _ _, h => by
    injection h with _ h2; injection h2 with ha hb
    rw [encSType_inj D ha, encSType_inj D hb]

/-- Encodes a typed variable `Var D.sig` into `Val`. -/
def encVar (D : DeciderATRS) (v : Var D.sig) : Val := .pair (encNat v.1) (encSType D v.2)

/-- `encVar D` is injective. -/
theorem encVar_inj (D : DeciderATRS) {v1 v2 : Var D.sig} (h : encVar D v1 = encVar D v2) : v1 = v2 := by
  cases v1 with | mk n1 t1 => cases v2 with | mk n2 t2 =>
  unfold encVar at h; injection h with h1 h2; dsimp only at h1 h2
  rw [encNat_inj h1, encSType_inj D h2]

/-- Encodes an applicative term `Term D.sig` into `Val`. -/
def encTerm (D : DeciderATRS) : Term D.sig -> Val
  | .sym f => .pair .nil (encNat (symId D f))
  | .app s t => .pair (.pair .nil .nil) (.pair (encTerm D s) (encTerm D t))
  | .var v => .pair (.pair .nil (.pair .nil .nil)) (encVar D v)

/-- `encTerm D` is injective. -/
theorem encTerm_inj (D : DeciderATRS) :
    forall {t1 t2 : Term D.sig}, encTerm D t1 = encTerm D t2 -> t1 = t2
  | .sym _, .sym _, h => by injection h with _ h2; exact congrArg Term.sym (symId_inj D (encNat_inj h2))
  | .sym _, .app _ _, h => nomatch h
  | .sym _, .var _, h => nomatch h
  | .app _ _, .sym _, h => nomatch h
  | .app _ _, .app _ _, h => by
    injection h with _ h2; injection h2 with ha hb
    rw [encTerm_inj D ha, encTerm_inj D hb]
  | .app _ _, .var _, h => nomatch h
  | .var _, .sym _, h => nomatch h
  | .var _, .app _ _, h => nomatch h
  | .var _, .var _, h => by injection h with _ h2; exact congrArg Term.var (encVar_inj D h2)

/-- Encodes a pattern-match binding list `List (Prod (Var D.sig) (Term D.sig))` into `Val`. -/
def encBindings (D : DeciderATRS) (bs : List (Prod (Var D.sig) (Term D.sig))) : Val :=
  encList (fun p => .pair (encVar D p.1) (encTerm D p.2)) bs

/-- Encodes an Algorithm 5.2 statement key `(f, (args, t))` into `Val`. -/
def encStmtKey (D : DeciderATRS) (k : Prod D.sig.Sym (Prod (List Nat) (Term D.sig))) : Val :=
  .pair (encNat (symId D k.1)) (.pair (encList encNat k.2.1) (encTerm D k.2.2))

/-- `encStmtKey D` is injective. -/
theorem encStmtKey_inj (D : DeciderATRS) {k1 k2 : Prod D.sig.Sym (Prod (List Nat) (Term D.sig))}
    (h : encStmtKey D k1 = encStmtKey D k2) : k1 = k2 := by
  cases k1 with | mk f1 p1 => cases p1 with | mk a1 t1 =>
  cases k2 with | mk f2 p2 => cases p2 with | mk a2 t2 =>
  unfold encStmtKey at h; injection h with hf hp; injection hp with ha ht; dsimp only at hf ha ht
  rw [symId_inj D (encNat_inj hf), encList_inj encNat_inj ha, encTerm_inj D ht]

/-- Encodes the sort-indexed `baseBucket B` table over `D.allSorts`. -/
def encBuckets (D : DeciderATRS) (B : List (Term D.sig)) : Val :=
  encList (fun s => .pair (encNat (sortId D s)) (encList (encTerm D) (baseBucket B s))) D.allSorts

/-- Encodes the sort-indexed base-sort cardinalities `semCard B (.base s)` over `D.allSorts`. -/
def encBaseCards (D : DeciderATRS) (B : List (Term D.sig)) : Val :=
  encList (fun s => .pair (encNat (sortId D s)) (encNat (semCard B (.base s)))) D.allSorts

/-- Encodes the symbol-indexed target sort table over `D.allSyms`. -/
def encSymTargetSorts (D : DeciderATRS) : Val :=
  encList (fun f => .pair (encNat (symId D f)) (encNat (sortId D (D.sig.symType f).targetSort))) D.allSyms

/-- Encodes the defined-symbol specification list `(fId, (argTys, targetSortId))`. -/
def encDefnSymSpecs (D : DeciderATRS) : Val :=
  encList (fun f =>
    .pair (encNat (symId D f))
      (.pair (encList (encSType D) (D.sig.symType f).argTypes)
        (encNat (sortId D (D.sig.symType f).targetSort))))
    (D.allSyms.filter (fun f => !(D.sig.isCtor f)))

/-- Lookup bridge for `valLookupDef` on mapped lists containing `k`. -/
theorem valLookupDef_map_of_mem {alpha beta : Type} [DecidableEq alpha]
    {fk : alpha -> Val} {fv : beta -> Val} (hfk : forall {a b}, fk a = fk b -> a = b)
    (g : alpha -> beta) (d : beta) (k : alpha) :
    forall xs : List alpha, Membership.mem xs k ->
      valLookupDef (fk k) (fv d) (encList (fun a => .pair (fk a) (fv (g a))) xs) = fv (g k)
  | [], hm => False.elim (List.not_mem_nil hm)
  | x :: xs, hm => by
    unfold encList valLookupDef
    cases hd : decide (k = x) with
    | true =>
      have e := of_decide_eq_true hd; subst e; exact ite_of_true rfl
    | false =>
      have hne := of_decide_eq_false hd
      rw [ite_of_false (fun h => hne (hfk h))]
      cases List.mem_cons.mp hm with
      | inl e => exact False.elim (hne e)
      | inr hr => exact valLookupDef_map_of_mem hfk g d k xs hr

/-- Lookup bridge for `encBuckets D B`. -/
theorem valLookupDef_encBuckets (D : DeciderATRS) (B : List (Term D.sig)) (s : D.sig.SortId) :
    valLookupDef (encNat (sortId D s)) .nil (encBuckets D B) = encList (encTerm D) (baseBucket B s) :=
  valLookupDef_map_of_mem (fk := fun a => encNat (sortId D a)) (fv := encList (encTerm D))
    (fun h => sortId_inj D (encNat_inj h)) (fun a => baseBucket B a) [] s D.allSorts (D.allSorts_complete s)

/-- Lookup bridge for `encBaseCards D B`. -/
theorem valLookupDef_encBaseCards (D : DeciderATRS) (B : List (Term D.sig)) (s : D.sig.SortId) :
    valLookupDef (encNat (sortId D s)) (encNat 1) (encBaseCards D B) = encNat (semCard B (.base s)) :=
  valLookupDef_map_of_mem (fk := fun a => encNat (sortId D a)) (fv := encNat)
    (fun h => sortId_inj D (encNat_inj h)) (fun a => semCard B (.base a)) 1 s D.allSorts (D.allSorts_complete s)

/-- Lookup bridge for `encSymTargetSorts D`. -/
theorem valLookupDef_encSymTargetSorts (D : DeciderATRS) (f : D.sig.Sym) :
    valLookupDef (encNat (symId D f)) (encNat 0) (encSymTargetSorts D) =
      encNat (sortId D (D.sig.symType f).targetSort) :=
  valLookupDef_map_of_mem (fk := fun a => encNat (symId D a)) (fv := fun s => encNat (sortId D s))
    (fun h => symId_inj D (encNat_inj h)) (fun a => (D.sig.symType a).targetSort) D.sortBool f D.allSyms
    (D.allSyms_complete f) |> fun h => by
      have h0 : valLookupDef (encNat (symId D f)) (encNat 0) (encSymTargetSorts D) =
          valLookupDef (encNat (symId D f)) (encNat (sortId D D.sortBool)) (encSymTargetSorts D) := by
        have hgen : forall (d1 d2 : Val) (xs : List D.sig.Sym), Membership.mem xs f ->
            valLookupDef (encNat (symId D f)) d1
              (encList (fun a => .pair (encNat (symId D a)) (encNat (sortId D (D.sig.symType a).targetSort))) xs) =
            valLookupDef (encNat (symId D f)) d2
              (encList (fun a => .pair (encNat (symId D a)) (encNat (sortId D (D.sig.symType a).targetSort))) xs) := by
          intro d1 d2 xs
          induction xs with
          | nil => intro hm; exact False.elim (List.not_mem_nil hm)
          | cons y ys ih =>
            intro hm; unfold encList valLookupDef
            cases hd : decide (f = y) with
            | true => have e := of_decide_eq_true hd; subst e; rw [ite_of_true rfl, ite_of_true rfl]
            | false =>
              have hne := of_decide_eq_false hd
              have hnv : Not (encNat (symId D f) = encNat (symId D y)) := fun e => hne (symId_inj D (encNat_inj e))
              rw [ite_of_false hnv, ite_of_false hnv]
              cases List.mem_cons.mp hm with
              | inl e => exact False.elim (hne e)
              | inr hr => exact ih hr
        exact hgen _ _ D.allSyms (D.allSyms_complete f)
      rw [h0]; exact h

/-- Lookup bridge for `encBindings D bs` matching `substOfPairs`. -/
theorem valLookupDef_encBindings (D : DeciderATRS) (v : Var D.sig) :
    forall bs : List (Prod (Var D.sig) (Term D.sig)),
      valLookupDef (encVar D v) (encTerm D (.var v)) (encBindings D bs) = encTerm D (substOfPairs bs v)
  | [] => rfl
  | (w, t) :: rest => by
    unfold encBindings encList valLookupDef substOfPairs
    cases hd : decide (v = w) with
    | true =>
      have e := of_decide_eq_true hd; subst e; rw [ite_of_true rfl, ite_of_true rfl]
    | false =>
      have hne := of_decide_eq_false hd
      rw [ite_of_false (fun h => hne (encVar_inj D h)), ite_of_false hne]
      exact valLookupDef_encBindings D v rest

/-- Size bound on `encTerm D t` for any ground term `t` (no variables). -/
theorem encTerm_size_le_of_ground (D : DeciderATRS) :
    forall t : Term D.sig, t.vars = [] -> (encTerm D t).size <= (2 * D.allSyms.length + 5) * t.size
  | .var _, hv => False.elim (nomatch hv)
  | .sym f, _ => by
    simp only [encTerm, Val.size, encNat_size, Term.size, Nat.mul_one]
    have hlt := symId_lt D f
    have h1 : 1 + (2 * symId D f + 1) + 1 <= 2 * D.allSyms.length + 5 := by
      have hm := Nat.mul_le_mul_left 2 (Nat.le_of_lt hlt)
      have ha := Nat.add_le_add hm (by decide : 3 <= 5)
      have heq : 1 + (2 * symId D f + 1) + 1 = 2 * symId D f + 3 := by
        rw [Nat.add_comm 1 (2 * symId D f + 1), Nat.add_assoc (2 * symId D f) 1 1, Nat.add_assoc (2 * symId D f) 2 1]
      rw [heq]; exact ha
    exact h1
  | .app s t, hv => by
    have hsp := List.append_eq_nil_iff.mp hv
    have ihs := encTerm_size_le_of_ground D s hsp.1
    have iht := encTerm_size_le_of_ground D t hsp.2
    simp only [encTerm, Val.size, Term.size]
    let C := 2 * D.allSyms.length + 5
    have h5 : 5 <= C := Nat.le_add_left 5 (2 * D.allSyms.length)
    have hsum : (1 + 1 + 1) + ((encTerm D s).size + (encTerm D t).size + 1) + 1 =
        (encTerm D s).size + (encTerm D t).size + 5 := by
      rw [Nat.add_comm 3 ((encTerm D s).size + (encTerm D t).size + 1),
        Nat.add_assoc ((encTerm D s).size + (encTerm D t).size) 1 3,
        Nat.add_assoc ((encTerm D s).size + (encTerm D t).size) 4 1]
    rw [hsum]
    have hle : (encTerm D s).size + (encTerm D t).size + 5 <= C * s.size + C * t.size + C :=
      Nat.add_le_add (Nat.add_le_add ihs iht) h5
    have heq : C * s.size + C * t.size + C = C * (s.size + t.size + 1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    rw [heq] at hle; exact hle

/-- Closed form for `semSingleton B iota u` via `idxOf?` and powers of `2`. -/
theorem semSingleton_eq_pow_idxOf {sig : Sig} (B : List (Term sig)) (iota : sig.SortId) (u : Term sig) :
    semSingleton B iota u = match idxOf? u (baseBucket B iota) with | some j => 2 ^ j | none => 0 := by
  let rhs := match idxOf? u (baseBucket B iota) with | some j => 2 ^ j | none => 0
  have hrhs_lt : rhs < semCard B (.base iota) := by
    dsimp only [rhs, semCard]
    cases hi : idxOf? u (baseBucket B iota) with
    | none => exact Nat.pow_pos Nat.zero_lt_two
    | some j =>
      match idxOf?_some_inv hi with
      | Exists.intro hj _ =>
        have h1 : 2 ^ j < 2 ^ (j + 1) := by
          rw [Nat.pow_succ, Nat.mul_two]
          exact Nat.lt_add_of_pos_right (Nat.pow_pos Nat.zero_lt_two)
        exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right Nat.zero_lt_two hj)
  have hbit : forall (j k : Nat), getDigit 2 (2 ^ j) k = if j = k then 1 else 0 := by
    intro j k
    unfold getDigit
    cases hd : decide (j = k) with
    | true =>
      have e := of_decide_eq_true hd; subst e
      rw [ite_of_true rfl, Nat.div_self (Nat.pow_pos Nat.zero_lt_two)]
    | false =>
      have hne := of_decide_eq_false hd; rw [ite_of_false hne]
      cases hlt : decide (j < k) with
      | true =>
        have hjk := of_decide_eq_true hlt
        have hp : 2 ^ j < 2 ^ k := by
          have h1 : 2 ^ j < 2 ^ (j + 1) := by
            rw [Nat.pow_succ, Nat.mul_two]; exact Nat.lt_add_of_pos_right (Nat.pow_pos Nat.zero_lt_two)
          exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right Nat.zero_lt_two hjk)
        rw [Nat.div_eq_of_lt hp]
      | false =>
        have hge : k + 1 <= j := Nat.lt_of_le_of_ne (Nat.le_of_not_lt (of_decide_eq_false hlt)) (Ne.symm hne)
        have hsub : k + (j - k) = j := Nat.add_sub_cancel' (Nat.le_of_succ_le hge)
        have hpos : 1 <= j - k := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hge)
        cases hm : j - k with
        | zero => rw [hm] at hpos; exact False.elim (Nat.not_succ_le_zero 0 hpos)
        | succ d =>
          rw [<- hsub, hm, Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.pow_pos Nat.zero_lt_two),
            Nat.pow_succ, Nat.mul_mod_left]
  refine semVal_base_ext B iota (semSingleton_lt B iota u) hrhs_lt (fun v => ?_)
  unfold semMem semMemBool
  cases hv : idxOf? v (baseBucket B iota) with
  | none => exact Iff.intro id id
  | some k =>
    match idxOf?_some_inv hv with
    | Exists.intro hk hvk =>
      have hv_mem : Membership.mem (baseBucket B iota) v := by rw [<- hvk]; exact List.getElem_mem hk
      have hL : semMemBool B iota (semSingleton B iota u) v = decide (v = u) :=
        semMemBool_semOfPred B iota (fun w => decide (w = u)) hv_mem
      unfold semMemBool at hL; rw [hv] at hL; dsimp only at hL
      dsimp only
      rw [hL, decide_eq_true_eq]
      cases hu : idxOf? u (baseBucket B iota) with
      | none =>
        have h0 : getDigit 2 0 k = 0 := by unfold getDigit; rw [Nat.zero_div]
        rw [h0]
        refine Iff.intro (fun e => ?_) (fun h => nomatch h)
        subst e; rw [hv] at hu; cases hu
      | some j =>
        match idxOf?_some_inv hu with
        | Exists.intro hj huj =>
          rw [hbit j k]
          cases hd : decide (j = k) with
          | true =>
            have e := of_decide_eq_true hd; rw [ite_of_true e]
            subst e; exact Iff.intro (fun _ => rfl) (fun _ => hvk.symm.trans huj)
          | false =>
            have hne := of_decide_eq_false hd; rw [ite_of_false hne]
            exact Iff.intro (fun e => by
              subst e; rw [hv] at hu; exact False.elim (hne (Option.some.inj hu).symm)) (fun h => nomatch h)

/-! ## Section 2: Closure-Free Pure Specification of Algorithm 5.2 -/

/-- Exact data subterms contributed by the input bitstring `D.encodeBits x`. -/
def inputDataSubterms (D : DeciderATRS) : List Bool -> List (Term D.sig)
  | [] => [.sym D.cNil]
  | b :: bs => D.encodeBits (b :: bs) :: .sym (if b then D.cBit1 else D.cBit0) :: inputDataSubterms D bs

/-- Fixed compile-time list of data subterms appearing in rule RHSs of `D`. -/
def rhsDataSubterms (D : DeciderATRS) : List (Term D.sig) :=
  ((D.atrs.rules.map (fun rl => rl.rhs.subterms)).flatten).filter Term.isDataBool

/-- Exact filtered input data subterms for sort flags `(bL, bS)`. -/
def inputBucketPure (D : DeciderATRS) (bL bS : Bool) : List Bool -> List (Term D.sig)
  | [] => if bL then [.sym D.cNil] else []
  | b :: bs =>
    let tail := inputBucketPure D bL bS bs
    let l1 := if bS then .sym (if b then D.cBit1 else D.cBit0) :: tail else tail
    if bL then D.encodeBits (b :: bs) :: l1 else l1

/-- Fixed compile-time RHS data subterms of base sort `iota`. -/
def rhsBucketForSort (D : DeciderATRS) (iota : D.sig.SortId) : List (Term D.sig) :=
  (rhsDataSubterms D).filter (fun u => decide (u.typeOf? = some (.base iota)))

/-- Exact `bList` decomposition for `s = .app (.sym D.dDecide) (D.encodeBits x)`. -/
theorem bList_input_eq (D : DeciderATRS) (x : List Bool) :
    bList D.atrs (.app (.sym D.dDecide) (D.encodeBits x)) = inputDataSubterms D x ++ rhsDataSubterms D := by
  unfold bList rhsDataSubterms
  rw [List.filter_append]
  congr 1
  have hs_not : (Term.app (.sym D.dDecide) (D.encodeBits x)).isDataBool = false := by
    cases hd : (Term.app (.sym D.dDecide) (D.encodeBits x)).isDataBool with
    | false => rfl
    | true =>
      have hdata := (isDataBool_eq_true_iff _).mp hd
      exact False.elim (not_isData_of_defn D.dDecide_defn [D.encodeBits x] hdata)
  have hsub_s : (Term.app (.sym D.dDecide) (D.encodeBits x)).subterms =
      .app (.sym D.dDecide) (D.encodeBits x) :: (D.encodeBits x).subterms := rfl
  rw [hsub_s, List.filter_cons, hs_not]
  simp only [Bool.false_eq_true, ite_false]
  have haux : forall y : List Bool, (D.encodeBits y).subterms.filter Term.isDataBool = inputDataSubterms D y := by
    intro y
    induction y with
    | nil =>
      have hc : (Term.sym D.cNil : Term D.sig).isDataBool = true :=
        (isDataBool_eq_true_iff _).mpr (D.encodeBits_isData [])
      simp only [DeciderATRS.encodeBits, Term.subterms, Term.strictSubterms, List.filter_cons,
        List.filter_nil, hc, ite_true, inputDataSubterms]
    | cons b bs ih =>
      have he_d : (D.encodeBits (b :: bs)).isDataBool = true :=
        (isDataBool_eq_true_iff _).mpr (D.encodeBits_isData (b :: bs))
      have hb_d : (Term.sym (if b then D.cBit1 else D.cBit0) : Term D.sig).isDataBool = true := by
        refine (isDataBool_eq_true_iff _).mpr (And.intro ?_ rfl)
        cases b with
        | false =>
          exact IsPattern.ctor D.cBit0 [] D.sortSymb D.cBit0_ctor
            (by unfold HasType Term.typeOf?; exact congrArg some D.cBit0_type)
            (fun _ h => False.elim (List.not_mem_nil h))
        | true =>
          exact IsPattern.ctor D.cBit1 [] D.sortSymb D.cBit1_ctor
            (by unfold HasType Term.typeOf?; exact congrArg some D.cBit1_type)
            (fun _ h => False.elim (List.not_mem_nil h))
      have hsub_c : (D.encodeBits (b :: bs)).subterms =
          D.encodeBits (b :: bs) :: .sym (if b then D.cBit1 else D.cBit0) :: (D.encodeBits bs).subterms := rfl
      rw [hsub_c, List.filter_cons, he_d, ite_of_true rfl, List.filter_cons, hb_d, ite_of_true rfl, ih]; rfl
  exact haux x

/-- Exact sort-bucket equality for `baseBucket (bList D.atrs s) iota`. -/
theorem baseBucket_bList_eq (D : DeciderATRS) (x : List Bool) (iota : D.sig.SortId) :
    baseBucket (bList D.atrs (.app (.sym D.dDecide) (D.encodeBits x))) iota =
      dedupList (inputBucketPure D (decide (D.sortList = iota)) (decide (D.sortSymb = iota)) x ++
        rhsBucketForSort D iota) := by
  unfold baseBucket rhsBucketForSort
  rw [bList_input_eq D x, List.filter_append]
  congr 1; congr 1
  induction x with
  | nil =>
    simp only [inputDataSubterms, inputBucketPure, List.filter_cons, List.filter_nil]
    have hty : (Term.sym D.cNil : Term D.sig).typeOf? = some (.base D.sortList) := D.encodeBits_hasType []
    rw [hty]
    cases hd : decide (D.sortList = iota) with
    | true =>
      have e := of_decide_eq_true hd; subst e; simp
    | false =>
      have hne := of_decide_eq_false hd
      have hne' : Not (some (SType.base D.sortList) = some (SType.base iota)) := fun h =>
        hne (SType.base.inj (Option.some.inj h))
      rw [decide_eq_false hne']
  | cons b bs ih =>
    simp only [inputDataSubterms, inputBucketPure, List.filter_cons, ih]
    have hty_e : (D.encodeBits (b :: bs)).typeOf? = some (.base D.sortList) := D.encodeBits_hasType (b :: bs)
    have hty_b : (Term.sym (if b then D.cBit1 else D.cBit0) : Term D.sig).typeOf? = some (.base D.sortSymb) := by
      cases b <;> simp [Term.typeOf?, D.cBit0_type, D.cBit1_type]
    rw [hty_e, hty_b]
    have hdecL : decide (some (SType.base D.sortList) = some (SType.base iota)) = decide (D.sortList = iota) := by
      cases h : decide (D.sortList = iota) with
      | true => rw [of_decide_eq_true h]; exact decide_eq_true rfl
      | false => exact decide_eq_false (fun e => of_decide_eq_false h (SType.base.inj (Option.some.inj e)))
    have hdecS : decide (some (SType.base D.sortSymb) = some (SType.base iota)) = decide (D.sortSymb = iota) := by
      cases h : decide (D.sortSymb = iota) with
      | true => rw [of_decide_eq_true h]; exact decide_eq_true rfl
      | false => exact decide_eq_false (fun e => of_decide_eq_false h (SType.base.inj (Option.some.inj e)))
    rw [hdecL, hdecS]

/-- Encoded compile-time sort specification list `(sortId, (isL, (isS, rhsBucket)))` over `D.allSorts`. -/
def encSortSpecs (D : DeciderATRS) : Val :=
  encList (fun s =>
    .pair (encNat (sortId D s))
      (.pair (encBool (decide (D.sortList = s)))
        (.pair (encBool (decide (D.sortSymb = s)))
          (encList (encTerm D) (rhsBucketForSort D s)))))
    D.allSorts

/-- Direct list-recursive base-sort bit-packer matching `semOfPred`. -/
def semOfPredList {sig : Sig} (p : Term sig -> Bool) : List (Term sig) -> Nat
  | [] => 0
  | u :: us => (if p u then 1 else 0) + 2 * semOfPredList p us

/-- `semOfPredList p bucket` equals `packDigits 2` over `bucket`. -/
theorem semOfPredList_eq_packDigits {sig : Sig} (p : Term sig -> Bool) :
    forall bucket : List (Term sig),
      semOfPredList p bucket =
        packDigits 2 (fun j => match bucket[j]? with | some u => if p u then 1 else 0 | none => 0) bucket.length
  | [] => rfl
  | u :: us => by
    simp only [semOfPredList, List.length_cons, packDigits, List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [semOfPredList_eq_packDigits p us]
    cases p u <;> rfl

/-- `semOfPredList p (baseBucket B iota)` equals `semOfPred B iota p`. -/
theorem semOfPredList_eq_semOfPred {sig : Sig} (B : List (Term sig)) (iota : sig.SortId)
    (p : Term sig -> Bool) :
    semOfPredList p (baseBucket B iota) = semOfPred B iota p :=
  semOfPredList_eq_packDigits p (baseBucket B iota)

/-- `semOfPredList p bucket < 2 ^ bucket.length`. -/
theorem semOfPredList_lt {sig : Sig} (p : Term sig -> Bool) (bucket : List (Term sig)) :
    semOfPredList p bucket < 2 ^ bucket.length := by
  rw [semOfPredList_eq_packDigits]; exact packDigits_lt 2 (Nat.le_succ 1) _ _

/-- Shifted digit packer `packDigitsFrom b f cur rem` without modular reduction. -/
def packDigitsFrom (b : Nat) (f : Nat -> Nat) : Nat -> Nat -> Nat
  | _, 0 => 0
  | cur, rem + 1 => f cur + b * packDigitsFrom b f (cur + 1) rem

/-- `packDigitsFrom b f cur rem < b ^ rem` when `1 <= b` and `f` lands `< b`. -/
theorem packDigitsFrom_lt (b : Nat) (hb : 1 <= b) (f : Nat -> Nat)
    (hf : forall k, f k < b) :
    forall rem cur : Nat, packDigitsFrom b f cur rem < b ^ rem
  | 0, _ => Nat.zero_lt_one
  | r + 1, cur => by
    unfold packDigitsFrom
    have ih := packDigitsFrom_lt b hb f hf r (cur + 1)
    have hmul : b * packDigitsFrom b f (cur + 1) r + b <= b * b ^ r := by
      rw [<- Nat.mul_succ]; exact Nat.mul_le_mul_left b ih
    rw [Nat.pow_succ, Nat.mul_comm (b ^ r) b]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (hf cur) _) (by rw [Nat.add_comm]; exact hmul)

/-- `packDigitsFrom b f cur rem` agrees with `packDigits b (fun k => f (cur + k)) rem` when `f < b`. -/
theorem packDigitsFrom_eq_packDigits (b : Nat) (f : Nat -> Nat) (hf : forall k, f k < b) :
    forall rem cur : Nat, packDigitsFrom b f cur rem = packDigits b (fun k => f (cur + k)) rem
  | 0, _ => rfl
  | r + 1, cur => by
    simp only [packDigitsFrom, packDigits, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (hf cur), packDigitsFrom_eq_packDigits b f hf r (cur + 1)]
    congr 2; congr 1
    funext k; simp only [Nat.add_assoc, Nat.add_comm 1 k]

/-- Closure-free type-directed currying of `conf f (cs ++ rest)` into `[[ty]]_B`. -/
def packCurryByTy {sig : Sig} (B : List (Term sig))
    (conf : sig.Sym -> List Nat -> Term sig -> Bool) (f : sig.Sym) :
    List Nat -> SType sig.SortId -> Nat
  | cs, .base iota => semOfPred B iota (fun u => conf f cs u)
  | cs, .arr a b =>
    packDigitsFrom (semCard B b) (fun x => packCurryByTy B conf f (cs ++ [x]) b) 0 (semCard B a)

/-- `packCurryByTy B conf f cs ty < semCard B ty`. -/
theorem packCurryByTy_lt {sig : Sig} (B : List (Term sig))
    (conf : sig.Sym -> List Nat -> Term sig -> Bool) (f : sig.Sym) :
    forall (ty : SType sig.SortId) (cs : List Nat), packCurryByTy B conf f cs ty < semCard B ty
  | .base iota, _ => semOfPred_lt B iota _
  | .arr a b, cs =>
    packDigitsFrom_lt (semCard B b) (semCard_pos B b) _
      (fun x => packCurryByTy_lt B conf f b (cs ++ [x])) (semCard B a) 0

/-- `packCurryByTy` agrees with `packCurry` on `ty.argTypes` and `ty.targetSort`. -/
theorem packCurryByTy_eq_packCurry {sig : Sig} (B : List (Term sig))
    (conf : sig.Sym -> List Nat -> Term sig -> Bool) (f : sig.Sym) :
    forall (ty : SType sig.SortId) (cs : List Nat),
      packCurryByTy B conf f cs ty =
        packCurry B ty.argTypes (.base ty.targetSort)
          (fun rest => semOfPred B ty.targetSort (fun u => conf f (cs ++ rest) u))
  | .base iota, cs => by
    simp only [packCurryByTy, SType.argTypes, SType.targetSort, packCurry, List.append_nil]
  | .arr a b, cs => by
    simp only [packCurryByTy, SType.argTypes, SType.targetSort, packCurry, semLam]
    have hfold : b.argTypes.foldr SType.arr (.base b.targetSort) = b := by
      rw [SType.foldr_arr_base]; exact SType.mkArr_argTypes_targetSort b
    rw [hfold, packDigitsFrom_eq_packDigits (semCard B b) _ (fun x => packCurryByTy_lt B conf f b (cs ++ [x]))]
    congr 1; funext x
    rw [Nat.zero_add, packCurryByTy_eq_packCurry B conf f b (cs ++ [x])]
    congr 1; funext rest
    simp only [List.append_assoc, List.singleton_append]

/-- Static closure-free evaluation plan for a rule RHS body in Algorithm 5.2. -/
inductive NFPlan (sig : Sig) : Type where
  | dataTerm (iota : sig.SortId) (tmpl : Term sig) : NFPlan sig
  | varApp (argIdx : Nat) (ty : SType sig.SortId) (subArgs : List (NFPlan sig)) : NFPlan sig
  | defApp (f : sig.Sym) (remTy : SType sig.SortId) (subArgs : List (NFPlan sig)) : NFPlan sig

mutual
  /-- Node size of an `NFPlan`. -/
  def NFPlan.size {sig : Sig} : NFPlan sig -> Nat
    | .dataTerm _ _ => 1
    | .varApp _ _ ps => 1 + NFPlan.listSize ps
    | .defApp _ _ ps => 1 + NFPlan.listSize ps

  /-- Total node size of a list of `NFPlan`s. -/
  def NFPlan.listSize {sig : Sig} : List (NFPlan sig) -> Nat
    | [] => 0
    | p :: ps => p.size + NFPlan.listSize ps
end

mutual
  /-- Pure evaluator for `NFPlan`. -/
  def evalNFPlan {sig : Sig} (B : List (Term sig))
      (conf : sig.Sym -> List Nat -> Term sig -> Bool) (args : List Nat)
      (bs : List (Prod (Var sig) (Term sig))) : NFPlan sig -> Nat
    | .dataTerm iota tmpl => semSingleton B iota (tmpl.subst (substOfPairs bs))
    | .varApp argIdx ty ps => applyList B ty (args.getD argIdx 0) (evalNFPlanList B conf args bs ps)
    | .defApp f remTy ps => packCurryByTy B conf f (evalNFPlanList B conf args bs ps) remTy

  /-- Pure evaluator for a list of `NFPlan`s. -/
  def evalNFPlanList {sig : Sig} (B : List (Term sig))
      (conf : sig.Sym -> List Nat -> Term sig -> Bool) (args : List Nat)
      (bs : List (Prod (Var sig) (Term sig))) : List (NFPlan sig) -> List Nat
    | [] => []
    | p :: ps => evalNFPlan B conf args bs p :: evalNFPlanList B conf args bs ps
end

/-- `evalNFPlanList` equals `List.map (evalNFPlan ...)`. -/
theorem evalNFPlanList_eq_map {sig : Sig} (B : List (Term sig))
    (conf : sig.Sym -> List Nat -> Term sig -> Bool) (args : List Nat)
    (bs : List (Prod (Var sig) (Term sig))) :
    forall ps : List (NFPlan sig),
      evalNFPlanList B conf args bs ps = ps.map (evalNFPlan B conf args bs)
  | [] => rfl
  | _ :: ps => congrArg (List.cons _) (evalNFPlanList_eq_map B conf args bs ps)

/-- Static compiler from a well-typed RHS term into an `NFPlan`. -/
def compileNFPlan (D : DeciderATRS) (pats : List (Term D.sig)) (freshVs : List (Var D.sig))
    (t : Term D.sig) : NFPlan D.sig :=
  match t.head with
  | .sym f =>
    if D.sig.isCtor f then
      .dataTerm (match t.typeOf? with | some (.base iota) => iota | _ => D.sortBool) t
    else
      let remTy := match t.typeOf? with | some ty => ty | _ => .base (D.sig.symType f).targetSort
      .defApp f remTy (t.args.attach.map (fun a => compileNFPlan D pats freshVs a.1))
  | .var v =>
    match findVarPatIdx pats 0 v with
    | some idx => .varApp idx v.2 (t.args.attach.map (fun a => compileNFPlan D pats freshVs a.1))
    | none =>
      match findVarIdx freshVs 0 v with
      | some idx => .varApp (pats.length + idx) v.2 (t.args.attach.map (fun a => compileNFPlan D pats freshVs a.1))
      | none => .dataTerm (match v.2 with | .base iota => iota | _ => D.sortBool) t
  | .app _ _ => .dataTerm D.sortBool t
termination_by t.size
decreasing_by
  all_goals
    have hsub0 : StrictSubterm (Term.mkApps t.head t.args) a.1 :=
      strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro a.1 (And.intro a.2 (Or.inl rfl))))
    have hsub : StrictSubterm t a.1 :=
      Eq.mp (congrArg (fun x => StrictSubterm x a.1) (Term.mkApps_head_args t)) hsub0
    exact StrictSubterm.size_lt hsub

mutual
  /-- Encodes an `NFPlan` into `Val`. -/
  def encNFPlan (D : DeciderATRS) : NFPlan D.sig -> Val
    | .dataTerm iota tmpl => .pair .nil (.pair (encNat (sortId D iota)) (encTerm D tmpl))
    | .varApp idx ty ps => .pair (.pair .nil .nil) (.pair (encNat idx) (.pair (encSType D ty) (encNFPlanList D ps)))
    | .defApp f remTy ps =>
      .pair (.pair .nil (.pair .nil .nil)) (.pair (encNat (symId D f)) (.pair (encSType D remTy) (encNFPlanList D ps)))

  /-- Encodes a list of `NFPlan`s into `Val`. -/
  def encNFPlanList (D : DeciderATRS) : List (NFPlan D.sig) -> Val
    | [] => .nil
    | p :: ps => .pair (encNFPlan D p) (encNFPlanList D ps)
end

/-- Static pattern descriptor for streaming `enumMatchBindings`. -/
inductive PatSpec (sig : Sig) : Type where
  | varPat : PatSpec sig
  | dataPat (iota : sig.SortId) (pat : Term sig) : PatSpec sig
  | badPat : PatSpec sig

/-- Compiles a LHS pattern term into a `PatSpec`. -/
def compilePatSpec {sig : Sig} : Term sig -> PatSpec sig
  | .var _ => .varPat
  | p => match p.typeOf? with | some (.base iota) => .dataPat iota p | _ => .badPat

/-- Encodes a `PatSpec` into `Val`. -/
def encPatSpec (D : DeciderATRS) : PatSpec D.sig -> Val
  | .varPat => .nil
  | .dataPat iota p => .pair (.pair .nil .nil) (.pair (encNat (sortId D iota)) (encTerm D p))
  | .badPat => .pair .nil .nil

/-- Compiled static rule descriptor for Algorithm 5.2. -/
structure CompiledRule (sig : Sig) where
  -- LHS head symbol.
  headSym : sig.Sym
  -- Pattern arity `rl.lhs.args.length`.
  arity : Nat
  -- Compiled LHS pattern descriptors.
  patSpecs : List (PatSpec sig)
  -- Compiled RHS evaluation plan.
  plan : NFPlan sig

/-- Compiles all symbol-headed rules of `D` into `CompiledRule`s. -/
def compiledRules (D : DeciderATRS) : List (CompiledRule D.sig) :=
  D.atrs.rules.filterMap fun rl =>
    match rl.lhs.head with
    | .sym f =>
      let pats := rl.lhs.args
      let fvs := freshVars rl ((D.sig.symType f).argTypes.drop pats.length)
      let rhsBody := Term.mkApps rl.rhs (fvs.map Term.var)
      some { headSym := f, arity := pats.length,
             patSpecs := pats.map compilePatSpec, plan := compileNFPlan D pats fvs rhsBody }
    | _ => none

/-- Encodes a `CompiledRule` into `Val`. -/
def encCompiledRule (D : DeciderATRS) (cr : CompiledRule D.sig) : Val :=
  .pair (encNat (symId D cr.headSym))
    (.pair (encNat cr.arity)
      (.pair (encList (encPatSpec D) cr.patSpecs) (encNFPlan D cr.plan)))

/-- Encodes `compiledRules D` into `Val`. -/
def encCompiledRules (D : DeciderATRS) : Val :=
  encList (encCompiledRule D) (compiledRules D)

mutual
  /-- Streaming existential check over pattern-match bindings without materializing the binding list. -/
  def anyMatchPatPure {sig : Sig} (B : List (Term sig))
      (check : List (Prod (Var sig) (Term sig)) -> Bool) :
      List (PatSpec sig) -> List Nat -> List (Prod (Var sig) (Term sig)) -> Bool
    | [], _, accBs => check accBs
    | _ :: _, [], _ => false
    | ps :: restP, a :: restA, accBs =>
      match ps with
      | .varPat => anyMatchPatPure B check restP restA accBs
      | .badPat => false
      | .dataPat iota p => anyMatchBucketPure B check p a restP restA accBs 0 (baseBucket B iota)

  /-- Inner bucket scan of `anyMatchPatPure`. -/
  def anyMatchBucketPure {sig : Sig} (B : List (Term sig))
      (check : List (Prod (Var sig) (Term sig)) -> Bool)
      (p : Term sig) (a : Nat) (restP : List (PatSpec sig)) (restA : List Nat)
      (accBs : List (Prod (Var sig) (Term sig))) : Nat -> List (Term sig) -> Bool
    | _, [] => false
    | idx, d :: ds =>
      (decide (getDigit 2 a idx = 1) &&
        match matchPattern p d with
        | some bs0 => anyMatchPatPure B check restP restA (accBs ++ bs0)
        | none => false) || anyMatchBucketPure B check p a restP restA accBs (idx + 1) ds
end

/-- Unfolding lemma for `anyMatchPatPure` on `.dataPat`. -/
theorem anyMatchPatPure_dataPat {sig : Sig} (B : List (Term sig))
    (check : List (Prod (Var sig) (Term sig)) -> Bool)
    (iota : sig.SortId) (p : Term sig) (a : Nat)
    (restP : List (PatSpec sig)) (restA : List Nat)
    (accBs : List (Prod (Var sig) (Term sig))) :
    anyMatchPatPure B check (.dataPat iota p :: restP) (a :: restA) accBs =
      anyMatchBucketPure B check p a restP restA accBs 0 (baseBucket B iota) := by
  rw [anyMatchPatPure]

/-- Pure compiled-rule disjunction matching `A.rules.any (ruleMatches ...)`. -/
def anyRuleMatchPure {sig : Sig} (B : List (Term sig))
    (conf : sig.Sym -> List Nat -> Term sig -> Bool)
    (f : sig.Sym) (args : List Nat) (t : Term sig) : List (CompiledRule sig) -> Bool
  | [] => false
  | cr :: crs =>
    (decide (cr.headSym = f) && decide (cr.arity <= args.length) &&
      anyMatchPatPure B
        (fun bs => semMemBool B (sig.symType f).targetSort (evalNFPlan B conf args bs cr.plan) t)
        cr.patSpecs args []) ||
    anyRuleMatchPure B conf f args t crs

/-- Pure list-filtering confirmation step on `remKeys`. -/
def stepConfList {sig : Sig} (B : List (Term sig)) (crs : List (CompiledRule sig))
    (conf : List (Prod sig.Sym (Prod (List Nat) (Term sig)))) :
    List (Prod sig.Sym (Prod (List Nat) (Term sig))) ->
    List (Prod sig.Sym (Prod (List Nat) (Term sig)))
  | [] => []
  | k :: ks =>
    let tail := stepConfList B crs conf ks
    if memBool k conf || anyRuleMatchPure B (fun f a u => memBool (f, (a, u)) conf) k.1 k.2.1 k.2.2 crs
    then k :: tail else tail

/-- Pure `n`-step confirmation table iteration starting from `conf`. -/
def iterConfList {sig : Sig} (B : List (Term sig)) (crs : List (CompiledRule sig))
    (allKeys : List (Prod sig.Sym (Prod (List Nat) (Term sig)))) :
    Nat -> List (Prod sig.Sym (Prod (List Nat) (Term sig))) ->
    List (Prod sig.Sym (Prod (List Nat) (Term sig)))
  | 0, conf => conf
  | n + 1, conf => iterConfList B crs allKeys n (stepConfList B crs conf allKeys)

/-- Every key in `stepConfList B crs conf ks` belongs to `ks`, and its length is at most `ks.length`. -/
theorem stepConfList_sublist {sig : Sig} (B : List (Term sig)) (crs : List (CompiledRule sig))
    (conf : List (Prod sig.Sym (Prod (List Nat) (Term sig)))) :
    forall ks : List (Prod sig.Sym (Prod (List Nat) (Term sig))),
      (forall k, Membership.mem (stepConfList B crs conf ks) k -> Membership.mem ks k) /\
      (stepConfList B crs conf ks).length <= ks.length
  | [] => And.intro (fun _ h => h) (Nat.le_refl 0)
  | k :: ks => by
    have ih := stepConfList_sublist B crs conf ks
    unfold stepConfList; dsimp only
    cases (memBool k conf || anyRuleMatchPure B (fun f a u => memBool (f, (a, u)) conf) k.1 k.2.1 k.2.2 crs) with
    | true =>
      simp only [ite_true, List.length_cons]
      refine And.intro (fun x hx => ?_) (Nat.succ_le_succ ih.2)
      cases List.mem_cons.mp hx with
      | inl e => subst e; exact List.mem_cons_self ..
      | inr hr => exact List.mem_cons_of_mem k (ih.1 x hr)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact And.intro (fun x hx => List.mem_cons_of_mem k (ih.1 x hx)) (Nat.le_trans ih.2 (Nat.le_succ _))

/-- Membership characterization for `stepConfList`. -/
theorem mem_stepConfList_iff {sig : Sig} (B : List (Term sig)) (crs : List (CompiledRule sig))
    (conf : List (Prod sig.Sym (Prod (List Nat) (Term sig)))) (x : Prod sig.Sym (Prod (List Nat) (Term sig))) :
    forall ks : List (Prod sig.Sym (Prod (List Nat) (Term sig))),
      Membership.mem (stepConfList B crs conf ks) x <->
        Membership.mem ks x /\
        (memBool x conf || anyRuleMatchPure B (fun f a u => memBool (f, (a, u)) conf) x.1 x.2.1 x.2.2 crs) = true
  | [] => by simp [stepConfList]
  | k :: ks => by
    unfold stepConfList; dsimp only
    cases hp : (memBool k conf || anyRuleMatchPure B (fun f a u => memBool (f, (a, u)) conf) k.1 k.2.1 k.2.2 crs) with
    | true =>
      simp only [ite_true, List.mem_cons, mem_stepConfList_iff B crs conf x ks]
      constructor
      . intro h; cases h with
        | inl e => subst e; exact And.intro (Or.inl rfl) hp
        | inr hr => exact And.intro (Or.inr hr.1) hr.2
      . intro h; cases h.1 with
        | inl e => exact Or.inl e
        | inr hr => exact Or.inr (And.intro hr h.2)
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.mem_cons, mem_stepConfList_iff B crs conf x ks]
      constructor
      . intro h; exact And.intro (Or.inr h.1) h.2
      . intro h; cases h.1 with
        | inl e => subst e; rw [hp] at h; cases h.2
        | inr hr => exact And.intro hr h.2

/-! ## Section 3: `FExpr` Program Slots (`prog[20..39]` and `prog[0]`) -/

/-- Slot 20: computes `(encTerm D (encodeBits x), encList (encTerm D) (inputBucketPure D bL bS x))`. -/
def bodyInputBucket (D : DeciderATRS) : FExpr :=
  let cNilV := valConst (encTerm D (.sym D.cNil))
  let cBit0V := valConst (encTerm D (.sym D.cBit0))
  let cBit1V := valConst (encTerm D (.sym D.cBit1))
  let cConsV := valConst (encTerm D (.sym D.cCons))
  .matchPair (.var 0) (.pair .nil .nil)
    (.matchPair (.var 1) (.pair .nil .nil)
      (.matchPair (.var 2)
        (.pair cNilV (.matchPair (.var 0) .nil (.pair cNilV .nil)))
        (.letE (.call 20 (.pair (.var 1) (.var 5)))
          (.matchPair (.var 0) (.pair .nil .nil)
            (.letE (.matchPair (.var 3) cBit0V cBit1V)
              (.letE (.pair (.pair .nil .nil) (.pair (.pair (.pair .nil .nil) (.pair cConsV (.var 0))) (.var 1)))
                (.letE (.matchPair (.var 8) (.var 3) (.pair (.var 3) (.var 5)))
                  (.pair (.var 1) (.matchPair (.var 8) (.var 0) (.pair (.var 3) (.var 2)))))))))))

/-- Slot 21: builds `(encBaseCards D B, encBuckets D B)` from `(bits, sortSpecs)`. -/
def bodyBuildStat : FExpr :=
  .matchPair (.var 0) (.pair .nil .nil)
    (.matchPair (.var 1) (.pair .nil .nil)
      (.matchPair (.var 0) (.pair .nil .nil)
        (.matchPair (.var 1) (.pair .nil .nil)
          (.matchPair (.var 1) (.pair .nil .nil)
            (.letE (.call 4 (.call 2 (.pair (fSnd (.call 20 (.pair (.var 8) (.pair (.var 2) (.var 0))))) (.var 1))))
              (.letE (.call 11 (.pair (valConst (encNat 2)) (.call 8 (.var 0))))
                (.matchPair (.call 21 (.pair (.var 10) (.var 9))) (.pair .nil .nil)
                  (.pair (.pair (.pair (.var 8) (.var 2)) (.var 0))
                         (.pair (.pair (.var 8) (.var 3)) (.var 1))))))))))

/-- Slot 22: computes `encNat (semCard B ty)` from `(encSType D ty, baseCards)`. -/
def bodySemCard : FExpr :=
  .matchPair (.var 0) (fSucc fZero)
    (.matchPair (.var 0) (fSucc fZero)
      (.matchPair (.var 0)
        (.call 7 (.pair (.var 1) (.pair (.var 3) (fSucc fZero))))
        (.matchPair (.var 3) (fSucc fZero)
          (.call 11 (.pair (.call 22 (.pair (.var 1) (.var 7))) (.call 22 (.pair (.var 0) (.var 7))))))))

/-- Slot 23: maps `bodySemCard` over a list of encoded `SType`s. -/
def bodyMapSemCard : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 0) .nil
      (.pair (.call 22 (.pair (.var 0) (.var 3))) (.call 23 (.pair (.var 1) (.var 3)))))

/-- Slot 24: maps `t -> (fId, (argsVal, t))` over a bucket. -/
def bodyMkKeysBucket : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 1) .nil
      (.matchPair (.var 1) .nil
        (.pair (.pair (.var 4) (.pair (.var 2) (.var 0)))
               (.call 24 (.pair (.var 4) (.pair (.var 2) (.var 1)))))))

/-- Slot 25: flatMaps `bodyMkKeysBucket` over `argLists`. -/
def bodyMkKeysArgLists : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 1) .nil
      (.matchPair (.var 0) .nil
        (.call 2 (.pair (.call 24 (.pair (.var 4) (.pair (.var 0) (.var 3))))
                        (.call 25 (.pair (.var 4) (.pair (.var 1) (.var 3))))))))

/-- Slot 26: builds `encList (encStmtKey D) (allStmts B D.allSyms)` from `(defnSymSpecs, stat)`. -/
def bodyBuildAllKeys : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 1) .nil
      (.matchPair (.var 2) .nil
        (.matchPair (.var 0) .nil
          (.matchPair (.var 1) .nil
            (.call 2 (.pair
              (.call 25 (.pair (.var 2)
                (.pair (.call 19 (.call 23 (.pair (.var 0) (.var 6))))
                       (.call 7 (.pair (.var 1) (.pair (.var 7) .nil))))))
              (.call 26 (.pair (.var 5) (.var 9)))))))))

/-- Slot 27: structural pattern matching `matchPattern p d` on `encTerm D` values. -/
def bodyMatchPattern : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 0) .nil
      (.matchPair (.var 0)
        (.matchPair (.var 3) .nil
          (.matchPair (.var 0)
            (.matchPair (.call 1 (.pair (.var 3) (.var 1))) .nil (fSucc .nil))
            .nil))
        (.matchPair (.var 1)
          (.matchPair (.var 3) .nil
            (.matchPair (.var 7) .nil
              (.matchPair (.var 0) .nil
                (.matchPair (.var 1)
                  (.matchPair (.var 3) .nil
                    (.matchPair (.call 27 (.pair (.var 6) (.var 0))) .nil
                      (.matchPair (.call 27 (.pair (.var 9) (.var 3))) .nil
                        (fSucc (.call 2 (.pair (.var 3) (.var 1)))))))
                  .nil))))
          (fSucc (.pair (.pair (.var 5) (.var 7)) .nil)))))

/-- Slot 28: substitutes `bs` into `tmpl` matching `Term.subst (substOfPairs bs)`. -/
def bodySubstTerm : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 0) .nil
      (.matchPair (.var 0)
        (.var 2)
        (.matchPair (.var 1)
          (.matchPair (.var 3) .nil
            (.pair (.pair .nil .nil)
              (.pair (.call 28 (.pair (.var 0) (.var 7))) (.call 28 (.pair (.var 1) (.var 7))))))
          (.call 7 (.pair (.var 5) (.pair (.var 7) (.var 6)))))))

/-- Slot 29: iterated functional application matching `applyList`. -/
def bodyApplyList : FExpr :=
  .matchPair (.var 0) fZero
    (.matchPair (.var 1) fZero
      (.matchPair (.var 1) fZero
        (.matchPair (.var 0)
          (.var 2)
          (.matchPair (.var 6) (.var 4)
            (.matchPair (.var 0)
              (.var 6)
              (.matchPair (.var 3) (.var 8)
                (.call 29 (.pair (.var 1)
                  (.pair (.call 16 (.pair (.call 22 (.pair (.var 1) (.var 9))) (.pair (.var 10) (.var 6))))
                         (.pair (.var 7) (.var 9)))))))))))

/-- Slot 30: packs confirmation predicate over a base-sort bucket matching `semOfPredList`. -/
def bodySemOfPredConf : FExpr :=
  .matchPair (.var 0) fZero
    (.matchPair (.var 1) fZero
      (.matchPair (.var 1) fZero
        (.matchPair (.var 0) fZero
          (.letE (.call 30 (.pair (.var 6) (.pair (.var 4) (.pair (.var 1) (.var 3)))))
            (.letE (.call 9 (.pair (.var 0) (.var 0)))
              (.matchPair (.call 3 (.pair (.pair (.var 8) (.pair (.var 6) (.var 2))) (.var 5)))
                (.var 0) (fSucc (.var 2))))))))

/-- Slot 31: closure-free type-directed currying matching `packCurryByTy`. -/
def bodyPackCurry : FExpr :=
  .matchPair (.var 0) fZero
    (.matchPair (.var 1) fZero
      (.matchPair (.var 1) fZero
        (.matchPair (.var 1) fZero
          (.matchPair (.var 1) fZero
            (.matchPair (.var 4) fZero
              (.matchPair (.var 0)
                (.call 30 (.pair (.var 10)
                  (.pair (.var 8) (.pair (.call 7 (.pair (.var 1) (.pair (.var 3) .nil))) (.var 4)))))
                (.matchPair (.var 3) fZero
                  (.call 32 (.pair (.pair (.var 14) (.pair (.var 12) (.var 1)))
                    (.pair (.pair fZero (.pair (.call 22 (.pair (.var 0) (.var 6)))
                                               (.call 22 (.pair (.var 1) (.var 6)))))
                           (.var 11)))))))))))

/-- Slot 32: digit-packing loop matching `packDigitsFrom` for `bodyPackCurry`. -/
def bodyPackCurryLoop : FExpr :=
  .matchPair (.var 0) fZero
    (.matchPair (.var 0) fZero
      (.matchPair (.var 1) fZero
        (.matchPair (.var 5) fZero
          (.matchPair (.var 0) fZero
            (.matchPair (.var 1) fZero
              (.matchPair (.var 0) fZero
                (.call 9 (.pair
                  (.call 31 (.pair (.var 10)
                    (.pair (.call 2 (.pair (.var 8) (.pair (.var 4) .nil)))
                           (.pair (.var 9) (.var 7)))))
                  (.call 10 (.pair (.var 3)
                    (.call 32 (.pair (.var 12)
                      (.pair (.pair (fSucc (.var 4)) (.pair (.var 1) (.var 3))) (.var 7))))))))))))))

/-- Slot 33: static `NFPlan` evaluator matching `evalNFPlan`. -/
def bodyEvalPlan : FExpr :=
  .matchPair (.var 0) fZero
    (.matchPair (.var 1) fZero
      (.matchPair (.var 0) fZero
        (.matchPair (.var 4) fZero
          (.matchPair (.var 0)
            (.matchPair (.var 1) fZero
              (.matchPair (.var 7) fZero
                (.matchPair (.var 1) fZero
                  (.matchPair (.call 5 (.pair (.call 28 (.pair (.var 5) (.var 9)))
                                              (.call 7 (.pair (.var 4) (.pair (.var 1) .nil)))))
                    fZero (.call 11 (.pair (valConst (encNat 2)) (.var 1)))))))
            (.matchPair (.var 1)
              (.matchPair (.var 3) fZero
                (.matchPair (.var 1) fZero
                  (.matchPair (.var 11) fZero
                    (.matchPair (.var 1) fZero
                      (.call 29 (.pair (.var 4)
                        (.pair (.call 6 (.pair (.var 12) (.pair (.var 6) fZero)))
                               (.pair (.call 34 (.pair (.var 5) (.var 17))) (.var 0)))))))))
              (.matchPair (.var 5) fZero
                (.matchPair (.var 1) fZero
                  (.call 31 (.pair (.var 2)
                    (.pair (.call 34 (.pair (.var 1) (.var 15))) (.pair (.var 0) (.var 13))))))))))))

/-- Slot 34: maps `bodyEvalPlan` over a list of encoded `NFPlan`s. -/
def bodyEvalPlanList : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 0) .nil
      (.pair (.call 33 (.pair (.var 0) (.var 3))) (.call 34 (.pair (.var 1) (.var 3)))))

/-- Slot 35: streaming existential pattern-match binding search matching `anyMatchPatPure`. -/
def bodyAnyMatchPat : FExpr :=
  .matchPair (.var 0) fFalse
    (.matchPair (.var 0) fFalse
      (.matchPair (.var 3) fFalse
        (.matchPair (.var 1) fFalse
          (.matchPair (.var 4)
            (.matchPair (.var 0) fFalse
              (.matchPair (.var 1) fFalse
                (.matchPair (.var 1) fFalse
                  (.letE (.call 33 (.pair (.var 4) (.pair (.pair (.var 2) (.var 8)) (.var 7))))
                    (.matchPair (.call 5 (.pair (.var 2) (.var 1))) fFalse
                      (.matchPair (.call 16 (.pair (valConst (encNat 2)) (.pair (.var 2) (.var 1))))
                        fFalse (.matchPair (.var 1) fTrue fFalse)))))))
            (.matchPair (.var 7) fFalse
              (.matchPair (.var 2)
                (.call 35 (.pair (.pair (.var 3) (.var 1)) (.var 11)))
                (.matchPair (.var 0) fFalse
                  (.matchPair (.var 3) fFalse
                    (.matchPair (.var 11) fFalse
                      (.matchPair (.var 1) fFalse
                        (.call 36 (.pair (.pair fZero (.call 7 (.pair (.var 4) (.pair (.var 1) .nil))))
                          (.pair (.pair (.var 5) (.var 10))
                                 (.pair (.pair (.var 13) (.var 11)) (.var 21)))))))))))))))

/-- Slot 36: inner bucket scan matching `anyMatchBucketPure`. -/
def bodyAnyMatchBucket : FExpr :=
  .matchPair (.var 0) fFalse
    (.matchPair (.var 0) fFalse
      (.matchPair (.var 1) fFalse
        (.matchPair (.var 5) fFalse
          (.matchPair (.var 0) fFalse
            (.matchPair (.var 3) fFalse
              (.matchPair (.var 1) fFalse
                (fOr
                  (.matchPair (.call 16 (.pair (valConst (encNat 2)) (.pair (.var 5) (.var 10)))) fFalse
                    (.matchPair (.var 1)
                      (.matchPair (.call 27 (.pair (.var 6) (.var 10))) fFalse
                        (.call 35 (.pair (.var 6) (.pair (.call 2 (.pair (.var 4) (.var 1))) (.var 5)))))
                      fFalse))
                  (.call 36 (.pair (.pair (fSucc (.var 10)) (.var 9)) (.var 13))))))))))

/-- Slot 37: disjunction over compiled rules matching `anyRuleMatchPure`. -/
def bodyAnyRuleMatch : FExpr :=
  .matchPair (.var 0) fFalse
    (.matchPair (.var 0) fFalse
      (.matchPair (.var 3) fFalse
        (.matchPair (.var 0) fFalse
          (.matchPair (.var 1) fFalse
            (.matchPair (.var 4) fFalse
              (.matchPair (.var 1) fFalse
                (.matchPair (.var 1) fFalse
                  (fOr
                    (.matchPair (.call 1 (.pair (.var 4) (.var 8))) fFalse
                      (.matchPair (.call 12 (.pair (.call 8 (.var 8)) (.var 4)))
                        (.call 35 (.pair (.pair (.var 2) (.var 8))
                          (.pair .nil (.pair (.pair (.var 3) (.pair (.var 8) (.var 9))) (.var 13)))))
                        fFalse))
                    (.call 37 (.pair (.var 13) (.var 15)))))))))))

/-- Slot 38: one confirmation-table step matching `stepConfList`. -/
def bodyStepConf (D : DeciderATRS) : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 0) .nil
      (.matchPair (.var 3) .nil
        (.matchPair (.var 1) .nil
          (.matchPair (.var 4) .nil
            (.matchPair (.var 1) .nil
              (.letE (.call 38 (.pair (.var 9) (.var 11)))
                (.matchPair
                  (fOr (.call 3 (.pair (.var 9) (.var 7)))
                    (.call 37 (.pair (valConst (encCompiledRules D))
                      (.pair (.pair (.var 3)
                        (.pair (.var 1)
                          (.pair (.call 7 (.pair (.call 7 (.pair (.var 3)
                            (.pair (valConst (encSymTargetSorts D)) fZero))) (.pair (.var 6) .nil))) (.var 2))))
                        (.var 12)))))
                  (.var 0) (.pair (.var 11) (.var 2)))))))))

/-- Slot 39: fixed-iteration confirmation loop matching `iterConfList`. -/
def bodyIterConf : FExpr :=
  .matchPair (.var 0) .nil
    (.matchPair (.var 1) .nil
      (.matchPair (.var 1) .nil
        (.matchPair (.var 4)
          (.var 0)
          (.call 39 (.pair (.var 1)
            (.pair (.var 4) (.pair (.call 38 (.pair (.var 4) (.var 5))) (.var 3))))))))

/-- Slot 0: end-to-end entry point for Algorithm 5.2 on `encBitList x`. -/
def bodyAlgDecideEntry (D : DeciderATRS) : FExpr :=
  .letE (.call 21 (.pair (.var 0) (valConst (encSortSpecs D))))
    (.letE (.call 26 (.pair (valConst (encDefnSymSpecs D)) (.var 0)))
      (.letE (.call 39 (.pair (.var 0) (.pair (.var 0) (.pair .nil (.var 1)))))
        (.letE (fFst (.call 20 (.pair (.var 3) (.pair fTrue fFalse))))
          (.letE (.call 7 (.pair (valConst (encNat (sortId D D.sortList))) (.pair (fSnd (.var 3)) .nil)))
            (.letE (.matchPair (.call 5 (.pair (.var 1) (.var 0))) fZero
              (.call 11 (.pair (valConst (encNat 2)) (.var 1))))
              (.call 3 (.pair
                (.pair (valConst (encNat (symId D D.dDecide)))
                  (.pair (.pair (.var 0) .nil) (valConst (encTerm D (.sym D.cTrue)))))
                (.var 3))))))))

/-- Extra 20 `FExpr` function bodies placed at indices `20..39`. -/
def algExtraFns (D : DeciderATRS) : List FExpr :=
  [ bodyInputBucket D, bodyBuildStat, bodySemCard, bodyMapSemCard, bodyMkKeysBucket,
    bodyMkKeysArgLists, bodyBuildAllKeys, bodyMatchPattern, bodySubstTerm, bodyApplyList,
    bodySemOfPredConf, bodyPackCurry, bodyPackCurryLoop, bodyEvalPlan, bodyEvalPlanList,
    bodyAnyMatchPat, bodyAnyMatchBucket, bodyAnyRuleMatch, bodyStepConf D, bodyIterConf ]

/-- Complete 40-function `FExpr` program implementing Algorithm 5.2 for `D`. -/
def algDecideProg (D : DeciderATRS) : List FExpr :=
  bodyAlgDecideEntry D :: stdLibFns ++ algExtraFns D

/-- `algDecideProg D` hosts the 19-function standard library at `prog[1..19]`. -/
theorem algDecideProg_hasStdLib (D : DeciderATRS) : HasStdLib (algDecideProg D) :=
  hasStdLib_of_prefix (bodyAlgDecideEntry D) (algExtraFns D)

/-- `1 <= (algDecideProg D).length`. -/
theorem algDecideProg_len_pos (D : DeciderATRS) : 1 <= (algDecideProg D).length :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Predicate certifying that `prog` hosts `stdLibFns` (`1..19`) and `algExtraFns D` (`20..39`). -/
structure HasAlgProg (D : DeciderATRS) (prog : List FExpr) : Prop where
  -- Standard library slots `1..19`.
  hlib : HasStdLib prog
  -- Slot 20: `bodyInputBucket D`.
  h20 : prog[20]? = some (bodyInputBucket D)
  -- Slot 21: `bodyBuildStat`.
  h21 : prog[21]? = some bodyBuildStat
  -- Slot 22: `bodySemCard`.
  h22 : prog[22]? = some bodySemCard
  -- Slot 23: `bodyMapSemCard`.
  h23 : prog[23]? = some bodyMapSemCard
  -- Slot 24: `bodyMkKeysBucket`.
  h24 : prog[24]? = some bodyMkKeysBucket
  -- Slot 25: `bodyMkKeysArgLists`.
  h25 : prog[25]? = some bodyMkKeysArgLists
  -- Slot 26: `bodyBuildAllKeys`.
  h26 : prog[26]? = some bodyBuildAllKeys
  -- Slot 27: `bodyMatchPattern`.
  h27 : prog[27]? = some bodyMatchPattern
  -- Slot 28: `bodySubstTerm`.
  h28 : prog[28]? = some bodySubstTerm
  -- Slot 29: `bodyApplyList`.
  h29 : prog[29]? = some bodyApplyList
  -- Slot 30: `bodySemOfPredConf`.
  h30 : prog[30]? = some bodySemOfPredConf
  -- Slot 31: `bodyPackCurry`.
  h31 : prog[31]? = some bodyPackCurry
  -- Slot 32: `bodyPackCurryLoop`.
  h32 : prog[32]? = some bodyPackCurryLoop
  -- Slot 33: `bodyEvalPlan`.
  h33 : prog[33]? = some bodyEvalPlan
  -- Slot 34: `bodyEvalPlanList`.
  h34 : prog[34]? = some bodyEvalPlanList
  -- Slot 35: `bodyAnyMatchPat`.
  h35 : prog[35]? = some bodyAnyMatchPat
  -- Slot 36: `bodyAnyMatchBucket`.
  h36 : prog[36]? = some bodyAnyMatchBucket
  -- Slot 37: `bodyAnyRuleMatch`.
  h37 : prog[37]? = some bodyAnyRuleMatch
  -- Slot 38: `bodyStepConf D`.
  h38 : prog[38]? = some (bodyStepConf D)
  -- Slot 39: `bodyIterConf`.
  h39 : prog[39]? = some bodyIterConf

/-- `algDecideProg D` satisfies `HasAlgProg D`. -/
theorem algDecideProg_hasAlgProg (D : DeciderATRS) : HasAlgProg D (algDecideProg D) :=
  { hlib := algDecideProg_hasStdLib D,
    h20 := rfl, h21 := rfl, h22 := rfl, h23 := rfl, h24 := rfl,
    h25 := rfl, h26 := rfl, h27 := rfl, h28 := rfl, h29 := rfl,
    h30 := rfl, h31 := rfl, h32 := rfl, h33 := rfl, h34 := rfl,
    h35 := rfl, h36 := rfl, h37 := rfl, h38 := rfl, h39 := rfl }

/-- Master value-size bound bundle for a run of `algDecideProg D` on input `x` with `B = bList D.atrs s`. -/
structure AlgBounds (D : DeciderATRS) (x : List Bool) (B : List (Term D.sig)) (U M : Nat) : Prop where
  -- Positive cardinality bound `U`.
  hU : 1 <= U
  -- `U` is bounded by `M`.
  hUM : U <= M
  -- `B.length <= M`.
  hB : B.length <= M
  -- `x.length + 1 <= M`.
  hx : x.length + 1 <= M
  -- `(encBitList x).size <= M`.
  hBits : (encBitList x).size <= M
  -- `(encBaseCards D B).size <= M`.
  hBaseCards : (encBaseCards D B).size <= M
  -- `(encBuckets D B).size <= M`.
  hBuckets : (encBuckets D B).size <= M
  -- `(encList (encStmtKey D) (allStmts B D.allSyms)).size <= M`.
  hAllKeys : (encList (encStmtKey D) (allStmts B D.allSyms)).size <= M
  -- `(encSortSpecs D).size <= M`.
  hSortSpecs : (encSortSpecs D).size <= M
  -- `(encDefnSymSpecs D).size <= M`.
  hDefnSpecs : (encDefnSymSpecs D).size <= M
  -- `(encCompiledRules D).size <= M`.
  hCompRules : (encCompiledRules D).size <= M
  -- `(encSymTargetSorts D).size <= M`.
  hSymTargets : (encSymTargetSorts D).size <= M
  -- Every base-sort cardinality is bounded by `U`.
  hBaseCardLt : forall s : D.sig.SortId, semCard B (.base s) <= U
  -- Every term in `B` has encoded size at most `M`.
  hTermB : forall t : Term D.sig, Membership.mem B t -> (encTerm D t).size <= M
  -- Every encoded sort ID has size at most `M`.
  hSortId : forall s : D.sig.SortId, (encNat (sortId D s)).size <= M
  -- Every encoded symbol ID has size at most `M`.
  hSymId : forall f : D.sig.Sym, (encNat (symId D f)).size <= M
  -- Every encoded `cNil`, `cBit0`, `cBit1`, `cCons`, `cTrue` term has size at most `M`.
  hCtorTerm : (encTerm D (.sym D.cNil)).size <= M /\ (encTerm D (.sym D.cBit0)).size <= M /\
    (encTerm D (.sym D.cBit1)).size <= M /\ (encTerm D (.sym D.cCons)).size <= M /\
    (encTerm D (.sym D.cTrue)).size <= M
  -- Input bucket encoded size is bounded by `M` for any sort flags.
  hInBuck : forall (bL bS : Bool) (y : List Bool), y.length <= x.length ->
    (encTerm D (D.encodeBits y)).size <= M /\
    (encList (encTerm D) (inputBucketPure D bL bS y)).size <= M
  -- Every `baseBucket B s` encoded list has size at most `M`.
  hBuckSize : forall s : D.sig.SortId, (encList (encTerm D) (baseBucket B s)).size <= M
  -- Every `rhsBucketForSort D s` encoded list has size at most `M`.
  hRhsBuck : forall s : D.sig.SortId, (encList (encTerm D) (rhsBucketForSort D s)).size <= M
  -- Every `argLists` for defined symbols `f` has encoded size at most `M`.
  hArgLists : forall f : D.sig.Sym, D.sig.isCtor f = false ->
    (encList (encList encNat) (enumNatList ((D.sig.symType f).argTypes.map (semCard B)))).size <= M /\
    (forall a, Membership.mem (D.sig.symType f).argTypes a -> semCard B a <= U) /\
    (encList encNat ((D.sig.symType f).argTypes.map (semCard B))).size <= M

end PNP.KopS17
