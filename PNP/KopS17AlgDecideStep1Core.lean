/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17AlgDecideProgCore

/-!
# Verified `FRuns` Bounds for Algorithm 5.2 Slots `20..29` (Kop & Simonsen 2017, Sec. 5.2)

Self-contained core-Lean, choice-free polynomial `FRuns` correctness and cost proofs for the first
ten Algorithm 5.2 `FExpr` slots (`prog[20..29]` of `algDecideProg D`): input-bucket construction,
static sort-table construction, semantic cardinality computation, statement-key enumeration,
structural pattern matching, term substitution, and iterated functional application.

## Contents

1. **Master-Bound Size Helpers and Standard Library Wrappers:**
   - List-size monotonicity (`encList_len_succ_le_size`, `encList_append_size_ge`), pair projection
     bounds, and uniform `M`-polynomial wrappers for `prog[1..16]`.
2. **Input Bucket and Static Sort Tables (`inputBucket_runs`, `buildStat_runs`):**
   - Verified `FRuns` bounds for slots `20` and `21`.
3. **Semantic Cardinalities and Statement Key Enumeration (`semCard_runs` .. `buildAllKeys_runs`):**
   - Verified `FRuns` bounds for slots `22..26` under `STypeBounded B U`.
4. **Pattern Matching, Substitution, and Iterated Application (`prog[27..29]`):**
   - Verified `FRuns` bounds for `bodyMatchPattern`, `bodySubstTerm`, and `bodyApplyList`.
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Master-Bound Size Helpers and Standard Library Wrappers -/

/-- `xs.length + 1 <= (encList f xs).size` for any encoding `f`. -/
theorem encList_len_succ_le_size {alpha : Type} (f : alpha -> Val) (xs : List alpha) :
    xs.length + 1 <= (encList f xs).size := by
  rw [<- valLen_encList f xs]; exact valLen_lt_size (encList f xs)

/-- Both halves of an encoded list append have size at most the appended list. -/
theorem encList_append_size_ge {alpha : Type} (f : alpha -> Val) :
    forall xs ys : List alpha,
      (encList f xs).size <= (encList f (xs ++ ys)).size /\
      (encList f ys).size <= (encList f (xs ++ ys)).size
  | [], ys => And.intro (Val.size_pos _) (Nat.le_refl _)
  | x :: xs, ys => by
    have ih := encList_append_size_ge f xs ys
    simp only [List.cons_append, encList, Val.size]
    exact And.intro
      (Nat.add_le_add_right (Nat.add_le_add_left ih.1 (f x).size) 1)
      (Nat.le_trans ih.2 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)))

/-- Left component size bound for `Val.pair`. -/
theorem val_pair_left_le (v1 v2 : Val) : v1.size <= (Val.pair v1 v2).size :=
  Nat.le_trans (Nat.le_add_right v1.size v2.size) (Nat.le_succ _)

/-- Right component size bound for `Val.pair`. -/
theorem val_pair_right_le (v1 v2 : Val) : v2.size <= (Val.pair v1 v2).size :=
  Nat.le_trans (Nat.le_add_left v2.size v1.size) (Nat.le_succ _)

/-- Lifts a left pair-component bound from `(Val.pair v1 v2).size <= d * X`. -/
theorem val_pair_left_X {v1 v2 : Val} {d X : Nat} (h : (Val.pair v1 v2).size <= d * X) :
    v1.size <= d * X :=
  Nat.le_trans (val_pair_left_le v1 v2) h

/-- Lifts a right pair-component bound from `(Val.pair v1 v2).size <= d * X`. -/
theorem val_pair_right_X {v1 v2 : Val} {d X : Nat} (h : (Val.pair v1 v2).size <= d * X) :
    v2.size <= d * X :=
  Nat.le_trans (val_pair_right_le v1 v2) h

/-- Lifts `v.size <= M` to `v.size <= 1 * (retScale prog * M)`. -/
theorem le_one_X (prog : List FExpr) {v : Val} {M : Nat} (h : v.size <= M) :
    v.size <= 1 * (retScale prog * M) :=
  lift_X prog (by rw [Nat.one_mul]; exact h)

/-- Lifts any fixed value's size into `v.size * M` when `1 <= M`. -/
theorem val_size_le_self_M (v : Val) {M : Nat} (hM : 1 <= M) : v.size <= v.size * M :=
  const_le_mul_of_pos hM

/-- Lifts any fixed value's size into `v.size * (retScale prog * M)` when `1 <= M`. -/
theorem val_size_le_self_X (prog : List FExpr) (v : Val) {M : Nat} (hM : 1 <= M) :
    v.size <= v.size * (retScale prog * M) :=
  const_le_mul_of_pos (Nat.mul_pos (one_le_retScale prog) hM)

/-- Encoded `Nat` size bound `(encNat a).size <= (2 * k + 1) * M` when `a <= k * M` and `1 <= M`. -/
theorem encNat_size_le_kM {a k M : Nat} (hM : 1 <= M) (ha : a <= k * M) :
    (encNat a).size <= (2 * k + 1) * M := by
  rw [encNat_size, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 ha) hM

/-- Recovers `a <= k * M` from `(encNat a).size <= k * M`. -/
theorem le_of_encNat_size_le {a k M : Nat} (h : (encNat a).size <= k * M) : a <= k * M := by
  rw [encNat_size] at h
  have ha : a <= 2 * a + 1 := by
    rw [Nat.two_mul]; exact Nat.le_trans (Nat.le_add_right a a) (Nat.le_succ _)
  exact Nat.le_trans ha h

/-- Introduces an existential over `Nat` with witness synthesized from the proof body. -/
theorem exists_intro_flip {P : Nat -> Prop} {w : Nat} (h : P w) : Exists P := Exists.intro w h

/-- Introduces nested existentials over `C` and `e` with `C` synthesized from the proof body. -/
theorem exists2_intro_flip {P : Nat -> Nat -> Prop} (e : Nat) {C : Nat} (h : P C e) :
    Exists fun c => Exists fun k => P c k := Exists.intro C (Exists.intro e h)

/-- Widens a polynomial bound `C1` to `C1 + C2`. -/
theorem poly_le_left {r C1 C2 e P M : Nat} (h : r <= C1 * P * M ^ e) :
    r <= (C1 + C2) * P * M ^ e :=
  Nat.le_trans h (Nat.mul_le_mul_right (M ^ e) (Nat.mul_le_mul_right P (Nat.le_add_right C1 C2)))

/-- Widens a polynomial bound `C2` to `C1 + C2`. -/
theorem poly_le_right {r C1 C2 e P M : Nat} (h : r <= C2 * P * M ^ e) :
    r <= (C1 + C2) * P * M ^ e :=
  Nat.le_trans h (Nat.mul_le_mul_right (M ^ e) (Nat.mul_le_mul_right P (Nat.le_add_left C2 C1)))

/-- Closes `0 + c * (P * M) <= c * P * M ^ e` when `1 <= M` and `1 <= e`. -/
theorem poly_zero_lin {c P M e : Nat} (hM : 1 <= M) (he : 1 <= e) :
    0 + c * (P * M) <= c * P * M ^ e := by
  rw [Nat.zero_add]; exact poly_lin hM he

/-- Combines one polynomial bound and linear overhead at exponent `e >= 1`. -/
theorem poly_add1_lin {r1 C1 c e P M : Nat} (hM : 1 <= M) (he : 1 <= e)
    (h1 : r1 <= C1 * P * M ^ e) :
    r1 + c * (P * M) <= (C1 + c) * P * M ^ e :=
  poly_add_le h1 (poly_lin hM he)

/-- Combines two polynomial bounds and linear overhead at exponent `e >= 1`. -/
theorem poly_add2_lin {r1 r2 C1 C2 c e P M : Nat} (hM : 1 <= M) (he : 1 <= e)
    (h1 : r1 <= C1 * P * M ^ e) (h2 : r2 <= C2 * P * M ^ e) :
    r1 + r2 + c * (P * M) <= (C1 + C2 + c) * P * M ^ e :=
  poly_add_le (poly_add_le h1 h2) (poly_lin hM he)

/-- Combines three polynomial bounds and linear overhead at exponent `e >= 1`. -/
theorem poly_add3_lin {r1 r2 r3 C1 C2 C3 c e P M : Nat} (hM : 1 <= M) (he : 1 <= e)
    (h1 : r1 <= C1 * P * M ^ e) (h2 : r2 <= C2 * P * M ^ e) (h3 : r3 <= C3 * P * M ^ e) :
    r1 + r2 + r3 + c * (P * M) <= (C1 + C2 + C3 + c) * P * M ^ e :=
  poly_add_le (poly_add_le (poly_add_le h1 h2) h3) (poly_lin hM he)

/-- Combines four polynomial bounds and linear overhead at exponent `e >= 1`. -/
theorem poly_add4_lin {r1 r2 r3 r4 C1 C2 C3 C4 c e P M : Nat} (hM : 1 <= M) (he : 1 <= e)
    (h1 : r1 <= C1 * P * M ^ e) (h2 : r2 <= C2 * P * M ^ e)
    (h3 : r3 <= C3 * P * M ^ e) (h4 : r4 <= C4 * P * M ^ e) :
    r1 + r2 + r3 + r4 + c * (P * M) <= (C1 + C2 + C3 + C4 + c) * P * M ^ e :=
  poly_add_le (poly_add_le (poly_add_le (poly_add_le h1 h2) h3) h4) (poly_lin hM he)

/-- Combines five polynomial bounds and linear overhead at exponent `e >= 1`. -/
theorem poly_add5_lin {r1 r2 r3 r4 r5 C1 C2 C3 C4 C5 c e P M : Nat} (hM : 1 <= M) (he : 1 <= e)
    (h1 : r1 <= C1 * P * M ^ e) (h2 : r2 <= C2 * P * M ^ e) (h3 : r3 <= C3 * P * M ^ e)
    (h4 : r4 <= C4 * P * M ^ e) (h5 : r5 <= C5 * P * M ^ e) :
    r1 + r2 + r3 + r4 + r5 + c * (P * M) <= (C1 + C2 + C3 + C4 + C5 + c) * P * M ^ e :=
  poly_add_le (poly_add_le (poly_add_le (poly_add_le (poly_add_le h1 h2) h3) h4) h5) (poly_lin hM he)

/-- Combines six polynomial bounds and linear overhead at exponent `e >= 1`. -/
theorem poly_add6_lin {r1 r2 r3 r4 r5 r6 C1 C2 C3 C4 C5 C6 c e P M : Nat} (hM : 1 <= M) (he : 1 <= e)
    (h1 : r1 <= C1 * P * M ^ e) (h2 : r2 <= C2 * P * M ^ e) (h3 : r3 <= C3 * P * M ^ e)
    (h4 : r4 <= C4 * P * M ^ e) (h5 : r5 <= C5 * P * M ^ e) (h6 : r6 <= C6 * P * M ^ e) :
    r1 + r2 + r3 + r4 + r5 + r6 + c * (P * M) <= (C1 + C2 + C3 + C4 + C5 + C6 + c) * P * M ^ e :=
  poly_add_le (poly_add_le (poly_add_le (poly_add_le (poly_add_le (poly_add_le h1 h2) h3) h4) h5) h6)
    (poly_lin hM he)

/-- Uniform `M`-polynomial wrapper for `valEq_runs` (`prog[1]`). -/
theorem valEq_runs_M {prog : List FExpr} (hlib : HasStdLib prog) {a b : Val} {ca cb M : Nat}
    (ha : a.size <= ca * M) (hb : b.size <= cb * M) :
    FRuns prog [.pair a b] bodyValEq (encBool (decide (a = b)))
      ((2000 * (ca + cb) ^ 2) * retScale prog * M ^ 2) :=
  (valEq_runs hlib a b).mono (poly_scale_pow (lin_add_le ha hb))

/-- Uniform `M`-polynomial wrapper for `listAppend_runs` (`prog[2]`). -/
theorem listAppend_runs_M {prog : List FExpr} (hlib : HasStdLib prog) {xs ys : Val} {c1 c2 M : Nat}
    (h1 : xs.size <= c1 * M) (h2 : ys.size <= c2 * M) :
    FRuns prog [.pair xs ys] bodyListAppend (valAppend xs ys)
      ((2000 * (c1 + c2) ^ 2) * retScale prog * M ^ 2) :=
  (listAppend_runs hlib xs ys).mono (poly_scale_pow (lin_add_le h1 h2))

/-- Uniform `M`-polynomial wrapper for `listMem_runs` (`prog[3]`). -/
theorem listMem_runs_M {prog : List FExpr} (hlib : HasStdLib prog) {x xs : Val} {c1 c2 M : Nat}
    (h1 : x.size <= c1 * M) (h2 : xs.size <= c2 * M) :
    FRuns prog [.pair x xs] bodyListMem (encBool (valMem x xs))
      ((4000 * (c1 + c2) ^ 3) * retScale prog * M ^ 3) :=
  (listMem_runs hlib x xs).mono (poly_scale_pow (lin_add_le h1 h2))

/-- Uniform `M`-polynomial wrapper for `listDedup_runs` (`prog[4]`). -/
theorem listDedup_runs_M {prog : List FExpr} (hlib : HasStdLib prog) {xs : Val} {c M : Nat}
    (h : xs.size <= c * M) :
    FRuns prog [xs] bodyListDedup (valDedup xs)
      ((6000 * c ^ 4) * retScale prog * M ^ 4) :=
  (listDedup_runs hlib xs).mono (poly_scale_pow h)

/-- Uniform `M`-polynomial wrapper for `listIdxOf_runs` (`prog[5]`). -/
theorem listIdxOf_runs_M {prog : List FExpr} (hlib : HasStdLib prog) {x xs : Val} {c1 c2 M : Nat}
    (h1 : x.size <= c1 * M) (h2 : xs.size <= c2 * M) :
    FRuns prog [.pair x xs] bodyListIdxOf (encOpt encNat (valIdxOf x xs))
      ((4000 * (c1 + c2) ^ 3) * retScale prog * M ^ 3) :=
  (listIdxOf_runs hlib x xs).mono (poly_scale_pow (lin_add_le h1 h2))

/-- Uniform `M`-polynomial wrapper for `listNthDef_runs` (`prog[6]`). -/
theorem listNthDef_runs_M {prog : List FExpr} (hlib : HasStdLib prog) {defVal xs : Val} {n c1 c2 c3 M : Nat}
    (h1 : xs.size <= c1 * M) (h2 : (encNat n).size <= c2 * M) (h3 : defVal.size <= c3 * M) :
    FRuns prog [.pair xs (.pair (encNat n) defVal)] bodyListNthDef (valNthDef defVal xs n)
      ((3000 * (c1 + c2 + c3) ^ 2) * retScale prog * M ^ 2) :=
  (listNthDef_runs hlib defVal xs n).mono (poly_scale_pow (lin_add_le (lin_add_le h1 h2) h3))

/-- Uniform `M`-polynomial wrapper for `listLookupDef_runs` (`prog[7]`). -/
theorem listLookupDef_runs_M {prog : List FExpr} (hlib : HasStdLib prog) {k defVal kvs : Val}
    {c1 c2 c3 M : Nat}
    (h1 : k.size <= c1 * M) (h2 : kvs.size <= c2 * M) (h3 : defVal.size <= c3 * M) :
    FRuns prog [.pair k (.pair kvs defVal)] bodyListLookupDef (valLookupDef k defVal kvs)
      ((6000 * (c1 + c2 + c3) ^ 3) * retScale prog * M ^ 3) :=
  (listLookupDef_runs hlib k defVal kvs).mono (poly_scale_pow (lin_add_le (lin_add_le h1 h2) h3))

/-- Uniform `M`-polynomial wrapper for `listLen_runs` (`prog[8]`). -/
theorem listLen_runs_M {prog : List FExpr} (hlib : HasStdLib prog) {xs : Val} {c M : Nat}
    (h : xs.size <= c * M) :
    FRuns prog [xs] bodyListLen (encNat (valLen xs))
      ((2000 * c ^ 2) * retScale prog * M ^ 2) :=
  (listLen_runs hlib xs).mono (poly_scale_pow h)

/-- Uniform `M`-polynomial wrapper for `natAdd_runs` (`prog[9]`). -/
theorem natAdd_runs_M {prog : List FExpr} (hlib : HasStdLib prog) {a b ca cb M : Nat}
    (hM : 1 <= M) (ha : a <= ca * M) (hb : b <= cb * M) :
    FRuns prog [.pair (encNat a) (encNat b)] bodyNatAdd (encNat (a + b))
      ((2000 * (ca + cb + 1) ^ 2) * retScale prog * M ^ 2) :=
  (natAdd_runs hlib a b).mono (poly_scale_pow (lin_add_le (lin_add_le ha hb) (by rw [Nat.one_mul]; exact hM)))

/-- Uniform `M`-polynomial wrapper for `natMul_runs` (`prog[10]`). -/
theorem natMul_runs_M {prog : List FExpr} (hlib : HasStdLib prog) {a b ca cb cp M : Nat}
    (hM : 1 <= M) (hp : a * b <= cp * M) (ha : a <= ca * M) (hb : b <= cb * M) :
    FRuns prog [.pair (encNat a) (encNat b)] bodyNatMul (encNat (a * b))
      ((4000 * (cp + ca + cb + 1) ^ 3) * retScale prog * M ^ 3) :=
  (natMul_runs hlib a b).mono (poly_scale_pow
    (lin_add_le (lin_add_le (lin_add_le hp ha) hb) (by rw [Nat.one_mul]; exact hM)))

/-- Uniform `M`-polynomial wrapper for `natPow_runs` (`prog[11]`). -/
theorem natPow_runs_M {prog : List FExpr} (hlib : HasStdLib prog) {b e cb ce cp M : Nat}
    (hM : 1 <= M) (hp : b ^ e <= cp * M) (hb : b <= cb * M) (he : e <= ce * M) :
    FRuns prog [.pair (encNat b) (encNat e)] bodyNatPow (encNat (b ^ e))
      ((40000 * (cp + cb + 2 * ce + 2) ^ 4) * retScale prog * M ^ 4) := by
  have h2e : 2 * e <= (2 * ce) * M := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 he
  have h2 : 2 <= 2 * M := const_le_mul_of_pos hM
  exact (natPow_runs hlib b e).mono (poly_scale_pow (lin_add_le (lin_add_le (lin_add_le hp hb) h2e) h2))

/-- Uniform `M`-polynomial wrapper for `natLt_runs` (`prog[12]`). -/
theorem natLt_runs_M {prog : List FExpr} (hlib : HasStdLib prog) {a b ca cb M : Nat}
    (hM : 1 <= M) (ha : a <= ca * M) (hb : b <= cb * M) :
    FRuns prog [.pair (encNat a) (encNat b)] bodyNatLt (encBool (decide (a < b)))
      ((2000 * (ca + cb + 1) ^ 2) * retScale prog * M ^ 2) :=
  (natLt_runs hlib b a).mono (poly_scale_pow (lin_add_le (lin_add_le ha hb) (by rw [Nat.one_mul]; exact hM)))

/-- Uniform `M`-polynomial wrapper for `getDigit_runs` (`prog[16]`). -/
theorem getDigit_runs_M {prog : List FExpr} (hlib : HasStdLib prog) {base code j cb cc cj M : Nat}
    (hM : 1 <= M) (hc : code <= cc * M) (hb : base <= cb * M) (hj : j <= cj * M) :
    FRuns prog [.pair (encNat base) (.pair (encNat code) (encNat j))] bodyGetDigit
      (encNat (getDigit base code j))
      ((24000 * (cc + cb + cj + 1) ^ 4) * retScale prog * M ^ 4) :=
  (getDigit_runs hlib base code j).mono (poly_scale_pow
    (lin_add_le (lin_add_le (lin_add_le hc hb) hj) (by rw [Nat.one_mul]; exact hM)))

/-- Uniform `M`-polynomial wrapper for `enumNatList_runs` (`prog[19]`) at fixed arity `k`. -/
theorem enumNatList_runs_M {prog : List FExpr} (hlib : HasStdLib prog) (k : Nat) :
    Exists fun C => forall (bounds : List Nat) (U M : Nat),
      bounds.length = k -> 1 <= U -> U <= M ->
      (forall b, Membership.mem bounds b -> b <= U) ->
      FRuns prog [encList encNat bounds] bodyEnumNatList (encList (encList encNat) (enumNatList bounds))
        (C * retScale prog * M ^ (3 * (k + 3))) := by
  let K0 := 8 * (4 * k + 3) + 3
  refine Exists.intro (20000 * (k + 1) * K0 ^ 3) (fun bounds U M hlen hU hUM hall => ?_)
  have hM : 1 <= M := Nat.le_trans hU hUM
  let Q := U ^ bounds.length
  let S := (U + 1) * ((2 * U + 2) * (Q * (bounds.length * (2 * U + 2) + 2) + 1)) + U + 2
  have hQ : Q <= M ^ k := by dsimp only [Q]; rw [hlen]; exact Nat.pow_le_pow_left hUM k
  have hU1 : U + 1 <= 2 * M := by rw [Nat.two_mul]; exact Nat.add_le_add hUM hM
  have h2U2 : 2 * U + 2 <= 4 * M := by
    have h1 : 2 * U + 2 = 2 * (U + 1) := by rw [Nat.mul_add, Nat.mul_one]
    rw [h1]
    have h2 := Nat.mul_le_mul_left 2 hU1
    rw [<- Nat.mul_assoc] at h2; exact h2
  have hinner : bounds.length * (2 * U + 2) + 2 <= (4 * k + 2) * M := by
    rw [hlen]
    have h1 : k * (2 * U + 2) <= (4 * k) * M := by
      have ha := Nat.mul_le_mul_left k h2U2
      rw [<- Nat.mul_assoc, Nat.mul_comm k 4] at ha; exact ha
    exact lin_add_le h1 (const_le_mul_of_pos hM)
  have hQ1 : Q * (bounds.length * (2 * U + 2) + 2) + 1 <= (4 * k + 3) * M ^ (k + 1) := by
    have h1 : Q * (bounds.length * (2 * U + 2) + 2) <= (4 * k + 2) * M ^ (k + 1) := by
      have ha := Nat.mul_le_mul hQ hinner
      have heq : M ^ k * ((4 * k + 2) * M) = (4 * k + 2) * M ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (M ^ k) ((4 * k + 2) * M), Nat.mul_assoc (4 * k + 2) M (M ^ k),
          Nat.mul_comm M (M ^ k)]
      rw [heq] at ha; exact ha
    have h2 : 1 <= 1 * M ^ (k + 1) := by rw [Nat.one_mul]; exact Nat.pow_pos hM
    have hsum := lin_add_le h1 h2
    rw [Nat.add_assoc] at hsum; exact hsum
  have hM2 : (2 * U + 2) * (Q * (bounds.length * (2 * U + 2) + 2) + 1) <= (4 * (4 * k + 3)) * M ^ (k + 2) := by
    have ha := Nat.mul_le_mul h2U2 hQ1
    have heq : 4 * M * ((4 * k + 3) * M ^ (k + 1)) = 4 * (4 * k + 3) * M ^ (k + 2) := by
      conv => rhs; rw [Nat.pow_succ]
      rw [Nat.mul_assoc 4 M ((4 * k + 3) * M ^ (k + 1)),
        Nat.mul_comm M ((4 * k + 3) * M ^ (k + 1)), Nat.mul_assoc (4 * k + 3) (M ^ (k + 1)) M,
        <- Nat.mul_assoc 4 (4 * k + 3)]
    rw [heq] at ha; exact ha
  have hM3 : (U + 1) * ((2 * U + 2) * (Q * (bounds.length * (2 * U + 2) + 2) + 1)) <=
      (8 * (4 * k + 3)) * M ^ (k + 3) := by
    have ha := Nat.mul_le_mul hU1 hM2
    have heq : 2 * M * (4 * (4 * k + 3) * M ^ (k + 2)) = 8 * (4 * k + 3) * M ^ (k + 3) := by
      conv => rhs; rw [Nat.pow_succ]
      rw [Nat.mul_assoc 2 M (4 * (4 * k + 3) * M ^ (k + 2)),
        Nat.mul_comm M (4 * (4 * k + 3) * M ^ (k + 2)), Nat.mul_assoc (4 * (4 * k + 3)) (M ^ (k + 2)) M,
        <- Nat.mul_assoc 2 (4 * (4 * k + 3)), <- Nat.mul_assoc 2 4 (4 * k + 3)]
    rw [heq] at ha; exact ha
  have hU2 : U + 2 <= 3 * M ^ (k + 3) := by
    have h1 : U + 2 <= 3 * M := by
      have ha : U + 2 <= 1 * M + 2 * M := Nat.add_le_add (by rw [Nat.one_mul]; exact hUM) (const_le_mul_of_pos hM)
      rw [<- Nat.add_mul] at ha; exact ha
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 3 (le_pow_of_pos hM (k + 3) (Nat.succ_le_succ (Nat.zero_le _))))
  have hS : S <= K0 * M ^ (k + 3) := by
    dsimp only [S, K0]; rw [Nat.add_assoc _ U 2]; exact lin_add_le hM3 hU2
  have hS3 : ((U + 1) * ((2 * U + 2) * (U ^ k * (k * (2 * U + 2) + 2) + 1)) + U + 2) ^ 3 <=
      K0 ^ 3 * M ^ (3 * (k + 3)) := by
    have h1 := Nat.pow_le_pow_left hS 3
    dsimp only [S, Q] at h1; rw [hlen] at h1
    rw [Nat.mul_pow, <- Nat.pow_mul, Nat.mul_comm (k + 3) 3] at h1; exact h1
  refine (enumNatList_runs hlib U hU bounds hall).mono ?_
  rw [hlen]
  have hmul := Nat.mul_le_mul_left (20000 * retScale prog * (k + 1)) hS3
  have heq : 20000 * retScale prog * (k + 1) * (K0 ^ 3 * M ^ (3 * (k + 3))) =
      20000 * (k + 1) * K0 ^ 3 * retScale prog * M ^ (3 * (k + 3)) := by
    rw [<- Nat.mul_assoc (20000 * retScale prog * (k + 1)) (K0 ^ 3),
      Nat.mul_assoc 20000 (retScale prog) (k + 1), Nat.mul_comm (retScale prog) (k + 1),
      <- Nat.mul_assoc 20000 (k + 1) (retScale prog),
      Nat.mul_assoc (20000 * (k + 1)) (retScale prog) (K0 ^ 3), Nat.mul_comm (retScale prog) (K0 ^ 3),
      <- Nat.mul_assoc (20000 * (k + 1)) (K0 ^ 3) (retScale prog)]
  rw [heq] at hmul; exact hmul

/-! ## Section 2: Input Bucket and Static Sort-Table Construction (`prog[20..21]`) -/

/-- Correctness and linear iteration cost bound for `bodyInputBucket D` (`prog[20]`). -/
theorem inputBucket_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog)
    (bL bS : Bool) (M : Nat) (hM : 1 <= M)
    (hcNil : (encTerm D (.sym D.cNil)).size <= M)
    (hcBit0 : (encTerm D (.sym D.cBit0)).size <= M)
    (hcBit1 : (encTerm D (.sym D.cBit1)).size <= M)
    (hcCons : (encTerm D (.sym D.cCons)).size <= M) :
    forall y : List Bool,
      (encBitList y).size <= M ->
      (forall z : List Bool, z.length <= y.length ->
        (encTerm D (D.encodeBits z)).size <= M /\
        (encList (encTerm D) (inputBucketPure D bL bS z)).size <= M) ->
      FRuns prog [.pair (encBitList y) (.pair (encBool bL) (encBool bS))] (bodyInputBucket D)
        (.pair (encTerm D (D.encodeBits y)) (encList (encTerm D) (inputBucketPure D bL bS y)))
        ((y.length + 1) * (20000 * retScale prog * M)) := by
  let P := retScale prog; let X := P * M
  have hP : 1 <= P := one_le_retScale prog
  have hX : 1 <= X := Nat.mul_pos hP hM
  have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
  have hnilX : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
  have hbL : (encBool bL).size <= 3 * X := Nat.le_trans (encBool_size_le bL) (const_le_mul_of_pos hX)
  have hbS : (encBool bS).size <= 3 * X := Nat.le_trans (encBool_size_le bS) (const_le_mul_of_pos hX)
  have hfl : (Val.pair (encBool bL) (encBool bS)).size <= 7 * X := pair_size_le_X hbL hbS hX
  have hcNilX : (encTerm D (.sym D.cNil)).size <= 1 * X := le_one_X prog hcNil
  have hcBit0X : (encTerm D (.sym D.cBit0)).size <= 1 * X := le_one_X prog hcBit0
  have hcBit1X : (encTerm D (.sym D.cBit1)).size <= 1 * X := le_one_X prog hcBit1
  have hcConsX : (encTerm D (.sym D.cCons)).size <= 1 * X := le_one_X prog hcCons
  intro y
  induction y with
  | nil =>
    intro hby _
    have hbyX : (encBitList []).size <= 1 * X := le_one_X prog hby
    have hp0 : (Val.pair (encBitList []) (.pair (encBool bL) (encBool bS))).size <= 9 * X :=
      pair_size_le_X hbyX hfl hX
    have he0 : envSize [.pair (encBitList []) (.pair (encBool bL) (encBool bS))] <= 9 * X :=
      envSize_single_le hp0
    have he1 : envSize [encBitList [], .pair (encBool bL) (encBool bS),
        .pair (encBitList []) (.pair (encBool bL) (encBool bS))] <= 17 * X :=
      envSize_cons_le hbyX (envSize_cons_le hfl he0)
    have he2 : envSize [encBool bL, encBool bS, encBitList [], .pair (encBool bL) (encBool bS),
        .pair (encBitList []) (.pair (encBool bL) (encBool bS))] <= 23 * X :=
      envSize_cons_le hbL (envSize_cons_le hbS he1)
    have hbr : FRuns prog [encBool bL, encBool bS, encBitList [], .pair (encBool bL) (encBool bS),
        .pair (encBitList []) (.pair (encBool bL) (encBool bS))]
        (.matchPair (.var 0) .nil (.pair (valConst (encTerm D (.sym D.cNil))) .nil))
        (encList (encTerm D) (inputBucketPure D bL bS [])) (0 + 600 * X) := by
      cases bL with
      | false =>
        exact (FRuns.matchNilX (FRuns.varX 0 rfl he2) (FRuns.nilX hX) hX).mono (by
          simp only [Nat.zero_add]; exact Nat.mul_le_mul_right X (by decide))
      | true =>
        exact (FRuns.matchPairX (FRuns.varX 0 rfl he2)
          (FRuns.pairX (FRuns.nilX hX) (FRuns.valConstX hcNilX) hX) hbL).mono (by
          simp only [Nat.zero_add]; exact Nat.mul_le_mul_right X (by decide))
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
      (FRuns.matchNilX (FRuns.varX 2 rfl he2) (FRuns.pairX hbr (FRuns.valConstX hcNilX) hX) hX) hfl) hp0).mono ?_
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul, Nat.add_zero]
    rw [Nat.mul_assoc 20000 P M]; exact Nat.mul_le_mul_right X (by decide)
  | cons b bs ih =>
    intro hby hsub
    have hbyX : (encBitList (b :: bs)).size <= 1 * X := le_one_X prog hby
    have hbX : (encBool b).size <= 3 * X := Nat.le_trans (encBool_size_le b) (const_le_mul_of_pos hX)
    have hbs : (encBitList bs).size <= M := Nat.le_trans (val_pair_right_le _ _) hby
    have hbsX : (encBitList bs).size <= 1 * X := le_one_X prog hbs
    have hrec_ih := ih hbs (fun z hz => hsub z (Nat.le_trans hz (Nat.le_succ _)))
    have hcur := hsub (b :: bs) (Nat.le_refl _)
    have hprev := hsub bs (Nat.le_succ _)
    have hebsX : (encTerm D (D.encodeBits bs)).size <= 1 * X := le_one_X prog hprev.1
    have htailX : (encList (encTerm D) (inputBucketPure D bL bS bs)).size <= 1 * X := le_one_X prog hprev.2
    have hrecValX : (Val.pair (encTerm D (D.encodeBits bs))
        (encList (encTerm D) (inputBucketPure D bL bS bs))).size <= 3 * X :=
      pair_size_le_X hebsX htailX hX
    have hecurX : (encTerm D (D.encodeBits (b :: bs))).size <= 1 * X := le_one_X prog hcur.1
    let bTerm := encTerm D (.sym (if b then D.cBit1 else D.cBit0))
    have hbTermX : bTerm.size <= 1 * X := by
      dsimp only [bTerm]; cases b with | false => exact hcBit0X | true => exact hcBit1X
    let l1 := encList (encTerm D)
      (if bS then .sym (if b then D.cBit1 else D.cBit0) :: inputBucketPure D bL bS bs else inputBucketPure D bL bS bs)
    have hl1X : l1.size <= 3 * X := by
      dsimp only [l1]; cases bS with
      | false => exact Nat.le_trans htailX (Nat.mul_le_mul_right X (by decide : 1 <= 3))
      | true => exact pair_size_le_X hbTermX htailX hX
    have hp0 : (Val.pair (encBitList (b :: bs)) (.pair (encBool bL) (encBool bS))).size <= 9 * X :=
      pair_size_le_X hbyX hfl hX
    let e0 := [Val.pair (encBitList (b :: bs)) (.pair (encBool bL) (encBool bS))]
    let e1 := encBitList (b :: bs) :: .pair (encBool bL) (encBool bS) :: e0
    let e2 := encBool bL :: encBool bS :: e1
    let e3 := encBool b :: encBitList bs :: e2
    let e4 := Val.pair (encTerm D (D.encodeBits bs)) (encList (encTerm D) (inputBucketPure D bL bS bs)) :: e3
    let e5 := encTerm D (D.encodeBits bs) :: encList (encTerm D) (inputBucketPure D bL bS bs) :: e4
    let e6 := bTerm :: e5
    let e7 := encTerm D (D.encodeBits (b :: bs)) :: e6
    let e8 := l1 :: e7
    have he0 : envSize e0 <= 9 * X := envSize_single_le hp0
    have he1 : envSize e1 <= _ * X := envSize_cons_le hbyX (envSize_cons_le hfl he0)
    have he2 : envSize e2 <= _ * X := envSize_cons_le hbL (envSize_cons_le hbS he1)
    have he3 : envSize e3 <= _ * X := envSize_cons_le hbX (envSize_cons_le hbsX he2)
    have he4 : envSize e4 <= _ * X := envSize_cons_le hrecValX he3
    have he5 : envSize e5 <= _ * X := envSize_cons_le hebsX (envSize_cons_le htailX he4)
    have he6 : envSize e6 <= _ * X := envSize_cons_le hbTermX he5
    have he7 : envSize e7 <= _ * X := envSize_cons_le hecurX he6
    have he7p := envSize_cons_le hnilX (envSize_cons_le hnilX he7)
    have he8 : envSize e8 <= _ * X := envSize_cons_le hl1X he7
    have he8p := envSize_cons_le hnilX (envSize_cons_le hnilX he8)
    have hargRec : (Val.pair (encBitList bs) (.pair (encBool bL) (encBool bS))).size <= 9 * X :=
      pair_size_le_X hbsX hfl hX
    have hcRec := FRuns.callX hprog.h20 (FRuns.pairX (FRuns.varX 5 rfl he3) (FRuns.varX 1 rfl he3) hX)
      hrec_ih hargRec hR
    have hbRun : FRuns prog e5 (.matchPair (.var 3) (valConst (encTerm D (.sym D.cBit0)))
        (valConst (encTerm D (.sym D.cBit1)))) bTerm (0 + 800 * X) := by
      dsimp only [bTerm]; cases b with
      | false =>
        exact (FRuns.matchNilX (FRuns.varX 3 rfl he5) (FRuns.valConstX hcBit0X) hX).mono (by
          simp only [Nat.zero_add]; exact Nat.mul_le_mul_right X (by decide))
      | true =>
        exact (FRuns.matchPairX (FRuns.varX 3 rfl he5) (FRuns.valConstX hcBit1X) hbX).mono (by
          simp only [Nat.zero_add]; exact Nat.mul_le_mul_right X (by decide))
    have htermRun : FRuns prog e6
        (.pair (.pair .nil .nil) (.pair (.pair (.pair .nil .nil)
          (.pair (valConst (encTerm D (.sym D.cCons))) (.var 0))) (.var 1)))
        (encTerm D (D.encodeBits (b :: bs))) (0 + 1400 * X) :=
      (FRuns.pairX
        (FRuns.pairX (FRuns.varX 1 rfl he6)
          (FRuns.pairX (FRuns.pairX (FRuns.varX 0 rfl he6) (FRuns.valConstX hcConsX) hX)
            (FRuns.pairX (FRuns.nilX hX) (FRuns.nilX hX) hX) hX) hX)
        (FRuns.pairX (FRuns.nilX hX) (FRuns.nilX hX) hX) hX).mono (by
          simp only [Nat.zero_add]; exact Nat.mul_le_mul_right X (by decide))
    have hl1Run : FRuns prog e7 (.matchPair (.var 8) (.var 3) (.pair (.var 3) (.var 5))) l1 (0 + 2300 * X) := by
      dsimp only [l1]; cases bS with
      | false =>
        exact (FRuns.matchNilX (FRuns.varX 8 rfl he7) (FRuns.varX 3 rfl he7) hX).mono (by
          simp only [Nat.zero_add]; exact Nat.mul_le_mul_right X (by decide))
      | true =>
        exact (FRuns.matchPairX (FRuns.varX 8 rfl he7)
          (FRuns.pairX (FRuns.varX 5 rfl he7p) (FRuns.varX 3 rfl he7p) hX) hbS).mono (by
          simp only [Nat.zero_add]; exact Nat.mul_le_mul_right X (by decide))
    have hl2Run : FRuns prog e8 (.matchPair (.var 8) (.var 0) (.pair (.var 3) (.var 2)))
        (encList (encTerm D) (inputBucketPure D bL bS (b :: bs))) (0 + 2500 * X) := by
      unfold inputBucketPure; dsimp only [l1]
      cases bL with
      | false =>
        exact (FRuns.matchNilX (FRuns.varX 8 rfl he8) (FRuns.varX 0 rfl he8) hX).mono (by
          simp only [Nat.zero_add]; exact Nat.mul_le_mul_right X (by decide))
      | true =>
        exact (FRuns.matchPairX (FRuns.varX 8 rfl he8)
          (FRuns.pairX (FRuns.varX 2 rfl he8p) (FRuns.varX 3 rfl he8p) hX) hbL).mono (by
          simp only [Nat.zero_add]; exact Nat.mul_le_mul_right X (by decide))
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
      (FRuns.matchPairX (FRuns.varX 2 rfl he2)
        (FRuns.letEX hcRec
          (FRuns.matchPairX (FRuns.varX 0 rfl he4)
            (FRuns.letEX hbRun
              (FRuns.letEX htermRun
                (FRuns.letEX hl1Run
                  (FRuns.pairX hl2Run (FRuns.varX 1 rfl he8) hX) hl1X) hecurX) hbTermX) hrecValX) hrecValX)
        hbyX) hfl) hp0).mono ?_
    simp only [Nat.zero_add, Nat.add_zero, List.length_cons]
    conv => rhs; rw [Nat.succ_mul]
    refine Nat.add_le_add_left ?_ _
    rw [Nat.mul_assoc 20000 P M]; exact Nat.mul_le_mul_right X (by decide)

/-- Encodes sort specifications for a list `ss : List D.sig.SortId`. -/
def encSortSpecsList (D : DeciderATRS) (ss : List D.sig.SortId) : Val :=
  encList (fun s =>
    .pair (encNat (sortId D s))
      (.pair (encBool (decide (D.sortList = s)))
        (.pair (encBool (decide (D.sortSymb = s)))
          (encList (encTerm D) (rhsBucketForSort D s)))))
    ss

/-- Encodes base-sort cardinalities for a list `ss : List D.sig.SortId`. -/
def encBaseCardsList (D : DeciderATRS) (B : List (Term D.sig)) (ss : List D.sig.SortId) : Val :=
  encList (fun s => .pair (encNat (sortId D s)) (encNat (semCard B (.base s)))) ss

/-- Encodes base-sort buckets for a list `ss : List D.sig.SortId`. -/
def encBucketsList (D : DeciderATRS) (B : List (Term D.sig)) (ss : List D.sig.SortId) : Val :=
  encList (fun s => .pair (encNat (sortId D s)) (encList (encTerm D) (baseBucket B s))) ss

/-- Size bound on `encSortSpecsList D ss` under `AlgBounds`. -/
theorem encSortSpecsList_size_le (D : DeciderATRS) {x B U M} (hb : AlgBounds D x B U M) :
    forall ss : List D.sig.SortId, (encSortSpecsList D ss).size <= (ss.length * 12 + 1) * M
  | [] => by simp only [encSortSpecsList, encList, Val.size, List.length_nil, Nat.zero_mul, Nat.zero_add,
      Nat.one_mul]; exact Nat.le_trans hb.hU hb.hUM
  | s :: ss => by
    have hM : 1 <= M := Nat.le_trans hb.hU hb.hUM
    have ih := encSortSpecsList_size_le D hb ss
    simp only [encSortSpecsList, encList, Val.size, List.length_cons]
    have hsId : (encNat (sortId D s)).size <= 1 * M := by rw [Nat.one_mul]; exact hb.hSortId s
    have hrhs : (encList (encTerm D) (rhsBucketForSort D s)).size <= 1 * M := by rw [Nat.one_mul]; exact hb.hRhsBuck s
    have hbL : (encBool (decide (D.sortList = s))).size <= 3 * M :=
      Nat.le_trans (encBool_size_le _) (const_le_mul_of_pos hM)
    have hbS : (encBool (decide (D.sortSymb = s))).size <= 3 * M :=
      Nat.le_trans (encBool_size_le _) (const_le_mul_of_pos hM)
    have hp3 := lin_add_le (lin_add_le hbS hrhs) (by rw [Nat.one_mul]; exact hM)
    have hp2 := lin_add_le (lin_add_le hbL hp3) (by rw [Nat.one_mul]; exact hM)
    have h1 := lin_add_le (lin_add_le hsId hp2) (by rw [Nat.one_mul]; exact hM)
    have htot := lin_add_le (lin_add_le h1 ih) (by rw [Nat.one_mul]; exact hM)
    have heq : 1 + (3 + (3 + 1 + 1) + 1) + 1 + (ss.length * 12 + 1) + 1 = (ss.length + 1) * 12 + 1 := by
      change 11 + (ss.length * 12 + 1) + 1 = (ss.length + 1) * 12 + 1
      rw [Nat.succ_mul, Nat.add_comm 11 (ss.length * 12 + 1), Nat.add_assoc (ss.length * 12) 1 11,
        Nat.add_comm 1 11, Nat.add_assoc (ss.length * 12) 11 1]
    rw [heq] at htot; exact htot

/-- Size bound on `encBaseCardsList D B ss` under `AlgBounds`. -/
theorem encBaseCardsList_size_le (D : DeciderATRS) {x B U M} (hb : AlgBounds D x B U M) :
    forall ss : List D.sig.SortId, (encBaseCardsList D B ss).size <= (ss.length * 6 + 1) * M
  | [] => by simp only [encBaseCardsList, encList, Val.size, List.length_nil, Nat.zero_mul, Nat.zero_add,
      Nat.one_mul]; exact Nat.le_trans hb.hU hb.hUM
  | s :: ss => by
    have hM : 1 <= M := Nat.le_trans hb.hU hb.hUM
    have ih := encBaseCardsList_size_le D hb ss
    simp only [encBaseCardsList, encList, Val.size, List.length_cons]
    have hsId : (encNat (sortId D s)).size <= 1 * M := by rw [Nat.one_mul]; exact hb.hSortId s
    have hsc : (encNat (semCard B (.base s))).size <= 3 * M :=
      encNat_size_le_kM hM (by rw [Nat.one_mul]; exact Nat.le_trans (hb.hBaseCardLt s) hb.hUM)
    have h1 := lin_add_le (lin_add_le hsId hsc) (by rw [Nat.one_mul]; exact hM)
    have htot := lin_add_le (lin_add_le h1 ih) (by rw [Nat.one_mul]; exact hM)
    have heq : 1 + 3 + 1 + (ss.length * 6 + 1) + 1 = (ss.length + 1) * 6 + 1 := by
      change 5 + (ss.length * 6 + 1) + 1 = (ss.length + 1) * 6 + 1
      rw [Nat.succ_mul, Nat.add_comm 5 (ss.length * 6 + 1), Nat.add_assoc (ss.length * 6) 1 5,
        Nat.add_comm 1 5, Nat.add_assoc (ss.length * 6) 5 1]
    rw [heq] at htot; exact htot

/-- Size bound on `encBucketsList D B ss` under `AlgBounds`. -/
theorem encBucketsList_size_le (D : DeciderATRS) {x B U M} (hb : AlgBounds D x B U M) :
    forall ss : List D.sig.SortId, (encBucketsList D B ss).size <= (ss.length * 4 + 1) * M
  | [] => by simp only [encBucketsList, encList, Val.size, List.length_nil, Nat.zero_mul, Nat.zero_add,
      Nat.one_mul]; exact Nat.le_trans hb.hU hb.hUM
  | s :: ss => by
    have hM : 1 <= M := Nat.le_trans hb.hU hb.hUM
    have ih := encBucketsList_size_le D hb ss
    simp only [encBucketsList, encList, Val.size, List.length_cons]
    have hsId : (encNat (sortId D s)).size <= 1 * M := by rw [Nat.one_mul]; exact hb.hSortId s
    have hbk : (encList (encTerm D) (baseBucket B s)).size <= 1 * M := by rw [Nat.one_mul]; exact hb.hBuckSize s
    have h1 := lin_add_le (lin_add_le hsId hbk) (by rw [Nat.one_mul]; exact hM)
    have htot := lin_add_le (lin_add_le h1 ih) (by rw [Nat.one_mul]; exact hM)
    have heq : 1 + 1 + 1 + (ss.length * 4 + 1) + 1 = (ss.length + 1) * 4 + 1 := by
      change 3 + (ss.length * 4 + 1) + 1 = (ss.length + 1) * 4 + 1
      rw [Nat.succ_mul, Nat.add_comm 3 (ss.length * 4 + 1), Nat.add_assoc (ss.length * 4) 1 3,
        Nat.add_comm 1 3, Nat.add_assoc (ss.length * 4) 3 1]
    rw [heq] at htot; exact htot

/-- Correctness and quartic cost bound for `bodyBuildStat` (`prog[21]`) over any sort list `ss`. -/
theorem buildStat_runs_list (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog) :
    forall ss : List D.sig.SortId,
      Exists fun C => forall (x : List Bool) (U M : Nat),
        let B := bList D.atrs (.app (.sym D.dDecide) (D.encodeBits x))
        AlgBounds D x B U M ->
        FRuns prog [.pair (encBitList x) (encSortSpecsList D ss)] bodyBuildStat
          (.pair (encBaseCardsList D B ss) (encBucketsList D B ss))
          (C * retScale prog * M ^ 4)
  | [] => by
    apply exists_intro_flip; intro x U M B hb
    let P := retScale prog; let X := P * M
    have hM : 1 <= M := Nat.le_trans hb.hU hb.hUM
    have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
    have hbx : (encBitList x).size <= 1 * X := le_one_X prog hb.hBits
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hp0 : (Val.pair (encBitList x) .nil).size <= 3 * X := pair_size_le_X hbx hnil hX
    have he0 := envSize_single_le hp0
    have he1 := envSize_cons_le hbx (envSize_cons_le hnil he0)
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0)
      (FRuns.matchNilX (FRuns.varX 1 rfl he1) (FRuns.pairX (FRuns.nilX hX) (FRuns.nilX hX) hX) hX) hp0).mono ?_
    simp only [Nat.zero_add]
    exact poly_lin hM (by decide : 1 <= 4)
  | s :: ss => by
    match buildStat_runs_list D hprog ss with
    | Exists.intro Cr hr =>
      let kSp := (s :: ss).length * 12 + 1
      let kSp' := ss.length * 12 + 1
      let kCard' := ss.length * 6 + 1
      let kBuck' := ss.length * 4 + 1
      apply exists_intro_flip; intro x U M B hb
      let P := retScale prog; let X := P * M
      have hM : 1 <= M := Nat.le_trans hb.hU hb.hUM
      have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
      have hbx : (encBitList x).size <= 1 * X := le_one_X prog hb.hBits
      have hsp : (encSortSpecsList D (s :: ss)).size <= kSp * X := lift_X prog (encSortSpecsList_size_le D hb (s :: ss))
      have hsp' : (encSortSpecsList D ss).size <= kSp' * X := lift_X prog (encSortSpecsList_size_le D hb ss)
      have htc : (encBaseCardsList D B ss).size <= kCard' * X := lift_X prog (encBaseCardsList_size_le D hb ss)
      have htb : (encBucketsList D B ss).size <= kBuck' * X := lift_X prog (encBucketsList_size_le D hb ss)
      have hrecP := pair_size_le_X htc htb hX
      let bL := decide (D.sortList = s); let bS := decide (D.sortSymb = s)
      have hsId : (encNat (sortId D s)).size <= 1 * X := le_one_X prog (hb.hSortId s)
      have hbL : (encBool bL).size <= 3 * X := Nat.le_trans (encBool_size_le bL) (const_le_mul_of_pos hX)
      have hbS : (encBool bS).size <= 3 * X := Nat.le_trans (encBool_size_le bS) (const_le_mul_of_pos hX)
      have hrhs : (encList (encTerm D) (rhsBucketForSort D s)).size <= 1 * X := le_one_X prog (hb.hRhsBuck s)
      have hp2 := pair_size_le_X hbS hrhs hX
      have hp1 := pair_size_le_X hbL hp2 hX
      have hspecS := pair_size_le_X hsId hp1 hX
      have hp0 := pair_size_le_X hbx hsp hX
      have he0 := envSize_single_le hp0
      have he1 := envSize_cons_le hbx (envSize_cons_le hsp he0)
      have he2 := envSize_cons_le hspecS (envSize_cons_le hsp' he1)
      have he3 := envSize_cons_le hsId (envSize_cons_le hp1 he2)
      have he4 := envSize_cons_le hbL (envSize_cons_le hp2 he3)
      have he5 := envSize_cons_le hbS (envSize_cons_le hrhs he4)
      have hinB := hb.hInBuck bL bS x (Nat.le_refl _)
      have hexbX : (encTerm D (D.encodeBits x)).size <= 1 * X := le_one_X prog hinB.1
      have hinBX : (encList (encTerm D) (inputBucketPure D bL bS x)).size <= 1 * X := le_one_X prog hinB.2
      have hpairIn := pair_size_le_X hexbX hinBX hX
      have he5f := envSize_cons_le hexbX (envSize_cons_le hinBX he5)
      have happSz : (valAppend (encList (encTerm D) (inputBucketPure D bL bS x))
          (encList (encTerm D) (rhsBucketForSort D s))).size <= 2 * M := by
        rw [Nat.two_mul]; exact Nat.le_trans (valAppend_size_le _ _) (Nat.add_le_add hinB.2 (hb.hRhsBuck s))
      have happX : (valAppend (encList (encTerm D) (inputBucketPure D bL bS x))
          (encList (encTerm D) (rhsBucketForSort D s))).size <= 2 * X := lift_X prog happSz
      have hbuckEq : valDedup (valAppend (encList (encTerm D) (inputBucketPure D bL bS x))
          (encList (encTerm D) (rhsBucketForSort D s))) = encList (encTerm D) (baseBucket B s) := by
        rw [valAppend_encList, valDedup_encList (encTerm_inj D), <- baseBucket_bList_eq D x s]
      have hbuckX : (encList (encTerm D) (baseBucket B s)).size <= 1 * X := le_one_X prog (hb.hBuckSize s)
      have he6 := envSize_cons_le hbuckX he5
      have hlenEq : valLen (encList (encTerm D) (baseBucket B s)) = (baseBucket B s).length := valLen_encList _ _
      have hlenM : (baseBucket B s).length <= 1 * M := by
        rw [Nat.one_mul]; exact Nat.le_trans (baseBucket_length_le B s) hb.hB
      have hlenX : (encNat (baseBucket B s).length).size <= 3 * X := lift_X prog (encNat_size_le_kM hM hlenM)
      have htwoX : (encNat 2).size <= 5 * X := by rw [encNat_size]; exact const_le_mul_of_pos hX
      have hcardM : semCard B (.base s) <= 1 * M := by
        rw [Nat.one_mul]; exact Nat.le_trans (hb.hBaseCardLt s) hb.hUM
      have hcardX : (encNat (semCard B (.base s))).size <= 3 * X := lift_X prog (encNat_size_le_kM hM hcardM)
      have he7 := envSize_cons_le hcardX he6
      have he8 := envSize_cons_le htc (envSize_cons_le htb he7)
      have harg20 := pair_size_le_X hbx (pair_size_le_X hbL hbS hX) hX
      have hc20 := FRuns.callX hprog.h20
        (FRuns.pairX (FRuns.pairX (FRuns.varX 0 rfl he5) (FRuns.varX 2 rfl he5) hX) (FRuns.varX 8 rfl he5) hX)
        (inputBucket_runs D hprog bL bS M hM hb.hCtorTerm.1 hb.hCtorTerm.2.1 hb.hCtorTerm.2.2.1 hb.hCtorTerm.2.2.2.1
          x hb.hBits (fun z hz => hb.hInBuck bL bS z hz)) harg20 hR
      have hfsnd := FRuns.fSndX hc20 he5f hpairIn
      have harg2 := pair_size_le_X hinBX hrhs hX
      have hc2 := FRuns.callX hprog.hlib.h2 (FRuns.pairX (FRuns.varX 1 rfl he5) hfsnd hX)
        (listAppend_runs_M hprog.hlib (c1 := 1) (c2 := 1)
          (by rw [Nat.one_mul]; exact hinB.2) (by rw [Nat.one_mul]; exact hb.hRhsBuck s)) harg2 hR
      have hc4 := FRuns.callX hprog.hlib.h4 hc2 (listDedup_runs_M hprog.hlib happSz) happX hR
      rw [hbuckEq] at hc4
      have hc8 := FRuns.callX hprog.hlib.h8 (FRuns.varX 0 rfl he6)
        (listLen_runs_M hprog.hlib (c := 1) (by rw [Nat.one_mul]; exact hb.hBuckSize s)) hbuckX hR
      rw [hlenEq] at hc8
      have harg11 := pair_size_le_X htwoX hlenX hX
      have hc11 := FRuns.callX hprog.hlib.h11 (FRuns.pairX hc8 (FRuns.valConstX htwoX) hX)
        (natPow_runs_M hprog.hlib (cb := 2) (ce := 1) (cp := 1) hM hcardM (const_le_mul_of_pos hM) hlenM) harg11 hR
      have harg21 := pair_size_le_X hbx hsp' hX
      have hc21 := FRuns.callX hprog.h21 (FRuns.pairX (FRuns.varX 9 rfl he7) (FRuns.varX 10 rfl he7) hX)
        (hr x U M hb) harg21 hR
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchPairX (FRuns.varX 1 rfl he3)
          (FRuns.matchPairX (FRuns.varX 1 rfl he4)
            (FRuns.letEX hc4 (FRuns.letEX hc11 (FRuns.matchPairX hc21
              (FRuns.pairX
                (FRuns.pairX (FRuns.varX 1 rfl he8) (FRuns.pairX (FRuns.varX 3 rfl he8) (FRuns.varX 8 rfl he8) hX) hX)
                (FRuns.pairX (FRuns.varX 0 rfl he8) (FRuns.pairX (FRuns.varX 2 rfl he8) (FRuns.varX 8 rfl he8) hX) hX)
                hX)
              hrecP) hcardX) hbuckX)
            hp2) hp1) hspecS) hsp) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
      have h20b : (x.length + 1) * (20000 * P * M) <= 20000 * P * M ^ 4 := by
        have h1 : (x.length + 1) * (20000 * P * M) <= 20000 * P * M ^ 2 := by
          have ha := poly_loop_close (n := x.length + 1) (K := 1) (e := 1) (C := 20000) (P := P) (M := M)
            (by rw [Nat.one_mul]; exact hb.hx) (by rw [Nat.pow_one]; exact Nat.le_refl _)
          rw [Nat.one_mul] at ha; exact ha
        exact poly_bump hM (by decide : 2 <= 4) h1
      exact poly_add6_lin hM (by decide : 1 <= 4) h20b
        (poly_bump hM (by decide : 2 <= 4) (Nat.le_refl _))
        (Nat.le_refl _)
        (poly_bump hM (by decide : 2 <= 4) (Nat.le_refl _))
        (Nat.le_refl _) (Nat.le_refl _)

/-- Specialized quartic cost bound for `bodyBuildStat` (`prog[21]`) on `encSortSpecs D`. -/
theorem buildStat_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog) :
    Exists fun C => forall (x : List Bool) (U M : Nat),
      let B := bList D.atrs (.app (.sym D.dDecide) (D.encodeBits x))
      AlgBounds D x B U M ->
      FRuns prog [.pair (encBitList x) (encSortSpecs D)] bodyBuildStat
        (.pair (encBaseCards D B) (encBuckets D B))
        (C * retScale prog * M ^ 4) :=
  buildStat_runs_list D hprog D.allSorts

/-! ## Section 3: Semantic Cardinalities and Statement Key Enumeration (`prog[22..26]`) -/

/-- Recursive bound predicate certifying that `semCard B ty'` is at most `U` for all subtypes `ty'` of `ty`. -/
def STypeBounded {sig : Sig} (B : List (Term sig)) (U : Nat) : SType sig.SortId -> Prop
  | .base s => semCard B (.base s) <= U
  | .arr a b => semCard B (.arr a b) <= U /\ STypeBounded B U a /\ STypeBounded B U b

/-- Every `STypeBounded B U ty` satisfies `semCard B ty <= U`. -/
theorem STypeBounded.le {sig : Sig} {B : List (Term sig)} {U : Nat} :
    forall {ty : SType sig.SortId}, STypeBounded B U ty -> semCard B ty <= U
  | .base _, h => h
  | .arr _ _, h => h.1

/-- Correctness and quartic cost bound for `bodySemCard` (`prog[22]`). -/
theorem semCard_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog) :
    forall ty : SType D.sig.SortId,
      Exists fun C => forall (B : List (Term D.sig)) (U M : Nat),
        1 <= U -> U <= M ->
        (encBaseCards D B).size <= M ->
        STypeBounded B U ty ->
        FRuns prog [.pair (encSType D ty) (encBaseCards D B)] bodySemCard
          (encNat (semCard B ty)) (C * retScale prog * M ^ 4)
  | .base s => by
    apply exists_intro_flip; intro B U M hU hUM hBC _
    let P := retScale prog; let X := P * M
    have hM : 1 <= M := Nat.le_trans hU hUM
    have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
    have hty : (encSType D (.base s)).size <= (encSType D (.base s)).size * X := val_size_le_self_X prog _ hM
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hsIdM : (encNat (sortId D s)).size <= (encNat (sortId D s)).size * M := val_size_le_self_M _ hM
    have hsIdX : (encNat (sortId D s)).size <= (encNat (sortId D s)).size * X := lift_X prog hsIdM
    have hbcX : (encBaseCards D B).size <= 1 * X := le_one_X prog hBC
    have honeM : (encNat 1).size <= 3 * M := by rw [encNat_size]; exact const_le_mul_of_pos hM
    have honeX : (encNat 1).size <= 3 * X := lift_X prog honeM
    have hp0 := pair_size_le_X hty hbcX hX
    have he0 := envSize_single_le hp0
    have he1 := envSize_cons_le hty (envSize_cons_le hbcX he0)
    have he2 := envSize_cons_le hnil (envSize_cons_le hsIdX he1)
    have harg7 := pair_size_le_X hsIdX (pair_size_le_X hbcX honeX hX) hX
    have hc7 := FRuns.callX hprog.hlib.h7
      (FRuns.pairX (FRuns.pairX (FRuns.fSuccX (FRuns.nilX hX) hX) (FRuns.varX 3 rfl he2) hX)
        (FRuns.varX 1 rfl he2) hX)
      (listLookupDef_runs_M hprog.hlib (c2 := 1) hsIdM (by rw [Nat.one_mul]; exact hBC) honeM) harg7 hR
    have hlu : valLookupDef (encNat (sortId D s)) (.pair .nil .nil) (encBaseCards D B) =
        encNat (semCard B (.base s)) := valLookupDef_encBaseCards D B s
    rw [hlu] at hc7
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
      (FRuns.matchNilX (FRuns.varX 0 rfl he2) hc7 hX) hty) hp0).mono ?_
    simp only [Nat.zero_add, Nat.add_zero]
    exact poly_add1_lin hM (by decide : 1 <= 4) (poly_bump hM (by decide : 3 <= 4) (Nat.le_refl _))
  | .arr a b => by
    match semCard_runs D hprog a, semCard_runs D hprog b with
    | Exists.intro Ca ha, Exists.intro Cb hb =>
      apply exists_intro_flip; intro B U M hU hUM hBC htb
      let P := retScale prog; let X := P * M
      have hM : 1 <= M := Nat.le_trans hU hUM
      have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have htag : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
      have haV : (encSType D a).size <= (encSType D a).size * X := val_size_le_self_X prog _ hM
      have hbV : (encSType D b).size <= (encSType D b).size * X := val_size_le_self_X prog _ hM
      have habV := pair_size_le_X haV hbV hX
      have hty := pair_size_le_X htag habV hX
      have hbcX : (encBaseCards D B).size <= 1 * X := le_one_X prog hBC
      have hp0 := pair_size_le_X hty hbcX hX
      have he0 := envSize_single_le hp0
      have he1 := envSize_cons_le hty (envSize_cons_le hbcX he0)
      have he2 := envSize_cons_le htag (envSize_cons_le habV he1)
      have he3 := envSize_cons_le hnil (envSize_cons_le hnil he2)
      have he4 := envSize_cons_le haV (envSize_cons_le hbV he3)
      have hargA := pair_size_le_X haV hbcX hX
      have hargB := pair_size_le_X hbV hbcX hX
      have hcaM : semCard B a <= 1 * M := by rw [Nat.one_mul]; exact Nat.le_trans htb.2.1.le hUM
      have hcbM : semCard B b <= 1 * M := by rw [Nat.one_mul]; exact Nat.le_trans htb.2.2.le hUM
      have hcabM : semCard B b ^ semCard B a <= 1 * M := by rw [Nat.one_mul]; exact Nat.le_trans htb.1 hUM
      have hcaX : (encNat (semCard B a)).size <= 3 * X := lift_X prog (encNat_size_le_kM hM hcaM)
      have hcbX : (encNat (semCard B b)).size <= 3 * X := lift_X prog (encNat_size_le_kM hM hcbM)
      have harg11 := pair_size_le_X hcbX hcaX hX
      have hcA := FRuns.callX hprog.h22 (FRuns.pairX (FRuns.varX 7 rfl he4) (FRuns.varX 0 rfl he4) hX)
        (ha B U M hU hUM hBC htb.2.1) hargA hR
      have hcB := FRuns.callX hprog.h22 (FRuns.pairX (FRuns.varX 7 rfl he4) (FRuns.varX 1 rfl he4) hX)
        (hb B U M hU hUM hBC htb.2.2) hargB hR
      have hc11 := FRuns.callX hprog.hlib.h11 (FRuns.pairX hcA hcB hX)
        (natPow_runs_M hprog.hlib (cb := 1) (ce := 1) (cp := 1) hM hcabM hcbM hcaM) harg11 hR
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
        (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchPairX (FRuns.varX 3 rfl he3) hc11 habV)
          htag) hty) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
      exact poly_add3_lin hM (by decide : 1 <= 4) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

/-- Correctness and quartic cost bound for `bodyMapSemCard` (`prog[23]`). -/
theorem mapSemCard_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog) :
    forall tys : List (SType D.sig.SortId),
      Exists fun C => forall (B : List (Term D.sig)) (U M : Nat),
        1 <= U -> U <= M ->
        (encBaseCards D B).size <= M ->
        (forall a, Membership.mem tys a -> STypeBounded B U a) ->
        FRuns prog [.pair (encList (encSType D) tys) (encBaseCards D B)] bodyMapSemCard
          (encList encNat (tys.map (semCard B))) (C * retScale prog * M ^ 4)
  | [] => by
    apply exists_intro_flip; intro B U M hU hUM hBC _
    let P := retScale prog; let X := P * M
    have hM : 1 <= M := Nat.le_trans hU hUM
    have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hbcX : (encBaseCards D B).size <= 1 * X := le_one_X prog hBC
    have hp0 := pair_size_le_X hnil hbcX hX
    have he0 := envSize_single_le hp0
    have he1 := envSize_cons_le hnil (envSize_cons_le hbcX he0)
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0)
      (FRuns.matchNilX (FRuns.varX 0 rfl he1) (FRuns.nilX hX) hX) hp0).mono ?_
    simp only [Nat.zero_add]
    exact poly_lin hM (by decide : 1 <= 4)
  | ty :: tys => by
    match semCard_runs D hprog ty, mapSemCard_runs D hprog tys with
    | Exists.intro C1 h1, Exists.intro C2 h2 =>
      apply exists_intro_flip; intro B U M hU hUM hBC hall
      let P := retScale prog; let X := P * M
      have hM : 1 <= M := Nat.le_trans hU hUM
      have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
      have htyV : (encSType D ty).size <= (encSType D ty).size * X := val_size_le_self_X prog _ hM
      have htysV : (encList (encSType D) tys).size <= (encList (encSType D) tys).size * X :=
        val_size_le_self_X prog _ hM
      have hlV := pair_size_le_X htyV htysV hX
      have hbcX : (encBaseCards D B).size <= 1 * X := le_one_X prog hBC
      have hp0 := pair_size_le_X hlV hbcX hX
      have he0 := envSize_single_le hp0
      have he1 := envSize_cons_le hlV (envSize_cons_le hbcX he0)
      have he2 := envSize_cons_le htyV (envSize_cons_le htysV he1)
      have harg1 := pair_size_le_X htyV hbcX hX
      have harg2 := pair_size_le_X htysV hbcX hX
      have hc1 := FRuns.callX hprog.h22 (FRuns.pairX (FRuns.varX 3 rfl he2) (FRuns.varX 0 rfl he2) hX)
        (h1 B U M hU hUM hBC (hall ty (List.mem_cons_self ..))) harg1 hR
      have hc2 := FRuns.callX hprog.h23 (FRuns.pairX (FRuns.varX 3 rfl he2) (FRuns.varX 1 rfl he2) hX)
        (h2 B U M hU hUM hBC (fun a ha => hall a (List.mem_cons_of_mem ty ha))) harg2 hR
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
        (FRuns.pairX hc2 hc1 hX) hlV) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
      exact poly_add2_lin hM (by decide : 1 <= 4) (Nat.le_refl _) (Nat.le_refl _)

/-- Correctness and quadratic cost bound for `bodyMkKeysBucket` (`prog[24]`). -/
theorem mkKeysBucket_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog)
    (f : D.sig.Sym) (args : List Nat) (M : Nat) (hM : 1 <= M)
    (hf : (encNat (symId D f)).size <= M) (ha : (encList encNat args).size <= M) :
    forall buck : List (Term D.sig),
      (encList (encTerm D) buck).size <= M ->
      FRuns prog [.pair (encNat (symId D f)) (.pair (encList encNat args) (encList (encTerm D) buck))]
        bodyMkKeysBucket
        (encList (encStmtKey D) (buck.map (fun t => (f, (args, t)))))
        (4000 * retScale prog * M ^ 2) := by
  let P := retScale prog; let X := P * M
  have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
  have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
  have hfX : (encNat (symId D f)).size <= 1 * X := le_one_X prog hf
  have haX : (encList encNat args).size <= 1 * X := le_one_X prog ha
  have hloop : forall buck : List (Term D.sig), (encList (encTerm D) buck).size <= M ->
      FRuns prog [.pair (encNat (symId D f)) (.pair (encList encNat args) (encList (encTerm D) buck))]
        bodyMkKeysBucket
        (encList (encStmtKey D) (buck.map (fun t => (f, (args, t)))))
        ((buck.length + 1) * (4000 * P * M)) := by
    intro buck
    induction buck with
    | nil =>
      intro _
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hp1 := pair_size_le_X haX hnil hX
      have hp0 := pair_size_le_X hfX hp1 hX
      have he0 := envSize_single_le hp0
      have he1 := envSize_cons_le hfX (envSize_cons_le hp1 he0)
      have he2 := envSize_cons_le haX (envSize_cons_le hnil he1)
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchNilX (FRuns.varX 1 rfl he2) (FRuns.nilX hX) hX) hp1) hp0).mono ?_
      simp only [List.length_nil, Nat.zero_add, Nat.one_mul, Nat.add_zero]
      rw [Nat.mul_assoc 4000 P M]; exact Nat.mul_le_mul_right X (by decide)
    | cons t ts ih =>
      intro hbk
      have hbkX : (encList (encTerm D) (t :: ts)).size <= 1 * X := le_one_X prog hbk
      have htX : (encTerm D t).size <= 1 * X := val_pair_left_X hbkX
      have htsM : (encList (encTerm D) ts).size <= M := Nat.le_trans (val_pair_right_le _ _) hbk
      have htsX : (encList (encTerm D) ts).size <= 1 * X := le_one_X prog htsM
      have hp1 := pair_size_le_X haX hbkX hX
      have hp0 := pair_size_le_X hfX hp1 hX
      have he0 := envSize_single_le hp0
      have he1 := envSize_cons_le hfX (envSize_cons_le hp1 he0)
      have he2 := envSize_cons_le haX (envSize_cons_le hbkX he1)
      have he3 := envSize_cons_le htX (envSize_cons_le htsX he2)
      have harg24 := pair_size_le_X hfX (pair_size_le_X haX htsX hX) hX
      have hc24 := FRuns.callX hprog.h24
        (FRuns.pairX (FRuns.pairX (FRuns.varX 1 rfl he3) (FRuns.varX 2 rfl he3) hX) (FRuns.varX 4 rfl he3) hX)
        (ih htsM) harg24 hR
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchPairX (FRuns.varX 1 rfl he2)
          (FRuns.pairX hc24 (FRuns.pairX (FRuns.pairX (FRuns.varX 0 rfl he3) (FRuns.varX 2 rfl he3) hX)
            (FRuns.varX 4 rfl he3) hX) hX) hbkX) hp1) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero, List.length_cons]
      conv => rhs; rw [Nat.succ_mul]
      refine Nat.add_le_add_left ?_ _
      rw [Nat.mul_assoc 4000 P M]; exact Nat.mul_le_mul_right X (by decide)
  intro buck hbk
  have hlen : buck.length + 1 <= 1 * M := by
    rw [Nat.one_mul]; exact Nat.le_trans (encList_len_succ_le_size (encTerm D) buck) hbk
  have hc := poly_loop_close (n := buck.length + 1) (K := 1) (e := 1) (C := 4000) (P := P) (M := M) hlen
    (by rw [Nat.pow_one]; exact Nat.le_refl _)
  rw [Nat.one_mul] at hc
  exact (hloop buck hbk).mono hc

/-- Correctness and cubic cost bound for `bodyMkKeysArgLists` (`prog[25]`). -/
theorem mkKeysArgLists_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog)
    (f : D.sig.Sym) (buck : List (Term D.sig)) (M : Nat) (hM : 1 <= M)
    (hf : (encNat (symId D f)).size <= M) (hbk : (encList (encTerm D) buck).size <= M) :
    forall argLists : List (List Nat),
      (encList (encList encNat) argLists).size <= M ->
      (encList (encStmtKey D) (argLists.flatMap (fun a => buck.map (fun t => (f, (a, t)))))).size <= M ->
      FRuns prog [.pair (encNat (symId D f)) (.pair (encList (encList encNat) argLists) (encList (encTerm D) buck))]
        bodyMkKeysArgLists
        (encList (encStmtKey D) (argLists.flatMap (fun a => buck.map (fun t => (f, (a, t))))))
        (16000 * retScale prog * M ^ 3) := by
  let P := retScale prog; let X := P * M
  have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
  have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
  have hfX : (encNat (symId D f)).size <= 1 * X := le_one_X prog hf
  have hbkX : (encList (encTerm D) buck).size <= 1 * X := le_one_X prog hbk
  have hloop : forall argLists : List (List Nat),
      (encList (encList encNat) argLists).size <= M ->
      (encList (encStmtKey D) (argLists.flatMap (fun a => buck.map (fun t => (f, (a, t)))))).size <= M ->
      FRuns prog [.pair (encNat (symId D f)) (.pair (encList (encList encNat) argLists) (encList (encTerm D) buck))]
        bodyMkKeysArgLists
        (encList (encStmtKey D) (argLists.flatMap (fun a => buck.map (fun t => (f, (a, t))))))
        ((argLists.length + 1) * (16000 * P * M ^ 2)) := by
    intro argLists
    induction argLists with
    | nil =>
      intro _ _
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hp1 := pair_size_le_X hnil hbkX hX
      have hp0 := pair_size_le_X hfX hp1 hX
      have he0 := envSize_single_le hp0
      have he1 := envSize_cons_le hfX (envSize_cons_le hp1 he0)
      have he2 := envSize_cons_le hnil (envSize_cons_le hbkX he1)
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchNilX (FRuns.varX 0 rfl he2) (FRuns.nilX hX) hX) hp1) hp0).mono ?_
      simp only [List.length_nil, Nat.zero_add, Nat.one_mul, Nat.add_zero]
      exact Nat.le_trans (Nat.mul_le_mul_right X (by decide : _ <= 16000)) (poly_lin hM (by decide : 1 <= 2))
    | cons a rest ih =>
      intro hal hout
      have halX : (encList (encList encNat) (a :: rest)).size <= 1 * X := le_one_X prog hal
      have haM : (encList encNat a).size <= M := Nat.le_trans (val_pair_left_le _ _) hal
      have haX : (encList encNat a).size <= 1 * X := le_one_X prog haM
      have hrestM : (encList (encList encNat) rest).size <= M := Nat.le_trans (val_pair_right_le _ _) hal
      have hrestX : (encList (encList encNat) rest).size <= 1 * X := le_one_X prog hrestM
      have hsp := encList_append_size_ge (encStmtKey D) (buck.map (fun t => (f, (a, t))))
        (rest.flatMap (fun a' => buck.map (fun t => (f, (a', t)))))
      have hout1 : (encList (encStmtKey D) (buck.map (fun t => (f, (a, t))))).size <= M := Nat.le_trans hsp.1 hout
      have hout2 : (encList (encStmtKey D) (rest.flatMap (fun a' => buck.map (fun t => (f, (a', t)))))).size <= M :=
        Nat.le_trans hsp.2 hout
      have hp1 := pair_size_le_X halX hbkX hX
      have hp0 := pair_size_le_X hfX hp1 hX
      have he0 := envSize_single_le hp0
      have he1 := envSize_cons_le hfX (envSize_cons_le hp1 he0)
      have he2 := envSize_cons_le halX (envSize_cons_le hbkX he1)
      have he3 := envSize_cons_le haX (envSize_cons_le hrestX he2)
      have harg24 := pair_size_le_X hfX (pair_size_le_X haX hbkX hX) hX
      have harg25 := pair_size_le_X hfX (pair_size_le_X hrestX hbkX hX) hX
      have harg2 := pair_size_le_X (le_one_X prog hout1) (le_one_X prog hout2) hX
      have hc24 := FRuns.callX hprog.h24
        (FRuns.pairX (FRuns.pairX (FRuns.varX 3 rfl he3) (FRuns.varX 0 rfl he3) hX) (FRuns.varX 4 rfl he3) hX)
        (mkKeysBucket_runs D hprog f a M hM hf haM buck hbk) harg24 hR
      have hc25 := FRuns.callX hprog.h25
        (FRuns.pairX (FRuns.pairX (FRuns.varX 3 rfl he3) (FRuns.varX 1 rfl he3) hX) (FRuns.varX 4 rfl he3) hX)
        (ih hrestM hout2) harg25 hR
      have hc2 := FRuns.callX hprog.hlib.h2 (FRuns.pairX hc25 hc24 hX)
        (listAppend_runs_M hprog.hlib (c1 := 1) (c2 := 1)
          (by rw [Nat.one_mul]; exact hout1) (by rw [Nat.one_mul]; exact hout2)) harg2 hR
      rw [valAppend_encList] at hc2
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchPairX (FRuns.varX 0 rfl he2) hc2 halX) hp1) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero, List.length_cons]
      conv => rhs; rw [Nat.succ_mul]
      have h12 : 4000 * P * M ^ 2 + 2000 * (1 + 1) ^ 2 * P * M ^ 2 = 12000 * P * M ^ 2 := by
        rw [<- Nat.add_mul (4000 * P), <- Nat.add_mul 4000]
      rw [Nat.add_assoc ((rest.length + 1) * (16000 * P * M ^ 2)),
        Nat.add_assoc ((rest.length + 1) * (16000 * P * M ^ 2))]
      refine Nat.add_le_add_left ?_ _
      change 4000 * P * M ^ 2 + 2000 * (1 + 1) ^ 2 * P * M ^ 2 + _ * X <= 16000 * P * M ^ 2
      rw [h12]
      refine Nat.le_trans (Nat.add_le_add_left (?_ : _ <= 4000 * P * M ^ 2) _)
        (by rw [<- Nat.add_mul (12000 * P), <- Nat.add_mul 12000]; exact Nat.le_refl _)
      exact Nat.le_trans (Nat.mul_le_mul_right X (by decide)) (poly_lin hM (by decide : 1 <= 2))
  intro argLists hal hout
  have hlen : argLists.length + 1 <= 1 * M := by
    rw [Nat.one_mul]; exact Nat.le_trans (encList_len_succ_le_size (encList encNat) argLists) hal
  have hc := poly_loop_close (n := argLists.length + 1) (K := 1) (e := 2) (C := 16000) (P := P) (M := M) hlen
    (Nat.le_refl _)
  rw [Nat.one_mul] at hc
  exact (hloop argLists hal hout).mono hc

/-- Encodes defined-symbol specifications for a list `fs : List D.sig.Sym`. -/
def encDefnSymSpecsList (D : DeciderATRS) (fs : List D.sig.Sym) : Val :=
  encList (fun f =>
    .pair (encNat (symId D f))
      (.pair (encList (encSType D) (D.sig.symType f).argTypes)
        (encNat (sortId D (D.sig.symType f).targetSort))))
    fs

/-- Enumerates statement keys for a list of defined symbols `fs`. -/
def allStmtsOf {sig : Sig} (B : List (Term sig)) (fs : List sig.Sym) :
    List (Prod sig.Sym (Prod (List Nat) (Term sig))) :=
  fs.flatMap fun f =>
    let argLists := enumNatList ((sig.symType f).argTypes.map (semCard B))
    let bucket := baseBucket B (sig.symType f).targetSort
    argLists.flatMap fun args => bucket.map fun t => (f, (args, t))

/-- Correctness and polynomial cost bound for `bodyBuildAllKeys` (`prog[26]`) over any defined-symbol list `fs`. -/
theorem buildAllKeys_runs_list (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog) :
    forall fs : List D.sig.Sym,
      (forall f, Membership.mem fs f -> D.sig.isCtor f = false) ->
      Exists fun C => Exists fun e => forall (x : List Bool) (B : List (Term D.sig)) (U M : Nat),
        AlgBounds D x B U M ->
        (forall f, Membership.mem fs f ->
          forall a, Membership.mem (D.sig.symType f).argTypes a -> STypeBounded B U a) ->
        (encList (encStmtKey D) (allStmtsOf B fs)).size <= M ->
        FRuns prog [.pair (encDefnSymSpecsList D fs) (.pair (encBaseCards D B) (encBuckets D B))]
          bodyBuildAllKeys (encList (encStmtKey D) (allStmtsOf B fs))
          (C * retScale prog * M ^ e)
  | [], _ => by
    apply exists2_intro_flip 1; intro x B U M hb _ _
    let P := retScale prog; let X := P * M
    have hM : 1 <= M := Nat.le_trans hb.hU hb.hUM
    have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hbcX : (encBaseCards D B).size <= 1 * X := le_one_X prog hb.hBaseCards
    have hbkX : (encBuckets D B).size <= 1 * X := le_one_X prog hb.hBuckets
    have hstat := pair_size_le_X hbcX hbkX hX
    have hp0 := pair_size_le_X hnil hstat hX
    have he0 := envSize_single_le hp0
    have he1 := envSize_cons_le hnil (envSize_cons_le hstat he0)
    have he2 := envSize_cons_le hbcX (envSize_cons_le hbkX he1)
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
      (FRuns.matchNilX (FRuns.varX 2 rfl he2) (FRuns.nilX hX) hX) hstat) hp0).mono ?_
    simp only [Nat.zero_add]
    exact poly_lin hM (Nat.le_refl 1)
  | f :: fs, hdef => by
    have hfDef : D.sig.isCtor f = false := hdef f (List.mem_cons_self ..)
    have hfsDef : forall g, Membership.mem fs g -> D.sig.isCtor g = false :=
      fun g hg => hdef g (List.mem_cons_of_mem f hg)
    match mapSemCard_runs D hprog (D.sig.symType f).argTypes,
          enumNatList_runs_M hprog.hlib (D.sig.symType f).argTypes.length,
          buildAllKeys_runs_list D hprog fs hfsDef with
    | Exists.intro C23 h23, Exists.intro C19 h19, Exists.intro Cr (Exists.intro er hr) =>
      let e19 := 3 * ((D.sig.symType f).argTypes.length + 3)
      let eTot := Nat.max (Nat.max 4 e19) er
      have he4 : 4 <= eTot := Nat.le_trans (Nat.le_max_left 4 e19) (Nat.le_max_left _ er)
      have he19 : e19 <= eTot := Nat.le_trans (Nat.le_max_right 4 e19) (Nat.le_max_left _ er)
      have her : er <= eTot := Nat.le_max_right _ er
      have he1 : 1 <= eTot := Nat.le_trans (by decide : 1 <= 4) he4
      apply exists2_intro_flip eTot; intro x B U M hb hstb hout
      let P := retScale prog; let X := P * M
      have hM : 1 <= M := Nat.le_trans hb.hU hb.hUM
      have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
      have hsp := encList_append_size_ge (encStmtKey D)
        ((enumNatList ((D.sig.symType f).argTypes.map (semCard B))).flatMap
          (fun args => (baseBucket B (D.sig.symType f).targetSort).map (fun t => (f, (args, t)))))
        (allStmtsOf B fs)
      have hout1 : (encList (encStmtKey D)
          ((enumNatList ((D.sig.symType f).argTypes.map (semCard B))).flatMap
            (fun args => (baseBucket B (D.sig.symType f).targetSort).map (fun t => (f, (args, t)))))).size <= M :=
        Nat.le_trans hsp.1 hout
      have hout2 : (encList (encStmtKey D) (allStmtsOf B fs)).size <= M := Nat.le_trans hsp.2 hout
      have hbcX : (encBaseCards D B).size <= 1 * X := le_one_X prog hb.hBaseCards
      have hbkX : (encBuckets D B).size <= 1 * X := le_one_X prog hb.hBuckets
      have hstat := pair_size_le_X hbcX hbkX hX
      have hspecsX : (encDefnSymSpecsList D (f :: fs)).size <= (encDefnSymSpecsList D (f :: fs)).size * X :=
        val_size_le_self_X prog _ hM
      have hrestX : (encDefnSymSpecsList D fs).size <= (encDefnSymSpecsList D fs).size * X :=
        val_size_le_self_X prog _ hM
      have hfIdX : (encNat (symId D f)).size <= 1 * X := le_one_X prog (hb.hSymId f)
      have hatysX : (encList (encSType D) (D.sig.symType f).argTypes).size <=
          (encList (encSType D) (D.sig.symType f).argTypes).size * X := val_size_le_self_X prog _ hM
      have htarX : (encNat (sortId D (D.sig.symType f).targetSort)).size <= 1 * X :=
        le_one_X prog (hb.hSortId (D.sig.symType f).targetSort)
      have hpInner := pair_size_le_X hatysX htarX hX
      have hspecF := pair_size_le_X hfIdX hpInner hX
      have hp0 := pair_size_le_X hspecsX hstat hX
      have he0 := envSize_single_le hp0
      have he1e := envSize_cons_le hspecsX (envSize_cons_le hstat he0)
      have he2e := envSize_cons_le hbcX (envSize_cons_le hbkX he1e)
      have he3e := envSize_cons_le hspecF (envSize_cons_le hrestX he2e)
      have he4e := envSize_cons_le hfIdX (envSize_cons_le hpInner he3e)
      have he5e := envSize_cons_le hatysX (envSize_cons_le htarX he4e)
      have hnilX : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hnilM : Val.nil.size <= 1 * M := by rw [Nat.one_mul]; exact hM
      have hargL := hb.hArgLists f hfDef
      have hcardsX : (encList encNat ((D.sig.symType f).argTypes.map (semCard B))).size <= 1 * X :=
        le_one_X prog hargL.2.2
      have halX : (encList (encList encNat) (enumNatList ((D.sig.symType f).argTypes.map (semCard B)))).size <=
          1 * X := le_one_X prog hargL.1
      have hbuckFX : (encList (encTerm D) (baseBucket B (D.sig.symType f).targetSort)).size <= 1 * X :=
        le_one_X prog (hb.hBuckSize (D.sig.symType f).targetSort)
      have harg23 := pair_size_le_X hatysX hbcX hX
      have hc23 := FRuns.callX hprog.h23 (FRuns.pairX (FRuns.varX 6 rfl he5e) (FRuns.varX 0 rfl he5e) hX)
        (h23 B U M hb.hU hb.hUM hb.hBaseCards (hstb f (List.mem_cons_self ..))) harg23 hR
      have hbounds_le : forall b, Membership.mem ((D.sig.symType f).argTypes.map (semCard B)) b -> b <= U := by
        intro b hbm
        match List.mem_map.mp hbm with
        | Exists.intro a (And.intro ha heq) => rw [<- heq]; exact hargL.2.1 a ha
      have hc19 := FRuns.callX hprog.hlib.h19 hc23
        (h19 ((D.sig.symType f).argTypes.map (semCard B)) U M (List.length_map ..) hb.hU hb.hUM hbounds_le) hcardsX hR
      have harg7 := pair_size_le_X htarX (pair_size_le_X hbkX hnilX hX) hX
      have hc7 := FRuns.callX hprog.hlib.h7
        (FRuns.pairX (FRuns.pairX (FRuns.nilX hX) (FRuns.varX 7 rfl he5e) hX) (FRuns.varX 1 rfl he5e) hX)
        (listLookupDef_runs_M hprog.hlib (c1 := 1) (c2 := 1) (c3 := 1)
          (by rw [Nat.one_mul]; exact hb.hSortId _) (by rw [Nat.one_mul]; exact hb.hBuckets) hnilM) harg7 hR
      rw [valLookupDef_encBuckets] at hc7
      have harg25 := pair_size_le_X hfIdX (pair_size_le_X halX hbuckFX hX) hX
      have hc25 := FRuns.callX hprog.h25 (FRuns.pairX (FRuns.pairX hc7 hc19 hX) (FRuns.varX 2 rfl he5e) hX)
        (mkKeysArgLists_runs D hprog f (baseBucket B (D.sig.symType f).targetSort) M hM
          (hb.hSymId f) (hb.hBuckSize _) (enumNatList ((D.sig.symType f).argTypes.map (semCard B))) hargL.1 hout1)
        harg25 hR
      have harg26 := pair_size_le_X hrestX hstat hX
      have hc26 := FRuns.callX hprog.h26 (FRuns.pairX (FRuns.varX 9 rfl he5e) (FRuns.varX 5 rfl he5e) hX)
        (hr x B U M hb (fun g hg => hstb g (List.mem_cons_of_mem f hg)) hout2) harg26 hR
      have harg2 := pair_size_le_X (le_one_X prog hout1) (le_one_X prog hout2) hX
      have hc2 := FRuns.callX hprog.hlib.h2 (FRuns.pairX hc26 hc25 hX)
        (listAppend_runs_M hprog.hlib (c1 := 1) (c2 := 1)
          (by rw [Nat.one_mul]; exact hout1) (by rw [Nat.one_mul]; exact hout2)) harg2 hR
      rw [valAppend_encList] at hc2
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1e)
        (FRuns.matchPairX (FRuns.varX 2 rfl he2e) (FRuns.matchPairX (FRuns.varX 0 rfl he3e)
          (FRuns.matchPairX (FRuns.varX 1 rfl he4e) hc2 hpInner) hspecF) hspecsX) hstat) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
      exact poly_add6_lin hM he1
        (poly_bump hM her (Nat.le_refl _))
        (poly_bump hM (Nat.le_trans (by decide : 3 <= 4) he4) (Nat.le_refl _))
        (poly_bump hM he4 (Nat.le_refl _))
        (poly_bump hM he19 (Nat.le_refl _))
        (poly_bump hM (Nat.le_trans (by decide : 3 <= 4) he4) (Nat.le_refl _))
        (poly_bump hM (Nat.le_trans (by decide : 2 <= 4) he4) (Nat.le_refl _))

/-- Specialized polynomial cost bound for `bodyBuildAllKeys` (`prog[26]`) on `encDefnSymSpecs D`. -/
theorem buildAllKeys_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog) :
    Exists fun C => Exists fun e => forall (x : List Bool) (B : List (Term D.sig)) (U M : Nat),
      AlgBounds D x B U M ->
      (forall f, D.sig.isCtor f = false ->
        forall a, Membership.mem (D.sig.symType f).argTypes a -> STypeBounded B U a) ->
      FRuns prog [.pair (encDefnSymSpecs D) (.pair (encBaseCards D B) (encBuckets D B))]
        bodyBuildAllKeys (encList (encStmtKey D) (allStmts B D.allSyms))
        (C * retScale prog * M ^ e) := by
  have hdef : forall f, Membership.mem (D.allSyms.filter (fun g => !(D.sig.isCtor g))) f -> D.sig.isCtor f = false := by
    intro f hf
    have hp := (List.mem_filter.mp hf).2
    cases hc : D.sig.isCtor f with
    | false => rfl
    | true => rw [hc] at hp; cases hp
  match buildAllKeys_runs_list D hprog (D.allSyms.filter (fun g => !(D.sig.isCtor g))) hdef with
  | Exists.intro C (Exists.intro e h) =>
    exact Exists.intro C (Exists.intro e (fun x B U M hb hstb =>
      h x B U M hb (fun f hf => hstb f (hdef f hf)) hb.hAllKeys))

/-! ## Section 4: Pattern Matching, Substitution, and Iterated Application (`prog[27..29]`) -/

/-- Encoded bindings returned by `matchPattern p d` have size at most `(encTerm D p).size * M`. -/
theorem matchPattern_encBindings_size_le (D : DeciderATRS) :
    forall (p d : Term D.sig) (bs : List (Prod (Var D.sig) (Term D.sig))) (M : Nat),
      1 <= M -> (encTerm D d).size <= M -> matchPattern p d = some bs ->
      (encBindings D bs).size <= (encTerm D p).size * M
  | .var v, d, bs, M, hM, hd, hm => by
    cases Option.some.inj hm
    simp only [encBindings, encList, encTerm, Val.size]
    have h1 : (encVar D v).size + (encTerm D d).size + 1 + 1 + 1 <= (encVar D v).size * M + 6 * M := by
      have hv : (encVar D v).size <= (encVar D v).size * M := const_le_mul_of_pos hM
      have h3 : (encTerm D d).size + 3 <= 6 * M := by
        have hdm : (encTerm D d).size + 3 <= 1 * M + 5 * M :=
          Nat.add_le_add (by rw [Nat.one_mul]; exact hd) (Nat.le_trans (by decide : 3 <= 5) (const_le_mul_of_pos hM))
        rw [<- Nat.add_mul] at hdm; exact hdm
      have ha : (encVar D v).size + (encTerm D d).size + 1 + 1 + 1 =
          (encVar D v).size + ((encTerm D d).size + 3) := by simp only [Nat.add_assoc]
      rw [ha]; exact Nat.add_le_add hv h3
    have h2 : (encVar D v).size * M + 6 * M = (1 + (1 + 1 + 1) + 1 + (encVar D v).size + 1) * M := by
      rw [<- Nat.add_mul, Nat.add_comm ((encVar D v).size) 6]
      have h6 : 6 + (encVar D v).size = 1 + (1 + 1 + 1) + 1 + (encVar D v).size + 1 := by
        rw [Nat.add_assoc 5 (encVar D v).size 1, Nat.add_comm (encVar D v).size 1, <- Nat.add_assoc 5 1]
      rw [h6]
    rw [<- h2]; exact h1
  | .sym c1, .sym c2, bs, M, hM, _, hm => by
    unfold matchPattern at hm
    cases hc : decide (c1 = c2) with
    | false => rw [ite_of_false (of_decide_eq_false hc)] at hm; cases hm
    | true =>
      rw [ite_of_true (of_decide_eq_true hc)] at hm; cases Option.some.inj hm
      simp only [encBindings, encList, Val.size]
      exact Nat.mul_pos (Val.size_pos _) hM
  | .sym _, .app _ _, _, _, _, _, hm => nomatch hm
  | .sym _, .var _, _, _, _, _, hm => nomatch hm
  | .app _ _, .sym _, _, _, _, _, hm => nomatch hm
  | .app _ _, .var _, _, _, _, _, hm => nomatch hm
  | .app p1 p2, .app d1 d2, bs, M, hM, hd, hm => by
    unfold matchPattern at hm
    cases h1 : matchPattern p1 d1 with
    | none => rw [h1] at hm; cases hm
    | some l1 =>
      rw [h1] at hm
      cases h2 : matchPattern p2 d2 with
      | none => rw [h2] at hm; cases hm
      | some l2 =>
        rw [h2] at hm; cases Option.some.inj hm
        have hd1 : (encTerm D d1).size <= M :=
          Nat.le_trans (val_pair_left_le _ _) (Nat.le_trans (val_pair_right_le _ _) hd)
        have hd2 : (encTerm D d2).size <= M :=
          Nat.le_trans (val_pair_right_le _ _) (Nat.le_trans (val_pair_right_le _ _) hd)
        have ih1 := matchPattern_encBindings_size_le D p1 d1 l1 M hM hd1 h1
        have ih2 := matchPattern_encBindings_size_le D p2 d2 l2 M hM hd2 h2
        have ha : (encBindings D (l1 ++ l2)).size <= (encBindings D l1).size + (encBindings D l2).size := by
          unfold encBindings; rw [<- valAppend_encList]; exact valAppend_size_le _ _
        have hsum := Nat.le_trans ha (lin_add_le ih1 ih2)
        have hp : (encTerm D p1).size + (encTerm D p2).size <= (encTerm D (.app p1 p2)).size := by
          simp only [encTerm, Val.size]
          exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))
        exact Nat.le_trans hsum (Nat.mul_le_mul_right M hp)

/-- Correctness and quadratic cost bound for `bodyMatchPattern` (`prog[27]`). -/
theorem matchPattern_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog) :
    forall p : Term D.sig,
      Exists fun C => forall (d : Term D.sig) (M : Nat),
        1 <= M -> (encTerm D d).size <= M ->
        FRuns prog [.pair (encTerm D p) (encTerm D d)] bodyMatchPattern
          (encOpt (encBindings D) (matchPattern p d)) (C * retScale prog * M ^ 2)
  | .sym c1 => by
    have h_eq : Exists fun C => forall (c2 : D.sig.Sym) (M : Nat), 1 <= M -> (encTerm D (.sym c2)).size <= M ->
        c1 = c2 -> FRuns prog [.pair (encTerm D (.sym c1)) (encTerm D (.sym c2))] bodyMatchPattern
          (encOpt (encBindings D) (matchPattern (.sym c1) (.sym c2))) (C * retScale prog * M ^ 2) := by
      apply exists_intro_flip; intro c2 M hM hd heq; subst heq
      let P := retScale prog; let X := P * M
      have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hp1M : (encNat (symId D c1)).size <= (encNat (symId D c1)).size * M := val_size_le_self_M _ hM
      have hp1X : (encNat (symId D c1)).size <= (encNat (symId D c1)).size * X := lift_X prog hp1M
      have hpV := pair_size_le_X hnil hp1X hX; have hdX : (encTerm D (.sym c1)).size <= 1 * X := le_one_X prog hd
      have hdPayM : (encNat (symId D c1)).size <= 1 * M := by
        rw [Nat.one_mul]; exact Nat.le_trans (val_pair_right_le _ _) hd
      have hdPayX : (encNat (symId D c1)).size <= 1 * X := le_one_X prog (Nat.le_trans (val_pair_right_le _ _) hd)
      have hp0 := pair_size_le_X hpV hdX hX; have he0 := envSize_single_le hp0
      have he1 := envSize_cons_le hpV (envSize_cons_le hdX he0)
      have he2 := envSize_cons_le hnil (envSize_cons_le hp1X he1)
      have he3 := envSize_cons_le hnil (envSize_cons_le hdPayX he2)
      have hc1 := FRuns.callX hprog.hlib.h1 (FRuns.pairX (FRuns.varX 1 rfl he3) (FRuns.varX 3 rfl he3) hX)
        (valEq_runs_M hprog.hlib hp1M hdPayM) (pair_size_le_X hp1X hdPayX hX) hR
      rw [decide_eq_true rfl] at hc1
      have hbool : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
      unfold matchPattern; rw [ite_of_true rfl]
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
        (FRuns.matchNilX (FRuns.varX 0 rfl he2) (FRuns.matchPairX (FRuns.varX 3 rfl he2)
          (FRuns.matchNilX (FRuns.varX 0 rfl he3)
            (FRuns.matchPairX hc1 (FRuns.fSuccX (FRuns.nilX hX) hX) hbool) hX) hdX) hX) hpV) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero]; exact poly_add1_lin hM (by decide : 1 <= 2) (Nat.le_refl _)
    have h_ne : Exists fun C => forall (c2 : D.sig.Sym) (M : Nat), 1 <= M -> (encTerm D (.sym c2)).size <= M ->
        Not (c1 = c2) -> FRuns prog [.pair (encTerm D (.sym c1)) (encTerm D (.sym c2))] bodyMatchPattern
          (encOpt (encBindings D) (matchPattern (.sym c1) (.sym c2))) (C * retScale prog * M ^ 2) := by
      apply exists_intro_flip; intro c2 M hM hd hne
      let P := retScale prog; let X := P * M
      have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hp1M : (encNat (symId D c1)).size <= (encNat (symId D c1)).size * M := val_size_le_self_M _ hM
      have hp1X : (encNat (symId D c1)).size <= (encNat (symId D c1)).size * X := lift_X prog hp1M
      have hpV := pair_size_le_X hnil hp1X hX; have hdX : (encTerm D (.sym c2)).size <= 1 * X := le_one_X prog hd
      have hdPayM : (encNat (symId D c2)).size <= 1 * M := by
        rw [Nat.one_mul]; exact Nat.le_trans (val_pair_right_le _ _) hd
      have hdPayX : (encNat (symId D c2)).size <= 1 * X := le_one_X prog (Nat.le_trans (val_pair_right_le _ _) hd)
      have hp0 := pair_size_le_X hpV hdX hX; have he0 := envSize_single_le hp0
      have he1 := envSize_cons_le hpV (envSize_cons_le hdX he0)
      have he2 := envSize_cons_le hnil (envSize_cons_le hp1X he1)
      have he3 := envSize_cons_le hnil (envSize_cons_le hdPayX he2)
      have hc1 := FRuns.callX hprog.hlib.h1 (FRuns.pairX (FRuns.varX 1 rfl he3) (FRuns.varX 3 rfl he3) hX)
        (valEq_runs_M hprog.hlib hp1M hdPayM) (pair_size_le_X hp1X hdPayX hX) hR
      rw [decide_eq_false (fun e => hne (symId_inj D (encNat_inj e)))] at hc1
      unfold matchPattern; rw [ite_of_false hne]
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
        (FRuns.matchNilX (FRuns.varX 0 rfl he2) (FRuns.matchPairX (FRuns.varX 3 rfl he2)
          (FRuns.matchNilX (FRuns.varX 0 rfl he3)
            (FRuns.matchNilX hc1 (FRuns.nilX hX) hX) hX) hdX) hX) hpV) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero]; exact poly_add1_lin hM (by decide : 1 <= 2) (Nat.le_refl _)
    have h_other : Exists fun C => forall (d : Term D.sig) (t1 t2 payD : Val) (M : Nat),
        1 <= M -> (encTerm D d).size <= M -> encTerm D d = .pair (.pair t1 t2) payD ->
        matchPattern (.sym c1) d = none ->
        FRuns prog [.pair (encTerm D (.sym c1)) (encTerm D d)] bodyMatchPattern
          (encOpt (encBindings D) (matchPattern (.sym c1) d)) (C * retScale prog * M ^ 2) := by
      apply exists_intro_flip; intro d t1 t2 payD M hM hd hdeq hnone
      let P := retScale prog; let X := P * M; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hp1X : (encNat (symId D c1)).size <= (encNat (symId D c1)).size * X := val_size_le_self_X prog _ hM
      have hpV := pair_size_le_X hnil hp1X hX; have hdX : (encTerm D d).size <= 1 * X := le_one_X prog hd
      rw [hdeq] at hdX |-
      have htagX : (Val.pair t1 t2).size <= 1 * X := val_pair_left_X hdX
      have hpayX : payD.size <= 1 * X := val_pair_right_X hdX
      have hp0 := pair_size_le_X hpV hdX hX; have he0 := envSize_single_le hp0
      have he1 := envSize_cons_le hpV (envSize_cons_le hdX he0)
      have he2 := envSize_cons_le hnil (envSize_cons_le hp1X he1)
      have he3 := envSize_cons_le htagX (envSize_cons_le hpayX he2)
      rw [hnone]
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
        (FRuns.matchNilX (FRuns.varX 0 rfl he2) (FRuns.matchPairX (FRuns.varX 3 rfl he2)
          (FRuns.matchPairX (FRuns.varX 0 rfl he3) (FRuns.nilX hX) htagX) hdX) hX) hpV) hp0).mono ?_
      simp only [Nat.zero_add]; exact poly_lin hM (by decide : 1 <= 2)
    match h_eq, h_ne, h_other with
    | Exists.intro C1 f1, Exists.intro C2 f2, Exists.intro C3 f3 =>
      refine Exists.intro ((C1 + C2) + C3) (fun d M hM hd => ?_)
      cases d with
      | sym c2 =>
        cases hdec : decide (c1 = c2) with
        | true => exact (f1 c2 M hM hd (of_decide_eq_true hdec)).mono (poly_le_left (poly_le_left (Nat.le_refl _)))
        | false => exact (f2 c2 M hM hd (of_decide_eq_false hdec)).mono (poly_le_left (poly_le_right (Nat.le_refl _)))
      | app d1 d2 => exact (f3 (.app d1 d2) .nil .nil _ M hM hd rfl rfl).mono (poly_le_right (Nat.le_refl _))
      | var v => exact (f3 (.var v) .nil (.pair .nil .nil) _ M hM hd rfl rfl).mono (poly_le_right (Nat.le_refl _))
  | .var v => by
    apply exists_intro_flip; intro d M hM hd
    let P := retScale prog; let X := P * M
    have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have htag2 : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
    have htagP := pair_size_le_X hnil htag2 hX
    have hvX : (encVar D v).size <= (encVar D v).size * X := val_size_le_self_X prog _ hM
    have hpV := pair_size_le_X htagP hvX hX
    have hdX : (encTerm D d).size <= 1 * X := le_one_X prog hd
    have hp0 := pair_size_le_X hpV hdX hX
    have he0 := envSize_single_le hp0
    have he1 := envSize_cons_le hpV (envSize_cons_le hdX he0)
    have he2 := envSize_cons_le htagP (envSize_cons_le hvX he1)
    have he3 := envSize_cons_le hnil (envSize_cons_le htag2 he2)
    have he4 := envSize_cons_le hnil (envSize_cons_le hnil he3)
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
      (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchPairX (FRuns.varX 1 rfl he3)
        (FRuns.fSuccX (FRuns.pairX (FRuns.nilX hX)
          (FRuns.pairX (FRuns.varX 7 rfl he4) (FRuns.varX 5 rfl he4) hX) hX) hX) htag2) htagP) hpV) hp0).mono ?_
    simp only [Nat.zero_add]
    exact poly_lin hM (by decide : 1 <= 2)
  | .app p1 p2 => by
    match matchPattern_runs D hprog p1, matchPattern_runs D hprog p2 with
    | Exists.intro C1 h1, Exists.intro C2 h2 =>
      have h_sym : Exists fun C => forall (c : D.sig.Sym) (M : Nat), 1 <= M -> (encTerm D (.sym c)).size <= M ->
          FRuns prog [.pair (encTerm D (.app p1 p2)) (encTerm D (.sym c))] bodyMatchPattern
            (encOpt (encBindings D) (matchPattern (.app p1 p2) (.sym c))) (C * retScale prog * M ^ 2) := by
        apply exists_intro_flip; intro c M hM hd
        let P := retScale prog; let X := P * M; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
        have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
        have htagP : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
        have hp1X : (encTerm D p1).size <= (encTerm D p1).size * X := val_size_le_self_X prog _ hM
        have hp2X : (encTerm D p2).size <= (encTerm D p2).size * X := val_size_le_self_X prog _ hM
        have hpayP := pair_size_le_X hp1X hp2X hX; have hpV := pair_size_le_X htagP hpayP hX
        have hdX : (encTerm D (.sym c)).size <= 1 * X := le_one_X prog hd
        have hdPayX : (encNat (symId D c)).size <= 1 * X := val_pair_right_X hdX
        have hp0 := pair_size_le_X hpV hdX hX; have he0 := envSize_single_le hp0
        have he1 := envSize_cons_le hpV (envSize_cons_le hdX he0)
        have he2 := envSize_cons_le htagP (envSize_cons_le hpayP he1)
        have he3 := envSize_cons_le hnil (envSize_cons_le hnil he2)
        have he4 := envSize_cons_le hp1X (envSize_cons_le hp2X he3)
        have he5 := envSize_cons_le hnil (envSize_cons_le hdPayX he4)
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
          (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchNilX (FRuns.varX 1 rfl he3)
            (FRuns.matchPairX (FRuns.varX 3 rfl he3) (FRuns.matchPairX (FRuns.varX 7 rfl he4)
              (FRuns.matchNilX (FRuns.varX 0 rfl he5) (FRuns.nilX hX) hX) hdX) hpayP) hX) htagP) hpV) hp0).mono ?_
        simp only [Nat.zero_add]; exact poly_lin hM (by decide : 1 <= 2)
      have h_var : Exists fun C => forall (v : Var D.sig) (M : Nat), 1 <= M -> (encTerm D (.var v)).size <= M ->
          FRuns prog [.pair (encTerm D (.app p1 p2)) (encTerm D (.var v))] bodyMatchPattern
            (encOpt (encBindings D) (matchPattern (.app p1 p2) (.var v))) (C * retScale prog * M ^ 2) := by
        apply exists_intro_flip; intro v M hM hd
        let P := retScale prog; let X := P * M; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
        have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
        have htagP : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
        have hp1X : (encTerm D p1).size <= (encTerm D p1).size * X := val_size_le_self_X prog _ hM
        have hp2X : (encTerm D p2).size <= (encTerm D p2).size * X := val_size_le_self_X prog _ hM
        have hpayP := pair_size_le_X hp1X hp2X hX; have hpV := pair_size_le_X htagP hpayP hX
        have hdX : (encTerm D (.var v)).size <= 1 * X := le_one_X prog hd
        have htagD : (Val.pair .nil (.pair .nil .nil)).size <= 1 * X := val_pair_left_X hdX
        have hdPayX : (encVar D v).size <= 1 * X := val_pair_right_X hdX
        have hp0 := pair_size_le_X hpV hdX hX; have he0 := envSize_single_le hp0
        have he1 := envSize_cons_le hpV (envSize_cons_le hdX he0)
        have he2 := envSize_cons_le htagP (envSize_cons_le hpayP he1)
        have he3 := envSize_cons_le hnil (envSize_cons_le hnil he2)
        have he4 := envSize_cons_le hp1X (envSize_cons_le hp2X he3)
        have he5 := envSize_cons_le htagD (envSize_cons_le hdPayX he4)
        have he6 := envSize_cons_le hnil (envSize_cons_le htagP he5)
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
          (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchNilX (FRuns.varX 1 rfl he3)
            (FRuns.matchPairX (FRuns.varX 3 rfl he3) (FRuns.matchPairX (FRuns.varX 7 rfl he4)
              (FRuns.matchPairX (FRuns.varX 0 rfl he5)
                (FRuns.matchPairX (FRuns.varX 1 rfl he6) (FRuns.nilX hX) htagP) htagD) hdX) hpayP) hX)
          htagP) hpV) hp0).mono ?_
        simp only [Nat.zero_add]; exact poly_lin hM (by decide : 1 <= 2)
      have h_app_n1 : Exists fun C => forall (d1 d2 : Term D.sig) (M : Nat), 1 <= M ->
          (encTerm D (.app d1 d2)).size <= M -> matchPattern p1 d1 = none ->
          FRuns prog [.pair (encTerm D (.app p1 p2)) (encTerm D (.app d1 d2))] bodyMatchPattern
            (encOpt (encBindings D) (matchPattern (.app p1 p2) (.app d1 d2))) (C * retScale prog * M ^ 2) := by
        apply exists_intro_flip; intro d1 d2 M hM hd hn1
        let P := retScale prog; let X := P * M; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
        have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
        have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
        have htagP : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
        have hp1X : (encTerm D p1).size <= (encTerm D p1).size * X := val_size_le_self_X prog _ hM
        have hp2X : (encTerm D p2).size <= (encTerm D p2).size * X := val_size_le_self_X prog _ hM
        have hpayP := pair_size_le_X hp1X hp2X hX; have hpV := pair_size_le_X htagP hpayP hX
        have hdX : (encTerm D (.app d1 d2)).size <= 1 * X := le_one_X prog hd
        have hdPayM : (Val.pair (encTerm D d1) (encTerm D d2)).size <= M := Nat.le_trans (val_pair_right_le _ _) hd
        have hdPayX : (Val.pair (encTerm D d1) (encTerm D d2)).size <= 1 * X := le_one_X prog hdPayM
        have hd1M : (encTerm D d1).size <= M := Nat.le_trans (val_pair_left_le _ _) hdPayM
        have hd1X : (encTerm D d1).size <= 1 * X := le_one_X prog hd1M
        have hd2X : (encTerm D d2).size <= 1 * X := val_pair_right_X hdPayX
        have hp0 := pair_size_le_X hpV hdX hX; have he0 := envSize_single_le hp0
        have he1 := envSize_cons_le hpV (envSize_cons_le hdX he0)
        have he2 := envSize_cons_le htagP (envSize_cons_le hpayP he1)
        have he3 := envSize_cons_le hnil (envSize_cons_le hnil he2)
        have he4 := envSize_cons_le hp1X (envSize_cons_le hp2X he3)
        have he5 := envSize_cons_le htagP (envSize_cons_le hdPayX he4)
        have he6 := envSize_cons_le hnil (envSize_cons_le hnil he5)
        have he7 := envSize_cons_le hd1X (envSize_cons_le hd2X he6)
        have hc1 := FRuns.callX hprog.h27 (FRuns.pairX (FRuns.varX 0 rfl he7) (FRuns.varX 6 rfl he7) hX)
          (h1 d1 M hM hd1M) (pair_size_le_X hp1X hd1X hX) hR
        rw [hn1] at hc1; unfold matchPattern; rw [hn1]
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
          (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchNilX (FRuns.varX 1 rfl he3)
            (FRuns.matchPairX (FRuns.varX 3 rfl he3) (FRuns.matchPairX (FRuns.varX 7 rfl he4)
              (FRuns.matchPairX (FRuns.varX 0 rfl he5) (FRuns.matchNilX (FRuns.varX 1 rfl he6)
                (FRuns.matchPairX (FRuns.varX 3 rfl he6)
                  (FRuns.matchNilX hc1 (FRuns.nilX hX) hX) hdPayX) hX) htagP) hdX) hpayP) hX)
          htagP) hpV) hp0).mono ?_
        simp only [Nat.zero_add, Nat.add_zero]; exact poly_add1_lin hM (by decide : 1 <= 2) (Nat.le_refl _)
      have h_app_n2 : Exists fun C => forall (d1 d2 : Term D.sig) (l1 : List (Prod (Var D.sig) (Term D.sig))) (M : Nat),
          1 <= M -> (encTerm D (.app d1 d2)).size <= M ->
          matchPattern p1 d1 = some l1 -> matchPattern p2 d2 = none ->
          FRuns prog [.pair (encTerm D (.app p1 p2)) (encTerm D (.app d1 d2))] bodyMatchPattern
            (encOpt (encBindings D) (matchPattern (.app p1 p2) (.app d1 d2))) (C * retScale prog * M ^ 2) := by
        apply exists_intro_flip; intro d1 d2 l1 M hM hd hs1 hn2
        let P := retScale prog; let X := P * M; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
        have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
        have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
        have htagP : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
        have hp1X : (encTerm D p1).size <= (encTerm D p1).size * X := val_size_le_self_X prog _ hM
        have hp2X : (encTerm D p2).size <= (encTerm D p2).size * X := val_size_le_self_X prog _ hM
        have hpayP := pair_size_le_X hp1X hp2X hX; have hpV := pair_size_le_X htagP hpayP hX
        have hdX : (encTerm D (.app d1 d2)).size <= 1 * X := le_one_X prog hd
        have hdPayM : (Val.pair (encTerm D d1) (encTerm D d2)).size <= M := Nat.le_trans (val_pair_right_le _ _) hd
        have hdPayX : (Val.pair (encTerm D d1) (encTerm D d2)).size <= 1 * X := le_one_X prog hdPayM
        have hd1M : (encTerm D d1).size <= M := Nat.le_trans (val_pair_left_le _ _) hdPayM
        have hd2M : (encTerm D d2).size <= M := Nat.le_trans (val_pair_right_le _ _) hdPayM
        have hd1X : (encTerm D d1).size <= 1 * X := le_one_X prog hd1M
        have hd2X : (encTerm D d2).size <= 1 * X := le_one_X prog hd2M
        have hl1X : (encBindings D l1).size <= (encTerm D p1).size * X :=
          lift_X prog (matchPattern_encBindings_size_le D p1 d1 l1 M hM hd1M hs1)
        have hopt1 := pair_size_le_X hnil hl1X hX; have hp0 := pair_size_le_X hpV hdX hX
        have he0 := envSize_single_le hp0; have he1 := envSize_cons_le hpV (envSize_cons_le hdX he0)
        have he2 := envSize_cons_le htagP (envSize_cons_le hpayP he1)
        have he3 := envSize_cons_le hnil (envSize_cons_le hnil he2)
        have he4 := envSize_cons_le hp1X (envSize_cons_le hp2X he3)
        have he5 := envSize_cons_le htagP (envSize_cons_le hdPayX he4)
        have he6 := envSize_cons_le hnil (envSize_cons_le hnil he5)
        have he7 := envSize_cons_le hd1X (envSize_cons_le hd2X he6)
        have he8 := envSize_cons_le hnil (envSize_cons_le hl1X he7)
        have hc1 := FRuns.callX hprog.h27 (FRuns.pairX (FRuns.varX 0 rfl he7) (FRuns.varX 6 rfl he7) hX)
          (h1 d1 M hM hd1M) (pair_size_le_X hp1X hd1X hX) hR
        have hc2 := FRuns.callX hprog.h27 (FRuns.pairX (FRuns.varX 3 rfl he8) (FRuns.varX 9 rfl he8) hX)
          (h2 d2 M hM hd2M) (pair_size_le_X hp2X hd2X hX) hR
        rw [hs1] at hc1; rw [hn2] at hc2; unfold matchPattern; rw [hs1, hn2]
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
          (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchNilX (FRuns.varX 1 rfl he3)
            (FRuns.matchPairX (FRuns.varX 3 rfl he3) (FRuns.matchPairX (FRuns.varX 7 rfl he4)
              (FRuns.matchPairX (FRuns.varX 0 rfl he5) (FRuns.matchNilX (FRuns.varX 1 rfl he6)
                (FRuns.matchPairX (FRuns.varX 3 rfl he6)
                  (FRuns.matchPairX hc1 (FRuns.matchNilX hc2 (FRuns.nilX hX) hX) hopt1) hdPayX) hX)
              htagP) hdX) hpayP) hX) htagP) hpV) hp0).mono ?_
        simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
        exact poly_add2_lin hM (by decide : 1 <= 2) (Nat.le_refl _) (Nat.le_refl _)
      have h_app_s : Exists fun C => forall (d1 d2 : Term D.sig)
          (l1 l2 : List (Prod (Var D.sig) (Term D.sig))) (M : Nat),
          1 <= M -> (encTerm D (.app d1 d2)).size <= M ->
          matchPattern p1 d1 = some l1 -> matchPattern p2 d2 = some l2 ->
          FRuns prog [.pair (encTerm D (.app p1 p2)) (encTerm D (.app d1 d2))] bodyMatchPattern
            (encOpt (encBindings D) (matchPattern (.app p1 p2) (.app d1 d2))) (C * retScale prog * M ^ 2) := by
        apply exists_intro_flip; intro d1 d2 l1 l2 M hM hd hs1 hs2
        let P := retScale prog; let X := P * M; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
        have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
        have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
        have htagP : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
        have hp1X : (encTerm D p1).size <= (encTerm D p1).size * X := val_size_le_self_X prog _ hM
        have hp2X : (encTerm D p2).size <= (encTerm D p2).size * X := val_size_le_self_X prog _ hM
        have hpayP := pair_size_le_X hp1X hp2X hX; have hpV := pair_size_le_X htagP hpayP hX
        have hdX : (encTerm D (.app d1 d2)).size <= 1 * X := le_one_X prog hd
        have hdPayM : (Val.pair (encTerm D d1) (encTerm D d2)).size <= M := Nat.le_trans (val_pair_right_le _ _) hd
        have hdPayX : (Val.pair (encTerm D d1) (encTerm D d2)).size <= 1 * X := le_one_X prog hdPayM
        have hd1M : (encTerm D d1).size <= M := Nat.le_trans (val_pair_left_le _ _) hdPayM
        have hd2M : (encTerm D d2).size <= M := Nat.le_trans (val_pair_right_le _ _) hdPayM
        have hd1X : (encTerm D d1).size <= 1 * X := le_one_X prog hd1M
        have hd2X : (encTerm D d2).size <= 1 * X := le_one_X prog hd2M
        have hl1M := matchPattern_encBindings_size_le D p1 d1 l1 M hM hd1M hs1
        have hl2M := matchPattern_encBindings_size_le D p2 d2 l2 M hM hd2M hs2
        have hl1X : (encBindings D l1).size <= (encTerm D p1).size * X := lift_X prog hl1M
        have hl2X : (encBindings D l2).size <= (encTerm D p2).size * X := lift_X prog hl2M
        have hopt1 := pair_size_le_X hnil hl1X hX; have hopt2 := pair_size_le_X hnil hl2X hX
        have hp0 := pair_size_le_X hpV hdX hX; have he0 := envSize_single_le hp0
        have he1 := envSize_cons_le hpV (envSize_cons_le hdX he0)
        have he2 := envSize_cons_le htagP (envSize_cons_le hpayP he1)
        have he3 := envSize_cons_le hnil (envSize_cons_le hnil he2)
        have he4 := envSize_cons_le hp1X (envSize_cons_le hp2X he3)
        have he5 := envSize_cons_le htagP (envSize_cons_le hdPayX he4)
        have he6 := envSize_cons_le hnil (envSize_cons_le hnil he5)
        have he7 := envSize_cons_le hd1X (envSize_cons_le hd2X he6)
        have he8 := envSize_cons_le hnil (envSize_cons_le hl1X he7)
        have he9 := envSize_cons_le hnil (envSize_cons_le hl2X he8)
        have hc1 := FRuns.callX hprog.h27 (FRuns.pairX (FRuns.varX 0 rfl he7) (FRuns.varX 6 rfl he7) hX)
          (h1 d1 M hM hd1M) (pair_size_le_X hp1X hd1X hX) hR
        have hc2 := FRuns.callX hprog.h27 (FRuns.pairX (FRuns.varX 3 rfl he8) (FRuns.varX 9 rfl he8) hX)
          (h2 d2 M hM hd2M) (pair_size_le_X hp2X hd2X hX) hR
        have hcApp := FRuns.callX hprog.hlib.h2 (FRuns.pairX (FRuns.varX 1 rfl he9) (FRuns.varX 3 rfl he9) hX)
          (listAppend_runs_M hprog.hlib hl1M hl2M) (pair_size_le_X hl1X hl2X hX) hR
        rw [hs1] at hc1; rw [hs2] at hc2; unfold matchPattern; rw [hs1, hs2]
        rw [show valAppend (encBindings D l1) (encBindings D l2) = encBindings D (l1 ++ l2) from
          valAppend_encList _ l1 l2] at hcApp
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
          (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchNilX (FRuns.varX 1 rfl he3)
            (FRuns.matchPairX (FRuns.varX 3 rfl he3) (FRuns.matchPairX (FRuns.varX 7 rfl he4)
              (FRuns.matchPairX (FRuns.varX 0 rfl he5) (FRuns.matchNilX (FRuns.varX 1 rfl he6)
                (FRuns.matchPairX (FRuns.varX 3 rfl he6)
                  (FRuns.matchPairX hc1 (FRuns.matchPairX hc2 (FRuns.fSuccX hcApp hX) hopt2) hopt1) hdPayX) hX)
              htagP) hdX) hpayP) hX) htagP) hpV) hp0).mono ?_
        simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
        exact poly_add3_lin hM (by decide : 1 <= 2) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      match h_sym, h_var, h_app_n1, h_app_n2, h_app_s with
      | Exists.intro Cs fs, Exists.intro Cv fv, Exists.intro Cn1 fn1, Exists.intro Cn2 fn2, Exists.intro Ca fa =>
        refine Exists.intro ((((Cs + Cv) + Cn1) + Cn2) + Ca) (fun d M hM hd => ?_)
        cases d with
        | sym c => exact (fs c M hM hd).mono (poly_le_left (poly_le_left (poly_le_left (poly_le_left (Nat.le_refl _)))))
        | var v =>
          exact (fv v M hM hd).mono (poly_le_left (poly_le_left (poly_le_left (poly_le_right (Nat.le_refl _)))))
        | app d1 d2 =>
          cases hm1 : matchPattern p1 d1 with
          | none => exact (fn1 d1 d2 M hM hd hm1).mono (poly_le_left (poly_le_left (poly_le_right (Nat.le_refl _))))
          | some l1 =>
            cases hm2 : matchPattern p2 d2 with
            | none => exact (fn2 d1 d2 l1 M hM hd hm1 hm2).mono (poly_le_left (poly_le_right (Nat.le_refl _)))
            | some l2 => exact (fa d1 d2 l1 l2 M hM hd hm1 hm2).mono (poly_le_right (Nat.le_refl _))

/-- Size bound on `encTerm D (tmpl.subst (substOfPairs bs))` from `(encBindings D bs).size <= kBs * M`. -/
theorem substTerm_encSize_le (D : DeciderATRS) (kBs : Nat) :
    forall tmpl : Term D.sig,
      Exists fun kRes => forall (bs : List (Prod (Var D.sig) (Term D.sig))) (M : Nat),
        1 <= M -> (encBindings D bs).size <= kBs * M ->
        (encTerm D (tmpl.subst (substOfPairs bs))).size <= kRes * M
  | .sym c => Exists.intro (encTerm D (.sym c)).size (fun _ _ hM _ => const_le_mul_of_pos hM)
  | .var v => by
    refine Exists.intro ((encTerm D (.var v)).size + kBs) (fun bs M hM hbs => ?_)
    have haux : forall ps : List (Prod (Var D.sig) (Term D.sig)),
        (encTerm D (substOfPairs ps v)).size <= (encTerm D (.var v)).size + (encBindings D ps).size := by
      intro ps
      induction ps with
      | nil => exact Nat.le_add_right _ _
      | cons p rest ih =>
        unfold substOfPairs encBindings encList
        cases hd : decide (v = p.1) with
        | true =>
          rw [ite_of_true (of_decide_eq_true hd)]
          exact Nat.le_trans (Nat.le_trans (val_pair_right_le _ _) (val_pair_left_le _ _)) (Nat.le_add_left _ _)
        | false =>
          rw [ite_of_false (of_decide_eq_false hd)]
          exact Nat.le_trans ih (Nat.add_le_add_left (val_pair_right_le _ _) _)
    exact Nat.le_trans (haux bs) (lin_add_le (const_le_mul_of_pos hM) hbs)
  | .app t1 t2 => by
    match substTerm_encSize_le D kBs t1, substTerm_encSize_le D kBs t2 with
    | Exists.intro k1 h1, Exists.intro k2 h2 =>
      refine Exists.intro (k1 + k2 + 5) (fun bs M hM hbs => ?_)
      simp only [Term.subst, encTerm, Val.size]
      have h5 : (1 + 1 + 1) + ((encTerm D (t1.subst (substOfPairs bs))).size +
          (encTerm D (t2.subst (substOfPairs bs))).size + 1) + 1 =
          ((encTerm D (t1.subst (substOfPairs bs))).size + (encTerm D (t2.subst (substOfPairs bs))).size) + 5 := by
        rw [Nat.add_comm 3, Nat.add_assoc _ 1 3, Nat.add_assoc _ 4 1]
      rw [h5]
      exact lin_add_le (lin_add_le (h1 bs M hM hbs) (h2 bs M hM hbs)) (const_le_mul_of_pos hM)

/-- Correctness and cubic cost bound for `bodySubstTerm` (`prog[28]`). -/
theorem substTerm_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog) (kBs : Nat) :
    forall tmpl : Term D.sig,
      Exists fun C => forall (bs : List (Prod (Var D.sig) (Term D.sig))) (M : Nat),
        1 <= M -> (encBindings D bs).size <= kBs * M ->
        FRuns prog [.pair (encTerm D tmpl) (encBindings D bs)] bodySubstTerm
          (encTerm D (tmpl.subst (substOfPairs bs))) (C * retScale prog * M ^ 3)
  | .sym c => by
    apply exists_intro_flip; intro bs M hM hbs
    let P := retScale prog; let X := P * M
    have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have hcX : (encNat (symId D c)).size <= (encNat (symId D c)).size * X := val_size_le_self_X prog _ hM
    have htV := pair_size_le_X hnil hcX hX
    have hbsX : (encBindings D bs).size <= kBs * X := lift_X prog hbs
    have hp0 := pair_size_le_X htV hbsX hX
    have he0 := envSize_single_le hp0
    have he1 := envSize_cons_le htV (envSize_cons_le hbsX he0)
    have he2 := envSize_cons_le hnil (envSize_cons_le hcX he1)
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
      (FRuns.matchNilX (FRuns.varX 0 rfl he2) (FRuns.varX 2 rfl he2) hX) htV) hp0).mono ?_
    simp only [Nat.zero_add]
    exact poly_lin hM (by decide : 1 <= 3)
  | .var v => by
    apply exists_intro_flip; intro bs M hM hbs
    let P := retScale prog; let X := P * M
    have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
    have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
    have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
    have htag2 : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
    have htagV := pair_size_le_X hnil htag2 hX
    have hvM : (encVar D v).size <= (encVar D v).size * M := val_size_le_self_M _ hM
    have hvX : (encVar D v).size <= (encVar D v).size * X := lift_X prog hvM
    have htM : (encTerm D (.var v)).size <= (encTerm D (.var v)).size * M := val_size_le_self_M _ hM
    have htV := pair_size_le_X htagV hvX hX
    have hbsX : (encBindings D bs).size <= kBs * X := lift_X prog hbs
    have hp0 := pair_size_le_X htV hbsX hX
    have he0 := envSize_single_le hp0
    have he1 := envSize_cons_le htV (envSize_cons_le hbsX he0)
    have he2 := envSize_cons_le htagV (envSize_cons_le hvX he1)
    have he3 := envSize_cons_le hnil (envSize_cons_le htag2 he2)
    have he4 := envSize_cons_le hnil (envSize_cons_le hnil he3)
    have harg7 := pair_size_le_X hvX (pair_size_le_X hbsX htV hX) hX
    have hc7 := FRuns.callX hprog.hlib.h7
      (FRuns.pairX (FRuns.pairX (FRuns.varX 6 rfl he4) (FRuns.varX 7 rfl he4) hX) (FRuns.varX 5 rfl he4) hX)
      (listLookupDef_runs_M hprog.hlib hvM hbs htM) harg7 hR
    rw [valLookupDef_encBindings] at hc7
    refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
      (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchPairX (FRuns.varX 1 rfl he3) hc7 htag2) htagV)
      htV) hp0).mono ?_
    simp only [Nat.zero_add, Nat.add_zero]
    exact poly_add1_lin hM (by decide : 1 <= 3) (Nat.le_refl _)
  | .app t1 t2 => by
    match substTerm_runs D hprog kBs t1, substTerm_runs D hprog kBs t2 with
    | Exists.intro C1 h1, Exists.intro C2 h2 =>
      apply exists_intro_flip; intro bs M hM hbs
      let P := retScale prog; let X := P * M
      have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have htagA : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
      have ht1X : (encTerm D t1).size <= (encTerm D t1).size * X := val_size_le_self_X prog _ hM
      have ht2X : (encTerm D t2).size <= (encTerm D t2).size * X := val_size_le_self_X prog _ hM
      have hpayA := pair_size_le_X ht1X ht2X hX
      have htV := pair_size_le_X htagA hpayA hX
      have hbsX : (encBindings D bs).size <= kBs * X := lift_X prog hbs
      have hp0 := pair_size_le_X htV hbsX hX
      have he0 := envSize_single_le hp0
      have he1 := envSize_cons_le htV (envSize_cons_le hbsX he0)
      have he2 := envSize_cons_le htagA (envSize_cons_le hpayA he1)
      have he3 := envSize_cons_le hnil (envSize_cons_le hnil he2)
      have he4 := envSize_cons_le ht1X (envSize_cons_le ht2X he3)
      have harg1 := pair_size_le_X ht1X hbsX hX
      have harg2 := pair_size_le_X ht2X hbsX hX
      have hc1 := FRuns.callX hprog.h28 (FRuns.pairX (FRuns.varX 7 rfl he4) (FRuns.varX 0 rfl he4) hX)
        (h1 bs M hM hbs) harg1 hR
      have hc2 := FRuns.callX hprog.h28 (FRuns.pairX (FRuns.varX 7 rfl he4) (FRuns.varX 1 rfl he4) hX)
        (h2 bs M hM hbs) harg2 hR
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 0 rfl he1)
        (FRuns.matchPairX (FRuns.varX 0 rfl he2) (FRuns.matchNilX (FRuns.varX 1 rfl he3)
          (FRuns.matchPairX (FRuns.varX 3 rfl he3)
            (FRuns.pairX (FRuns.pairX hc2 hc1 hX) (FRuns.pairX (FRuns.nilX hX) (FRuns.nilX hX) hX) hX)
            hpayA) hX) htagA) htV) hp0).mono ?_
      simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
      exact poly_add2_lin hM (by decide : 1 <= 3) (Nat.le_refl _) (Nat.le_refl _)

/-- Helper for the empty-argument-list case of `bodyApplyList` (`prog[29]`). -/
theorem applyList_runs_nil (D : DeciderATRS) {prog : List FExpr} (ty : SType D.sig.SortId) :
    Exists fun C => forall (B : List (Term D.sig)) (U M fCode : Nat),
      1 <= U -> U <= M -> (encBaseCards D B).size <= M -> fCode <= M ->
      FRuns prog [.pair (encSType D ty) (.pair (encNat fCode) (.pair (encList encNat []) (encBaseCards D B)))]
        bodyApplyList (encNat (applyList B ty fCode [])) (C * retScale prog * M ^ 4) := by
  apply exists_intro_flip; intro B U M fCode hU hUM hBC hf
  let P := retScale prog; let X := P * M
  have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
  have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
  have htyX : (encSType D ty).size <= (encSType D ty).size * X := val_size_le_self_X prog _ hM
  have hfX : (encNat fCode).size <= 3 * X := lift_X prog (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hf))
  have hbcX : (encBaseCards D B).size <= 1 * X := le_one_X prog hBC
  have hp2 := pair_size_le_X hnil hbcX hX; have hp1 := pair_size_le_X hfX hp2 hX; have hp0 := pair_size_le_X htyX hp1 hX
  have he0 := envSize_single_le hp0; have he1 := envSize_cons_le htyX (envSize_cons_le hp1 he0)
  have he2 := envSize_cons_le hfX (envSize_cons_le hp2 he1); have he3 := envSize_cons_le hnil (envSize_cons_le hbcX he2)
  have heq : applyList B ty fCode [] = fCode := by cases ty <;> rfl
  rw [heq]
  refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
    (FRuns.matchPairX (FRuns.varX 1 rfl he2) (FRuns.matchNilX (FRuns.varX 0 rfl he3)
      (FRuns.varX 2 rfl he3) hX) hp2) hp1) hp0).mono ?_
  simp only [Nat.zero_add]; exact poly_lin hM (by decide : 1 <= 4)

/-- Correctness and quartic cost bound for `bodyApplyList` (`prog[29]`). -/
theorem applyList_runs (D : DeciderATRS) {prog : List FExpr} (hprog : HasAlgProg D prog) (kXs : Nat) :
    forall ty : SType D.sig.SortId,
      Exists fun C => forall (B : List (Term D.sig)) (U M fCode : Nat) (xs : List Nat),
        1 <= U -> U <= M ->
        (encBaseCards D B).size <= M ->
        STypeBounded B U ty ->
        fCode <= M ->
        (encList encNat xs).size <= kXs * M ->
        FRuns prog [.pair (encSType D ty) (.pair (encNat fCode) (.pair (encList encNat xs) (encBaseCards D B)))]
          bodyApplyList (encNat (applyList B ty fCode xs)) (C * retScale prog * M ^ 4)
  | .base s => by
    have h_cons : Exists fun C => forall (B : List (Term D.sig)) (U M fCode x : Nat) (xs : List Nat),
        1 <= U -> U <= M -> (encBaseCards D B).size <= M -> fCode <= M ->
        (encList encNat (x :: xs)).size <= kXs * M ->
        FRuns prog [.pair (encSType D (.base s))
            (.pair (encNat fCode) (.pair (encList encNat (x :: xs)) (encBaseCards D B)))]
          bodyApplyList (encNat (applyList B (.base s) fCode (x :: xs))) (C * retScale prog * M ^ 4) := by
      apply exists_intro_flip; intro B U M fCode x xs hU hUM hBC hf hxs
      let P := retScale prog; let X := P * M
      have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
      have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
      have hsIdX : (encNat (sortId D s)).size <= (encNat (sortId D s)).size * X := val_size_le_self_X prog _ hM
      have htyX := pair_size_le_X hnil hsIdX hX
      have hfX : (encNat fCode).size <= 3 * X := lift_X prog (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hf))
      have hxsX : (encList encNat (x :: xs)).size <= kXs * X := lift_X prog hxs
      have hxX : (encNat x).size <= kXs * X := val_pair_left_X hxsX
      have hxs'X : (encList encNat xs).size <= kXs * X := val_pair_right_X hxsX
      have hbcX : (encBaseCards D B).size <= 1 * X := le_one_X prog hBC
      have hp2 := pair_size_le_X hxsX hbcX hX; have hp1 := pair_size_le_X hfX hp2 hX
      have hp0 := pair_size_le_X htyX hp1 hX; have he0 := envSize_single_le hp0
      have he1 := envSize_cons_le htyX (envSize_cons_le hp1 he0)
      have he2 := envSize_cons_le hfX (envSize_cons_le hp2 he1)
      have he3 := envSize_cons_le hxsX (envSize_cons_le hbcX he2)
      have he4 := envSize_cons_le hxX (envSize_cons_le hxs'X he3)
      have he5 := envSize_cons_le hnil (envSize_cons_le hsIdX he4)
      refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
        (FRuns.matchPairX (FRuns.varX 1 rfl he2) (FRuns.matchPairX (FRuns.varX 0 rfl he3)
          (FRuns.matchPairX (FRuns.varX 6 rfl he4)
            (FRuns.matchNilX (FRuns.varX 0 rfl he5) (FRuns.varX 6 rfl he5) hX) htyX) hxsX) hp2) hp1) hp0).mono ?_
      simp only [Nat.zero_add]; exact poly_lin hM (by decide : 1 <= 4)
    match applyList_runs_nil D (prog := prog) (.base s), h_cons with
    | Exists.intro C1 f1, Exists.intro C2 f2 =>
      refine Exists.intro (C1 + C2) (fun B U M fCode xs hU hUM hBC _ hf hxs => ?_)
      cases xs with
      | nil => exact (f1 B U M fCode hU hUM hBC hf).mono (poly_le_left (Nat.le_refl _))
      | cons x xs' => exact (f2 B U M fCode x xs' hU hUM hBC hf hxs).mono (poly_le_right (Nat.le_refl _))
  | .arr a b => by
    match semCard_runs D hprog b, applyList_runs D hprog kXs b with
    | Exists.intro C22 h22, Exists.intro Cb hb =>
      have h_cons : Exists fun C => forall (B : List (Term D.sig)) (U M fCode x : Nat) (xs : List Nat),
          1 <= U -> U <= M -> (encBaseCards D B).size <= M -> STypeBounded B U (.arr a b) ->
          fCode <= M -> (encList encNat (x :: xs)).size <= kXs * M ->
          FRuns prog [.pair (encSType D (.arr a b))
              (.pair (encNat fCode) (.pair (encList encNat (x :: xs)) (encBaseCards D B)))]
            bodyApplyList (encNat (applyList B (.arr a b) fCode (x :: xs))) (C * retScale prog * M ^ 4) := by
        apply exists_intro_flip; intro B U M fCode x xs hU hUM hBC htb hf hxs
        let P := retScale prog; let X := P * M
        have hM : 1 <= M := Nat.le_trans hU hUM; have hX : 1 <= X := Nat.mul_pos (one_le_retScale prog) hM
        have hR : progRetTags prog <= X := Nat.le_trans (progRetTags_le_retScale prog) (const_le_mul_of_pos hM)
        have hnil : Val.nil.size <= 1 * X := by rw [Nat.one_mul]; exact hX
        have htag : (Val.pair .nil .nil).size <= 3 * X := const_le_mul_of_pos hX
        have haV : (encSType D a).size <= (encSType D a).size * X := val_size_le_self_X prog _ hM
        have hbV : (encSType D b).size <= (encSType D b).size * X := val_size_le_self_X prog _ hM
        have habV := pair_size_le_X haV hbV hX; have htyX := pair_size_le_X htag habV hX
        have hfX : (encNat fCode).size <= 3 * X := lift_X prog (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hf))
        have hxsX : (encList encNat (x :: xs)).size <= kXs * X := lift_X prog hxs
        have hxM : (encNat x).size <= kXs * M := Nat.le_trans (val_pair_left_le _ _) hxs
        have hxVal : x <= kXs * M := le_of_encNat_size_le hxM
        have hxX : (encNat x).size <= kXs * X := lift_X prog hxM
        have hxs'M : (encList encNat xs).size <= kXs * M := Nat.le_trans (val_pair_right_le _ _) hxs
        have hxs'X : (encList encNat xs).size <= kXs * X := lift_X prog hxs'M
        have hbcX : (encBaseCards D B).size <= 1 * X := le_one_X prog hBC
        have hp2 := pair_size_le_X hxsX hbcX hX; have hp1 := pair_size_le_X hfX hp2 hX
        have hp0 := pair_size_le_X htyX hp1 hX; have he0 := envSize_single_le hp0
        have he1 := envSize_cons_le htyX (envSize_cons_le hp1 he0)
        have he2 := envSize_cons_le hfX (envSize_cons_le hp2 he1)
        have he3 := envSize_cons_le hxsX (envSize_cons_le hbcX he2)
        have he4 := envSize_cons_le hxX (envSize_cons_le hxs'X he3)
        have he5 := envSize_cons_le htag (envSize_cons_le habV he4)
        have he6 := envSize_cons_le hnil (envSize_cons_le hnil he5)
        have he7 := envSize_cons_le haV (envSize_cons_le hbV he6)
        have hcbM : semCard B b <= 1 * M := by rw [Nat.one_mul]; exact Nat.le_trans htb.2.2.le hUM
        have hcbX : (encNat (semCard B b)).size <= 3 * X := lift_X prog (encNat_size_le_kM hM hcbM)
        have hnextM : semApp B a b fCode x <= M :=
          Nat.le_trans (Nat.le_of_lt (semApp_lt B a b fCode x)) (Nat.le_trans htb.2.2.le hUM)
        have hnextX : (encNat (semApp B a b fCode x)).size <= 3 * X :=
          lift_X prog (encNat_size_le_kM hM (by rw [Nat.one_mul]; exact hnextM))
        have hc22 := FRuns.callX hprog.h22 (FRuns.pairX (FRuns.varX 9 rfl he7) (FRuns.varX 1 rfl he7) hX)
          (h22 B U M hU hUM hBC htb.2.2) (pair_size_le_X hbV hbcX hX) hR
        have hc16 := FRuns.callX hprog.hlib.h16
          (FRuns.pairX (FRuns.pairX (FRuns.varX 6 rfl he7) (FRuns.varX 10 rfl he7) hX) hc22 hX)
          (getDigit_runs_M hprog.hlib (cb := 1) (cc := 1) (cj := kXs) hM (by rw [Nat.one_mul]; exact hf) hcbM hxVal)
          (pair_size_le_X hcbX (pair_size_le_X hfX hxX hX) hX) hR
        have hc29 := FRuns.callX hprog.h29
          (FRuns.pairX (FRuns.pairX (FRuns.pairX (FRuns.varX 9 rfl he7) (FRuns.varX 7 rfl he7) hX) hc16 hX)
            (FRuns.varX 1 rfl he7) hX)
          (hb B U M (semApp B a b fCode x) xs hU hUM hBC htb.2.2 hnextM hxs'M)
          (pair_size_le_X hbV (pair_size_le_X hnextX (pair_size_le_X hxs'X hbcX hX) hX) hX) hR
        refine (FRuns.matchPairX (FRuns.varX 0 rfl he0) (FRuns.matchPairX (FRuns.varX 1 rfl he1)
          (FRuns.matchPairX (FRuns.varX 1 rfl he2) (FRuns.matchPairX (FRuns.varX 0 rfl he3)
            (FRuns.matchPairX (FRuns.varX 6 rfl he4) (FRuns.matchPairX (FRuns.varX 0 rfl he5)
              (FRuns.matchPairX (FRuns.varX 3 rfl he6) hc29 habV) htag) htyX) hxsX) hp2) hp1) hp0).mono ?_
        simp only [Nat.zero_add, Nat.add_zero, <- Nat.add_assoc]
        exact poly_add3_lin hM (by decide : 1 <= 4) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      match applyList_runs_nil D (prog := prog) (.arr a b), h_cons with
      | Exists.intro C1 f1, Exists.intro C2 f2 =>
        refine Exists.intro (C1 + C2) (fun B U M fCode xs hU hUM hBC htb hf hxs => ?_)
        cases xs with
        | nil => exact (f1 B U M fCode hU hUM hBC hf).mono (poly_le_left (Nat.le_refl _))
        | cons x xs' => exact (f2 B U M fCode x xs' hU hUM hBC htb hf hxs).mono (poly_le_right (Nat.le_refl _))

end PNP.KopS17
