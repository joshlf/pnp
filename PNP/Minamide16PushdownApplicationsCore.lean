/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Minamide16IndexedWPDSSaturationTheorem
import PNP.BaudruDLMRT22RegularLanguageSemiringCore

/-!
# Pushdown System Applications Core (Minamide 2016, Sections 7.1-7.2)

Zero-Mathlib formalization of shared fixed-length word/weight-algebra helpers and Sections 7.1-7.2
of Yasuhiko Minamide, *"Weighted Pushdown Systems with Indexed Weight Domains"* (*Logical Methods in
Computer Science*, Vol. 12(2:9):1-27, 2016, `doi:10.2168/lmcs-12(2:9)2016`, `arXiv:1603.07790`).

## Main Components

1. **Fixed-Length Word & Weight-Algebra Helpers:** `WordN`, `wordNTake`, list prefix/drop/zip
   utilities, finite flat-map combinators, and `WeightStructure` tensor-cast lemmas.
2. **Local Variables in Singleton-Stack Weight Structure (`Section 7.1`):** `localVarWeightStruct`,
   `localVarSemiring`, `localVarSemiring_locallyBounded`, `PDS`, `sec_7_1_sig_equiv`, and
   `sec_7_1_config_equiv`.
3. **Conditional Pushdown Systems (`Section 7.2`, `Definition 7.1`):** `CondPDS`,
   `condFullWeightStruct`, `condClosureWeightStruct`, `condClosure_finite`,
   `condClosureSemiring_locallyBounded`, `sec_7_2_forward`, and `sec_7_2_backward`.
-/

set_option autoImplicit false

namespace PNP.Minamide16

open PNP.Baudru21

/-! ## Shared List, Fixed-Length Word, and Weight-Algebra Helpers -/

/-- Words of fixed length `n` over alphabet `Gamma`. -/
abbrev WordN (Gamma : Type) (n : Nat) : Type :=
  { w : List Gamma // w.length = n }

/-- Extensionality for fixed-length words `WordN`. -/
theorem wordN_ext {Gamma : Type} {n : Nat} {x y : WordN Gamma n} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

/-- Take the first `k <= n` symbols of a `WordN`. -/
def wordNTake {Gamma : Type} {n : Nat} (k : Nat) (h : k <= n) (x : WordN Gamma n) : WordN Gamma k :=
  .mk (x.1.take k) (by rw [List.length_take, x.2]; exact Nat.min_eq_left h)

/-- Underlying list of `wordNTake`. -/
theorem wordNTake_val {Gamma : Type} {n : Nat} (k : Nat) (h : k <= n) (x : WordN Gamma n) :
    (wordNTake k h x).1 = x.1.take k := rfl

/-- Dropping `u.length` elements from `u ++ v` yields `v`. -/
theorem list_drop_append_self {alpha : Type} : forall (u v : List alpha), (u ++ v).drop u.length = v
  | [], _ => rfl | _ :: u, v => list_drop_append_self u v

/-- Taking `u.length` elements from `u ++ v` yields `u`. -/
theorem list_take_append_self {alpha : Type} : forall (u v : List alpha), (u ++ v).take u.length = u
  | [], _ => rfl | a :: u, v => congrArg (List.cons a) (list_take_append_self u v)

/-- Two lists with equal `take k` and `drop k` are equal. -/
theorem list_take_drop_split {alpha : Type} {xs ys : List alpha} (k : Nat)
    (ht : xs.take k = ys.take k) (hd : xs.drop k = ys.drop k) : xs = ys := by
  rw [<- List.take_append_drop k xs, <- List.take_append_drop k ys, ht, hd]

/-- Iterated prefix `take` collapses when `k1 <= k2`. -/
theorem list_take_take_of_le {alpha : Type} {k1 k2 : Nat} (h : k1 <= k2) (xs : List alpha) :
    (xs.take k2).take k1 = xs.take k1 := by rw [List.take_take, Nat.min_eq_left h]

/-- Reassembles `(xs.take k2).drop k1 ++ xs.drop k2` into `xs.drop k1`. -/
theorem list_take_drop_append_drop {alpha : Type} :
    forall {k1 k2 : Nat}, k1 <= k2 -> forall (xs : List alpha), (xs.take k2).drop k1 ++ xs.drop k2 = xs.drop k1
  | 0, k2, _, xs => by simp only [List.drop_zero]; exact List.take_append_drop k2 xs
  | _ + 1, 0, h, _ => False.elim (Nat.not_succ_le_zero _ h)
  | _ + 1, _ + 1, _, [] => rfl
  | _ + 1, _ + 1, h, _ :: xs => by
    simp only [List.take_succ_cons, List.drop_succ_cons]
    exact list_take_drop_append_drop (Nat.le_of_succ_le_succ h) xs

/-- First-component length monotonicity under `ProperSig.le`. -/
theorem properSig_le_len_fst {Gamma : Type} {s1 s2 : ProperSig Gamma} (h : ProperSig.le s1 s2) :
    s1.1.length <= s2.1.length := by
  cases h with | intro _ hr => rw [hr.1, List.length_append]; exact Nat.le_add_right _ _

/-- Second-component length monotonicity under `ProperSig.le`. -/
theorem properSig_le_len_snd {Gamma : Type} {s1 s2 : ProperSig Gamma} (h : ProperSig.le s1 s2) :
    s1.2.length <= s2.2.length := by
  cases h with | intro _ hr => rw [hr.2, List.length_append]; exact Nat.le_add_right _ _

/-- Shared suffix equality of components under `ProperSig.le`. -/
theorem properSig_le_drop_eq {Gamma : Type} {s1 s2 : ProperSig Gamma} (h : ProperSig.le s1 s2) :
    s2.1.drop s1.1.length = s2.2.drop s1.2.length := by
  cases h with | intro _ hr => rw [hr.1, hr.2, list_drop_append_self, list_drop_append_self]

/-- Shared extension length equality under `ProperSig.le`. -/
theorem properSig_le_sub_eq {Gamma : Type} {s1 s2 : ProperSig Gamma} (h : ProperSig.le s1 s2) :
    s2.1.length - s1.1.length = s2.2.length - s1.2.length := by
  cases h with | intro _ hr =>
  rw [hr.1, hr.2, List.length_append, List.length_append, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

/-- Full-length `wordNTake` is the identity on `WordN`. -/
theorem wordNTake_refl_eq {Gamma : Type} {n : Nat} (h : n <= n) (x : WordN Gamma n) :
    wordNTake n h x = x := wordN_ext (by rw [wordNTake_val]; exact List.take_of_length_le (Nat.le_of_eq x.2))

/-- Composition of `wordNTake` for nested lengths. -/
theorem wordNTake_take_eq {Gamma : Type} {k1 k2 k3 : Nat} (h12 : k1 <= k2) (h23 : k2 <= k3)
    (x : WordN Gamma k3) : wordNTake k1 h12 (wordNTake k2 h23 x) = wordNTake k1 (Nat.le_trans h12 h23) x :=
  wordN_ext (list_take_take_of_le h12 x.1)

/-- Length of suffix dropped from a `WordN` under `ProperSig.le`. -/
theorem wordN_drop_sub_len {alpha Gamma : Type} {s1 s2 : ProperSig alpha} (h : ProperSig.le s1 s2)
    (x : WordN Gamma s2.1.length) : (x.1.drop s1.1.length).length = s2.2.length - s1.2.length := by
  rw [List.length_drop, x.2]; exact properSig_le_sub_eq h

private theorem unit_list_eq_replicate : forall w : List Unit, w = List.replicate w.length ()
  | [] => rfl | () :: ws => congrArg (List.cons ()) (unit_list_eq_replicate ws)

/-- Equal-length `List Unit` values are equal. -/
theorem unit_word_eq_of_len_eq {u v : List Unit} (h : u.length = v.length) : u = v := by
  rw [unit_list_eq_replicate u, unit_list_eq_replicate v, h]

/-- Concatenation of `List.replicate` unit lists. -/
theorem replicate_unit_add (m n : Nat) :
    List.replicate m () ++ List.replicate n () = List.replicate (m + n) () :=
  unit_word_eq_of_len_eq (by simp [List.length_replicate])

/-- Singleton-alphabet unit placeholder `List Unit` of the same length as `w`. -/
abbrev repU {alpha : Type} (w : List alpha) : List Unit := List.replicate w.length ()

/-- Embeds `w : List Gamma` into `WordN Gamma (repU w).length`. -/
abbrev mkW {Gamma : Type} (w : List Gamma) : WordN Gamma (repU w).length :=
  .mk w (List.length_replicate (n := w.length) (a := ())).symm

/-- Distributivity of `repU` over list concatenation. -/
theorem repU_append {alpha : Type} (u v : List alpha) : repU u ++ repU v = repU (u ++ v) := by
  dsimp only [repU]; rw [List.length_append, replicate_unit_add]

/-- `repU` depends only on list length. -/
theorem repU_len_eq {alpha beta : Type} {u : List alpha} {v : List beta} (h : u.length = v.length) :
    repU u = repU v := by dsimp only [repU]; rw [h]

/-- A list of length zero is empty. -/
theorem list_len_zero_eq_nil {alpha : Type} {w : List alpha} (h : w.length = 0) : w = [] :=
  match w, h with | [], _ => rfl

/-- A list of length one is a singleton. -/
theorem list_len_one_exists {alpha : Type} {w : List alpha} (h : w.length = 1) :
    Exists fun g : alpha => w = [g] := match w, h with | [g], _ => .intro g rfl

/-- Counts elements satisfying boolean predicate `P`. -/
def countPBool {alpha : Type} (P : alpha -> Bool) : List alpha -> Nat
  | [] => 0 | x :: xs => if P x then countPBool P xs + 1 else countPBool P xs

/-- `countPBool` is bounded by list length. -/
theorem countPBool_le_length {alpha : Type} (P : alpha -> Bool) :
    forall xs : List alpha, countPBool P xs <= xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    dsimp only [countPBool, List.length]; cases P x with
    | false => exact Nat.le_succ_of_le (countPBool_le_length P xs)
    | true => exact Nat.add_le_add_right (countPBool_le_length P xs) 1

private theorem countPBool_le_of_imp {alpha : Type} (P1 P2 : alpha -> Bool) :
    forall xs : List alpha, (forall x, Membership.mem xs x -> P1 x = true -> P2 x = true) ->
      countPBool P1 xs <= countPBool P2 xs
  | [], _ => Nat.le_refl 0
  | b :: ys, h => by
    dsimp only [countPBool]
    have htl := countPBool_le_of_imp P1 P2 ys (fun z hz => h z (List.mem_cons_of_mem _ hz))
    cases hb1 : P1 b with
    | false => cases P2 b with | false => exact htl | true => exact Nat.le_succ_of_le htl
    | true => rw [h b (List.mem_cons_self ..) hb1]; exact Nat.add_le_add_right htl 1

/-- Strict monotonicity of `countPBool` under pointwise implication and witness. -/
theorem countPBool_lt_of_imp_strict {alpha : Type} (P1 P2 : alpha -> Bool) :
    forall xs : List alpha, (forall x, Membership.mem xs x -> P1 x = true -> P2 x = true) ->
      (Exists fun x0 => Membership.mem xs x0 /\ P2 x0 = true /\ P1 x0 = false) -> countPBool P1 xs < countPBool P2 xs
  | [], _, .intro _ (.intro hm _) => nomatch hm
  | a :: xs, himp, .intro x0 (.intro hx0 (.intro hp2 hp1)) => by
    have htail : forall x, Membership.mem xs x -> P1 x = true -> P2 x = true :=
      fun x hx => himp x (List.mem_cons_of_mem _ hx)
    dsimp only [countPBool]; rcases List.mem_cons.mp hx0 with rfl | hmem
    . rw [hp1, hp2]; exact Nat.lt_succ_of_le (countPBool_le_of_imp P1 P2 xs htail)
    . have hlt := countPBool_lt_of_imp_strict P1 P2 xs htail (.intro x0 (.intro hmem (.intro hp2 hp1)))
      cases ha1 : P1 a with
      | false => cases P2 a with | false => exact hlt | true => exact Nat.lt_succ_of_lt hlt
      | true => rw [himp a (List.mem_cons_self ..) ha1]; exact Nat.add_lt_add_right hlt 1

/-- Subtractive order flip `a < b <= c -> c - b < c - a`. -/
theorem nat_sub_lt_of_lt_le {a b c : Nat} (hlt : a < b) (hle : b <= c) : c - b < c - a :=
  Nat.lt_of_succ_le (Nat.le_sub_of_add_le (by
    calc c - b + 1 + a = c - b + (a + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 a]
      _ <= c - b + b := Nat.add_le_add_left hlt (c - b)
      _ = c := Nat.sub_add_cancel hle))

/-- First-component length bound from `sigLe`. -/
theorem sigLe_proper_len_fst {Gamma : Type} {w1 w2 u1 u2 : List Gamma}
    (h : sigLe (.proper w1 w2) (.proper u1 u2)) : w1.length <= u1.length :=
  properSig_le_len_fst (s1 := (w1, w2)) (s2 := (u1, u2)) h

/-- Second-component length bound from `sigLe`. -/
theorem sigLe_proper_len_snd {Gamma : Type} {w1 w2 u1 u2 : List Gamma}
    (h : sigLe (.proper w1 w2) (.proper u1 u2)) : w2.length <= u2.length :=
  properSig_le_len_snd (s1 := (w1, w2)) (s2 := (u1, u2)) h

/-- Dropping `n` elements when `u.length = n` leaves `v`. -/
theorem list_drop_append_of_len {alpha : Type} {u v : List alpha} {n : Nat} (h : u.length = n) :
    (u ++ v).drop n = v := by subst h; exact list_drop_append_self u v

/-- Prefix `wordNTake` of a concatenated `WordN` extracts the left factor. -/
theorem wordNTake_eq_of_append {Gamma : Type} {n m : Nat} {u v : List Gamma} (hn : u.length = n) (h : n <= m)
    (x : WordN Gamma m) (hx : x.1 = u ++ v) : wordNTake n h x = .mk u hn := by
  subst hn; exact wordN_ext (by rw [wordNTake_val, hx, list_take_append_self])

/-- Indexed list lookup using `Fin xs.length`. -/
def listGet.{u} {alpha : Type u} : (xs : List alpha) -> Fin xs.length -> alpha
  | x :: _, .mk 0 _ => x | _ :: xs, .mk (k + 1) h => listGet xs (.mk k (Nat.lt_of_succ_lt_succ h))

private theorem listGet_of_mem.{u} {alpha : Type u} :
    forall (xs : List alpha) (x : alpha), Membership.mem xs x -> Exists fun i : Fin xs.length => listGet xs i = x
  | _ :: xs, x, hx => by
    rcases List.mem_cons.mp hx with rfl | ht
    . exact .intro (.mk 0 (Nat.zero_lt_succ xs.length)) rfl
    . match listGet_of_mem xs x ht with | .intro i hi => exact .intro (.mk (i.1 + 1) (Nat.succ_lt_succ i.2)) hi

/-- Flat-maps a list-producing function across a list. -/
def listFlatMap {alpha beta : Type} : List alpha -> (alpha -> List beta) -> List beta
  | [], _ => [] | x :: xs, f => f x ++ listFlatMap xs f

/-- Membership characterization of `listFlatMap`. -/
theorem mem_listFlatMap {alpha beta : Type} (f : alpha -> List beta) :
    forall {xs : List alpha} {b : beta},
      Membership.mem (listFlatMap xs f) b <-> Exists fun x => Membership.mem xs x /\ Membership.mem (f x) b
  | [], _ => .intro (fun h => nomatch h) (fun (.intro _ (.intro hm _)) => nomatch hm)
  | x :: xs, _ => .intro
    (fun h => by
      rcases List.mem_append.mp h with h1 | h2
      . exact .intro x (.intro (List.mem_cons_self ..) h1)
      . match (mem_listFlatMap f).mp h2 with
        | .intro y (.intro hy hby) => exact .intro y (.intro (List.mem_cons_of_mem _ hy) hby))
    (fun (.intro y (.intro hy hby)) => by
      rcases List.mem_cons.mp hy with rfl | ht
      . exact List.mem_append_left _ hby
      . exact List.mem_append_right _ ((mem_listFlatMap f).mpr (.intro y (.intro ht hby))))

/-- Duplicate-freeness of `listFlatMap` under disjoint fiber ranges. -/
theorem nodup_listFlatMap {alpha beta : Type} (f : alpha -> List beta) (hf : forall x, (f x).Nodup)
    (hdisj : forall x y z, Not (x = y) -> Membership.mem (f x) z -> Membership.mem (f y) z -> False) :
    forall xs : List alpha, xs.Nodup -> (listFlatMap xs f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have hcons := List.nodup_cons.mp hnd
    refine List.nodup_append.mpr (.intro (hf x) (.intro (nodup_listFlatMap f hf hdisj xs hcons.2) ?_))
    intro z hzx y hzy heq; subst heq
    match (mem_listFlatMap f).mp hzy with
    | .intro x' (.intro hx' hzx') => exact hdisj x x' z (fun h => hcons.1 (by rw [h]; exact hx')) hzx hzx'

/-- Distributivity of `List.zip` over equal-length prefix appends. -/
theorem list_zip_append {alpha beta : Type} :
    forall (a1 : List alpha) (b1 : List beta) (a2 : List alpha) (b2 : List beta),
      a1.length = b1.length -> List.zip (a1 ++ a2) (b1 ++ b2) = List.zip a1 b1 ++ List.zip a2 b2
  | [], [], _, _, _ => rfl
  | _ :: a1, _ :: b1, a2, b2, h => congrArg (List.cons _) (list_zip_append a1 b1 a2 b2 (Nat.succ.inj h))

/-- Length of `List.zip` of equal-length lists. -/
theorem list_zip_length_eq {alpha beta : Type} :
    forall (a : List alpha) (b : List beta), a.length = b.length -> (List.zip a b).length = a.length
  | [], [], _ => rfl | _ :: a, _ :: b, h => congrArg Nat.succ (list_zip_length_eq a b (Nat.succ.inj h))

/-- First projection of `List.zip` of equal-length lists. -/
theorem list_map_fst_zip {alpha beta : Type} :
    forall (a : List alpha) (b : List beta), a.length = b.length -> (List.zip a b).map Prod.fst = a
  | [], [], _ => rfl | x :: a, _ :: b, h => congrArg (List.cons x) (list_map_fst_zip a b (Nat.succ.inj h))

/-- Second projection of `List.zip` of equal-length lists. -/
theorem list_map_snd_zip {alpha beta : Type} :
    forall (a : List alpha) (b : List beta), a.length = b.length -> (List.zip a b).map Prod.snd = b
  | [], [], _ => rfl | _ :: a, y :: b, h => congrArg (List.cons y) (list_map_snd_zip a b (Nat.succ.inj h))

/-- Every member of `List.zip w w` lies on the diagonal. -/
theorem list_zip_mem_diag {alpha : Type} :
    forall (w : List alpha) (p : Prod alpha alpha), Membership.mem (List.zip w w) p -> p.1 = p.2
  | _ :: ws, _, hp => by
    rcases List.mem_cons.mp hp with rfl | ht; exact rfl; exact list_zip_mem_diag ws _ ht

/-- Equal-length lists whose zip contains only diagonal pairs are equal. -/
theorem list_eq_of_zip_mem_eq {alpha : Type} :
    forall (u v : List alpha), u.length = v.length ->
      (forall p : Prod alpha alpha, Membership.mem (List.zip u v) p -> p.1 = p.2) -> u = v
  | [], [], _, _ => rfl
  | a :: u, b :: v, hlen, hp => by
    have hab : a = b := hp (a, b) (List.mem_cons_self ..)
    have htl := list_eq_of_zip_mem_eq u v (Nat.succ.inj hlen) (fun p h => hp p (List.mem_cons_of_mem _ h))
    rw [hab, htl]

/-- Casts left-extension `ConvIndexedSemiring.mul` into `WeightStructure.scMul`. -/
theorem weightStruct_mul_left_cast {alpha : Type} [DecidableEq alpha] (W : WeightStructure alpha)
    {u1 u1' u2 u2' d : List alpha} (hd : u1' = u2 ++ d) (hle : sigLe (.proper u2 u2') (.proper u1' (u2' ++ d)))
    (a1 : W.toConvIndexedSemiring.D (.proper u1 u1')) (a2 : W.toConvIndexedSemiring.D (.proper u2 u2')) :
    castD W.toConvIndexedSemiring.D (sigMul_proper_left hd) (W.toConvIndexedSemiring.mul a1 a2) =
      W.scMul (s1 := (u1, u1')) (s2 := (u1', u2' ++ d)) rfl a1 (W.toExt hle a2) := by
  have hsc : StrictCompat (.proper u1 u1') (.proper u1' (u2' ++ d)) := rfl
  have htr : castD W.toConvIndexedSemiring.D (sigMul_eq_of_le_strict_right hle hsc)
      (W.toConvIndexedSemiring.mul a1 a2) =
      W.toConvIndexedSemiring.mul a1 (W.toConvIndexedSemiring.ext hle a2) := W.toTensor_strict_right hle hsc a1 a2
  have h1 := congrArg (castD W.toConvIndexedSemiring.D (sigMul_proper_strict u1 u1' (u2' ++ d))) htr
  rw [castD_trans] at h1
  have h2 := congrArg (castD W.toConvIndexedSemiring.D (sigMul_proper_strict u1 u1' (u2' ++ d)))
    (W.toTensor_strict_eq a1 (W.toExt hle a2))
  exact h1.trans (h2.trans ((castD_trans ..).trans (castD_rfl ..)))

/-- Casts right-extension `ConvIndexedSemiring.mul` into `WeightStructure.scMul`. -/
theorem weightStruct_mul_right_cast {alpha : Type} [DecidableEq alpha] (W : WeightStructure alpha)
    {u1 u1' u2 u2' d : List alpha} (hd : u2 = u1' ++ d) (hle : sigLe (.proper u1 u1') (.proper (u1 ++ d) u2))
    (a1 : W.toConvIndexedSemiring.D (.proper u1 u1')) (a2 : W.toConvIndexedSemiring.D (.proper u2 u2')) :
    castD W.toConvIndexedSemiring.D (sigMul_proper_right hd) (W.toConvIndexedSemiring.mul a1 a2) =
      W.scMul (s1 := (u1 ++ d, u2)) (s2 := (u2, u2')) rfl (W.toExt hle a1) a2 := by
  have hsc : StrictCompat (.proper (u1 ++ d) u2) (.proper u2 u2') := rfl
  have htr : castD W.toConvIndexedSemiring.D (sigMul_eq_of_le_strict_left hle hsc)
      (W.toConvIndexedSemiring.mul a1 a2) =
      W.toConvIndexedSemiring.mul (W.toConvIndexedSemiring.ext hle a1) a2 := W.toTensor_strict_left hle hsc a1 a2
  have h1 := congrArg (castD W.toConvIndexedSemiring.D (sigMul_proper_strict (u1 ++ d) u2 u2')) htr
  rw [castD_trans] at h1
  have h2 := congrArg (castD W.toConvIndexedSemiring.D (sigMul_proper_strict (u1 ++ d) u2 u2'))
    (W.toTensor_strict_eq (W.toExt hle a1) a2)
  exact h1.trans (h2.trans ((castD_trans ..).trans (castD_rfl ..)))

/-- Any signature product equal to `.proper` is not `.top`. -/
theorem sigMul_proper_ne_top {alpha : Type} [DecidableEq alpha] {s1 s2 : StackSig alpha} {u1 u2 : List alpha}
    (h : sigMul s1 s2 = StackSig.proper u1 u2) : Not (sigMul s1 s2 = StackSig.top) := by
  rw [h]; intro ht; cases ht

/-- Reassociates `castD` along a right-append `repU` signature proof. -/
theorem castD_repU_left {alpha : Type} (D : StackSig Unit -> Type) {u1 u1' u2 u2' d d2 : List alpha}
    (hd : repU u1' = repU u2 ++ repU d) (hd2 : d2.length = d.length)
    (hmul' : sigMul (.proper (repU u1) (repU u1')) (.proper (repU u2) (repU u2')) =
      .proper (repU u1) (repU (u2' ++ d2)))
    (x : D (sigMul (.proper (repU u1) (repU u1')) (.proper (repU u2) (repU u2')))) :
    castD D hmul' x = castD D (by
        rw [repU_append, repU_len_eq (u := u2' ++ d) (v := u2' ++ d2)
          (by rw [List.length_append, List.length_append, hd2])] :
        StackSig.proper (repU u1) (repU u2' ++ repU d) = .proper (repU u1) (repU (u2' ++ d2)))
      (castD D (sigMul_proper_left hd) x) := by
  have h1 : StackSig.proper (repU u1) (repU u2' ++ repU d) = .proper (repU u1) (repU (u2' ++ d2)) :=
    congrArg (StackSig.proper (repU u1)) (by
      rw [repU_append, repU_len_eq (u := u2' ++ d) (v := u2' ++ d2)
        (by rw [List.length_append, List.length_append, hd2])])
  rw [castD_irrel D hmul' ((sigMul_proper_left hd).trans h1), <- castD_trans D (sigMul_proper_left hd) h1]

/-- Reassociates `castD` along a left-append `repU` signature proof. -/
theorem castD_repU_right {alpha : Type} (D : StackSig Unit -> Type) {u1 u1' u2 u2' d d1 : List alpha}
    (hd : repU u2 = repU u1' ++ repU d) (hd1 : d1.length = d.length)
    (hmul' : sigMul (.proper (repU u1) (repU u1')) (.proper (repU u2) (repU u2')) =
      .proper (repU (u1 ++ d1)) (repU u2'))
    (x : D (sigMul (.proper (repU u1) (repU u1')) (.proper (repU u2) (repU u2')))) :
    castD D hmul' x = castD D (by
        rw [repU_append, repU_len_eq (u := u1 ++ d) (v := u1 ++ d1)
          (by rw [List.length_append, List.length_append, hd1])] :
        StackSig.proper (repU u1 ++ repU d) (repU u2') = .proper (repU (u1 ++ d1)) (repU u2'))
      (castD D (sigMul_proper_right hd) x) := by
  have h1 : StackSig.proper (repU u1 ++ repU d) (repU u2') = .proper (repU (u1 ++ d1)) (repU u2') :=
    congrArg (fun p => StackSig.proper p (repU u2')) (by
      rw [repU_append, repU_len_eq (u := u1 ++ d) (v := u1 ++ d1)
        (by rw [List.length_append, List.length_append, hd1])])
  rw [castD_irrel D hmul' ((sigMul_proper_right hd).trans h1), <- castD_trans D (sigMul_proper_right hd) h1]

/-! ## Section 1: Encoding Local Variables into Weight (`Section 7.1`) -/

private theorem wordNRel_ext {Gamma : Type} {m n : Nat} {R1 R2 : WordN Gamma m -> WordN Gamma n -> Prop}
    (h : forall x y, R1 x y <-> R2 x y) : R1 = R2 := funext (fun x => funext (fun y => propext (h x y)))

/-- Weight structure `W_Gamma` over the singleton alphabet `Unit` encoding relations
between fixed-length stack segments `Gamma^m` and `Gamma^n` (`Section 7.1`). -/
def localVarWeightStruct (Gamma : Type) : WeightStructure Unit where
  D s := WordN Gamma s.1.length -> WordN Gamma s.2.length -> Prop
  add R1 R2 x y := R1 x y \/ R2 x y
  zero _ _ _ := False
  scMul {s1 _} hsc R1 R2 x z := Exists fun y : WordN Gamma s1.2.length =>
    R1 x y /\ R2 (.mk y.1 (y.2.trans (congrArg List.length hsc))) z
  one _ x y := x = y
  add_assoc _ _ _ := wordNRel_ext (fun _ _ => or_assoc)
  zero_add _ := wordNRel_ext (fun _ _ => iff_of_eq (false_or _))
  add_zero _ := wordNRel_ext (fun _ _ => iff_of_eq (or_false _))
  add_comm _ _ := wordNRel_ext (fun _ _ => or_comm)
  add_idem _ := wordNRel_ext (fun _ _ => iff_of_eq (or_self _))
  scMul_assoc _ _ _ _ _ := wordNRel_ext (fun _ _ => .intro
    (fun (.intro y2 (.intro (.intro y1 (.intro ha hb)) hc)) => .intro y1 (.intro ha (.intro y2 (.intro hb hc))))
    (fun (.intro y1 (.intro ha (.intro y2 (.intro hb hc)))) => .intro y2 (.intro (.intro y1 (.intro ha hb)) hc)))
  one_scMul _ := wordNRel_ext (fun x _ => .intro
    (fun (.intro _ (.intro hxy hyz)) => by subst hxy; exact hyz) (fun h => .intro x (.intro rfl h)))
  scMul_one _ := wordNRel_ext (fun _ z => .intro
    (fun (.intro _ (.intro hxy hyz)) => by subst hyz; exact hxy) (fun h => .intro z (.intro h rfl)))
  left_distrib _ _ _ _ := wordNRel_ext (fun _ _ => .intro
    (fun (.intro y (.intro ha hbc)) =>
      hbc.elim (fun hb => .inl (.intro y (.intro ha hb))) (fun hc => .inr (.intro y (.intro ha hc))))
    (fun h => h.elim
      (fun (.intro y (.intro ha hb)) => .intro y (.intro ha (.inl hb)))
      (fun (.intro y (.intro ha hc)) => .intro y (.intro ha (.inr hc)))))
  right_distrib _ _ _ _ := wordNRel_ext (fun _ _ => .intro
    (fun (.intro y (.intro hab hc)) =>
      hab.elim (fun ha => .inl (.intro y (.intro ha hc))) (fun hb => .inr (.intro y (.intro hb hc))))
    (fun h => h.elim
      (fun (.intro y (.intro ha hc)) => .intro y (.intro (.inl ha) hc))
      (fun (.intro y (.intro hb hc)) => .intro y (.intro (.inr hb) hc))))
  zero_scMul _ _ := wordNRel_ext (fun _ _ => .intro (fun (.intro _ (.intro hf _)) => hf) False.elim)
  scMul_zero _ _ := wordNRel_ext (fun _ _ => .intro (fun (.intro _ (.intro _ hf)) => hf) False.elim)
  ext {s1 _} hle R x y :=
    R (wordNTake s1.1.length (properSig_le_len_fst hle) x) (wordNTake s1.2.length (properSig_le_len_snd hle) y) /\
      x.1.drop s1.1.length = y.1.drop s1.2.length
  ext_refl _ := wordNRel_ext (fun x y => by
    rw [wordNTake_refl_eq _ x, wordNTake_refl_eq _ y]
    rw [List.drop_eq_nil_of_le (Nat.le_of_eq x.2), List.drop_eq_nil_of_le (Nat.le_of_eq y.2)]
    exact .intro (fun h => h.1) (fun h => .intro h rfl))
  ext_trans {s1 s2 s3} h12 h23 _ := wordNRel_ext (fun x y => by
    have h12a := properSig_le_len_fst h12; have h12b := properSig_le_len_snd h12
    have h23a := properSig_le_len_fst h23; have h23b := properSig_le_len_snd h23
    refine .intro (fun (.intro (.intro hr hmid) htail) => by
      rw [wordNTake_take_eq h12a h23a, wordNTake_take_eq h12b h23b] at hr; rw [wordNTake_val, wordNTake_val] at hmid
      refine .intro hr ?_
      rw [<- list_take_drop_append_drop h12a x.1, <- list_take_drop_append_drop h12b y.1, hmid, htail])
      (fun (.intro hr hdrop) => by
        rw [<- wordNTake_take_eq h12a h23a x, <- wordNTake_take_eq h12b h23b y] at hr
        have hdrop' : (x.1.take s2.1.length).drop s1.1.length ++ x.1.drop s2.1.length =
            (y.1.take s2.2.length).drop s1.2.length ++ y.1.drop s2.2.length := by
          rw [list_take_drop_append_drop h12a x.1, list_take_drop_append_drop h12b y.1]; exact hdrop
        have hlen : ((x.1.take s2.1.length).drop s1.1.length).length =
            ((y.1.take s2.2.length).drop s1.2.length).length := by
          simp only [List.length_drop, List.length_take, x.2, y.2, Nat.min_eq_left h23a, Nat.min_eq_left h23b]
          exact properSig_le_sub_eq h12
        have htk := congrArg (List.take ((x.1.take s2.1.length).drop s1.1.length).length) hdrop'
        have hdp := congrArg (List.drop ((x.1.take s2.1.length).drop s1.1.length).length) hdrop'
        rw [list_take_append_self, hlen, list_take_append_self] at htk
        rw [list_drop_append_self, hlen, list_drop_append_self] at hdp
        exact .intro (.intro hr htk) hdp))
  ext_zero _ := wordNRel_ext (fun _ _ => .intro (fun h => h.1) False.elim)
  ext_add _ _ _ := wordNRel_ext (fun _ _ => .intro
    (fun (.intro hab hs) => hab.elim (fun ha => .inl (.intro ha hs)) (fun hb => .inr (.intro hb hs)))
    (fun h => h.elim (fun (.intro ha hs) => .intro (.inl ha) hs) (fun (.intro hb hs) => .intro (.inr hb) hs)))
  ext_scMul {s1 s1' s2 s2'} h1 h2 hsc hsc' _ _ := wordNRel_ext (fun x z => by
    have h1b := properSig_le_len_snd h1; have h2a := properSig_le_len_fst h2
    have hm0 : s1.2.length = s2.1.length := congrArg List.length hsc
    have hm0' : s1'.2.length = s2'.1.length := congrArg List.length hsc'
    refine .intro (fun (.intro (.intro y1 (.intro ha hb)) hdrop) => by
      let y : WordN Gamma s1'.2.length := .mk (y1.1 ++ x.1.drop s1.1.length)
        (by rw [List.length_append, y1.2, wordN_drop_sub_len h1 x]; exact Nat.add_sub_of_le h1b)
      have hyt := wordNTake_eq_of_append y1.2 h1b y rfl
      have hyd := list_drop_append_of_len y1.2 (v := x.1.drop s1.1.length)
      have hy2t := wordNTake_eq_of_append (y1.2.trans hm0) h2a (.mk y.1 (y.2.trans hm0')) rfl
      refine .intro y (.intro (.intro (by rw [hyt]; exact ha) hyd.symm) (.intro (by rw [hy2t]; exact hb) ?_))
      change y.1.drop s2.1.length = z.1.drop s2.2.length; rw [<- hm0, hyd]; exact hdrop)
      (fun (.intro y (.intro (.intro ha hxy) (.intro hb hyz))) => by
        dsimp only at hyz
        refine .intro (.intro (wordNTake s1.2.length h1b y) (.intro ha ?_)) (by rw [hxy, hm0, hyz])
        have hy2t : Subtype.mk (wordNTake s1.2.length h1b y).1 ((wordNTake s1.2.length h1b y).2.trans hm0) =
            wordNTake s2.1.length h2a (.mk y.1 (y.2.trans hm0')) := wordN_ext (by simp only [wordNTake_val, hm0])
        rw [hy2t]; exact hb))
  ext_one {w _} _ := wordNRel_ext (fun _ _ => .intro
    (fun (.intro ht hd) => wordN_ext (list_take_drop_split w.length (congrArg Subtype.val ht) hd))
    (fun hxy => by dsimp only at hxy; subst hxy; exact .intro rfl rfl))

/-- Conversion-equipped indexed semiring induced by `localVarWeightStruct Gamma` (`Section 7.1`). -/
def localVarSemiring (Gamma : Type) : ConvIndexedSemiring (StackSig Unit) :=
  (localVarWeightStruct Gamma).toConvIndexedSemiring

/-- `localVarSemiring Gamma` is locally bounded whenever `Gamma` is finite (`Section 7.1`). -/
theorem localVarSemiring_locallyBounded (Gamma : Type) [FinAlpha Gamma] :
    LocallyBounded (localVarSemiring Gamma).toIdempotentIndexedSemiring := by
  let rank : (u : Unit) -> (localVarSemiring Gamma).D (.proper [u] []) -> Nat := fun _ R =>
    letI := Classical.propDecidable
    (FinAlpha.univ : List Gamma).length - countPBool (fun g => decide (R (.mk [g] rfl) (.mk [] rfl))) FinAlpha.univ
  refine locallyBounded_of_rank (localVarSemiring Gamma).toIdempotentIndexedSemiring rank
    (fun u R1 R2 (.intro hle hne) => ?_)
  cases u
  have hsub : forall (x : WordN Gamma 1) (y : WordN Gamma 0), R1 x y -> R2 x y := fun x y hx => by
    have heq : (R1 x y \/ R2 x y) = R2 x y := congrFun (congrFun hle x) y; rw [<- heq]; exact .inl hx
  have hex : Exists fun x : WordN Gamma 1 => Exists fun y : WordN Gamma 0 => R2 x y /\ Not (R1 x y) := by
    rcases Classical.em (Exists fun x : WordN Gamma 1 =>
        Exists fun y : WordN Gamma 0 => R2 x y /\ Not (R1 x y)) with h | hno
    . exact h
    . exfalso; apply hne; refine wordNRel_ext (fun x y => .intro (hsub x y) (fun h2 => ?_))
      rcases Classical.em (R1 x y) with h1 | hn1
      . exact h1
      . exact False.elim (hno (.intro x (.intro y (.intro h2 hn1))))
  match hex with
  | .intro x0 (.intro y0 (.intro hr2 hnr1)) =>
    match list_len_one_exists x0.2 with
    | .intro g0 hg0 =>
      have hx0 : x0 = .mk [g0] rfl := wordN_ext hg0
      have hy0 : y0 = .mk [] rfl := wordN_ext (list_len_zero_eq_nil y0.2)
      rw [hx0, hy0] at hr2 hnr1; dsimp only [rank]; letI := Classical.propDecidable
      exact nat_sub_lt_of_lt_le (countPBool_lt_of_imp_strict _ _ FinAlpha.univ
        (fun _ _ hg1 => decide_eq_true (hsub _ _ (of_decide_eq_true hg1)))
        (.intro g0 (.intro (FinAlpha.mem_univ g0) (.intro (decide_eq_true hr2) (decide_eq_false hnr1)))))
        (countPBool_le_length _ _)

/-- An unweighted pushdown transition rule `p --(pop / push)--> p'`. -/
structure PDSRule (P Gamma : Type) where
  -- Source control state.
  src : P
  -- Top stack symbol popped.
  pop : Gamma
  -- Target control state.
  dst : P
  -- Stack word pushed.
  push : List Gamma

/-- An unweighted pushdown system over control states `P` and stack alphabet `Gamma`. -/
structure PDS (Gamma : Type) where
  -- Finite control state type.
  P : Type
  [finP : FinAlpha P]
  [decP : DecidableEq P]
  -- Finite list of transition rules.
  rules : List (PDSRule P Gamma)

attribute [instance] PDS.finP PDS.decP

/-- Inductive stack-signature transition relation of an unweighted PDS `P` (`Section 7.1`). -/
inductive PDSSigStep {Gamma : Type} [DecidableEq Gamma] (P : PDS Gamma) : P.P -> StackSig Gamma -> P.P -> Prop where
  | one (p : P.P) : PDSSigStep P p (.proper [] []) p
  | rule {r : PDSRule P.P Gamma} (hm : Membership.mem P.rules r) : PDSSigStep P r.src (.proper [r.pop] r.push) r.dst
  | trans {p p'' p' : P.P} {s1 s2 : StackSig Gamma} :
      PDSSigStep P p s1 p'' -> PDSSigStep P p'' s2 p' -> Not (sigMul s1 s2 = .top) -> PDSSigStep P p (sigMul s1 s2) p'

/-- Inductive configuration transition relation `<p, w> =>_P <p', w'>` (`Section 7.1`). -/
inductive PDSConfigStep {Gamma : Type} (P : PDS Gamma) : P.P -> List Gamma -> P.P -> List Gamma -> Prop where
  | refl (p : P.P) (w : List Gamma) : PDSConfigStep P p w p w
  | step {r : PDSRule P.P Gamma} (hm : Membership.mem P.rules r) (w' : List Gamma) :
      PDSConfigStep P r.src (r.pop :: w') r.dst (r.push ++ w')
  | trans {p p'' p' : P.P} {w w'' w' : List Gamma} :
      PDSConfigStep P p w p'' w'' -> PDSConfigStep P p'' w'' p' w' -> PDSConfigStep P p w p' w'

/-- Single-rule relation `{(g, u)}` in `localVarWeightStruct Gamma` (`Section 7.1`). -/
def localVarRuleWeight {Gamma : Type} (g : Gamma) (u : List Gamma) :
    (localVarSemiring Gamma).D (.proper [()] (List.replicate u.length ())) := fun x y => x.1 = [g] /\ y.1 = u

/-- Translation of an unweighted PDS `P` to a singleton-stack WPDS over `localVarSemiring Gamma`
(`Section 7.1`). -/
def pdsToLocalVarWPDS {Gamma : Type} (P : PDS Gamma) : IndexedWPDS (localVarSemiring Gamma).toIndexedSemiring where
  P := P.P
  rules := P.rules.map (fun r =>
    WPDSRule.mk r.src () r.dst (List.replicate r.push.length ()) (localVarRuleWeight r.pop r.push))

private theorem pdsToLocalVar_mem_iff {Gamma : Type} {P : PDS Gamma}
    {r' : WPDSRule P.P (localVarSemiring Gamma).toIndexedSemiring} :
    Membership.mem (pdsToLocalVarWPDS P).rules r' <-> Exists fun r : PDSRule P.P Gamma =>
      Membership.mem P.rules r /\
      r' = WPDSRule.mk r.src () r.dst (List.replicate r.push.length ()) (localVarRuleWeight r.pop r.push) :=
  .intro (fun h => match List.mem_map.mp h with | .intro r (.intro hr heq) => .intro r (.intro hr heq.symm))
    (fun (.intro r (.intro hr heq)) => List.mem_map.mpr (.intro r (.intro hr heq.symm)))

private theorem localVar_mul_left_eval {Gamma : Type} {u1 u1' u2 u2' d : List Unit} (hd : u1' = u2 ++ d)
    (a1 : (localVarSemiring Gamma).D (.proper u1 u1')) (a2 : (localVarSemiring Gamma).D (.proper u2 u2'))
    (x : WordN Gamma u1.length) (z : WordN Gamma (u2' ++ d).length) :
    (castD (localVarSemiring Gamma).D (sigMul_proper_left hd) ((localVarSemiring Gamma).mul a1 a2)) x z <->
      Exists fun y : WordN Gamma u1'.length => a1 x y /\
        a2 (wordNTake u2.length (by rw [hd, List.length_append]; exact Nat.le_add_right _ _) y)
           (wordNTake u2'.length (by rw [List.length_append]; exact Nat.le_add_right _ _) z) /\
        y.1.drop u2.length = z.1.drop u2'.length := by
  have hle : sigLe (.proper u2 u2') (.proper u1' (u2' ++ d)) := by rw [hd]; exact sigLe_proper_append u2 u2' d
  exact iff_of_eq (congrFun (congrFun (weightStruct_mul_left_cast (localVarWeightStruct Gamma) hd hle a1 a2) x) z)

private theorem localVar_mul_right_eval {Gamma : Type} {u1 u1' u2 u2' d : List Unit} (hd : u2 = u1' ++ d)
    (a1 : (localVarSemiring Gamma).D (.proper u1 u1')) (a2 : (localVarSemiring Gamma).D (.proper u2 u2'))
    (x : WordN Gamma (u1 ++ d).length) (z : WordN Gamma u2'.length) :
    (castD (localVarSemiring Gamma).D (sigMul_proper_right hd) ((localVarSemiring Gamma).mul a1 a2)) x z <->
      Exists fun y : WordN Gamma u2.length =>
        a1 (wordNTake u1.length (by rw [List.length_append]; exact Nat.le_add_right _ _) x)
           (wordNTake u1'.length (by rw [hd, List.length_append]; exact Nat.le_add_right _ _) y) /\
        x.1.drop u1.length = y.1.drop u1'.length /\ a2 y z := by
  have hle : sigLe (.proper u1 u1') (.proper (u1 ++ d) u2) := by rw [hd]; exact sigLe_proper_append u1 u1' d
  exact (iff_of_eq (congrFun (congrFun
      (weightStruct_mul_right_cast (localVarWeightStruct Gamma) hd hle a1 a2) x) z)).trans
    (.intro (fun (.intro y (.intro (.intro h1 hdp) h2)) => .intro y (.intro h1 (.intro hdp h2)))
            (fun (.intro y (.intro h1 (.intro hdp h2))) => .intro y (.intro (.intro h1 hdp) h2)))

private theorem lv_castD_rel {Gamma : Type} {u1 u2 v1 v2 : List Unit} (h1 : u1 = v1) (h2 : u2 = v2)
    (a : (localVarSemiring Gamma).D (.proper u1 u2)) (x : WordN Gamma v1.length) (y : WordN Gamma v2.length) :
    castD (localVarSemiring Gamma).D (by rw [h1, h2] : StackSig.proper u1 u2 = .proper v1 v2) a x y <->
      a (.mk x.1 (x.2.trans (congrArg List.length h1.symm))) (.mk y.1 (y.2.trans (congrArg List.length h2.symm))) := by
  subst h1; subst h2; exact Iff.rfl

private theorem pdsSigStep_forward_aux {Gamma : Type} [DecidableEq Gamma] (P : PDS Gamma)
    {p p' : P.P} {s : StackSig Gamma} (hs : PDSSigStep P p s p') :
    forall (w w' : List Gamma), s = .proper w w' ->
      Exists fun a : (localVarSemiring Gamma).D (.proper (repU w) (repU w')) =>
        WPDSStep (pdsToLocalVarWPDS P) p (.proper (repU w) (repU w')) a p' /\ a (mkW w) (mkW w') := by
  induction hs with
  | one q =>
    intro _ _ heq; injection heq with hw0 hw0'; subst hw0; subst hw0'
    exact .intro (localVarSemiring Gamma).one (.intro (@WPDSStep.one _ _ _ (pdsToLocalVarWPDS P) q) rfl)
  | rule hm =>
    rename_i r; intro _ _ heq; injection heq with hw0 hw0'; subst hw0; subst hw0'
    exact .intro (localVarRuleWeight r.pop r.push)
      (.intro (WPDSStep.rule (pdsToLocalVar_mem_iff.mpr (.intro r (.intro hm rfl)))) (.intro rfl rfl))
  | trans h1 h2 hne ih1 ih2 =>
    rename_i p1 pm p2 s1 s2; intro _ _ heq; have hcmp := (sigMul_ne_top_iff s1 s2).mp hne
    cases s1 with | top => cases hcmp | proper u1 u1' =>
    cases s2 with | top => cases hcmp | proper u2 u2' =>
    match hcmp with
    | .inl (.intro d hd) =>
      rw [sigMul_proper_left hd] at heq; injection heq with hw0 hw0'; subst hw0; subst hw0'
      have hdu : repU u1' = repU u2 ++ repU d := by rw [hd, repU_append]
      match ih1 u1 u1' rfl, ih2 u2 u2' rfl with
      | .intro a1 (.intro hs1 ha1), .intro a2 (.intro hs2 ha2) =>
        have hmul' : sigMul (.proper (repU u1) (repU u1')) (.proper (repU u2) (repU u2')) =
            .proper (repU u1) (repU (u2' ++ d)) := by rw [sigMul_proper_left hdu, repU_append]
        refine .intro _ (.intro (wpdsStep_castD hmul' (WPDSStep.trans hs1 hs2 (sigMul_proper_ne_top hmul'))) ?_)
        let z2 : WordN Gamma (repU u2' ++ repU d).length :=
          .mk (u2' ++ d) (by simp only [repU, List.length_append, List.length_replicate])
        rw [castD_repU_left (localVarSemiring Gamma).D hdu rfl hmul', lv_castD_rel rfl (repU_append u2' d)]
        refine (localVar_mul_left_eval hdu a1 a2 (mkW u1) z2).mpr (.intro (mkW u1') (.intro ha1 (.intro ?_ ?_)))
        . rw [wordNTake_eq_of_append (mkW u2).2 _ (mkW u1') hd, wordNTake_eq_of_append (mkW u2').2 _ z2 rfl]
          exact ha2
        . change List.drop (repU u2).length u1' = List.drop (repU u2').length (u2' ++ d)
          rw [hd, list_drop_append_of_len (List.length_replicate ..).symm,
            list_drop_append_of_len (List.length_replicate ..).symm]
    | .inr (.intro d hd) =>
      rw [sigMul_proper_right hd] at heq; injection heq with hw0 hw0'; subst hw0; subst hw0'
      have hdu : repU u2 = repU u1' ++ repU d := by rw [hd, repU_append]
      match ih1 u1 u1' rfl, ih2 u2 u2' rfl with
      | .intro a1 (.intro hs1 ha1), .intro a2 (.intro hs2 ha2) =>
        have hmul' : sigMul (.proper (repU u1) (repU u1')) (.proper (repU u2) (repU u2')) =
            .proper (repU (u1 ++ d)) (repU u2') := by rw [sigMul_proper_right hdu, repU_append]
        refine .intro _ (.intro (wpdsStep_castD hmul' (WPDSStep.trans hs1 hs2 (sigMul_proper_ne_top hmul'))) ?_)
        let z1 : WordN Gamma (repU u1 ++ repU d).length :=
          .mk (u1 ++ d) (by simp only [repU, List.length_append, List.length_replicate])
        rw [castD_repU_right (localVarSemiring Gamma).D hdu rfl hmul', lv_castD_rel (repU_append u1 d) rfl]
        refine (localVar_mul_right_eval hdu a1 a2 z1 (mkW u2')).mpr (.intro (mkW u2) (.intro ?_ (.intro ?_ ha2)))
        . rw [wordNTake_eq_of_append (mkW u1).2 _ z1 rfl, wordNTake_eq_of_append (mkW u1').2 _ (mkW u2) hd]
          exact ha1
        . change List.drop (repU u1).length (u1 ++ d) = List.drop (repU u1').length u2
          rw [hd, list_drop_append_of_len (List.length_replicate ..).symm,
            list_drop_append_of_len (List.length_replicate ..).symm]

private abbrev lvCast {Gamma : Type} {s : StackSig Unit} {u1 u2 : List Unit} (h : s = .proper u1 u2)
    (a : (localVarSemiring Gamma).D s) : WordN Gamma u1.length -> WordN Gamma u2.length -> Prop :=
  castD (localVarSemiring Gamma).D h a

private theorem pdsSigStep_backward_aux {Gamma : Type} [DecidableEq Gamma] (P : PDS Gamma)
    {p p' : P.P} {s : StackSig Unit} {a : (localVarSemiring Gamma).D s} (hs : WPDSStep (pdsToLocalVarWPDS P) p s a p') :
    forall (u1 u2 : List Unit) (heq : s = .proper u1 u2) (w1 : WordN Gamma u1.length) (w2 : WordN Gamma u2.length),
      lvCast heq a w1 w2 -> PDSSigStep P p (.proper w1.1 w2.1) p' :=
  @WPDSStep.rec _ _ _ (pdsToLocalVarWPDS P)
    (fun p s a p' _ => forall u1 u2 (heq : s = .proper u1 u2) (w1 : WordN Gamma u1.length) (w2 : WordN Gamma u2.length),
      lvCast heq a w1 w2 -> PDSSigStep P p (.proper w1.1 w2.1) p')
    (fun q _ _ heq w1 w2 _ => by
      injection heq with hu1 hu2; subst hu1; subst hu2
      rw [list_len_zero_eq_nil w1.2, list_len_zero_eq_nil w2.2]; exact .one q)
    (fun hm' _ _ heq w1 w2 ha => by
      match pdsToLocalVar_mem_iff.mp hm' with
      | .intro r (.intro hr hreq) =>
        subst hreq; injection heq with hu1 hu2; subst hu1; subst hu2
        have ha' : localVarRuleWeight r.pop r.push w1 w2 := ha; rw [ha'.1, ha'.2]; exact .rule hr)
    (fun {p1 pm p2 s1 s2 a1 a2} _ _ hne ih1 ih2 _ _ heq w1 w2 ha => by
      have hcmp := (sigMul_ne_top_iff s1 s2).mp hne
      cases s1 with | top => cases hcmp | proper v1 v1' =>
      cases s2 with | top => cases hcmp | proper v2 v2' =>
      match hcmp with
      | .inl (.intro d hd) =>
        have heq' := (sigMul_proper_left hd).symm.trans heq; injection heq' with hv1 hv2d; subst hv1; subst hv2d
        dsimp only [lvCast] at ha; rw [castD_irrel (localVarSemiring Gamma).D heq (sigMul_proper_left hd)] at ha
        match (localVar_mul_left_eval hd a1 a2 w1 w2).mp ha with
        | .intro y (.intro hy1 (.intro hy2 hdrop)) =>
          have hsig : sigMul (.proper w1.1 y.1) (.proper (y.1.take v2.length) (w2.1.take v2'.length)) =
              .proper w1.1 w2.1 := by
            have hs_eq : StackSig.proper w1.1 y.1 = .proper w1.1 (y.1.take v2.length ++ y.1.drop v2.length) :=
              congrArg (StackSig.proper w1.1) (List.take_append_drop _ _).symm
            rw [hs_eq, sigMul_proper_left rfl, hdrop, List.take_append_drop]
          rw [<- hsig]; exact .trans (ih1 v1 v1' rfl w1 y hy1) (ih2 v2 v2' rfl _ _ hy2) (sigMul_proper_ne_top hsig)
      | .inr (.intro d hd) =>
        have heq' := (sigMul_proper_right hd).symm.trans heq; injection heq' with hv1d hv2'; subst hv1d; subst hv2'
        dsimp only [lvCast] at ha; rw [castD_irrel (localVarSemiring Gamma).D heq (sigMul_proper_right hd)] at ha
        match (localVar_mul_right_eval hd a1 a2 w1 w2).mp ha with
        | .intro y (.intro hy1 (.intro hdrop hy2)) =>
          have hsig : sigMul (.proper (w1.1.take v1.length) (y.1.take v1'.length)) (.proper y.1 w2.1) =
              .proper w1.1 w2.1 := by
            have hs_eq : StackSig.proper y.1 w2.1 = .proper (y.1.take v1'.length ++ y.1.drop v1'.length) w2.1 :=
              congrArg (fun x => StackSig.proper x w2.1) (List.take_append_drop _ _).symm
            rw [hs_eq, sigMul_proper_right rfl, <- hdrop, List.take_append_drop]
          rw [<- hsig]; exact .trans (ih1 v1 v1' rfl _ _ hy1) (ih2 v2 v2' rfl y w2 hy2) (sigMul_proper_ne_top hsig))
    _ _ _ _ hs

/-- **Section 7.1 Equivalence (Signature Form):** An unweighted PDS `P` derives stack signature
`w / w'` between `p` and `p'` iff the singleton-stack WPDS `pdsToLocalVarWPDS P` derives
`m / m'` with some relation `a` containing `(w, w')` (`m = |w|, m' = |w'|`). -/
theorem sec_7_1_sig_equiv {Gamma : Type} [DecidableEq Gamma] (P : PDS Gamma) (p p' : P.P) (w w' : List Gamma) :
    PDSSigStep P p (.proper w w') p' <->
      Exists fun a : (localVarSemiring Gamma).D (.proper (List.replicate w.length ()) (List.replicate w'.length ())) =>
        WPDSStep (pdsToLocalVarWPDS P) p (.proper (List.replicate w.length ()) (List.replicate w'.length ())) a p' /\
        a (.mk w (List.length_replicate ..).symm) (.mk w' (List.length_replicate ..).symm) :=
  .intro (fun hs => pdsSigStep_forward_aux P hs w w' rfl)
    (fun (.intro _ (.intro hs ha)) => pdsSigStep_backward_aux P hs _ _ rfl (mkW w) (mkW w') ha)

private theorem pdsConfigStep_forward_sig {Gamma : Type} [DecidableEq Gamma] (P : PDS Gamma)
    {p p' : P.P} {w w' : List Gamma} (hc : PDSConfigStep P p w p' w') :
    Exists fun u1 : List Gamma => Exists fun u2 : List Gamma => Exists fun suf : List Gamma =>
      w = u1 ++ suf /\ w' = u2 ++ suf /\ PDSSigStep P p (.proper u1 u2) p' := by
  induction hc with
  | refl q u => exact .intro [] (.intro [] (.intro u (.intro rfl (.intro rfl (.one q)))))
  | step hm tail => rename_i r; exact .intro [r.pop] (.intro r.push (.intro tail (.intro rfl (.intro rfl (.rule hm)))))
  | trans _ _ ih1 ih2 =>
    match ih1, ih2 with
    | .intro u1 (.intro u1' (.intro s1 (.intro hw0 (.intro hwm1 hs1)))),
      .intro u2 (.intro u2' (.intro s2 (.intro hwm2 (.intro hwf hs2)))) =>
      match list_prefix_dichotomy (hwm1.symm.trans hwm2) with
      | .inl (.intro d (.intro hu2 hs1d)) =>
        have hm := sigMul_proper_right (w1 := u1) (w2' := u2') hu2
        refine .intro (u1 ++ d) (.intro u2' (.intro s2 (.intro (by rw [hw0, hs1d, List.append_assoc])
          (.intro hwf (by rw [<- hm]; exact .trans hs1 hs2 (sigMul_proper_ne_top hm))))))
      | .inr (.intro d (.intro hu1' hs2d)) =>
        have hm := sigMul_proper_left (w1 := u1) (w2' := u2') hu1'
        refine .intro u1 (.intro (u2' ++ d) (.intro s1 (.intro hw0
          (.intro (by rw [hwf, hs2d, List.append_assoc])
            (by rw [<- hm]; exact .trans hs1 hs2 (sigMul_proper_ne_top hm))))))

private theorem pdsSigStep_to_config {Gamma : Type} [DecidableEq Gamma] (P : PDS Gamma)
    {p p' : P.P} {s : StackSig Gamma} (hs : PDSSigStep P p s p') :
    forall (u1 u2 suf : List Gamma), s = .proper u1 u2 -> PDSConfigStep P p (u1 ++ suf) p' (u2 ++ suf) := by
  induction hs with
  | one q => intro _ _ suf heq; injection heq with h1 h2; subst h1; subst h2; exact .refl q suf
  | rule hm => intro _ _ suf heq; injection heq with h1 h2; subst h1; subst h2; exact .step hm suf
  | trans h1 h2 hne ih1 ih2 =>
    rename_i p1 pm p2 s1 s2; intro _ _ suf heq; have hcmp := (sigMul_ne_top_iff s1 s2).mp hne
    cases s1 with | top => cases hcmp | proper v1 v1' =>
    cases s2 with | top => cases hcmp | proper v2 v2' =>
    match hcmp with
    | .inl (.intro d hd) =>
      rw [sigMul_proper_left hd] at heq; injection heq with h1 h2; subst h1; subst h2
      have s1' := ih1 v1 v1' suf rfl; rw [hd, List.append_assoc] at s1'; rw [List.append_assoc]
      exact .trans s1' (ih2 v2 v2' (d ++ suf) rfl)
    | .inr (.intro d hd) =>
      rw [sigMul_proper_right hd] at heq; injection heq with h1 h2; subst h1; subst h2
      have s2' := ih2 v2 v2' suf rfl; rw [hd, List.append_assoc] at s2'; rw [List.append_assoc]
      exact .trans (ih1 v1 v1' (d ++ suf) rfl) s2'

/-- **Section 7.1 Configuration Equivalence:** `<p, w> =>_P <p', w'>` iff
`<p, #^|w|> --(a)--> <p', #^|w'|>` in `pdsToLocalVarWPDS P` for some relation `a` containing `(w, w')`. -/
theorem sec_7_1_config_equiv {Gamma : Type} [DecidableEq Gamma] (P : PDS Gamma) (p p' : P.P) (w w' : List Gamma) :
    PDSConfigStep P p w p' w' <->
      Exists fun a : (localVarSemiring Gamma).D (.proper (List.replicate w.length ()) (List.replicate w'.length ())) =>
        WPDSConfigStep (pdsToLocalVarWPDS P) p (List.replicate w.length ()) p' (List.replicate w'.length ()) a /\
        a (.mk w (List.length_replicate ..).symm) (.mk w' (List.length_replicate ..).symm) := by
  refine .intro (fun hc => ?_) (fun (.intro a (.intro hc ha)) => ?_)
  . match pdsConfigStep_forward_sig P hc with
    | .intro u1 (.intro u2 (.intro suf (.intro hw (.intro hw' hsig)))) =>
      match (sec_7_1_sig_equiv P p p' u1 u2).mp hsig with
      | .intro a' (.intro hstep ha') =>
        have hle : sigLe (.proper (repU u1) (repU u2)) (.proper (repU w) (repU w')) := by
          rw [hw, hw', <- repU_append, <- repU_append]; exact sigLe_proper_append _ _ (repU suf)
        refine .intro ((localVarSemiring Gamma).ext hle a') (.intro (prop_5_4_backward hstep hle) (.intro ?_ ?_))
        . rw [wordNTake_eq_of_append (mkW u1).2 (sigLe_proper_len_fst hle) _ hw,
            wordNTake_eq_of_append (mkW u2).2 (sigLe_proper_len_snd hle) _ hw']; exact ha'
        . simp only [repU, List.length_replicate]; rw [hw, hw', list_drop_append_self, list_drop_append_self]
  . match prop_5_4_forward hc with
    | .intro s (.intro hle (.intro a' (.intro hs heq))) =>
      cases s with | top => exact False.elim hle | proper k1 k2 =>
      rw [heq] at ha
      have hsig := pdsSigStep_backward_aux P hs k1 k2 rfl _ _ ha.1
      have hc' := pdsSigStep_to_config P hsig (w.take k1.length) (w'.take k2.length) (w.drop k1.length) rfl
      have htake : w'.take k2.length ++ w.drop k1.length = w' := by rw [ha.2, List.take_append_drop]
      rw [List.take_append_drop, htake] at hc'; exact hc'

/-! ## Section 2: Conditional Pushdown Systems (`Section 7.2`, `Definition 7.1`) -/

/-- A conditional pushdown transition rule `p --(pop | push, condDFA)--> p'` (**Definition 7.1**). -/
structure CondRule (P Gamma : Type) where
  -- Source control state.
  src : P
  -- Stack symbol popped from the top of stack.
  pop : Gamma
  -- Target control state.
  dst : P
  -- Word pushed onto the stack.
  push : List Gamma
  -- Deterministic finite automaton checking the stack tail below the popped symbol.
  condDFA : FinDFA Gamma

/-- Conditional pushdown system (**Definition 7.1**). -/
structure CondPDS (Gamma : Type) where
  -- Finite control state type.
  P : Type
  [finP : FinAlpha P]
  [decP : DecidableEq P]
  -- Finite list of conditional rules.
  rules : List (CondRule P Gamma)

attribute [instance] CondPDS.finP CondPDS.decP

/-- Operational transition relation of a conditional pushdown system (`Section 7.2`). -/
inductive CondPDSStep {Gamma : Type} (P : CondPDS Gamma) : P.P -> List Gamma -> P.P -> List Gamma -> Prop where
  | refl (p : P.P) (w : List Gamma) : CondPDSStep P p w p w
  | step {r : CondRule P.P Gamma} (hm : Membership.mem P.rules r) (w' : List Gamma) :
      r.condDFA.Accepts w' -> CondPDSStep P r.src (r.pop :: w') r.dst (r.push ++ w')
  | trans {p p'' p' : P.P} {w w'' w' : List Gamma} :
      CondPDSStep P p w p'' w'' -> CondPDSStep P p'' w'' p' w' -> CondPDSStep P p w p' w'

private theorem condExt_trans {Gamma : Type} {s1 s2 s3 : ProperSig Gamma}
    (h12 : ProperSig.le s1 s2) (h23 : ProperSig.le s2 s3) (w : List Gamma) :
    s2.1.drop s1.1.length ++ (s3.1.drop s2.1.length ++ w) = s3.1.drop s1.1.length ++ w := by
  cases h12 with | intro r1 hr1 => cases h23 with | intro r2 hr2 =>
  have h1 : s2.1.drop s1.1.length = r1 := by rw [hr1.1, list_drop_append_self]
  have h2 : s3.1.drop s2.1.length = r2 := by rw [hr2.1, list_drop_append_self]
  have h3 : s3.1.drop s1.1.length = r1 ++ r2 := by rw [hr2.1, hr1.1, List.append_assoc, list_drop_append_self]
  rw [h1, h2, h3, List.append_assoc]

private theorem condExt_scMul {Gamma : Type} {s1 s1' s2 s2' : ProperSig Gamma}
    (h1 : ProperSig.le s1 s1') (_ : ProperSig.le s2 s2') (hsc : s1.2 = s2.1) (hsc' : s1'.2 = s2'.1) :
    s2'.1.drop s2.1.length = s1'.1.drop s1.1.length := by
  have hmid : s1'.2.drop s1.2.length = s2'.1.drop s2.1.length := by rw [hsc, hsc']
  exact ((properSig_le_drop_eq h1).trans hmid).symm

/-- Unrestricted left-quotient weight structure over `2^{Gamma^*}` (`Section 7.2`). -/
def condFullWeightStruct (Gamma : Type) : WeightStructure Gamma where
  D _ := List Gamma -> Prop
  add a b w := a w \/ b w
  zero _ _ := False
  scMul _ a b w := a w /\ b w
  one _ _ := True
  add_assoc _ _ _ := funext (fun _ => propext or_assoc)
  zero_add _ := funext (fun _ => false_or _)
  add_zero _ := funext (fun _ => or_false _)
  add_comm _ _ := funext (fun _ => propext or_comm)
  add_idem _ := funext (fun _ => or_self _)
  scMul_assoc _ _ _ _ _ := funext (fun _ => propext and_assoc)
  one_scMul _ := funext (fun _ => true_and _)
  scMul_one _ := funext (fun _ => and_true _)
  left_distrib _ _ _ _ := funext (fun _ => propext and_or_left)
  right_distrib _ _ _ _ := funext (fun _ => propext (.intro
    (fun (.intro hab hc) => hab.elim (fun ha => .inl (.intro ha hc)) (fun hb => .inr (.intro hb hc)))
    (fun h => h.elim (fun (.intro ha hc) => .intro (.inl ha) hc) (fun (.intro hb hc) => .intro (.inr hb) hc))))
  zero_scMul _ _ := funext (fun _ => false_and _)
  scMul_zero _ _ := funext (fun _ => and_false _)
  ext {s1 s2} _ a w := a (s2.1.drop s1.1.length ++ w)
  ext_refl _ := funext (fun _ => by rw [List.drop_eq_nil_of_le (Nat.le_refl _)]; rfl)
  ext_trans h12 h23 a := funext (fun w => congrArg a (condExt_trans h12 h23 w))
  ext_zero _ := rfl
  ext_add _ _ _ := rfl
  ext_scMul h1 h2 hsc hsc' _ _ := funext (fun _ => by dsimp only; rw [condExt_scMul h1 h2 hsc hsc'])
  ext_one _ := rfl

/-- Inductive closure `D` of rule condition languages under `empty`, `univ`, `union`,
`inter`, and left quotient (`Section 7.2`). -/
inductive CondClosed {Gamma : Type} (ds : List (FinDFA Gamma)) : (List Gamma -> Prop) -> Prop where
  | empty : CondClosed ds (fun _ => False)
  | univ : CondClosed ds (fun _ => True)
  | mem {d : FinDFA Gamma} : Membership.mem ds d -> CondClosed ds d.Accepts
  | union {L1 L2 : List Gamma -> Prop} : CondClosed ds L1 -> CondClosed ds L2 -> CondClosed ds (fun w => L1 w \/ L2 w)
  | inter {L1 L2 : List Gamma -> Prop} : CondClosed ds L1 -> CondClosed ds L2 -> CondClosed ds (fun w => L1 w /\ L2 w)
  | leftQuot (u : List Gamma) {L : List Gamma -> Prop} : CondClosed ds L -> CondClosed ds (fun w => L (u ++ w))

/-- Subtype of languages in the inductive quotient closure `CondClosed ds`. -/
abbrev CondClosureLang {Gamma : Type} (ds : List (FinDFA Gamma)) : Type := { L : List Gamma -> Prop // CondClosed ds L }

private theorem condClosureLang_ext {Gamma : Type} {ds : List (FinDFA Gamma)}
    {x y : CondClosureLang ds} (h : forall w, x.1 w <-> y.1 w) : x = y :=
  Subtype.ext (funext (fun w => propext (h w)))

/-- Left-quotient weight structure restricted to the finite quotient closure `CondClosureLang ds`
(`Section 7.2`). -/
def condClosureWeightStruct {Gamma : Type} (ds : List (FinDFA Gamma)) : WeightStructure Gamma where
  D _ := CondClosureLang ds
  add a b := .mk (fun w => a.1 w \/ b.1 w) (.union a.2 b.2)
  zero _ := .mk (fun _ => False) .empty
  scMul _ a b := .mk (fun w => a.1 w /\ b.1 w) (.inter a.2 b.2)
  one _ := .mk (fun _ => True) .univ
  add_assoc _ _ _ := condClosureLang_ext (fun _ => or_assoc)
  zero_add _ := condClosureLang_ext (fun _ => iff_of_eq (false_or _))
  add_zero _ := condClosureLang_ext (fun _ => iff_of_eq (or_false _))
  add_comm _ _ := condClosureLang_ext (fun _ => or_comm)
  add_idem _ := condClosureLang_ext (fun _ => iff_of_eq (or_self _))
  scMul_assoc _ _ _ _ _ := condClosureLang_ext (fun _ => and_assoc)
  one_scMul _ := condClosureLang_ext (fun _ => iff_of_eq (true_and _))
  scMul_one _ := condClosureLang_ext (fun _ => iff_of_eq (and_true _))
  left_distrib _ _ _ _ := condClosureLang_ext (fun _ => and_or_left)
  right_distrib _ _ _ _ := condClosureLang_ext (fun _ => .intro
    (fun (.intro hab hc) => hab.elim (fun ha => .inl (.intro ha hc)) (fun hb => .inr (.intro hb hc)))
    (fun h => h.elim (fun (.intro ha hc) => .intro (.inl ha) hc) (fun (.intro hb hc) => .intro (.inr hb) hc)))
  zero_scMul _ _ := condClosureLang_ext (fun _ => iff_of_eq (false_and _))
  scMul_zero _ _ := condClosureLang_ext (fun _ => iff_of_eq (and_false _))
  ext {s1 s2} _ a := .mk (fun w => a.1 (s2.1.drop s1.1.length ++ w)) (.leftQuot _ a.2)
  ext_refl _ := condClosureLang_ext (fun _ => by rw [List.drop_eq_nil_of_le (Nat.le_refl _)]; exact Iff.rfl)
  ext_trans h12 h23 a := condClosureLang_ext (fun w => iff_of_eq (congrArg a.1 (condExt_trans h12 h23 w)))
  ext_zero _ := condClosureLang_ext (fun _ => Iff.rfl)
  ext_add _ _ _ := condClosureLang_ext (fun _ => Iff.rfl)
  ext_scMul h1 h2 hsc hsc' _ _ := condClosureLang_ext (fun _ => by dsimp only; rw [condExt_scMul h1 h2 hsc hsc'])
  ext_one _ := condClosureLang_ext (fun _ => Iff.rfl)

/-- Conversion-equipped indexed semiring induced by `condClosureWeightStruct ds` (`Section 7.2`). -/
def condClosureSemiring {Gamma : Type} [DecidableEq Gamma] (ds : List (FinDFA Gamma)) :
    ConvIndexedSemiring (StackSig Gamma) := (condClosureWeightStruct ds).toConvIndexedSemiring

/-- Residual state-atom `(dfaIdx, stateIdx)` naming DFA `ds[dfaIdx]` and a state position in its
finite state list (`Section 7.2`). -/
structure CondAtom {Gamma : Type} (ds : List (FinDFA Gamma)) where
  -- Index of the DFA within `ds`.
  dfaIdx : Fin ds.length
  -- Position of the state within `(FinAlpha.univ : List (listGet ds dfaIdx).Q)`.
  stateIdx : Nat
  -- Proof that `stateIdx` is in bounds for that state list.
  stateLt : stateIdx < (FinAlpha.univ : List (listGet ds dfaIdx).Q).length

private theorem condAtom_eq_of_fields {Gamma : Type} {ds : List (FinDFA Gamma)}
    {a b : CondAtom ds} (h1 : a.dfaIdx = b.dfaIdx) (h2 : a.stateIdx = b.stateIdx) : a = b := by
  cases a; cases b; dsimp only at h1 h2; subst h1; subst h2; rfl

instance {Gamma : Type} (ds : List (FinDFA Gamma)) : DecidableEq (CondAtom ds) := fun a b =>
  if h1 : a.dfaIdx = b.dfaIdx then
    if h2 : a.stateIdx = b.stateIdx then isTrue (condAtom_eq_of_fields h1 h2)
    else isFalse (fun heq => h2 (congrArg CondAtom.stateIdx heq))
  else isFalse (fun heq => h1 (congrArg CondAtom.dfaIdx heq))

private def condAtomUniv {Gamma : Type} (ds : List (FinDFA Gamma)) : List (CondAtom ds) :=
  listFlatMap (FinAlpha.univ : List (Fin ds.length)) (fun i =>
    (FinAlpha.univ : List (Fin (FinAlpha.univ : List (listGet ds i).Q).length)).map (fun j => .mk i j.1 j.2))

/-- `FinAlpha` instance for `CondAtom ds`. -/
instance {Gamma : Type} (ds : List (FinDFA Gamma)) : FinAlpha (CondAtom ds) where
  univ := condAtomUniv ds
  mem_univ a := (mem_listFlatMap _).mpr (.intro a.dfaIdx (.intro (FinAlpha.mem_univ a.dfaIdx)
    (List.mem_map.mpr (.intro (.mk a.stateIdx a.stateLt)
      (.intro (FinAlpha.mem_univ _) (condAtom_eq_of_fields rfl rfl))))))
  nodup_univ := nodup_listFlatMap _
    (fun _ => List.Pairwise.map _
      (fun _ _ hne heq => hne (Fin.ext (congrArg CondAtom.stateIdx heq))) FinAlpha.nodup_univ)
    (fun _ _ _ hne ha1 ha2 => by
      match List.mem_map.mp ha1, List.mem_map.mp ha2 with
      | .intro _ (.intro _ h1), .intro _ (.intro _ h2) =>
        exact hne ((congrArg CondAtom.dfaIdx h1).trans (congrArg CondAtom.dfaIdx h2).symm))
    FinAlpha.univ FinAlpha.nodup_univ

private def listIdx {alpha : Type} [DecidableEq alpha] :
    (xs : List alpha) -> (x : alpha) -> Membership.mem xs x -> Fin xs.length
  | y :: ys, x, h =>
    if heq : y = x then .mk 0 (Nat.zero_lt_succ ys.length)
    else let idx := listIdx ys x (by rcases List.mem_cons.mp h with rfl | ht; exact False.elim (heq rfl); exact ht)
      .mk (idx.1 + 1) (Nat.succ_lt_succ idx.2)

private theorem listGet_listIdx {alpha : Type} [DecidableEq alpha] :
    forall (xs : List alpha) (x : alpha) (hx : Membership.mem xs x), listGet xs (listIdx xs x hx) = x
  | y :: ys, x, hx => by
    dsimp only [listIdx]; by_cases heq : y = x
    . rw [dite_eq_left_of_eq_true (eq_true heq)]; exact heq
    . rw [dite_eq_right_of_eq_false (eq_false heq)]; exact listGet_listIdx ys x _

/-- Evaluates whether `w` is accepted from atom `a`. -/
def CondAtom.eval {Gamma : Type} {ds : List (FinDFA Gamma)} (a : CondAtom ds) (w : List Gamma) : Bool :=
  let d := listGet ds a.dfaIdx
  d.accept (d.run (listGet (FinAlpha.univ : List d.Q) (.mk a.stateIdx a.stateLt)) w)

/-- Shifts atom `a` forward along word prefix `u`. -/
def CondAtom.shift {Gamma : Type} {ds : List (FinDFA Gamma)} (u : List Gamma) (a : CondAtom ds) : CondAtom ds :=
  let d := listGet ds a.dfaIdx
  let idx := listIdx (FinAlpha.univ : List d.Q)
    (d.run (listGet (FinAlpha.univ : List d.Q) (.mk a.stateIdx a.stateLt)) u) (FinAlpha.mem_univ _)
  .mk a.dfaIdx idx.1 idx.2

/-- Evaluating at `u ++ w` equals evaluating the `u`-shifted atom at `w`. -/
theorem CondAtom.eval_append {Gamma : Type} {ds : List (FinDFA Gamma)} (a : CondAtom ds) (u w : List Gamma) :
    a.eval (u ++ w) = (a.shift u).eval w := by
  dsimp only [CondAtom.eval, CondAtom.shift]; rw [FinDFA.run_append, listGet_listIdx]

private theorem boolVec_ext {n : Nat} : forall {v1 v2 : BoolVec n}, (forall i : Fin n, v1.get i = v2.get i) -> v1 = v2
  | .nil, .nil, _ => rfl
  | .cons b1 u1, .cons b2 u2, h => by
    have hb : b1 = b2 := h (.mk 0 (Nat.zero_lt_succ _))
    have hu := boolVec_ext (fun j => h j.succ); rw [hb, hu]

/-- Residual truth vector summarizing all `CondAtom ds` states on word `w`. -/
def tagVec {Gamma : Type} (ds : List (FinDFA Gamma)) (w : List Gamma) :
    BoolVec (FinAlpha.univ : List (CondAtom ds)).length :=
  BoolVec.ofFn (fun j => (listGet (FinAlpha.univ : List (CondAtom ds)) j).eval w)

/-- Transitions a residual truth vector across prefix `u`. -/
def shiftTagVec {Gamma : Type} (ds : List (FinDFA Gamma)) (u : List Gamma)
    (v : BoolVec (FinAlpha.univ : List (CondAtom ds)).length) :
    BoolVec (FinAlpha.univ : List (CondAtom ds)).length :=
  BoolVec.ofFn (fun j =>
    v.get (listIdx _ ((listGet (FinAlpha.univ : List (CondAtom ds)) j).shift u) (FinAlpha.mem_univ _)))

/-- `tagVec ds (u ++ w)` depends only on `u` and `tagVec ds w`. -/
theorem tagVec_append {Gamma : Type} (ds : List (FinDFA Gamma)) (u w : List Gamma) :
    tagVec ds (u ++ w) = shiftTagVec ds u (tagVec ds w) := by
  refine boolVec_ext (fun j => ?_)
  simp only [tagVec, shiftTagVec, BoolVec.get_ofFn]; rw [listGet_listIdx]; exact CondAtom.eval_append _ u w

private theorem condAtom_of_mem_ds {Gamma : Type} {ds : List (FinDFA Gamma)} {d : FinDFA Gamma}
    (hm : Membership.mem ds d) :
    Exists fun a : CondAtom ds => forall w : List Gamma, d.Accepts w <-> a.eval w = true := by
  match listGet_of_mem ds d hm with
  | .intro i hi =>
    subst hi; let idx := listIdx (FinAlpha.univ : List (listGet ds i).Q) (listGet ds i).start (FinAlpha.mem_univ _)
    refine .intro (.mk i idx.1 idx.2) (fun w => ?_); dsimp only [CondAtom.eval]; rw [listGet_listIdx]; exact Iff.rfl

private theorem condClosed_invariant {Gamma : Type} {ds : List (FinDFA Gamma)} {L : List Gamma -> Prop}
    (hc : CondClosed ds L) :
    Exists fun ev : BoolVec (FinAlpha.univ : List (CondAtom ds)).length -> Bool =>
      forall w, L w <-> ev (tagVec ds w) = true := by
  induction hc with
  | empty => exact .intro (fun _ => false) (fun _ => .intro False.elim (fun h => by cases h))
  | univ => exact .intro (fun _ => true) (fun _ => .intro (fun _ => rfl) (fun _ => trivial))
  | mem hm =>
    match condAtom_of_mem_ds hm with
    | .intro a ha =>
      refine .intro (fun v => v.get (listIdx FinAlpha.univ a (FinAlpha.mem_univ a))) (fun w => ?_)
      dsimp only; rw [ha w, tagVec, BoolVec.get_ofFn, listGet_listIdx]
  | union _ _ ih1 ih2 =>
    match ih1, ih2 with
    | .intro ev1 h1, .intro ev2 h2 =>
      exact .intro (fun v => ev1 v || ev2 v) (fun w => by rw [Bool.or_eq_true]; exact or_congr (h1 w) (h2 w))
  | inter _ _ ih1 ih2 =>
    match ih1, ih2 with
    | .intro ev1 h1, .intro ev2 h2 =>
      exact .intro (fun v => ev1 v && ev2 v) (fun w => by rw [Bool.and_eq_true]; exact and_congr (h1 w) (h2 w))
  | leftQuot u _ ih =>
    match ih with
    | .intro ev h =>
      exact .intro (fun v => ev (shiftTagVec ds u v)) (fun w => by dsimp only; rw [<- tagVec_append]; exact h (u ++ w))

private theorem condTagBit_iff {Gamma : Type} {ds : List (FinDFA Gamma)} {L : List Gamma -> Prop}
    {ev : BoolVec (FinAlpha.univ : List (CondAtom ds)).length -> Bool}
    (hev : forall w, L w <-> ev (tagVec ds w) = true) (w : List Gamma) :
    (letI := Classical.propDecidable; decide (Exists fun w' => tagVec ds w' = tagVec ds w /\ L w')) = true <-> L w := by
  letI := Classical.propDecidable; rw [decide_eq_true_iff]
  exact .intro (fun (.intro _ (.intro ht hw')) => by rw [hev, <- ht, <- hev]; exact hw')
    (fun h => .intro w (.intro rfl h))

/-- **Finiteness of Quotient Closure (`Section 7.2`):** `CondClosureLang ds` injects into a finite
boolean vector `BoolVec K` (specifically of length `2^|CondAtom ds|`). -/
theorem condClosure_finite {Gamma : Type} (ds : List (FinDFA Gamma)) :
    Exists fun K : Nat => Exists fun enc : CondClosureLang ds -> BoolVec K =>
      forall x y : CondClosureLang ds, enc x = enc y -> x = y := by
  let vecs : List (BoolVec (FinAlpha.univ : List (CondAtom ds)).length) := FinAlpha.univ
  letI := Classical.propDecidable
  let enc : CondClosureLang ds -> BoolVec vecs.length := fun L =>
    BoolVec.ofFn (fun j => decide (Exists fun w : List Gamma => tagVec ds w = listGet vecs j /\ L.1 w))
  refine .intro vecs.length (.intro enc (fun x y heq => ?_))
  match condClosed_invariant x.2, condClosed_invariant y.2 with
  | .intro _ hx, .intro _ hy =>
    refine condClosureLang_ext (fun w => ?_)
    let j := listIdx vecs (tagVec ds w) (FinAlpha.mem_univ (tagVec ds w))
    have hget : (enc x).get j = (enc y).get j := congrArg (fun v => v.get j) heq
    simp only [enc, BoolVec.get_ofFn] at hget; rw [listGet_listIdx] at hget
    rw [<- condTagBit_iff hx w, <- condTagBit_iff hy w, hget]

/-- `condClosureSemiring ds` is locally bounded for any finite list of condition DFAs `ds`
(`Section 7.2`). -/
theorem condClosureSemiring_locallyBounded {Gamma : Type} [DecidableEq Gamma] (ds : List (FinDFA Gamma)) :
    LocallyBounded (condClosureSemiring ds).toIdempotentIndexedSemiring := by
  let vecs : List (BoolVec (FinAlpha.univ : List (CondAtom ds)).length) := FinAlpha.univ
  let rank : (g : Gamma) -> (condClosureSemiring ds).D (.proper [g] []) -> Nat := fun _ L =>
    letI := Classical.propDecidable
    vecs.length - countPBool (fun v => decide (Exists fun w : List Gamma => tagVec ds w = v /\ L.1 w)) vecs
  refine locallyBounded_of_rank (condClosureSemiring ds).toIdempotentIndexedSemiring rank
    (fun _ L1 L2 (.intro hle hne) => ?_)
  match condClosed_invariant L1.2, condClosed_invariant L2.2 with
  | .intro _ h1, .intro _ _ =>
    have hsub : forall w : List Gamma, L1.1 w -> L2.1 w := fun w hw => by
      have hm : (L1.1 w \/ L2.1 w) = L2.1 w := congrFun (congrArg Subtype.val hle) w; rw [<- hm]; exact .inl hw
    have hex : Exists fun w0 : List Gamma => L2.1 w0 /\ Not (L1.1 w0) := by
      rcases Classical.em (Exists fun w0 : List Gamma => L2.1 w0 /\ Not (L1.1 w0)) with h | hno
      . exact h
      . exfalso; apply hne; refine condClosureLang_ext (fun w => .intro (hsub w) (fun hl2 => ?_))
        rcases Classical.em (L1.1 w) with hl1 | hnl1
        . exact hl1
        . exact False.elim (hno (.intro w (.intro hl2 hnl1)))
    match hex with
    | .intro w0 (.intro hw02 hw0n1) =>
      dsimp only [rank]; letI := Classical.propDecidable
      refine nat_sub_lt_of_lt_le (countPBool_lt_of_imp_strict _ _ vecs (fun v _ hv1 => ?_) ?_)
        (countPBool_le_length _ _)
      . match of_decide_eq_true hv1 with
        | .intro w (.intro htv hw1) => exact decide_eq_true (.intro w (.intro htv (hsub w hw1)))
      . refine .intro (tagVec ds w0) (.intro (FinAlpha.mem_univ _)
          (.intro (decide_eq_true (.intro w0 (.intro rfl hw02))) (decide_eq_false (fun hbad => ?_))))
        match hbad with
        | .intro w (.intro htv hw1) => exact hw0n1 ((h1 w0).mpr (by rw [<- htv]; exact (h1 w).mp hw1))

private def condRulesToWPDS {Gamma : Type} [DecidableEq Gamma] {P : Type} (ds : List (FinDFA Gamma)) :
    (rs : List (CondRule P Gamma)) -> (forall r, Membership.mem rs r -> Membership.mem ds r.condDFA) ->
    List (WPDSRule P (condClosureSemiring ds).toIndexedSemiring)
  | [], _ => []
  | r :: rs, hsub =>
    WPDSRule.mk r.src r.pop r.dst r.push (Subtype.mk r.condDFA.Accepts (.mem (hsub r (List.mem_cons_self ..)))) ::
      condRulesToWPDS ds rs (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

/-- Weighted pushdown system over `condClosureSemiring` simulating conditional PDS `P`
(`Section 7.2`). -/
def condPDSToWPDS {Gamma : Type} [DecidableEq Gamma] (P : CondPDS Gamma) :
    IndexedWPDS (condClosureSemiring (P.rules.map CondRule.condDFA)).toIndexedSemiring where
  P := P.P
  rules := condRulesToWPDS (P.rules.map CondRule.condDFA) P.rules
    (fun r hr => List.mem_map.mpr (.intro r (.intro hr rfl)))

private theorem mem_condRulesToWPDS_iff {Gamma : Type} [DecidableEq Gamma] {P : Type} (ds : List (FinDFA Gamma)) :
    forall (rs : List (CondRule P Gamma)) (hsub : forall r, Membership.mem rs r -> Membership.mem ds r.condDFA)
      (rw : WPDSRule P (condClosureSemiring ds).toIndexedSemiring),
      Membership.mem (condRulesToWPDS ds rs hsub) rw <->
        Exists fun r : CondRule P Gamma => Exists fun hr : Membership.mem rs r =>
          rw = WPDSRule.mk r.src r.pop r.dst r.push (Subtype.mk r.condDFA.Accepts (.mem (hsub r hr)))
  | [], _, _ => .intro (fun h => nomatch h) (fun (.intro _ (.intro hm _)) => nomatch hm)
  | r :: rs, hsub, rw => .intro (fun h => by
      rcases List.mem_cons.mp h with rfl | ht
      . exact .intro r (.intro (List.mem_cons_self ..) rfl)
      . match (mem_condRulesToWPDS_iff ds rs _ rw).mp ht with
        | .intro r' (.intro hr' heq) => exact .intro r' (.intro (List.mem_cons_of_mem _ hr') heq))
      (fun (.intro r' (.intro hr' heq)) => by
        rcases List.mem_cons.mp hr' with rfl | ht
        . rw [heq]; exact List.mem_cons_self ..
        . exact List.mem_cons_of_mem _ ((mem_condRulesToWPDS_iff ds rs _ rw).mpr (.intro r' (.intro ht heq))))

private theorem cond_mul_left_eval {Gamma : Type} [DecidableEq Gamma] (ds : List (FinDFA Gamma))
    {u1 u1' u2 u2' d : List Gamma} (hd : u1' = u2 ++ d)
    (a1 : (condClosureSemiring ds).D (.proper u1 u1')) (a2 : (condClosureSemiring ds).D (.proper u2 u2'))
    (w : List Gamma) :
    (castD (condClosureSemiring ds).D (sigMul_proper_left hd) ((condClosureSemiring ds).mul a1 a2)).1 w <->
      a1.1 w /\ a2.1 (d ++ w) := by
  have hle : sigLe (.proper u2 u2') (.proper u1' (u2' ++ d)) := by rw [hd]; exact sigLe_proper_append u2 u2' d
  refine (iff_of_eq (congrFun (congrArg Subtype.val
    (weightStruct_mul_left_cast (condClosureWeightStruct ds) hd hle a1 a2)) w)).trans ?_
  dsimp only [condClosureWeightStruct, WeightStructure.toExt]; rw [hd, list_drop_append_self]

private theorem cond_mul_right_eval {Gamma : Type} [DecidableEq Gamma] (ds : List (FinDFA Gamma))
    {u1 u1' u2 u2' d : List Gamma} (hd : u2 = u1' ++ d)
    (a1 : (condClosureSemiring ds).D (.proper u1 u1')) (a2 : (condClosureSemiring ds).D (.proper u2 u2'))
    (w : List Gamma) :
    (castD (condClosureSemiring ds).D (sigMul_proper_right hd) ((condClosureSemiring ds).mul a1 a2)).1 w <->
      a1.1 (d ++ w) /\ a2.1 w := by
  have hle : sigLe (.proper u1 u1') (.proper (u1 ++ d) u2) := by rw [hd]; exact sigLe_proper_append u1 u1' d
  refine (iff_of_eq (congrFun (congrArg Subtype.val
    (weightStruct_mul_right_cast (condClosureWeightStruct ds) hd hle a1 a2)) w)).trans ?_
  dsimp only [condClosureWeightStruct, WeightStructure.toExt]; rw [list_drop_append_self]

/-- **Section 7.2 Forward Simulation:** Every conditional PDS computation `<p1, w1> =>_P <p2, w2>`
lifts to a `WPDSStep` of `condPDSToWPDS P` at some `w1'/w2' <= w1/w2` whose weight contains the
shared tail `w`. -/
theorem sec_7_2_forward {Gamma : Type} [DecidableEq Gamma] (P : CondPDS Gamma)
    {p1 p2 : P.P} {w1 w2 : List Gamma} (hc : CondPDSStep P p1 w1 p2 w2) :
    Exists fun w : List Gamma => Exists fun w1' : List Gamma => Exists fun w2' : List Gamma =>
      Exists fun a : (condClosureSemiring (P.rules.map CondRule.condDFA)).D (.proper w1' w2') =>
        WPDSStep (condPDSToWPDS P) p1 (.proper w1' w2') a p2 /\ a.1 w /\ w1 = w1' ++ w /\ w2 = w2' ++ w := by
  induction hc with
  | refl p w =>
    exact .intro w (.intro [] (.intro [] (.intro (condClosureSemiring _).one
      (.intro (@WPDSStep.one _ _ _ (condPDSToWPDS P) p) (.intro trivial (.intro rfl rfl))))))
  | step hm w' hacc =>
    rename_i r
    have hmem : Membership.mem (condPDSToWPDS P).rules (WPDSRule.mk r.src r.pop r.dst r.push
        (Subtype.mk r.condDFA.Accepts (.mem (List.mem_map.mpr (.intro r (.intro hm rfl)))))) :=
      (mem_condRulesToWPDS_iff _ P.rules _ _).mpr (.intro r (.intro hm rfl))
    exact .intro w' (.intro [r.pop] (.intro r.push (.intro _ (.intro (.rule hmem) (.intro hacc (.intro rfl rfl))))))
  | trans _ _ ih1 ih2 =>
    match ih1, ih2 with
    | .intro u (.intro u1' (.intro u2' (.intro a1 (.intro hs1 (.intro ha1 (.intro hw1 hwmid1)))))),
      .intro v (.intro v1' (.intro v2' (.intro a2 (.intro hs2 (.intro ha2 (.intro hwmid2 hw2)))))) =>
      match list_prefix_dichotomy (hwmid1.symm.trans hwmid2) with
      | .inl (.intro d (.intro hv1' hud)) =>
        have hmul := sigMul_proper_right (w1 := u1') (w2' := v2') hv1'
        refine .intro v (.intro (u1' ++ d) (.intro v2' (.intro _
          (.intro (wpdsStep_castD hmul (WPDSStep.trans hs1 hs2 (sigMul_proper_ne_top hmul)))
          (.intro ((cond_mul_right_eval _ hv1' a1 a2 v).mpr (.intro (by rw [<- hud]; exact ha1) ha2))
            (.intro (by rw [hw1, hud, List.append_assoc]) hw2))))))
      | .inr (.intro d (.intro hu2' hvd)) =>
        have hmul := sigMul_proper_left (w1 := u1') (w2' := v2') hu2'
        refine .intro u (.intro u1' (.intro (v2' ++ d) (.intro _
          (.intro (wpdsStep_castD hmul (WPDSStep.trans hs1 hs2 (sigMul_proper_ne_top hmul)))
          (.intro ((cond_mul_left_eval _ hu2' a1 a2 u).mpr (.intro ha1 (by rw [<- hvd]; exact ha2)))
            (.intro hw1 (by rw [hw2, hvd, List.append_assoc])))))))

private theorem sec_7_2_backward_aux {Gamma : Type} [DecidableEq Gamma] (P : CondPDS Gamma)
    {p1 p2 : P.P} {s : StackSig Gamma} {a : (condClosureSemiring (P.rules.map CondRule.condDFA)).D s}
    (hs : WPDSStep (condPDSToWPDS P) p1 s a p2) :
    forall (w1 w2 w : List Gamma) (heq : s = .proper w1 w2),
      (castD (condClosureSemiring (P.rules.map CondRule.condDFA)).D heq a).1 w ->
      CondPDSStep P p1 (w1 ++ w) p2 (w2 ++ w) :=
  @WPDSStep.rec _ _ _ (condPDSToWPDS P)
    (fun p1 s a p2 _ => forall w1 w2 w (heq : s = .proper w1 w2),
      (castD (condClosureSemiring (P.rules.map CondRule.condDFA)).D heq a).1 w ->
      CondPDSStep P p1 (w1 ++ w) p2 (w2 ++ w))
    (fun p _ _ w heq _ => by injection heq with h1 h2; subst h1; subst h2; exact .refl p w)
    (fun {rw} hm _ _ w heq ha => by
      match (mem_condRulesToWPDS_iff _ P.rules _ rw).mp hm with
      | .intro r (.intro hr hreq) => subst hreq; injection heq with h1 h2; subst h1; subst h2; exact .step hr w ha)
    (fun {p1 pm p2 s1 s2 a1 a2} _ _ hne ih1 ih2 _ _ w heq ha => by
      have hcmp := (sigMul_ne_top_iff s1 s2).mp hne
      cases s1 with | top => cases hcmp | proper u1 u1' =>
      cases s2 with | top => cases hcmp | proper u2 u2' =>
      match hcmp with
      | .inl (.intro d hd) =>
        have heq' := (sigMul_proper_left hd).symm.trans heq; injection heq' with hw1 hw2; subst hw1; subst hw2
        rw [castD_irrel _ heq (sigMul_proper_left hd) _] at ha; have hp := (cond_mul_left_eval _ hd a1 a2 w).mp ha
        have s1' := ih1 u1 u1' w rfl hp.1; rw [hd, List.append_assoc] at s1'; rw [List.append_assoc]
        exact .trans s1' (ih2 u2 u2' (d ++ w) rfl hp.2)
      | .inr (.intro d hd) =>
        have heq' := (sigMul_proper_right hd).symm.trans heq; injection heq' with hw1 hw2; subst hw1; subst hw2
        rw [castD_irrel _ heq (sigMul_proper_right hd) _] at ha; have hp := (cond_mul_right_eval _ hd a1 a2 w).mp ha
        have s2' := ih2 u2 u2' w rfl hp.2; rw [hd, List.append_assoc] at s2'; rw [List.append_assoc]
        exact .trans (ih1 u1 u1' (d ++ w) rfl hp.1) s2')
    _ _ _ _ hs

/-- **Section 7.2 Backward Simulation:** Every `WPDSStep` of `condPDSToWPDS P` at `w1 / w2`
whose weight contains `w` yields a conditional PDS computation `<p1, w1 ++ w> =>_P <p2, w2 ++ w>`. -/
theorem sec_7_2_backward {Gamma : Type} [DecidableEq Gamma] (P : CondPDS Gamma) {p1 p2 : P.P} {w1 w2 w : List Gamma}
    {a : (condClosureSemiring (P.rules.map CondRule.condDFA)).D (.proper w1 w2)}
    (hs : WPDSStep (condPDSToWPDS P) p1 (.proper w1 w2) a p2) (ha : a.1 w) :
    CondPDSStep P p1 (w1 ++ w) p2 (w2 ++ w) := sec_7_2_backward_aux P hs w1 w2 w rfl ha

end PNP.Minamide16
