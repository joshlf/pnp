/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LhoteMS19SemigroupCore

/-!
# Inline Multicolor Ramsey, Idempotent Splitting (`Theorem 3`), Testing Letters, and Alphabets

This module builds Sections 2 and 3.1-3.2 of Nathan Lhote, Vincent Michielini, and
Michal Skrzypczak, *"Uniformisation Gives the Full Strength of Regular Languages"*
(*MFCS 2019*, LIPIcs Vol. 138, Article 61, pp. 61:1-61:13,
`doi:10.4230/LIPIcs.MFCS.2019.61`), strictly without Mathlib (`ml = 0`, `R = 0`):

1. **Inline Finite Multicolor Ramsey `R(|S|; 3)` & `Theorem 3 (n = 2)`:**
   - Constructive multicolor triangle bound `ramsey3Bound` and `ramsey3_triangle`
     with zero external black boxes (`0`-BB).
   - `thm3_ramsey_n2` and padded `thm3_ramsey_n2_padded` (`|w| >= N(2) + 2`).
2. **Testing Letters (`Section 3.1`, `Lemma 6`):**
   - Padded `w = x^(N(2) + 2)` and parenthesized `(e * s' * e)^#` (`[LhoteMS19-P2-3]`)
     embedding the two-element semigroup `(Bool, max)` inside `V`, yielding `A1^+ in Rec V`.
3. **Alphabet Independence (`Section 3.2`, `Lemmas 7-8` & `Corollary 9`):**
   - `lemma7_restrict_rec` and `lemma8_embed_rec` with explicit handling of `A1 = Empty`
     and arbitrary dummy state `s0 in S1` (`[LhoteMS19-P2-4]`).
   - `corollary9_existsLetter_rec` (`[exists a]_A`) and `corollary9_allLetters_rec` (`A^oplus`).
4. **Lexicographic Self-Uniformisation of `REG` (`Section 2`):**
   - Explicit bitmask powerset semigroup certifying `SelfUniformisable IsRegular`.
-/

set_option autoImplicit false

namespace PNP.LhoteMS19

/-! ## Section 1: Inline Finite Multicolor Ramsey `R(c; 3)` and `Theorem 3 (n = 2)` -/

/-- Multicolor triangle Ramsey bound `R(k; 3)`: `R(0; 3) = 2`, `R(k+1; 3) = (k+1)(R(k; 3)-1)+2`. -/
def ramsey3Bound : Nat -> Nat
  | 0 => 2
  | k + 1 => (k + 1) * (ramsey3Bound k - 1) + 2

/-- `ramsey3Bound k >= 2` for every `k : Nat`. -/
theorem ramsey3Bound_ge_two : forall k : Nat, 2 <= ramsey3Bound k
  | 0 => Nat.le_refl 2
  | k + 1 => by simp only [ramsey3Bound]; omega

/-- Partitioning a list length by a decidable predicate and its negation. -/
theorem length_filter_add_not {alpha : Type} (p : alpha -> Bool) :
    forall xs : List alpha, (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length
  | [] => rfl
  | a :: xs => by
      have ih := length_filter_add_not p xs
      cases hp : p a with
      | true =>
          have h1 : (a :: xs).filter p = a :: xs.filter p := by simp [hp]
          have h2 : (a :: xs).filter (fun x => !(p x)) = xs.filter (fun x => !(p x)) := by simp [hp]
          rw [h1, h2]
          simp only [List.length_cons]
          omega
      | false =>
          have h1 : (a :: xs).filter p = xs.filter p := by simp [hp]
          have h2 : (a :: xs).filter (fun x => !(p x)) = a :: xs.filter (fun x => !(p x)) := by simp [hp]
          rw [h1, h2]
          simp only [List.length_cons]
          omega

/-- Filtering twice by `q` then `p` is no longer than filtering by `p` alone. -/
theorem length_filter_filter_le {alpha : Type} (p q : alpha -> Bool) :
    forall xs : List alpha, ((xs.filter q).filter p).length <= (xs.filter p).length
  | [] => Nat.zero_le 0
  | a :: xs => by
      have ih := length_filter_filter_le p q xs
      cases hq : q a with
      | false =>
          have h1 : (a :: xs).filter q = xs.filter q := by simp [hq]
          rw [h1]
          cases hp : p a with
          | false =>
              have h2 : (a :: xs).filter p = xs.filter p := by simp [hp]
              rw [h2]; exact ih
          | true =>
              have h2 : (a :: xs).filter p = a :: xs.filter p := by simp [hp]
              rw [h2, List.length_cons]; omega
      | true =>
          have h1 : (a :: xs).filter q = a :: xs.filter q := by simp [hq]
          rw [h1]
          cases hp : p a with
          | false =>
              have h2 : (a :: xs.filter q).filter p = (xs.filter q).filter p := by simp [hp]
              have h3 : (a :: xs).filter p = xs.filter p := by simp [hp]
              rw [h2, h3]; exact ih
          | true =>
              have h2 : (a :: xs.filter q).filter p = a :: (xs.filter q).filter p := by simp [hp]
              have h3 : (a :: xs).filter p = a :: xs.filter p := by simp [hp]
              rw [h2, h3, List.length_cons, List.length_cons]; omega

/-- List-pigeonhole bucket lemma: if `|avail| * b < |xs|`, some color `c in avail` hits `>= b + 1`. -/
theorem exists_bucket_ge {C : Type} [DecidableEq C] :
    forall (avail : List C) (xs : List Nat) (f : Nat -> C) (b : Nat),
      (forall x, Membership.mem xs x -> Membership.mem avail (f x)) ->
      avail.length * b < xs.length ->
      Exists fun c : C => Membership.mem avail c /\
        b + 1 <= (xs.filter (fun x => decide (f x = c))).length
  | [], xs, f, _, hsub, hlt => by
      cases xs with
      | nil => simp at hlt
      | cons x _ => exact False.elim (List.not_mem_nil (hsub x List.mem_cons_self))
  | c :: cs, xs, f, b, hsub, hlt => by
      let xs_c := xs.filter (fun x => decide (f x = c))
      let xs_rest := xs.filter (fun x => !(decide (f x = c)))
      by_cases hhit : b + 1 <= xs_c.length
      . exact Exists.intro c (And.intro List.mem_cons_self hhit)
      . have hsum := length_filter_add_not (fun x => decide (f x = c)) xs
        have hcle : xs_c.length <= b := by omega
        have hxc : xs_c.length = (xs.filter (fun x => decide (f x = c))).length := rfl
        have hxr : xs_rest.length = (xs.filter (fun x => !(decide (f x = c)))).length := rfl
        have hlt_rest : cs.length * b < xs_rest.length := by
          simp only [List.length_cons] at hlt
          have hmul : (cs.length + 1) * b = cs.length * b + b := Nat.succ_mul cs.length b
          omega
        have hsub_rest : forall x, Membership.mem xs_rest x -> Membership.mem cs (f x) := by
          intro x hx
          simp only [xs_rest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx
          rcases List.mem_cons.mp (hsub x hx.1) with hfc | hcs
          . exact absurd hfc hx.2
          . exact hcs
        match exists_bucket_ge cs xs_rest f b hsub_rest hlt_rest with
        | Exists.intro c' (And.intro hc' hlen') =>
          refine Exists.intro c' (And.intro (List.mem_cons_of_mem c hc') ?_)
          exact Nat.le_trans hlen'
            (length_filter_filter_le (fun x => decide (f x = c')) (fun x => !(decide (f x = c))) xs)

/-- Filtering a strictly increasing list preserves strict order `Pairwise (<)`. -/
theorem pairwise_lt_filter :
    forall (xs : List Nat) (p : Nat -> Bool),
      xs.Pairwise (fun x y => x < y) -> (xs.filter p).Pairwise (fun x y => x < y)
  | [], _, _ => List.Pairwise.nil
  | a :: xs, p, hp => by
      have hparts := List.pairwise_cons.mp hp
      have ih := pairwise_lt_filter xs p hparts.2
      cases hpa : p a with
      | false => simp only [List.filter_cons, hpa]; exact ih
      | true =>
          simp only [List.filter_cons, hpa]
          apply List.pairwise_cons.mpr
          refine And.intro ?_ ih
          intro b hb
          exact hparts.1 b (List.mem_filter.mp hb).1

/-- Inline constructive finite multicolor Ramsey theorem for monochromatic triangles. -/
theorem ramsey3_triangle :
    forall (k : Nat) {C : Type} [DecidableEq C] (avail : List C),
      avail.length <= k ->
      forall (verts : List Nat),
        verts.Pairwise (fun x y => x < y) ->
        ramsey3Bound k <= verts.length ->
        forall (col : Nat -> Nat -> C),
          (forall i j, Membership.mem verts i -> Membership.mem verts j -> i < j ->
            Membership.mem avail (col i j)) ->
          Exists fun i : Nat => Exists fun j : Nat => Exists fun l : Nat =>
            Membership.mem verts i /\ Membership.mem verts j /\ Membership.mem verts l /\
            i < j /\ j < l /\ col i j = col j l /\ col i j = col i l
  | 0, C, _, avail, hlen, verts, hpw, hbound, col, hcol => by
      have hnil : avail = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      subst hnil
      cases verts with
      | nil => simp [ramsey3Bound] at hbound
      | cons v0 rest =>
          cases rest with
          | nil => simp [ramsey3Bound] at hbound
          | cons v1 _ =>
              have hv01 : v0 < v1 := (List.pairwise_cons.mp hpw).1 v1 List.mem_cons_self
              exact False.elim (List.not_mem_nil
                (hcol v0 v1 List.mem_cons_self (List.mem_cons_of_mem v0 List.mem_cons_self) hv01))
  | k + 1, C, _, avail, hlen, verts, hpw, hbound, col, hcol => by
      cases verts with
      | nil =>
          have hge2 := ramsey3Bound_ge_two (k + 1)
          simp at hbound; omega
      | cons v0 rest =>
          have hparts := List.pairwise_cons.mp hpw
          have hge2 := ramsey3Bound_ge_two k
          have hrest_gt : avail.length * (ramsey3Bound k - 1) < rest.length := by
            simp only [ramsey3Bound, List.length_cons] at hbound
            have hm : avail.length * (ramsey3Bound k - 1) <= (k + 1) * (ramsey3Bound k - 1) :=
              Nat.mul_le_mul_right _ hlen
            omega
          have hcol0 : forall v, Membership.mem rest v -> Membership.mem avail (col v0 v) :=
            fun v hv => hcol v0 v List.mem_cons_self (List.mem_cons_of_mem v0 hv) (hparts.1 v hv)
          match exists_bucket_ge avail rest (fun v => col v0 v) (ramsey3Bound k - 1) hcol0 hrest_gt with
          | Exists.intro c0 (And.intro hc0 hbucket) =>
            let S0 := rest.filter (fun v => decide (col v0 v = c0))
            have hS0_len : ramsey3Bound k <= S0.length := by
              change ramsey3Bound k <= (rest.filter (fun v => decide (col v0 v = c0))).length
              omega
            by_cases htri : Exists fun u : Nat => Exists fun v : Nat =>
                Membership.mem S0 u /\ Membership.mem S0 v /\ u < v /\ col u v = c0
            . match htri with
              | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv (And.intro huv hcoluv)))) =>
                have hu_rest : Membership.mem rest u := (List.mem_filter.mp hu).1
                have hv_rest : Membership.mem rest v := (List.mem_filter.mp hv).1
                have hc_u : col v0 u = c0 := decide_eq_true_eq.mp (List.mem_filter.mp hu).2
                have hc_v : col v0 v = c0 := decide_eq_true_eq.mp (List.mem_filter.mp hv).2
                refine Exists.intro v0 (Exists.intro u (Exists.intro v ?_))
                refine And.intro List.mem_cons_self (And.intro (List.mem_cons_of_mem v0 hu_rest)
                  (And.intro (List.mem_cons_of_mem v0 hv_rest) ?_))
                refine And.intro (hparts.1 u hu_rest) (And.intro huv ?_)
                rw [hc_u, hc_v, hcoluv]
                exact And.intro rfl rfl
            . have hS0_pw : S0.Pairwise (fun x y => x < y) := pairwise_lt_filter rest _ hparts.2
              have her_len : (avail.erase c0).length <= k := by
                have her := length_erase_of_mem hc0
                omega
              have hS0_col : forall u v, Membership.mem S0 u -> Membership.mem S0 v -> u < v ->
                  Membership.mem (avail.erase c0) (col u v) := by
                intro u v hu hv huv
                have hu_rest : Membership.mem rest u := (List.mem_filter.mp hu).1
                have hv_rest : Membership.mem rest v := (List.mem_filter.mp hv).1
                have hmem_av : Membership.mem avail (col u v) :=
                  hcol u v (List.mem_cons_of_mem v0 hu_rest) (List.mem_cons_of_mem v0 hv_rest) huv
                have hne : Not (col u v = c0) :=
                  fun heq => htri (Exists.intro u (Exists.intro v (And.intro hu (And.intro hv (And.intro huv heq)))))
                exact (List.mem_erase_of_ne hne).mpr hmem_av
              match ramsey3_triangle k (avail.erase c0) her_len S0 hS0_pw hS0_len col hS0_col with
              | Exists.intro i (Exists.intro j (Exists.intro l (And.intro hi (And.intro hj
                  (And.intro hl (And.intro hij (And.intro hjl hcols))))))) =>
                have hi_r := (List.mem_filter.mp hi).1
                have hj_r := (List.mem_filter.mp hj).1
                have hl_r := (List.mem_filter.mp hl).1
                exact Exists.intro i (Exists.intro j (Exists.intro l
                  (And.intro (List.mem_cons_of_mem v0 hi_r)
                    (And.intro (List.mem_cons_of_mem v0 hj_r)
                      (And.intro (List.mem_cons_of_mem v0 hl_r)
                        (And.intro hij (And.intro hjl hcols)))))))

/-- Subword slice `w[i .. j)`. -/
def sliceWord {A : Type} (w : List A) (i j : Nat) : List A :=
  (w.drop i).take (j - i)

/-- Contiguous slices concatenate: `slice w i j ++ slice w j k = slice w i k` for `i <= j <= k`. -/
theorem sliceWord_append {A : Type} (w : List A) {i j k : Nat} (hij : i <= j) (hjk : j <= k) :
    sliceWord w i j ++ sliceWord w j k = sliceWord w i k := by
  simp only [sliceWord]
  have hj_drop : w.drop j = (w.drop i).drop (j - i) := by
    rw [List.drop_drop]
    have hij_eq : i + (j - i) = j := by omega
    rw [hij_eq]
  rw [hj_drop, <- List.take_add]
  have hsum : j - i + (k - j) = k - i := by omega
  rw [hsum]

/-- Full-word decomposition along `0 <= i <= j <= l <= w.length`. -/
theorem word_decomp_four {A : Type} (w : List A) {i j l : Nat}
    (hij : i <= j) (hjl : j <= l) (hlw : l <= w.length) :
    sliceWord w 0 i ++ sliceWord w i j ++ sliceWord w j l ++ sliceWord w l w.length = w := by
  rw [sliceWord_append w (Nat.zero_le i) hij]
  rw [sliceWord_append w (Nat.zero_le j) hjl]
  rw [sliceWord_append w (Nat.zero_le l) hlw]
  simp [sliceWord]

/-- A strict slice `i < j <= w.length` is nonempty. -/
theorem sliceWord_ne_nil {A : Type} (w : List A) {i j : Nat} (hij : i < j) (hjw : j <= w.length) :
    Not (sliceWord w i j = []) := by
  simp only [sliceWord]
  intro hnil
  have hlen := congrArg List.length hnil
  simp only [List.length_take, List.length_drop, List.length_nil] at hlen
  omega

/-- Strictly increasing `Pairwise (<)` holds on `List.range n`. -/
theorem pairwise_lt_range : forall n : Nat, (List.range n).Pairwise (fun x y => x < y)
  | 0 => List.Pairwise.nil
  | n + 1 => by
      rw [List.range_succ]
      apply List.pairwise_append.mpr
      refine And.intro (pairwise_lt_range n) (And.intro (List.pairwise_singleton _ _) ?_)
      intro a ha b hb
      simp only [List.mem_range] at ha
      simp only [List.mem_singleton] at hb
      subst hb
      exact ha

/-- Explicit Ramsey threshold `N(2)` for `Theorem 3` (`n = 2`). -/
def thm3Bound (S : FinSemigroup) : Nat := ramsey3Bound S.fin.elems.length - 1

/-- **Theorem 3 (`n = 2`, Simon 1984 / LhoteMS19):** any word `w` with `|w| >= thm3Bound S`
    splits as `w = u ++ w0 ++ w1 ++ v` with nonempty `w0, w1` evaluating to one idempotent `e`. -/
theorem thm3_ramsey_n2 (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier)
    (w : List A) (hlen : thm3Bound S <= w.length) :
    Exists fun u : List A => Exists fun w0 : List A => Exists fun w1 : List A =>
      Exists fun v : List A => Exists fun e : S.carrier =>
        S.mul e e = e /\ Not (w0 = []) /\ Not (w1 = []) /\
        evalOpt S alpha w0 = some e /\ evalOpt S alpha w1 = some e /\
        w = u ++ w0 ++ w1 ++ v := by
  have hge2 := ramsey3Bound_ge_two S.fin.elems.length
  let verts := List.range (w.length + 1)
  have hverts_pw : verts.Pairwise (fun x y => x < y) := pairwise_lt_range (w.length + 1)
  have hverts_len : ramsey3Bound S.fin.elems.length <= verts.length := by
    simp only [verts, List.length_range, thm3Bound] at hlen |-
    omega
  let s0 := (List.exists_mem_of_ne_nil S.fin.elems S.nonempty).choose
  let col : Nat -> Nat -> S.carrier := fun i j =>
    if h : i < j /\ j <= w.length then
      evalNe S alpha (sliceWord w i j) (sliceWord_ne_nil w h.1 h.2)
    else s0
  have hcol : forall i j, Membership.mem verts i -> Membership.mem verts j -> i < j ->
      Membership.mem S.fin.elems (col i j) := fun _ _ _ _ _ => S.fin.complete _
  match ramsey3_triangle S.fin.elems.length S.fin.elems (Nat.le_refl _) verts hverts_pw
      hverts_len col hcol with
  | Exists.intro i (Exists.intro j (Exists.intro l (And.intro hi (And.intro hj
      (And.intro hl (And.intro hij (And.intro hjl (And.intro hcij hcil)))))))) =>
    have hiw : i <= w.length := by
      simp only [verts, List.mem_range] at hi; omega
    have hjw : j <= w.length := by
      simp only [verts, List.mem_range] at hj; omega
    have hlw : l <= w.length := by
      simp only [verts, List.mem_range] at hl; omega
    have hcij_val : col i j =
        evalNe S alpha (sliceWord w i j) (sliceWord_ne_nil w hij hjw) := by
      simp [col, hij, hjw]
    have hcjl_val : col j l =
        evalNe S alpha (sliceWord w j l) (sliceWord_ne_nil w hjl hlw) := by
      simp [col, hjl, hlw]
    have hil : i < l := Nat.lt_trans hij hjl
    have hcil_val : col i l =
        evalNe S alpha (sliceWord w i l) (sliceWord_ne_nil w hil hlw) := by
      simp [col, hil, hlw]
    let e := col i j
    have hw0_ne : Not (sliceWord w i j = []) := sliceWord_ne_nil w hij hjw
    have hw1_ne : Not (sliceWord w j l = []) := sliceWord_ne_nil w hjl hlw
    have hw01_ne : Not (sliceWord w i l = []) := sliceWord_ne_nil w hil hlw
    have he0 : evalOpt S alpha (sliceWord w i j) = some e := by
      rw [evalOpt_eq_some_evalNe S alpha (sliceWord w i j) hw0_ne]
      exact congrArg some hcij_val.symm
    have he1 : evalOpt S alpha (sliceWord w j l) = some e := by
      rw [evalOpt_eq_some_evalNe S alpha (sliceWord w j l) hw1_ne]
      exact congrArg some (hcjl_val.symm.trans hcij.symm)
    have he01 : evalOpt S alpha (sliceWord w i l) = some e := by
      rw [evalOpt_eq_some_evalNe S alpha (sliceWord w i l) hw01_ne]
      exact congrArg some (hcil_val.symm.trans hcil.symm)
    have hidem : S.mul e e = e := by
      have hsp := sliceWord_append w (Nat.le_of_lt hij) (Nat.le_of_lt hjl)
      have hopt : evalOpt S alpha (sliceWord w i l) =
          optMul S (evalOpt S alpha (sliceWord w i j)) (evalOpt S alpha (sliceWord w j l)) := by
        rw [<- hsp, evalOpt_append]
      rw [he01, he0, he1] at hopt
      simp only [optMul] at hopt
      exact Option.some.inj hopt.symm
    refine Exists.intro (sliceWord w 0 i) (Exists.intro (sliceWord w i j)
      (Exists.intro (sliceWord w j l) (Exists.intro (sliceWord w l w.length) (Exists.intro e ?_))))
    refine And.intro hidem (And.intro hw0_ne (And.intro hw1_ne (And.intro he0 (And.intro he1 ?_))))
    exact (word_decomp_four w (Nat.le_of_lt hij) (Nat.le_of_lt hjl) hlw).symm

/-- Padded `Theorem 3 (n = 2)` (`[LhoteMS19-P2-3]`): `|w| >= N(2) + 2` guarantees nonempty `u, v`. -/
theorem thm3_ramsey_n2_padded (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier)
    (w : List A) (hlen : thm3Bound S + 2 <= w.length) :
    Exists fun u : List A => Exists fun w0 : List A => Exists fun w1 : List A =>
      Exists fun v : List A => Exists fun e : S.carrier =>
        S.mul e e = e /\ Not (u = []) /\ Not (w0 = []) /\ Not (w1 = []) /\ Not (v = []) /\
        evalOpt S alpha w0 = some e /\ evalOpt S alpha w1 = some e /\
        w = u ++ w0 ++ w1 ++ v := by
  have h1 : 1 <= w.length := by omega
  let a := w[0]
  let rest1 := w.drop 1
  have hw_head : [a] ++ rest1 = w := by
    cases w with
    | nil => simp at h1
    | cons x xs => simp [a, rest1]
  have hr1_len : thm3Bound S + 1 <= rest1.length := by
    simp [rest1]; omega
  let mid := rest1.take (rest1.length - 1)
  let b := rest1[rest1.length - 1]'(by omega)
  have hrest1 : mid ++ [b] = rest1 := by
    have hpos : 0 < rest1.length := by omega
    have htake : rest1.take (rest1.length - 1) ++ rest1.drop (rest1.length - 1) = rest1 :=
      List.take_append_drop _ _
    have hdrop : rest1.drop (rest1.length - 1) = [b] := by
      have hidx : rest1.length - 1 < rest1.length := by omega
      rw [List.drop_eq_getElem_cons hidx]
      have hlen_drop : rest1.drop (rest1.length - 1 + 1) = [] :=
        List.drop_eq_nil_of_le (by omega)
      simp [b, hlen_drop]
    simpa [mid, hdrop] using htake
  have hmid_len : thm3Bound S <= mid.length := by
    simp [mid]; omega
  match thm3_ramsey_n2 S alpha mid hmid_len with
  | Exists.intro u (Exists.intro w0 (Exists.intro w1 (Exists.intro v (Exists.intro e
      (And.intro hidem (And.intro hw0 (And.intro hw1 (And.intro he0 (And.intro he1 hmid))))))))) =>
    refine Exists.intro ([a] ++ u) (Exists.intro w0 (Exists.intro w1 (Exists.intro (v ++ [b])
      (Exists.intro e ?_))))
    refine And.intro hidem (And.intro (by simp) (And.intro hw0 (And.intro hw1
      (And.intro (by simp) (And.intro he0 (And.intro he1 ?_))))))
    have hfull : w = [a] ++ (u ++ w0 ++ w1 ++ v) ++ [b] := by
      rw [<- hmid, List.append_assoc, hrest1, hw_head]
    simpa [List.append_assoc] using hfull

/-! ## Section 2: Testing Letters (`Section 3.1`, `Lemma 6`, `[LhoteMS19-P2-3]`) -/

/-- Concatenate `k` copies of a word `xs`. -/
def repeatList {alpha : Type} : Nat -> List alpha -> List alpha
  | 0, _ => []
  | k + 1, xs => xs ++ repeatList k xs

/-- `repeatList k xs` has length `k * xs.length`. -/
theorem repeatList_length {alpha : Type} (xs : List alpha) :
    forall k : Nat, (repeatList k xs).length = k * xs.length
  | 0 => by simp [repeatList]
  | k + 1 => by
      simp only [repeatList, List.length_append, repeatList_length xs k, Nat.succ_mul]
      omega

/-- Mapping a function commutes with `repeatList`. -/
theorem repeatList_map {alpha beta : Type} (f : alpha -> beta) (xs : List alpha) :
    forall k : Nat, (repeatList k xs).map f = repeatList k (xs.map f)
  | 0 => rfl
  | k + 1 => by simp [repeatList, repeatList_map f xs k]

/-- `repeatList (3 * m) xs = repeatList m (xs ++ xs ++ xs)`. -/
theorem repeatList_three_mul {alpha : Type} (xs : List alpha) :
    forall m : Nat, repeatList (3 * m) xs = repeatList m (xs ++ xs ++ xs)
  | 0 => rfl
  | m + 1 => by
      have h1 : 3 * (m + 1) = 3 * m + 3 := by omega
      have hstep : repeatList (3 * m + 3) xs = xs ++ xs ++ xs ++ repeatList (3 * m) xs := by
        have ha : 3 * m + 3 = (3 * m + 2) + 1 := by omega
        have hb : 3 * m + 2 = (3 * m + 1) + 1 := by omega
        rw [ha]
        change xs ++ repeatList (3 * m + 2) xs = xs ++ xs ++ xs ++ repeatList (3 * m) xs
        rw [hb]
        change xs ++ (xs ++ repeatList (3 * m + 1) xs) = xs ++ xs ++ xs ++ repeatList (3 * m) xs
        simp only [repeatList, List.append_assoc]
      rw [h1, hstep, repeatList_three_mul xs m]
      simp [repeatList, List.append_assoc]

/-- Evaluating `repeatList (k + 1) xs` in `S` gives `powSucc`. -/
theorem evalOpt_repeatList_succ (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier)
    (xs : List A) (hxs : Not (xs = [])) :
    forall k : Nat, evalOpt S alpha (repeatList (k + 1) xs) =
      some (powSucc S (evalNe S alpha xs hxs) k)
  | 0 => by
      simp only [repeatList, List.append_nil]
      exact evalOpt_eq_some_evalNe S alpha xs hxs
  | k + 1 => by
      change evalOpt S alpha (xs ++ repeatList (k + 1) xs) =
        some (powSucc S (evalNe S alpha xs hxs) (k + 1))
      rw [evalOpt_append, evalOpt_eq_some_evalNe S alpha xs hxs,
          evalOpt_repeatList_succ S alpha xs hxs k]
      simp only [optMul]
      exact congrArg some (mul_powSucc S (evalNe S alpha xs hxs) k)

/-- An idempotent satisfies `powSucc S e k = e` for every `k : Nat`. -/
theorem powSucc_idem (S : FinSemigroup) {e : S.carrier} (hid : S.mul e e = e) :
    forall k : Nat, powSucc S e k = e
  | 0 => rfl
  | k + 1 => by
      simp only [powSucc, powSucc_idem S hid k, hid]

/-- Right absorption `(e * s' * e)^# * e = (e * s' * e)^#` for idempotent `e`. -/
theorem powSucc_ese_mul_right (S : FinSemigroup) {e s' : S.carrier} (hid : S.mul e e = e) :
    forall k : Nat, S.mul (powSucc S (S.mul e (S.mul s' e)) k) e =
      powSucc S (S.mul e (S.mul s' e)) k
  | 0 => by
      change S.mul (S.mul e (S.mul s' e)) e = S.mul e (S.mul s' e)
      rw [S.mul_assoc, S.mul_assoc, hid]
  | k + 1 => by
      change S.mul (S.mul (powSucc S (S.mul e (S.mul s' e)) k) (S.mul e (S.mul s' e))) e =
        S.mul (powSucc S (S.mul e (S.mul s' e)) k) (S.mul e (S.mul s' e))
      rw [S.mul_assoc, S.mul_assoc, S.mul_assoc, hid]

/-- Left absorption `e * (e * s' * e)^# = (e * s' * e)^#` for idempotent `e`. -/
theorem powSucc_ese_mul_left (S : FinSemigroup) {e s' : S.carrier} (hid : S.mul e e = e) :
    forall k : Nat, S.mul e (powSucc S (S.mul e (S.mul s' e)) k) =
      powSucc S (S.mul e (S.mul s' e)) k
  | 0 => by
      change S.mul e (S.mul e (S.mul s' e)) = S.mul e (S.mul s' e)
      rw [<- S.mul_assoc, hid]
  | k + 1 => by
      change S.mul e (S.mul (powSucc S (S.mul e (S.mul s' e)) k) (S.mul e (S.mul s' e))) =
        S.mul (powSucc S (S.mul e (S.mul s' e)) k) (S.mul e (S.mul s' e))
      rw [<- S.mul_assoc, powSucc_ese_mul_left S hid k]

/-- Core algebraic step for **Lemma 6 (`[LhoteMS19-P2-3]`)**:
    every nonempty self-uniformisable pseudo-variety `V` contains `semigroup2Max = (Bool, ||)`. -/
theorem lemma6_semigroup2Max_in_variety {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V)) :
    V semigroup2Max := by
  let R := fullLang (Prod Unit Bool)
  have hR : Rec V R := rec_fullLang hV
  match hunif R hR with
  | Exists.intro F (And.intro hrecF (And.intro _ (And.intro hproj hfunc))) =>
    match hrecF with
    | Exists.intro S (And.intro hVS (Exists.intro alpha (Exists.intro T hrec))) =>
      let N := thm3Bound S
      let M := idempExp S
      have hM : 2 <= M := idempExp_ge_two S
      let w0 := List.replicate (N + 2) ()
      let pi0 := List.replicate (N + 2) false
      have hw0R : (projLang R).mem w0 := by
        refine (mem_projLang_iff_exists_zip).mpr (Exists.intro pi0 (And.intro (by simp [w0, pi0]) ?_))
        simp [R, fullLang, w0, pi0]
      rw [<- hproj] at hw0R
      match hw0R with
      | Exists.intro z (And.intro hzF hzfst) =>
        have hzlen : N + 2 <= z.length := by
          have h1 := congrArg List.length hzfst
          simp only [List.length_map, w0, List.length_replicate] at h1
          omega
        match thm3_ramsey_n2_padded S alpha z hzlen with
        | Exists.intro z0 (Exists.intro z1 (Exists.intro z2 (Exists.intro z3 (Exists.intro e
            (And.intro hid (And.intro hz0 (And.intro hz1 (And.intro hz2 (And.intro hz3
              (And.intro he1 (And.intro he2 hzsplit))))))))))) =>
          let z1' : List (Prod Unit Bool) := z1.map (fun p => (p.1, !p.2))
          have hz1'_ne : Not (z1' = []) := by
            intro hnil
            exact hz1 (List.map_eq_nil_iff.mp hnil)
          have hz1'_ne_z1 : Not (z1' = z1) := by
            intro heq
            cases z1 with
            | nil => exact hz1 rfl
            | cons p ps =>
                change (p.1, !p.2) :: ps.map (fun q => (q.1, !q.2)) = p :: ps at heq
                have h2 := congrArg Prod.snd (List.cons.inj heq).1
                cases hp2 : p.2 <;> simp [hp2] at h2
          let s0 := evalNe S alpha z0 hz0
          let s3 := evalNe S alpha z3 hz3
          let s' := evalNe S alpha z1' hz1'_ne
          let e' := powSucc S (S.mul e (S.mul s' e)) (M - 1)
          have he'_id : S.mul e' e' = e' := powSucc_idempExp_idem S _
          have he'_e : S.mul e' e = e' := powSucc_ese_mul_right S hid (M - 1)
          have he_e' : S.mul e e' = e' := powSucc_ese_mul_left S hid (M - 1)
          have he_ne_e' : Not (e = e') := by
            intro heeq
            let z_good := z0 ++ repeatList (3 * M) z1 ++ z3
            let z_bad := z0 ++ repeatList M (z1 ++ z1' ++ z1) ++ z3
            have h3M_pos : 1 <= 3 * M := by omega
            have heval_z : evalOpt S alpha z = some (S.mul s0 (S.mul e s3)) := by
              rw [hzsplit]
              simp only [evalOpt_append]
              rw [evalOpt_eq_some_evalNe S alpha z0 hz0, he1, he2,
                  evalOpt_eq_some_evalNe S alpha z3 hz3]
              simp only [optMul, S.mul_assoc]
              have h_es : S.mul e (S.mul e s3) = S.mul e s3 := by
                rw [<- S.mul_assoc, hid]
              rw [h_es]
            have heval_good : evalOpt S alpha z_good = some (S.mul s0 (S.mul e s3)) := by
              simp only [z_good, evalOpt_append]
              have h3m : 3 * M = (3 * M - 1) + 1 := by omega
              rw [h3m, evalOpt_repeatList_succ S alpha z1 hz1 (3 * M - 1)]
              have hz1_val : evalNe S alpha z1 hz1 = e := by
                have h := evalOpt_eq_some_evalNe S alpha z1 hz1
                rw [he1] at h
                exact Option.some.inj h.symm
              rw [hz1_val, powSucc_idem S hid, evalOpt_eq_some_evalNe S alpha z0 hz0,
                  evalOpt_eq_some_evalNe S alpha z3 hz3]
              simp only [optMul, S.mul_assoc]
              rfl
            have hz_good_F : F.mem z_good := by
              rw [hrec z_good, heval_good, <- heval_z, <- hrec z]
              exact hzF
            have hmid_ne : Not (z1 ++ z1' ++ z1 = []) := by simp [hz1]
            have hmid_val : evalNe S alpha (z1 ++ z1' ++ z1) hmid_ne = S.mul e (S.mul s' e) := by
              have hz1_val : evalNe S alpha z1 hz1 = e := by
                have h := evalOpt_eq_some_evalNe S alpha z1 hz1
                rw [he1] at h
                exact Option.some.inj h.symm
              have hz1'_val : evalNe S alpha z1' hz1'_ne = s' := rfl
              have h12 : Not (z1 ++ z1' = []) := by simp [hz1]
              rw [evalNe_append S alpha h12 hz1 hmid_ne, evalNe_append S alpha hz1 hz1'_ne h12]
              rw [hz1_val, hz1'_val, S.mul_assoc]
            have heval_bad : evalOpt S alpha z_bad = some (S.mul s0 (S.mul e' s3)) := by
              simp only [z_bad, evalOpt_append]
              have hm1 : M = (M - 1) + 1 := by omega
              rw [hm1, evalOpt_repeatList_succ S alpha (z1 ++ z1' ++ z1) hmid_ne (M - 1)]
              rw [hmid_val, evalOpt_eq_some_evalNe S alpha z0 hz0,
                  evalOpt_eq_some_evalNe S alpha z3 hz3]
              simp only [optMul, S.mul_assoc]
              rfl
            have hz_bad_F : F.mem z_bad := by
              rw [hrec z_bad, heval_bad, <- heeq, <- heval_good, <- hrec z_good]
              exact hz_good_F
            have hfst_eq : z_bad.map Prod.fst = z_good.map Prod.fst := by
              simp only [z_bad, z_good, List.map_append, repeatList_map]
              have h1 : z1'.map Prod.fst = z1.map Prod.fst := by
                simp only [z1', List.map_map, Function.comp_def]
              rw [h1, <- List.map_append, <- List.map_append, <- repeatList_map,
                  <- repeatList_three_mul, repeatList_map]
            have hzeq := hfunc z_bad z_good hz_bad_F hz_good_F hfst_eq
            have h3m_split : repeatList (3 * M) z1 = repeatList M (z1 ++ z1 ++ z1) :=
              repeatList_three_mul z1 M
            simp only [z_bad, z_good, h3m_split, List.append_assoc] at hzeq
            have hmid_eq := List.append_cancel_left hzeq
            simp only [<- List.append_assoc] at hmid_eq
            have hm1 : M = (M - 1) + 1 := by omega
            rw [hm1] at hmid_eq
            simp only [repeatList, List.append_assoc] at hmid_eq
            have hdrop1 := List.append_cancel_left hmid_eq
            have hlen_z1 : z1'.length = z1.length := by simp [z1']
            have hpref := List.append_inj_left hdrop1 hlen_z1
            exact hz1'_ne_z1 hpref
          let P_sub : S.carrier -> Prop := fun s => s = e \/ s = e'
          have hP_closed : forall a b, P_sub a -> P_sub b -> P_sub (S.mul a b) := by
            intro a b ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            . exact Or.inl hid
            . exact Or.inr he_e'
            . exact Or.inr he'_e
            . exact Or.inr he'_id
          have hP_ne : Exists fun s => P_sub s := Exists.intro e (Or.inl rfl)
          let S_sub := subFinSemigroup S P_sub hP_closed hP_ne
          have hV_sub : V S_sub := hPV.sub S P_sub hP_closed hP_ne hVS
          let phi : S_sub.carrier -> Bool := fun x => decide (x.1 = e')
          have hphi_hom : forall a b : S_sub.carrier, phi (S_sub.mul a b) = Bool.or (phi a) (phi b) := by
            intro pa pb
            match pa, pb with
            | Subtype.mk a ha, Subtype.mk b hb =>
              simp only [phi, S_sub, subFinSemigroup]
              have hne : decide (e = e') = false := decide_eq_false he_ne_e'
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              . simp [hid, hne]
              . simp [he_e']
              . simp [he'_e]
              . simp [he'_id]
          have hphi_surj : forall y : Bool, Exists fun x : S_sub.carrier => phi x = y := by
            intro y
            cases y with
            | false =>
                refine Exists.intro (Subtype.mk e (Or.inl rfl)) ?_
                simp [phi, he_ne_e']
            | true =>
                refine Exists.intro (Subtype.mk e' (Or.inr rfl)) ?_
                simp [phi]
          exact hPV.quot S_sub semigroup2Max phi hphi_hom hphi_surj hV_sub

/-- **Lemma 6 (`LhoteMS19`):** for every sub-alphabet `P : A -> Prop`, `subsetPlusLang P in Rec V`. -/
theorem lemma6_subsetPlus_in_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    {A : Type} [DecidableEq A] [FinType A] (P : A -> Prop) [DecidablePred P] :
    Rec V (subsetPlusLang P) := by
  have h2 : V semigroup2Max := lemma6_semigroup2Max_in_variety hPV hV hunif
  let alpha : A -> Bool := fun a => if P a then false else true
  refine Exists.intro semigroup2Max (And.intro h2 (Exists.intro alpha (Exists.intro (fun b => b = false) ?_)))
  have heval_iff : forall ws : List A,
      evalOpt semigroup2Max alpha ws = some false <->
      (Not (ws = []) /\ forall a, Membership.mem ws a -> P a) := by
    intro ws
    induction ws with
    | nil => simp [evalOpt]
    | cons x xs ih =>
        cases xs with
        | nil =>
            simp only [evalOpt, optMul, List.mem_singleton]
            by_cases hpx : P x
            . simp [alpha, hpx]; exact rfl
            . simp [alpha, hpx]; intro h; cases h
        | cons y ys =>
            have hne : Not (y :: ys = []) := by simp
            have hsome : evalOpt semigroup2Max alpha (y :: ys) =
                some (evalNe semigroup2Max alpha (y :: ys) hne) :=
              evalOpt_eq_some_evalNe semigroup2Max alpha (y :: ys) hne
            have hstep : evalOpt semigroup2Max alpha (x :: y :: ys) =
                some (Bool.or (alpha x) (evalNe semigroup2Max alpha (y :: ys) hne)) := by
              change optMul semigroup2Max (some (alpha x)) (evalOpt semigroup2Max alpha (y :: ys)) = _
              rw [hsome]
              rfl
            rw [hstep]
            have ih_l : evalNe semigroup2Max alpha (y :: ys) hne = false ->
                Not (y :: ys = []) /\ forall a, Membership.mem (y :: ys) a -> P a :=
              fun h => ih.mp (by rw [hsome]; exact congrArg some h)
            have ih_r : (Not (y :: ys = []) /\ forall a, Membership.mem (y :: ys) a -> P a) ->
                evalNe semigroup2Max alpha (y :: ys) hne = false :=
              fun h => Option.some.inj (hsome.symm.trans (ih.mpr h))
            constructor
            . intro h
              have hor : Bool.or (alpha x) (evalNe semigroup2Max alpha (y :: ys) hne) = false :=
                Option.some.inj h
              have hboth := Bool.or_eq_false_iff.mp hor
              refine And.intro (by simp) ?_
              intro a ha
              rcases List.mem_cons.mp ha with rfl | hmem
              . by_cases hpx : P a
                . exact hpx
                . have hfalse := hboth.1
                  simp [alpha, hpx] at hfalse
              . exact (ih_l hboth.2).2 a hmem
            . intro h
              have hpx : P x := h.2 x List.mem_cons_self
              have hrest : evalNe semigroup2Max alpha (y :: ys) hne = false :=
                ih_r (And.intro hne (fun a ha => h.2 a (List.mem_cons_of_mem x ha)))
              have hxfalse : alpha x = false := by simp [alpha, hpx]
              rw [hxfalse, hrest]
              rfl
  intro w
  have hew := heval_iff w
  simp only [subsetPlusLang]
  constructor
  . intro h
    rw [hew.mpr h]
    exact rfl
  . intro h
    cases he : evalOpt semigroup2Max alpha w with
    | none => rw [he] at h; exact False.elim h
    | some b =>
        rw [he] at h
        have hbf : b = false := h
        rw [hbf] at he
        exact hew.mp he

/-! ## Section 3: Alphabet Independence (`Lemmas 7-8`, `[LhoteMS19-P2-4]`) and `Corollary 9` -/

/-- **Lemma 7 (`LhoteMS19`):** restriction along `iota : A1 -> A2` preserves `Rec V`. -/
theorem lemma7_restrict_rec {V : FinSemigroup -> Prop}
    {A1 A2 : Type} [DecidableEq A1] [FinType A1] [DecidableEq A2] [FinType A2]
    (iota : A1 -> A2) {L2 : PosLang A2} (hL2 : Rec V L2) :
    Rec V (preimageLetterLang iota L2) :=
  rec_preimageLetterLang iota hL2

/-- Restricting an embedded language along an injective map recovers the original language. -/
theorem preimageLetterLang_embedLang {A1 A2 : Type} {iota : A1 -> A2}
    (hinj : forall x y, iota x = iota y -> x = y) (L1 : PosLang A1) :
    preimageLetterLang iota (embedLang iota L1) = L1 := by
  apply PosLang.ext
  intro w
  simp only [preimageLetterLang, embedLang]
  constructor
  . intro h
    match h with
    | Exists.intro u (And.intro hmap hu) =>
      have huw : u = w := list_map_inj hinj hmap
      rw [<- huw]
      exact hu
  . intro hw
    exact Exists.intro w (And.intro rfl hw)

/-- Partial inverse lookup for an injective map `iota : A1 -> A2` over a finite list. -/
def findPreimage {A1 A2 : Type} [DecidableEq A2] (iota : A1 -> A2) : List A1 -> A2 -> Option A1
  | [], _ => none
  | a :: xs, b => if iota a = b then some a else findPreimage iota xs b

/-- If `findPreimage` returns `some a`, then `iota a = b`. -/
theorem findPreimage_some {A1 A2 : Type} [DecidableEq A2] (iota : A1 -> A2) :
    forall (xs : List A1) (b : A2) (a : A1),
      findPreimage iota xs b = some a -> iota a = b
  | [], _, _, h => by cases h
  | x :: xs, b, a, h => by
      simp only [findPreimage] at h
      by_cases hxb : iota x = b
      . simp [hxb] at h
        rw [<- h]
        exact hxb
      . simp [hxb] at h
        exact findPreimage_some iota xs b a h

/-- If `a` is in `xs` and `iota` is injective, `findPreimage iota xs (iota a) = some a`. -/
theorem findPreimage_self {A1 A2 : Type} [DecidableEq A2] {iota : A1 -> A2}
    (hinj : forall x y, iota x = iota y -> x = y) :
    forall (xs : List A1) (a : A1),
      Membership.mem xs a -> findPreimage iota xs (iota a) = some a
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, a, h => by
      simp only [findPreimage]
      by_cases hxa : iota x = iota a
      . have heq := hinj x a hxa
        simp [heq]
      . have ha : Membership.mem xs a := by
          rcases List.mem_cons.mp h with rfl | hmem
          . exact absurd rfl hxa
          . exact hmem
        simp [hxa, findPreimage_self hinj xs a ha]

/-- **Lemma 8 (`LhoteMS19`, `[LhoteMS19-P2-4]`):** embedding `L1 subset A1^+` into `A2^+`
    via injective `iota : A1 -> A2` preserves `Rec V`, using dummy `s0 in S1` outside
    `iota(A1)` and covering `A1 = Empty`. -/
theorem lemma8_embed_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    {A1 A2 : Type} [DecidableEq A1] [F1 : FinType A1] [DecidableEq A2] [FinType A2]
    (iota : A1 -> A2) (hinj : forall x y, iota x = iota y -> x = y)
    {L1 : PosLang A1} (hL1 : Rec V L1) :
    Rec V (embedLang iota L1) := by
  have h2 : V semigroup2Max := lemma6_semigroup2Max_in_variety hPV hV hunif
  match hL1 with
  | Exists.intro S1 (And.intro hVS1 (Exists.intro alpha1 (Exists.intro T1 hrec1))) =>
    match List.exists_mem_of_ne_nil S1.fin.elems S1.nonempty with
    | Exists.intro s0 _ =>
      let beta : A2 -> Prod S1.carrier Bool := fun b =>
        match findPreimage iota F1.elems b with
        | some a => (alpha1 a, false)
        | none => (s0, true)
      let T2 : Prod S1.carrier Bool -> Prop := fun p => T1 p.1 /\ p.2 = false
      refine Exists.intro (prodFinSemigroup S1 semigroup2Max)
        (And.intro (hPV.prod S1 semigroup2Max hVS1 h2) (Exists.intro beta (Exists.intro T2 ?_)))
      let S12 := prodFinSemigroup S1 semigroup2Max
      have heval_map : forall u : List A1,
          evalOpt S12 beta (u.map iota) =
            match evalOpt S1 alpha1 u with
            | some s => some (s, false)
            | none => none := by
        intro u
        induction u with
        | nil => rfl
        | cons a us ih =>
            simp only [List.map_cons, evalOpt, beta, findPreimage_self hinj F1.elems a (F1.complete a)]
            rw [ih]
            cases hu : evalOpt S1 alpha1 us with
            | none => rfl
            | some s => rfl
      have heval_iff : forall w : List A2,
          optMem T2 (evalOpt S12 beta w) <-> Exists fun u : List A1 => u.map iota = w /\ L1.mem u := by
        intro w
        constructor
        . intro hw
          have hmem_pre : forall x, Membership.mem w x ->
              Exists fun a : A1 => findPreimage iota F1.elems x = some a := by
            suffices hs : forall (ws : List A2) (s1 : S1.carrier),
                evalOpt S12 beta ws = some (s1, false) ->
                forall x, Membership.mem ws x ->
                  Exists fun a : A1 => findPreimage iota F1.elems x = some a by
              cases hev : evalOpt S12 beta w with
              | none => rw [hev] at hw; exact False.elim hw
              | some p =>
                  rw [hev] at hw
                  cases hp2 : p.2 with
                  | true => simp [T2, optMem, hp2] at hw
                  | false =>
                      have hp : p = (p.1, false) := Prod.ext rfl hp2
                      rw [hp] at hev
                      exact hs w p.1 hev
            intro ws
            induction ws with
            | nil => intro s1 hev; simp [evalOpt] at hev
            | cons x xs ih =>
                intro s1 hev y hy
                simp only [evalOpt] at hev
                cases hfp : findPreimage iota F1.elems x with
                | none =>
                    simp only [beta, hfp] at hev
                    cases hxs : evalOpt S12 beta xs with
                    | none =>
                        rw [hxs] at hev
                        simp only [optMul] at hev
                        cases hev
                    | some q =>
                        rw [hxs] at hev
                        simp only [optMul, S12, prodFinSemigroup, semigroup2Max] at hev
                        have heq2 := congrArg (fun p : Prod S1.carrier Bool => p.2) (Option.some.inj hev)
                        simp at heq2
                | some ax =>
                    rcases List.mem_cons.mp hy with rfl | hmemxs
                    . exact Exists.intro ax hfp
                    . cases hxs : evalOpt S12 beta xs with
                      | none =>
                          have hxs_nil : xs = [] := (evalOpt_eq_none_iff S12 beta xs).mp hxs
                          rw [hxs_nil] at hmemxs
                          exact absurd hmemxs List.not_mem_nil
                      | some q =>
                          rw [hxs] at hev
                          simp only [beta, hfp, optMul, S12, prodFinSemigroup, semigroup2Max] at hev
                          have hq2 : q.2 = false :=
                            congrArg (fun p : Prod S1.carrier Bool => p.2) (Option.some.inj hev)
                          have hq : q = (q.1, false) := Prod.ext rfl hq2
                          rw [hq] at hxs
                          exact ih q.1 hxs y hmemxs
          have hlift : Exists fun u : List A1 => u.map iota = w := by
            clear hw
            induction w with
            | nil => exact Exists.intro [] rfl
            | cons x xs ih =>
                match hmem_pre x List.mem_cons_self with
                | Exists.intro ax hax =>
                  match ih (fun y hy => hmem_pre y (List.mem_cons_of_mem x hy)) with
                  | Exists.intro us hus =>
                    refine Exists.intro (ax :: us) ?_
                    simp [findPreimage_some iota F1.elems x ax hax, hus]
          match hlift with
          | Exists.intro u hu =>
            refine Exists.intro u (And.intro hu ?_)
            rw [<- hu, heval_map u] at hw
            rw [hrec1 u]
            cases heu : evalOpt S1 alpha1 u with
            | none => rw [heu] at hw; exact False.elim hw
            | some su =>
                rw [heu] at hw
                simp only [optMem, T2] at hw
                exact hw.1
        . intro h
          match h with
          | Exists.intro u (And.intro hu hmemu) =>
            rw [<- hu, heval_map u]
            rw [hrec1 u] at hmemu
            cases heu : evalOpt S1 alpha1 u with
            | none => rw [heu] at hmemu; exact False.elim hmemu
            | some su =>
                rw [heu] at hmemu
                simp only [optMem] at hmemu
                exact And.intro hmemu rfl
      intro w
      exact (heval_iff w).symm

/-- Explicit `A1 = Empty` specialization of `Lemma 8` (`[LhoteMS19-P2-4]`): any language over
    the empty alphabet embeds into `A2` as `emptyLang A2 in Rec V`. -/
theorem lemma8_empty_alphabet_guard {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    {A2 : Type} [DecidableEq A2] [FinType A2] (L1 : PosLang Empty) (hL1 : Rec V L1) :
    Rec V (embedLang (@Empty.elim A2) L1) :=
  lemma8_embed_rec hPV hV hunif (@Empty.elim A2) (fun x => nomatch x) hL1

/-- Language `[exists a]_A` of nonempty words over `A` containing at least one `a`. -/
def existsLetterLang (A : Type) (a : A) : PosLang A where
  mem := fun w => Not (w = []) /\ Membership.mem w a
  nonempty := fun h => h.1

/-- **Corollary 9(a) (`LhoteMS19`):** `[exists a]_A in Rec V`. -/
theorem corollary9_existsLetter_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    {A : Type} [DecidableEq A] [FinType A] (a : A) :
    Rec V (existsLetterLang A a) := by
  have hsub : Rec V (subsetPlusLang (fun x : A => Not (x = a))) :=
    lemma6_subsetPlus_in_rec hPV hV hunif (fun x => Not (x = a))
  have hcompl := rec_complLang hsub
  refine rec_of_ext (fun w => ?_) hcompl
  simp only [complLang, subsetPlusLang, existsLetterLang]
  constructor
  . intro h
    refine And.intro h.1 ?_
    by_cases ha : Membership.mem w a
    . exact ha
    . exfalso
      apply h.2
      refine And.intro h.1 ?_
      intro x hx heq
      subst heq
      exact ha hx
  . intro h
    refine And.intro h.1 ?_
    intro hc
    exact hc.2 a h.2 rfl

/-- Full-alphabet occurrence language `A^oplus`: every letter of `A` appears in `w`. -/
def allLettersLang (A : Type) [F : FinType A] : PosLang A :=
  listInterLang A (F.elems.map (existsLetterLang A))

/-- Membership characterization of `allLettersLang A`. -/
theorem mem_allLettersLang {A : Type} [F : FinType A] {w : List A} :
    (allLettersLang A).mem w <-> (Not (w = []) /\ forall a : A, Membership.mem w a) := by
  simp only [allLettersLang, mem_listInterLang, List.mem_map]
  constructor
  . intro h
    refine And.intro h.1 ?_
    intro a
    exact (h.2 (existsLetterLang A a) (Exists.intro a (And.intro (F.complete a) rfl))).2
  . intro h
    refine And.intro h.1 ?_
    intro L hL
    match hL with
    | Exists.intro a (And.intro _ ha) =>
      rw [<- ha]
      exact And.intro h.1 (h.2 a)

/-- **Corollary 9(b) (`LhoteMS19`):** `A^oplus in Rec V`. -/
theorem corollary9_allLetters_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    (A : Type) [DecidableEq A] [F : FinType A] :
    Rec V (allLettersLang A) := by
  apply rec_listInterLang hPV hV
  intro L hL
  simp only [List.mem_map] at hL
  match hL with
  | Exists.intro a (And.intro _ ha) =>
    rw [<- ha]
    exact corollary9_existsLetter_rec hPV hV hunif a

/-- Sub-alphabet `C^oplus` embedded inside `A^+`: all letters in `w` satisfy `P`,
    and every letter satisfying `P` appears in `w`. -/
def subsetAllLettersLang (A : Type) (P : A -> Prop) : PosLang A where
  mem := fun w => Not (w = []) /\ (forall x, Membership.mem w x -> P x) /\
    (forall x, P x -> Membership.mem w x)
  nonempty := fun h => h.1

/-- Membership in `subsetAllLettersLang A P` belongs to `Rec V`. -/
theorem corollary9_subsetAllLetters_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    (A : Type) [DecidableEq A] [F : FinType A] (P : A -> Prop) [DecidablePred P] :
    Rec V (subsetAllLettersLang A P) := by
  let L_sub := subsetPlusLang P
  let L_req := listInterLang A
    ((F.elems.filter (fun a => decide (P a))).map (existsLetterLang A))
  have hL_sub : Rec V L_sub := lemma6_subsetPlus_in_rec hPV hV hunif P
  have hL_req : Rec V L_req := by
    apply rec_listInterLang hPV hV
    intro L hL
    simp only [List.mem_map] at hL
    match hL with
    | Exists.intro a (And.intro _ ha) =>
      rw [<- ha]
      exact corollary9_existsLetter_rec hPV hV hunif a
  refine rec_of_ext (fun w => ?_) (rec_interLang hPV hL_sub hL_req)
  simp only [interLang, L_sub, L_req, subsetPlusLang, mem_listInterLang, List.mem_map,
    List.mem_filter, decide_eq_true_eq, subsetAllLettersLang]
  constructor
  . intro h
    refine And.intro h.1.1 (And.intro h.1.2 ?_)
    intro x hx
    have hex := h.2.2 (existsLetterLang A x)
      (Exists.intro x (And.intro (And.intro (F.complete x) hx) rfl))
    exact hex.2
  . intro h
    refine And.intro (And.intro h.1 h.2.1) (And.intro h.1 ?_)
    intro L hL
    match hL with
    | Exists.intro a (And.intro ha hLa) =>
      rw [<- hLa]
      exact And.intro h.1 (h.2.2 a ha.2)

/-! ## Section 4: Lexicographic Self-Uniformisation of `REG` (`Section 2`) -/

/-- Decidable equality on bit-vectors `Fin n -> Bool`. -/
instance finBoolDecEq : (n : Nat) -> DecidableEq (Fin n -> Bool)
  | 0, _, _ => isTrue (funext (fun i => Fin.elim0 i))
  | n + 1, f, g =>
      match inferInstanceAs (Decidable (f 0 = g 0)),
            finBoolDecEq n (fun i => f i.succ) (fun i => g i.succ) with
      | isTrue h0, isTrue ht => isTrue (funext (fun i => Fin.cases h0 (fun j => congrFun ht j) i))
      | isFalse h0, _ => isFalse (fun heq => h0 (congrFun heq 0))
      | _, isFalse ht => isFalse (fun heq => ht (funext (fun j => congrFun heq j.succ)))

/-- Prepend a fixed `Bool` at index `0` on `Fin n -> Bool`. -/
def consFinBool {n : Nat} (b : Bool) (f : Fin n -> Bool) : Fin (n + 1) -> Bool :=
  fun i => Fin.cases b f i

/-- `consFinBool b` is injective. -/
theorem consFinBool_inj {n : Nat} (b : Bool) {f g : Fin n -> Bool}
    (h : consFinBool b f = consFinBool b g) : f = g :=
  funext (fun j => congrFun h j.succ)

/-- Finite enumeration of `Fin n -> Bool`. -/
instance instFinTypeFinBool : (n : Nat) -> FinType (Fin n -> Bool)
  | 0 => {
      elems := [fun i => Fin.elim0 i]
      nodup := by simp
      complete := fun _ => by
        simp only [List.mem_singleton]
        exact funext (fun i => Fin.elim0 i)
    }
  | n + 1 =>
      let prev := instFinTypeFinBool n
      {
        elems := prev.elems.map (consFinBool false) ++ prev.elems.map (consFinBool true)
        nodup := by
          apply List.nodup_append.mpr
          refine And.intro (nodup_map_inj (fun _ _ => consFinBool_inj false) prev.nodup) ?_
          refine And.intro (nodup_map_inj (fun _ _ => consFinBool_inj true) prev.nodup) ?_
          intro x hx y hy hxy
          simp only [List.mem_map] at hx hy
          match hx, hy with
          | Exists.intro _ (And.intro _ hf), Exists.intro _ (And.intro _ hg) =>
            rw [<- hf, <- hg] at hxy
            have h0 := congrFun hxy 0
            simp [consFinBool] at h0
        complete := fun f => by
          have hf_sub : Membership.mem prev.elems (fun j => f j.succ) := prev.complete _
          have hrecon : forall b : Bool, f 0 = b -> consFinBool b (fun j => f j.succ) = f := by
            intro b hb
            exact funext (fun i => Fin.cases hb.symm (fun _ => rfl) i)
          cases hb : f 0 with
          | false =>
              simp only [List.mem_append, List.mem_map]
              exact Or.inl (Exists.intro (fun j => f j.succ) (And.intro hf_sub (hrecon false hb)))
          | true =>
              simp only [List.mem_append, List.mem_map]
              exact Or.inr (Exists.intro (fun j => f j.succ) (And.intro hf_sub (hrecon true hb)))
      }

/-- Position index of an element in a list. -/
def idxOfList {alpha : Type} [DecidableEq alpha] : List alpha -> alpha -> Nat
  | [], _ => 0
  | a :: xs, x => if a = x then 0 else 1 + idxOfList xs x

/-- `idxOfList` is injective on elements of the list. -/
theorem idxOfList_inj_of_mem {alpha : Type} [DecidableEq alpha] :
    forall {xs : List alpha} {a b : alpha},
      Membership.mem xs a -> Membership.mem xs b -> idxOfList xs a = idxOfList xs b -> a = b
  | [], _, _, ha, _, _ => absurd ha List.not_mem_nil
  | c :: xs, a, b, ha, hb, heq => by
      simp only [idxOfList] at heq
      by_cases hca : c = a
      . subst hca
        by_cases hcb : c = b
        . exact hcb
        . simp [hcb] at heq
          omega
      . by_cases hcb : c = b
        . subst hcb
          simp [hca] at heq
        . simp [hca, hcb] at heq
          have ha' : Membership.mem xs a := by
            rcases List.mem_cons.mp ha with rfl | hmem
            . exact absurd rfl hca
            . exact hmem
          have hb' : Membership.mem xs b := by
            rcases List.mem_cons.mp hb with rfl | hmem
            . exact absurd rfl hcb
            . exact hmem
          exact idxOfList_inj_of_mem ha' hb' (by omega)

/-- Lexicographic strict order on words over `B` induced by `idx : B -> Nat`. -/
def lexLt {B : Type} (idx : B -> Nat) : List B -> List B -> Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys =>
      if idx a < idx b then true
      else if idx b < idx a then false
      else lexLt idx xs ys

/-- `lexLt` is irreflexive. -/
theorem lexLt_irrefl {B : Type} (idx : B -> Nat) : forall xs : List B, lexLt idx xs xs = false
  | [] => rfl
  | a :: xs => by
      have hlt : Not (idx a < idx a) := Nat.lt_irrefl _
      simp [lexLt, hlt, lexLt_irrefl idx xs]

/-- `lexLt` is transitive. -/
theorem lexLt_trans {B : Type} (idx : B -> Nat) :
    forall xs ys zs : List B, lexLt idx xs ys = true -> lexLt idx ys zs = true -> lexLt idx xs zs = true
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | a :: xs, b :: ys, c :: zs, h1, h2 => by
      simp only [lexLt] at h1 h2
      by_cases hab : idx a < idx b <;> by_cases hbc : idx b < idx c
      . simp [lexLt, Nat.lt_trans hab hbc]
      . have hcb : Not (idx c < idx b) := by simp [hbc] at h2; exact Nat.not_lt_of_ge h2.1
        have hbc_eq : idx b = idx c := by omega
        simp only [lexLt]; rw [<- hbc_eq]; simp [hab]
      . have hba : Not (idx b < idx a) := by simp [hab] at h1; exact Nat.not_lt_of_ge h1.1
        have hab_eq : idx a = idx b := by omega
        simp only [lexLt]; rw [hab_eq]; simp [hbc]
      . have hba : Not (idx b < idx a) := by simp [hab] at h1; exact Nat.not_lt_of_ge h1.1
        have hcb : Not (idx c < idx b) := by simp [hbc] at h2; exact Nat.not_lt_of_ge h2.1
        have heq1 : idx a = idx b := by omega
        have heq2 : idx b = idx c := by omega
        simp only [lexLt]; rw [heq1, heq2]
        simp only [Nat.lt_irrefl, ite_false]
        simp [hab, hba] at h1; simp [hbc, hcb] at h2
        exact lexLt_trans idx xs ys zs h1 h2

/-- Trichotomy of `lexLt` when `idx` is injective on `B`. -/
theorem lexLt_trichotomy {B : Type} (idx : B -> Nat) (hinj : forall a b, idx a = idx b -> a = b) :
    forall xs ys : List B, xs = ys \/ lexLt idx xs ys = true \/ lexLt idx ys xs = true
  | [], [] => Or.inl rfl
  | [], _ :: _ => Or.inr (Or.inl rfl)
  | _ :: _, [] => Or.inr (Or.inr rfl)
  | a :: xs, b :: ys => by
      by_cases hab : idx a < idx b
      . exact Or.inr (Or.inl (by simp [lexLt, hab]))
      . by_cases hba : idx b < idx a
        . exact Or.inr (Or.inr (by simp [lexLt, hba]))
        . have heq : a = b := hinj a b (by omega)
          subst heq
          rcases lexLt_trichotomy idx hinj xs ys with h | h | h
          . exact Or.inl (congrArg (fun t => a :: t) h)
          . exact Or.inr (Or.inl (by simp [lexLt, h]))
          . exact Or.inr (Or.inr (by simp [lexLt, h]))

/-- All words of fixed length `n` over a finite alphabet `B`. -/
def allWords (B : Type) [F : FinType B] : Nat -> List (List B)
  | 0 => [[]]
  | n + 1 => F.elems.flatMap (fun b => (allWords B n).map (fun t => b :: t))

/-- Membership in `allWords B n` characterizes `List B` of length `n`. -/
theorem mem_allWords_iff {B : Type} [F : FinType B] :
    forall (n : Nat) (pi : List B), Membership.mem (allWords B n) pi <-> pi.length = n
  | 0, [] => by simp [allWords]
  | 0, _ :: _ => by simp [allWords]
  | n + 1, [] => by simp [allWords]
  | n + 1, b :: pi => by
      simp only [allWords, List.mem_flatMap, List.mem_map, List.length_cons]
      rw [Nat.add_right_cancel_iff]
      constructor
      . intro h
        match h with
        | Exists.intro b' (And.intro _ (Exists.intro pi' (And.intro hmem heq))) =>
          have hpi : pi = pi' := (List.cons.inj heq).2.symm
          rw [hpi]
          exact (mem_allWords_iff n pi').mp hmem
      . intro hlen
        exact Exists.intro b (And.intro (F.complete b)
          (Exists.intro pi (And.intro ((mem_allWords_iff n pi).mpr hlen) rfl)))

/-- Minimum-element selection in a finite list under strict total order `lexLt`. -/
theorem exists_lexMin_in_list {B : Type} (idx : B -> Nat)
    (hinj : forall a b, idx a = idx b -> a = b) (P : List B -> Prop) :
    forall L : List (List B), (Exists fun pi => Membership.mem L pi /\ P pi) ->
      Exists fun pi => Membership.mem L pi /\ P pi /\
        forall pi', Membership.mem L pi' -> P pi' -> lexLt idx pi' pi = false
  | [], h => by match h with | Exists.intro _ (And.intro hm _) => exact absurd hm List.not_mem_nil
  | x :: xs, h => by
      by_cases hex : Exists fun pi => Membership.mem xs pi /\ P pi
      . match exists_lexMin_in_list idx hinj P xs hex with
        | Exists.intro y (And.intro hymem (And.intro hyP hymin)) =>
          by_cases hxP : P x
          . rcases lexLt_trichotomy idx hinj x y with rfl | hxy | hyx
            . refine Exists.intro x (And.intro List.mem_cons_self (And.intro hxP fun pi' hmem' hP' => ?_))
              rcases List.mem_cons.mp hmem' with rfl | hmemxs
              . exact lexLt_irrefl idx pi'
              . exact hymin pi' hmemxs hP'
            . refine Exists.intro x (And.intro List.mem_cons_self (And.intro hxP fun pi' hmem' hP' => ?_))
              rcases List.mem_cons.mp hmem' with rfl | hmemxs
              . exact lexLt_irrefl idx pi'
              . by_cases hlt : lexLt idx pi' x = true
                . have hf := hymin pi' hmemxs hP'; rw [lexLt_trans idx pi' x y hlt hxy] at hf; cases hf
                . cases hval : lexLt idx pi' x with | false => rfl | true => exact absurd hval hlt
            . refine Exists.intro y (And.intro (List.mem_cons_of_mem x hymem) (And.intro hyP fun pi' hmem' hP' => ?_))
              rcases List.mem_cons.mp hmem' with rfl | hmemxs
              . by_cases hlt : lexLt idx pi' y = true
                . have hself := lexLt_trans idx pi' y pi' hlt hyx; rw [lexLt_irrefl idx pi'] at hself; cases hself
                . cases hval : lexLt idx pi' y with | false => rfl | true => exact absurd hval hlt
              . exact hymin pi' hmemxs hP'
          . refine Exists.intro y (And.intro (List.mem_cons_of_mem x hymem) (And.intro hyP fun pi' hmem' hP' => ?_))
            rcases List.mem_cons.mp hmem' with rfl | hmemxs
            . exact absurd hP' hxP
            . exact hymin pi' hmemxs hP'
      . have hxP : P x := by
          match h with
          | Exists.intro pi (And.intro hmem hP) =>
            rcases List.mem_cons.mp hmem with rfl | hmemxs
            . exact hP
            . exact absurd (Exists.intro pi (And.intro hmemxs hP)) hex
        refine Exists.intro x (And.intro List.mem_cons_self (And.intro hxP fun pi' hmem' hP' => ?_))
        rcases List.mem_cons.mp hmem' with rfl | hmemxs
        . exact lexLt_irrefl idx pi'
        . exact absurd (Exists.intro pi' (And.intro hmemxs hP')) hex

/-- In a `Nodup` list, distinct indices carry distinct elements. -/
theorem nodup_getElem_inj {alpha : Type} :
    forall {xs : List alpha}, xs.Nodup ->
      forall {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
        xs[i]'hi = xs[j]'hj -> i = j
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | a :: xs, hnd, 0, j + 1, _, hj, heq => by
      have hp := List.nodup_cons.mp hnd
      have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
      have hmem : Membership.mem xs a := by
        have hget : a = xs[j] := heq
        rw [hget]
        exact List.getElem_mem hj'
      exact absurd hmem hp.1
  | a :: xs, hnd, i + 1, 0, hi, _, heq => by
      have hp := List.nodup_cons.mp hnd
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have hmem : Membership.mem xs a := by
        have hget : xs[i] = a := heq
        rw [<- hget]
        exact List.getElem_mem hi'
      exact absurd hmem hp.1
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
      have hp := List.nodup_cons.mp hnd
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
      exact congrArg Nat.succ (nodup_getElem_inj hp.2 hi' hj' heq)

/-- Semantic predicate represented by a bitmask `U : Fin n -> Bool` over `S.fin.elems`. -/
def maskSem (S : FinSemigroup) (U : Fin S.fin.elems.length -> Bool) (s : S.carrier) : Prop :=
  Exists fun i : Fin S.fin.elems.length => S.fin.elems[i] = s /\ U i = true

/-- Semantic equivalence between `S.fin.elems[k]` membership and `maskSem`. -/
theorem maskSem_getElem (S : FinSemigroup) (U : Fin S.fin.elems.length -> Bool)
    (k : Fin S.fin.elems.length) : maskSem S U S.fin.elems[k] <-> U k = true := by
  constructor
  . intro h
    match h with
    | Exists.intro j (And.intro hj hjt) =>
      have hij : j = k := Fin.ext (nodup_getElem_inj S.fin.nodup j.2 k.2 hj)
      rw [<- hij]; exact hjt
  . intro hk; exact Exists.intro k (And.intro rfl hk)

/-- Two bitmasks with identical semantics are extensionally equal. -/
theorem maskSem_ext (S : FinSemigroup) {U V : Fin S.fin.elems.length -> Bool}
    (h : forall s, maskSem S U s <-> maskSem S V s) : U = V := by
  funext i
  exact Bool.eq_iff_iff.mpr ((maskSem_getElem S U i).symm.trans ((h S.fin.elems[i]).trans (maskSem_getElem S V i)))

/-- Union of two semigroup bitmasks. -/
def maskUnion {n : Nat} (U V : Fin n -> Bool) : Fin n -> Bool := fun k => U k || V k

/-- Product of two semigroup bitmasks `{ u * v | u in U, v in V }`. -/
def maskMul (S : FinSemigroup) (U V : Fin S.fin.elems.length -> Bool) :
    Fin S.fin.elems.length -> Bool :=
  fun k => (List.finRange S.fin.elems.length).any fun i =>
    U i && (List.finRange S.fin.elems.length).any fun j =>
      V j && decide (S.mul S.fin.elems[i] S.fin.elems[j] = S.fin.elems[k])

/-- Left-translation `{ s * u | u in U }` of a semigroup bitmask. -/
def maskMulLeft (S : FinSemigroup) (s : S.carrier) (U : Fin S.fin.elems.length -> Bool) :
    Fin S.fin.elems.length -> Bool :=
  fun k => (List.finRange S.fin.elems.length).any fun i =>
    U i && decide (S.mul s S.fin.elems[i] = S.fin.elems[k])

/-- Semantic characterization of `maskUnion`. -/
theorem maskSem_union (S : FinSemigroup) (U V : Fin S.fin.elems.length -> Bool) (x : S.carrier) :
    maskSem S (maskUnion U V) x <-> maskSem S U x \/ maskSem S V x := by
  constructor
  . intro h
    match h with
    | Exists.intro k (And.intro hk hUV) =>
      simp only [maskUnion, Bool.or_eq_true] at hUV
      cases hUV with
      | inl hU => exact Or.inl (Exists.intro k (And.intro hk hU))
      | inr hV => exact Or.inr (Exists.intro k (And.intro hk hV))
  . intro h
    cases h with
    | inl hU => match hU with
      | Exists.intro k (And.intro hk ht) => exact Exists.intro k (And.intro hk (by simp [maskUnion, ht]))
    | inr hV => match hV with
      | Exists.intro k (And.intro hk ht) => exact Exists.intro k (And.intro hk (by simp [maskUnion, ht]))

/-- Index lookup of any `x : S.carrier` inside `S.fin.elems`. -/
theorem exists_fin_getElem (S : FinSemigroup) (x : S.carrier) :
    Exists fun k : Fin S.fin.elems.length => S.fin.elems[k] = x := by
  match List.getElem_of_mem (S.fin.complete x) with
  | Exists.intro i (Exists.intro hi heq) =>
    exact Exists.intro (Fin.mk i hi) heq

/-- Semantic characterization of `maskMul`. -/
theorem maskSem_mul (S : FinSemigroup) (U V : Fin S.fin.elems.length -> Bool) (x : S.carrier) :
    maskSem S (maskMul S U V) x <->
      Exists fun u => Exists fun v => maskSem S U u /\ maskSem S V v /\ S.mul u v = x := by
  match exists_fin_getElem S x with
  | Exists.intro kx hkx =>
    subst hkx
    simp only [maskSem_getElem, maskMul, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    . intro h
      match h with
      | Exists.intro i (And.intro hi (Exists.intro j (And.intro hj hmul))) =>
        exact Exists.intro S.fin.elems[i] (Exists.intro S.fin.elems[j]
          (And.intro ((maskSem_getElem S U i).mpr hi)
            (And.intro ((maskSem_getElem S V j).mpr hj) hmul)))
    . intro h
      match h with
      | Exists.intro u (Exists.intro v (And.intro (Exists.intro i (And.intro hiu hi))
          (And.intro (Exists.intro j (And.intro hjv hj)) hmul))) =>
        rw [<- hiu, <- hjv] at hmul
        exact Exists.intro i (And.intro hi (Exists.intro j (And.intro hj hmul)))

/-- Semantic characterization of `maskMulLeft`. -/
theorem maskSem_mulLeft (S : FinSemigroup) (s : S.carrier)
    (U : Fin S.fin.elems.length -> Bool) (x : S.carrier) :
    maskSem S (maskMulLeft S s U) x <-> Exists fun u => maskSem S U u /\ S.mul s u = x := by
  match exists_fin_getElem S x with
  | Exists.intro kx hkx =>
    subst hkx
    simp only [maskSem_getElem, maskMulLeft, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    . intro h
      match h with
      | Exists.intro i (And.intro hi hmul) =>
        exact Exists.intro S.fin.elems[i] (And.intro ((maskSem_getElem S U i).mpr hi) hmul)
    . intro h
      match h with
      | Exists.intro u (And.intro (Exists.intro i (And.intro hiu hi)) hmul) =>
        rw [<- hiu] at hmul
        exact Exists.intro i (And.intro hi hmul)

/-- Multiplication for the lexicographic witness-tracking semigroup over `S`. -/
def lexMinMul (S : FinSemigroup)
    (x y : Prod S.carrier (Prod (Fin S.fin.elems.length -> Bool) (Fin S.fin.elems.length -> Bool))) :
    Prod S.carrier (Prod (Fin S.fin.elems.length -> Bool) (Fin S.fin.elems.length -> Bool)) :=
  (S.mul x.1 y.1,
    (maskUnion (maskMul S x.2.1 y.2.2) (maskMulLeft S x.1 y.2.1), maskMul S x.2.2 y.2.2))

/-- Associativity of `lexMinMul`. -/
theorem lexMinMul_assoc (S : FinSemigroup) (x y z :
    Prod S.carrier (Prod (Fin S.fin.elems.length -> Bool) (Fin S.fin.elems.length -> Bool))) :
    lexMinMul S (lexMinMul S x y) z = lexMinMul S x (lexMinMul S y z) := by
  refine Prod.ext (S.mul_assoc x.1 y.1 z.1) (Prod.ext (maskSem_ext S fun w => ?_) (maskSem_ext S fun w => ?_))
  . simp only [lexMinMul, maskSem_union, maskSem_mul, maskSem_mulLeft]
    constructor
    . intro h
      cases h with
      | inl hl =>
          match hl with
          | Exists.intro u (Exists.intro v (And.intro huv1 (And.intro hv3 huv))) =>
            cases huv1 with
            | inl ha =>
                match ha with
                | Exists.intro u1 (Exists.intro v2 (And.intro hu1 (And.intro hv2 huv12))) =>
                  refine Or.inl (Exists.intro u1 (Exists.intro (S.mul v2 v) (And.intro hu1
                    (And.intro (Exists.intro v2 (Exists.intro v (And.intro hv2 (And.intro hv3 rfl)))) ?_))))
                  rw [<- S.mul_assoc, huv12, huv]
            | inr hb =>
                match hb with
                | Exists.intro u2 (And.intro hu2 hsu2) =>
                  refine Or.inr (Exists.intro (S.mul u2 v) (And.intro (Or.inl (Exists.intro u2
                    (Exists.intro v (And.intro hu2 (And.intro hv3 rfl))))) ?_))
                  rw [<- S.mul_assoc, hsu2, huv]
      | inr hr =>
          match hr with
          | Exists.intro u (And.intro hu hsu) =>
            refine Or.inr (Exists.intro (S.mul y.1 u) (And.intro (Or.inr (Exists.intro u
              (And.intro hu rfl))) ?_))
            rw [<- S.mul_assoc, hsu]
    . intro h
      cases h with
      | inl hl =>
          match hl with
          | Exists.intro u1 (Exists.intro v (And.intro hu1 (And.intro (Exists.intro v2 (Exists.intro v3
              (And.intro hv2 (And.intro hv3 hv23)))) huv))) =>
            refine Or.inl (Exists.intro (S.mul u1 v2) (Exists.intro v3
              (And.intro (Or.inl (Exists.intro u1 (Exists.intro v2 (And.intro hu1 (And.intro hv2 rfl)))))
                (And.intro hv3 ?_))))
            rw [S.mul_assoc, hv23, huv]
      | inr hr =>
          match hr with
          | Exists.intro u (And.intro hyu hxu) =>
            cases hyu with
            | inl ha =>
                match ha with
                | Exists.intro u2 (Exists.intro v3 (And.intro hu2 (And.intro hv3 huv))) =>
                  refine Or.inl (Exists.intro (S.mul x.1 u2) (Exists.intro v3
                    (And.intro (Or.inr (Exists.intro u2 (And.intro hu2 rfl))) (And.intro hv3 ?_))))
                  rw [S.mul_assoc, huv, hxu]
            | inr hb =>
                match hb with
                | Exists.intro u3 (And.intro hu3 hyu3) =>
                  refine Or.inr (Exists.intro u3 (And.intro hu3 ?_))
                  rw [S.mul_assoc, hyu3, hxu]
  . simp only [lexMinMul, maskSem_mul]
    constructor
    . intro h
      match h with
      | Exists.intro u (Exists.intro v3 (And.intro (Exists.intro v1 (Exists.intro v2
          (And.intro hv1 (And.intro hv2 hv12)))) (And.intro hv3 huv))) =>
        refine Exists.intro v1 (Exists.intro (S.mul v2 v3) (And.intro hv1
          (And.intro (Exists.intro v2 (Exists.intro v3 (And.intro hv2 (And.intro hv3 rfl)))) ?_)))
        rw [<- S.mul_assoc, hv12, huv]
    . intro h
      match h with
      | Exists.intro v1 (Exists.intro u (And.intro hv1 (And.intro (Exists.intro v2 (Exists.intro v3
          (And.intro hv2 (And.intro hv3 hv23)))) huv))) =>
        refine Exists.intro (S.mul v1 v2) (Exists.intro v3 (And.intro (Exists.intro v1
          (Exists.intro v2 (And.intro hv1 (And.intro hv2 rfl)))) (And.intro hv3 ?_)))
        rw [S.mul_assoc, hv23, huv]

/-- Finite semigroup tracking `(eval, {eval(pi') | pi' < pi}, {eval(pi')})` over `S`. -/
def lexMinSemigroup (S : FinSemigroup) : FinSemigroup where
  carrier := Prod S.carrier (Prod (Fin S.fin.elems.length -> Bool) (Fin S.fin.elems.length -> Bool))
  decEq := inferInstance
  fin := inferInstance
  mul := lexMinMul S
  mul_assoc := lexMinMul_assoc S
  nonempty := by
    match List.exists_mem_of_ne_nil S.fin.elems S.nonempty with
    | Exists.intro s0 _ =>
      intro hnil
      let e0 : Prod S.carrier (Prod (Fin S.fin.elems.length -> Bool) (Fin S.fin.elems.length -> Bool)) :=
        (s0, (fun _ => false, fun _ => false))
      have hmem : Membership.mem (inferInstance : FinType _).elems e0 := FinType.complete e0
      rw [hnil] at hmem
      exact List.not_mem_nil hmem

/-- Letter homomorphism into `lexMinSemigroup S`. -/
def lexMinAlpha {A B : Type} [DecidableEq B] [FB : FinType B]
    (S : FinSemigroup) (alpha : Prod A B -> S.carrier) :
    Prod A B -> (lexMinSemigroup S).carrier :=
  fun p =>
    (alpha p,
      (fun k => FB.elems.any fun b' =>
        decide (idxOfList FB.elems b' < idxOfList FB.elems p.2) &&
          decide (alpha (p.1, b') = S.fin.elems[k]),
       fun k => FB.elems.any fun b' =>
        decide (alpha (p.1, b') = S.fin.elems[k])))

/-- Evaluation invariant for `lexMinSemigroup S`: tracks `eval(w, pi)` plus strict-smaller
    witnesses and all same-length witnesses. -/
theorem evalOpt_lexMin {A B : Type} [DecidableEq B] [FB : FinType B]
    (S : FinSemigroup) (alpha : Prod A B -> S.carrier) :
    forall (w : List A) (pi : List B),
      Not (w = []) -> w.length = pi.length ->
      Exists fun s : S.carrier =>
        Exists fun U : Fin S.fin.elems.length -> Bool =>
          Exists fun V : Fin S.fin.elems.length -> Bool =>
            evalOpt (lexMinSemigroup S) (lexMinAlpha S alpha) (w.zip pi) = some (s, (U, V)) /\
            evalOpt S alpha (w.zip pi) = some s /\
            (forall x, maskSem S U x <-> Exists fun pi' : List B =>
              pi'.length = w.length /\ lexLt (idxOfList FB.elems) pi' pi = true /\
              evalOpt S alpha (w.zip pi') = some x) /\
            (forall x, maskSem S V x <-> Exists fun pi' : List B =>
              pi'.length = w.length /\ evalOpt S alpha (w.zip pi') = some x)
  | [], _, hw, _ => absurd rfl hw
  | a :: xs, [], _, hlen => by simp at hlen
  | a :: xs, b :: ys, _, hlen => by
      cases xs with
      | nil =>
          cases ys with
          | nil =>
              refine Exists.intro (alpha (a, b))
                (Exists.intro (lexMinAlpha S alpha (a, b)).2.1
                  (Exists.intro (lexMinAlpha S alpha (a, b)).2.2 ?_))
              refine And.intro rfl (And.intro rfl (And.intro ?_ ?_))
              . intro x
                match exists_fin_getElem S x with
                | Exists.intro kx hkx =>
                  subst hkx
                  simp only [maskSem_getElem, lexMinAlpha, List.any_eq_true, Bool.and_eq_true,
                    decide_eq_true_eq]
                  constructor
                  . intro h
                    match h with
                    | Exists.intro b' (And.intro _ (And.intro hlt hval)) =>
                      refine Exists.intro [b'] (And.intro rfl (And.intro ?_ ?_))
                      . simp [lexLt, hlt]
                      . simp [evalOpt, optMul, hval]
                  . intro h
                    match h with
                    | Exists.intro pi' (And.intro hlen' (And.intro hlt hval)) =>
                      cases pi' with
                      | nil => simp at hlen'
                      | cons b' bs' =>
                          cases bs' with
                          | cons _ _ => simp at hlen'
                          | nil =>
                              simp only [lexLt] at hlt
                              by_cases hltb : idxOfList FB.elems b' < idxOfList FB.elems b
                              . simp only [List.zip_cons_cons, List.zip_nil_right, evalOpt, optMul] at hval
                                exact Exists.intro b'
                                  (And.intro (FB.complete b') (And.intro hltb (Option.some.inj hval)))
                              . simp [hltb] at hlt
              . intro x
                match exists_fin_getElem S x with
                | Exists.intro kx hkx =>
                  subst hkx
                  simp only [maskSem_getElem, lexMinAlpha, List.any_eq_true, decide_eq_true_eq]
                  constructor
                  . intro h
                    match h with
                    | Exists.intro b' (And.intro _ hval) =>
                      exact Exists.intro [b'] (And.intro rfl (by simp [evalOpt, optMul, hval]))
                  . intro h
                    match h with
                    | Exists.intro pi' (And.intro hlen' hval) =>
                      cases pi' with
                      | nil => simp at hlen'
                      | cons b' bs' =>
                          cases bs' with
                          | cons _ _ => simp at hlen'
                          | nil =>
                              simp only [List.zip_cons_cons, List.zip_nil_right, evalOpt, optMul] at hval
                              exact Exists.intro b' (And.intro (FB.complete b') (Option.some.inj hval))
          | cons _ _ => simp at hlen
      | cons x1 xs' =>
          cases ys with
          | nil => simp at hlen
          | cons y1 ys' =>
              have hlen' : (x1 :: xs').length = (y1 :: ys').length := Nat.succ_inj.mp hlen
              match evalOpt_lexMin S alpha (x1 :: xs') (y1 :: ys') (by simp) hlen' with
              | Exists.intro st (Exists.intro Ut (Exists.intro Vt
                  (And.intro hev_lm (And.intro hev_S (And.intro hUt hVt))))) =>
                let hd := lexMinAlpha S alpha (a, b)
                let res := lexMinMul S hd (st, (Ut, Vt))
                refine Exists.intro res.1 (Exists.intro res.2.1 (Exists.intro res.2.2 ?_))
                have hev_lm_full : evalOpt (lexMinSemigroup S) (lexMinAlpha S alpha)
                    ((a :: x1 :: xs').zip (b :: y1 :: ys')) = some res := by
                  change optMul (lexMinSemigroup S) (some hd)
                    (evalOpt (lexMinSemigroup S) (lexMinAlpha S alpha) ((x1 :: xs').zip (y1 :: ys'))) =
                    some res
                  rw [hev_lm]
                  rfl
                have hev_S_full : evalOpt S alpha ((a :: x1 :: xs').zip (b :: y1 :: ys')) =
                    some res.1 := by
                  change optMul S (some (alpha (a, b))) (evalOpt S alpha ((x1 :: xs').zip (y1 :: ys'))) =
                    some res.1
                  rw [hev_S]
                  rfl
                refine And.intro hev_lm_full (And.intro hev_S_full (And.intro ?_ ?_))
                . intro x
                  simp only [res, lexMinMul, maskSem_union, maskSem_mul, maskSem_mulLeft]
                  have hU1 : forall z, maskSem S hd.2.1 z <->
                      Exists fun b' : B => idxOfList FB.elems b' < idxOfList FB.elems b /\
                        alpha (a, b') = z := by
                    intro z
                    match exists_fin_getElem S z with
                    | Exists.intro kz hkz =>
                      subst hkz
                      simp only [maskSem_getElem, hd, lexMinAlpha, List.any_eq_true, Bool.and_eq_true,
                        decide_eq_true_eq]
                      constructor
                      . intro h
                        match h with
                        | Exists.intro b' (And.intro _ (And.intro h1 h2)) =>
                          exact Exists.intro b' (And.intro h1 h2)
                      . intro h
                        match h with
                        | Exists.intro b' (And.intro h1 h2) =>
                          exact Exists.intro b' (And.intro (FB.complete b') (And.intro h1 h2))
                  constructor
                  . intro h
                    cases h with
                    | inl hl => match hl with
                      | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv huv))) =>
                        match (hU1 u).mp hu, (hVt v).mp hv with
                        | Exists.intro b' (And.intro hlt hba), Exists.intro pis' (And.intro hplen hpe) =>
                          refine Exists.intro (b' :: pis')
                            (And.intro (by simp [hplen]) (And.intro (by simp [lexLt, hlt]) ?_))
                          simp only [List.zip_cons_cons, evalOpt, hpe, optMul, hba, huv]
                    | inr hr => match hr with
                      | Exists.intro u (And.intro hu hsu) =>
                        match (hUt u).mp hu with
                        | Exists.intro pis' (And.intro hplen (And.intro hplt hpe)) =>
                          refine Exists.intro (b :: pis') (And.intro (by simp [hplen])
                            (And.intro (by simp [lexLt, Nat.lt_irrefl, hplt]) ?_))
                          simp only [List.zip_cons_cons, evalOpt, hpe, optMul]
                          exact congrArg some hsu
                  . intro h
                    match h with
                    | Exists.intro pi' (And.intro hplen (And.intro hplt hpe)) =>
                      cases pi' with
                      | nil => simp at hplen
                      | cons b' pis' =>
                        have hplen' : pis'.length = (x1 :: xs').length := Nat.succ_inj.mp hplen
                        simp only [List.zip_cons_cons, evalOpt] at hpe
                        cases hps : evalOpt S alpha ((x1 :: xs').zip pis') with
                        | none =>
                            have hnil := (evalOpt_eq_none_iff S alpha ((x1 :: xs').zip pis')).mp hps
                            have hzl := @List.length_zip _ _ (x1 :: xs') pis'; rw [hnil] at hzl; simp [hplen'] at hzl
                        | some vs =>
                            rw [hps] at hpe; simp only [optMul, Option.some.injEq] at hpe; simp only [lexLt] at hplt
                            by_cases hlt : idxOfList FB.elems b' < idxOfList FB.elems b
                            . refine Or.inl (Exists.intro (alpha (a, b')) (Exists.intro vs ?_))
                              exact And.intro ((hU1 _).mpr (Exists.intro b' (And.intro hlt rfl)))
                                (And.intro ((hVt vs).mpr (Exists.intro pis' (And.intro hplen' hps))) hpe)
                            . simp only [hlt, ite_false] at hplt
                              by_cases hgt : idxOfList FB.elems b < idxOfList FB.elems b'
                              . simp [hgt] at hplt
                              . have hbb' : b' = b := idxOfList_inj_of_mem (FB.complete b') (FB.complete b) (by omega)
                                subst hbb'; simp only [hgt, ite_false] at hplt
                                exact Or.inr (Exists.intro vs (And.intro ((hUt vs).mpr
                                  (Exists.intro pis' (And.intro hplen' (And.intro hplt hps)))) hpe))
                . intro x; simp only [res, lexMinMul, maskSem_mul]
                  have hV1 : forall z, maskSem S hd.2.2 z <-> Exists fun b' : B => alpha (a, b') = z := by
                    intro z
                    match exists_fin_getElem S z with
                    | Exists.intro kz hkz =>
                      subst hkz; simp only [maskSem_getElem, hd, lexMinAlpha, List.any_eq_true, decide_eq_true_eq]
                      constructor
                      . intro h; match h with | Exists.intro b' (And.intro _ hb) => exact Exists.intro b' hb
                      . intro h; match h with
                        | Exists.intro b' hb => exact Exists.intro b' (And.intro (FB.complete b') hb)
                  constructor
                  . intro h
                    match h with
                    | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv huv))) =>
                      match (hV1 u).mp hu, (hVt v).mp hv with
                      | Exists.intro b' hba, Exists.intro pis' (And.intro hplen hpe) =>
                        refine Exists.intro (b' :: pis') (And.intro (by simp [hplen]) ?_)
                        simp only [List.zip_cons_cons, evalOpt, hpe, optMul, hba, huv]
                  . intro h
                    match h with
                    | Exists.intro pi' (And.intro hplen hpe) =>
                      cases pi' with
                      | nil => simp at hplen
                      | cons b' pis' =>
                        have hplen' : pis'.length = (x1 :: xs').length := Nat.succ_inj.mp hplen
                        simp only [List.zip_cons_cons, evalOpt] at hpe
                        cases hps : evalOpt S alpha ((x1 :: xs').zip pis') with
                        | none =>
                            have hnil := (evalOpt_eq_none_iff S alpha ((x1 :: xs').zip pis')).mp hps
                            have hzl := @List.length_zip _ _ (x1 :: xs') pis'; rw [hnil] at hzl; simp [hplen'] at hzl
                        | some vs =>
                            rw [hps] at hpe; simp only [optMul, Option.some.injEq] at hpe
                            exact Exists.intro (alpha (a, b')) (Exists.intro vs (And.intro ((hV1 _).mpr
                              (Exists.intro b' rfl)) (And.intro ((hVt vs).mpr
                                (Exists.intro pis' (And.intro hplen' hps))) hpe)))

/-- Zipping `.fst` and `.snd` projections recovers the original list of pairs. -/
theorem zip_map_fst_snd {alpha beta : Type} :
    forall z : List (Prod alpha beta), (z.map Prod.fst).zip (z.map Prod.snd) = z
  | [] => rfl
  | _ :: ps => by simp [zip_map_fst_snd ps]

/-- **Folklore (`Section 2`):** `REG` is self-uniformisable via lexicographically minimal witnesses. -/
theorem reg_selfUniformisable : SelfUniformisable IsRegular := by
  intro A B _ FA _ FB R hR
  match hR with
  | Exists.intro S (Exists.intro alpha (Exists.intro T hrec)) =>
    let S' := lexMinSemigroup S
    let alpha' := lexMinAlpha S alpha
    let T' : S'.carrier -> Prop := fun st => T st.1 /\ forall x, maskSem S st.2.1 x -> Not (T x)
    let F : PosLang (Prod A B) := {
      mem := fun z => optMem T' (evalOpt S' alpha' z)
      nonempty := fun h hw => by
        have hn := (evalOpt_eq_none_iff S' alpha' _).mpr hw
        rw [hn] at h
        exact h
    }
    have hF_reg : IsRegular F := Exists.intro S' (Exists.intro alpha' (Exists.intro T' (fun _ => Iff.rfl)))
    refine Exists.intro F (And.intro hF_reg ?_)
    have hsub : forall z, F.mem z -> R.mem z := by
      intro z hz
      have hne : Not (z = []) := F.nonempty hz
      let w := z.map Prod.fst
      let pi := z.map Prod.snd
      have hwne : Not (w = []) := fun h => hne (List.map_eq_nil_iff.mp h)
      have hlen : w.length = pi.length := by simp [w, pi]
      have hzip : w.zip pi = z := zip_map_fst_snd z
      match evalOpt_lexMin S alpha w pi hwne hlen with
      | Exists.intro s (Exists.intro U (Exists.intro V (And.intro hev_lm (And.intro hev_S _)))) =>
        change optMem T' (evalOpt S' alpha' z) at hz
        rw [<- hzip, hev_lm] at hz
        rw [hrec z, <- hzip, hev_S]
        exact hz.1
    have hfunc : IsFunctional F := by
      intro z1 z2 hz1 hz2 hfst
      have hne1 : Not (z1 = []) := F.nonempty hz1
      let w := z1.map Prod.fst
      let pi1 := z1.map Prod.snd
      let pi2 := z2.map Prod.snd
      have hwne : Not (w = []) := fun h => hne1 (List.map_eq_nil_iff.mp h)
      have hlen1 : w.length = pi1.length := by simp [w, pi1]
      have hlen2 : w.length = pi2.length := by simp [w, pi2, hfst]
      have hzip1 : w.zip pi1 = z1 := zip_map_fst_snd z1
      have hzip2 : w.zip pi2 = z2 := by
        have h2 := zip_map_fst_snd z2
        simpa [w, hfst, pi2] using h2
      match evalOpt_lexMin S alpha w pi1 hwne hlen1,
            evalOpt_lexMin S alpha w pi2 hwne hlen2 with
      | Exists.intro s1 (Exists.intro U1 (Exists.intro V1 (And.intro hev_lm1 (And.intro hev_S1 (And.intro hU1 _))))),
        Exists.intro s2 (Exists.intro U2 (Exists.intro V2 (And.intro hev_lm2 (And.intro hev_S2 (And.intro hU2 _))))) =>
        change optMem T' (evalOpt S' alpha' z1) at hz1
        change optMem T' (evalOpt S' alpha' z2) at hz2
        rw [<- hzip1, hev_lm1] at hz1
        rw [<- hzip2, hev_lm2] at hz2
        have hinj : forall a b : B, idxOfList FB.elems a = idxOfList FB.elems b -> a = b :=
          fun a b => idxOfList_inj_of_mem (FB.complete a) (FB.complete b)
        rcases lexLt_trichotomy (idxOfList FB.elems) hinj pi1 pi2 with hpi | h12 | h21
        . rw [<- hzip1, <- hzip2, hpi]
        . exfalso
          exact hz2.2 s1 ((hU2 s1).mpr (Exists.intro pi1 (And.intro hlen1.symm (And.intro h12 hev_S1)))) hz1.1
        . exfalso
          exact hz1.2 s2 ((hU1 s2).mpr (Exists.intro pi2 (And.intro hlen2.symm (And.intro h21 hev_S2)))) hz2.1
    have hproj : projLang F = projLang R := by
      apply PosLang.ext
      intro w
      constructor
      . intro hw
        cases hw with | intro z hz => exact Exists.intro z (And.intro (hsub z hz.1) hz.2)
      . intro hw
        have hwne : Not (w = []) := (projLang R).nonempty hw
        match (mem_projLang_iff_exists_zip).mp hw with
        | Exists.intro pi0 (And.intro hlen0 hmem0) =>
          have hinj : forall a b : B, idxOfList FB.elems a = idxOfList FB.elems b -> a = b :=
            fun a b => idxOfList_inj_of_mem (FB.complete a) (FB.complete b)
          have hex : Exists fun pi : List B =>
              Membership.mem (allWords B w.length) pi /\ R.mem (w.zip pi) :=
            Exists.intro pi0 (And.intro ((mem_allWords_iff w.length pi0).mpr hlen0.symm) hmem0)
          match exists_lexMin_in_list (idxOfList FB.elems) hinj (fun pi => R.mem (w.zip pi))
              (allWords B w.length) hex with
          | Exists.intro pi_min (And.intro hmem_min (And.intro hR_min hmin_prop)) =>
            have hlen_min : w.length = pi_min.length :=
              ((mem_allWords_iff w.length pi_min).mp hmem_min).symm
            match evalOpt_lexMin S alpha w pi_min hwne hlen_min with
            | Exists.intro s (Exists.intro U (Exists.intro V
                (And.intro hev_lm (And.intro hev_S (And.intro hU _))))) =>
              have hF_min : F.mem (w.zip pi_min) := by
                change optMem T' (evalOpt S' alpha' (w.zip pi_min))
                rw [hev_lm]
                refine And.intro ?_ ?_
                . rw [hrec (w.zip pi_min), hev_S] at hR_min
                  exact hR_min
                . intro x hx
                  match (hU x).mp hx with
                  | Exists.intro pi' (And.intro hplen' (And.intro hlt' hev')) =>
                    have hmem' : Membership.mem (allWords B w.length) pi' :=
                      (mem_allWords_iff w.length pi').mpr hplen'
                    intro hTx
                    have hR' : R.mem (w.zip pi') := by rw [hrec (w.zip pi'), hev']; exact hTx
                    have hf := hmin_prop pi' hmem' hR'
                    rw [hlt'] at hf
                    cases hf
              exact (mem_projLang_iff_exists_zip).mpr (Exists.intro pi_min (And.intro hlen_min hF_min))
    exact And.intro hsub (And.intro hproj hfunc)

end PNP.LhoteMS19
