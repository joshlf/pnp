/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CherubiniFL17PermCasesCore

/-!
# Proper 3-Compressible `(i, j)`-Automata Without Permutations (Cherubini, Frigeri, and Liu 2017, Section 4)

Pure-Lean (`ml = 0`, `R = 0`) formalization of Section 4 of:
- Alessandra Cherubini, Achille Frigeri, and Zuhua Liu,
  *"Composing short 3-compressing words on a 2-letter alphabet"*,
  *DMTCS* Vol. 19:1, Article 17 (2017), `doi:10.23638/dmtcs-19-1-17`, `arXiv:1406.1413`.

## Contents

1. **Non-Permutation Transition, Symmetry, and Invariant Helpers:**
   - Symmetry swaps (`isType1_swap`, `isType2_swap`), split predicates (`T2Split`), injectivity lemmas
     for Types 3 and 4 (`t3_inj_ne`, `t4_inj_ne`, `t4_eq_z_of_eq_x`), `mStep` helpers, depth-2
     properness (`proper_of_step2`), and finite-list 3MSA refutation (`not_3comp_of_list_inv`).
2. **Proposition 12 (`(1, 1)`, `(1, 2)`, `(2, 2)`, `(1, 4)`, `(2, 4)`-Automata):**
   - No such automaton is both proper and 3-compressible.
3. **Proposition 13 (`(1, 3)`-Automata):**
   - `Prop13Cond`, `prop13_word` (`ab^2a`), and `prop13_iff`.
4. **Proposition 14 (`(2, 3)`-Automata):**
   - `Prop14Cond`, `prop14_words` (`ab^2a`, `ab^3a`), and `prop14_iff`.
(Propositions 19, 22, and 25 are proved in `PNP.CherubiniFL17NonPermCasesCore`.)
-/

set_option autoImplicit false

namespace PNP.CherubiniFL17

/-! ## Section 1: Non-Permutation Transition, Symmetry, and Invariant Helpers -/

/-- Disjoint-fiber split predicate `{u, w} in {{x, z}, {x, v}, {y, z}, {y, v}}` for Type 2 letters. -/
def T2Split {Q : Type} (x y z v u w : Q) : Prop :=
  (LMem u [x, y] /\ LMem w [z, v]) \/ (LMem w [x, y] /\ LMem u [z, v])

/-- Swap the two missing states `x` and `y` in `IsType1`. -/
theorem isType1_swap {Q : Type} {f : Q -> Q} {x y z : Q}
    (ht : IsType1 f x y z) : IsType1 f y x z := by
  have hmem : forall q : Q, LMem q [x, y, z] -> LMem q [y, x, z] := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1
    . exact List.mem_cons_of_mem _ List.mem_cons_self
    . rcases List.mem_cons.mp h1 with rfl | h2
      . exact List.mem_cons_self
      . rcases List.mem_singleton.mp h2 with rfl
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine And.intro (Ne.symm ht.1) (And.intro ht.2.2.1 (And.intro ht.2.1
    (And.intro ht.2.2.2.1.symm (And.intro (ht.2.2.2.1.trans ht.2.2.2.2.1)
    (And.intro (fun q => And.intro (ht.2.2.2.2.2.1 q).2 (ht.2.2.2.2.2.1 q).1) ?_)))))
  intro q1 q2 heq
  rcases ht.2.2.2.2.2.2 q1 q2 heq with h | hp
  . exact Or.inl h
  . exact Or.inr (And.intro (hmem q1 hp.1) (hmem q2 hp.2))

/-- Swap the two 2-element fibers `(x, y)` and `(z, v)` in `IsType2`. -/
theorem isType2_swap {Q : Type} {f : Q -> Q} {x y z v : Q}
    (ht : IsType2 f x y z v) : IsType2 f z v x y := by
  refine And.intro ht.2.2.2.2.2.1 (And.intro (Ne.symm ht.2.1) (And.intro (Ne.symm ht.2.2.2.1)
    (And.intro (Ne.symm ht.2.2.1) (And.intro (Ne.symm ht.2.2.2.2.1) (And.intro ht.1
    (And.intro ht.2.2.2.2.2.2.2.1 (And.intro ht.2.2.2.2.2.2.1
    (And.intro (Ne.symm ht.2.2.2.2.2.2.2.2.1)
    (And.intro (fun q => And.intro (ht.2.2.2.2.2.2.2.2.2.1 q).2 (ht.2.2.2.2.2.2.2.2.2.1 q).1) ?_)))))))))
  intro q1 q2 heq
  rcases ht.2.2.2.2.2.2.2.2.2.2 q1 q2 heq with h | hp | hp
  . exact Or.inl h
  . exact Or.inr (Or.inr hp)
  . exact Or.inr (Or.inl hp)

/-- Split membership in a 2-element list into disjunction. -/
theorem mem2_cases {Q : Type} {q x y : Q} (h : LMem q [x, y]) : q = x \/ q = y := by
  rcases List.mem_cons.mp h with rfl | h1
  . exact Or.inl rfl
  . exact Or.inr (List.mem_singleton.mp h1)

/-- Build membership in a 2-element list from disjunction. -/
theorem mem2_of_or {Q : Type} {q x y : Q} (h : q = x \/ q = y) : LMem q [x, y] := by
  rcases h with rfl | rfl
  . exact List.mem_cons_self
  . exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Split membership in a 3-element list into disjunction. -/
theorem mem3_cases {Q : Type} {q x y z : Q} (h : LMem q [x, y, z]) :
    q = x \/ q = y \/ q = z := by
  rcases List.mem_cons.mp h with rfl | h1
  . exact Or.inl rfl
  . rcases List.mem_cons.mp h1 with rfl | h2
    . exact Or.inr (Or.inl rfl)
    . exact Or.inr (Or.inr (List.mem_singleton.mp h2))

/-- Build membership in a 3-element list from disjunction. -/
theorem mem3_of_or {Q : Type} {q x y z : Q} (h : q = x \/ q = y \/ q = z) :
    LMem q [x, y, z] := by
  rcases h with rfl | rfl | rfl
  . exact List.mem_cons_self
  . exact List.mem_cons_of_mem _ List.mem_cons_self
  . exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Split membership in a 4-element list into disjunction. -/
theorem mem4_cases {Q : Type} {q x y z v : Q} (h : LMem q [x, y, z, v]) :
    q = x \/ q = y \/ q = z \/ q = v := by
  rcases List.mem_cons.mp h with rfl | h1
  . exact Or.inl rfl
  . rcases List.mem_cons.mp h1 with rfl | h2
    . exact Or.inr (Or.inl rfl)
    . rcases List.mem_cons.mp h2 with rfl | h3
      . exact Or.inr (Or.inr (Or.inl rfl))
      . exact Or.inr (Or.inr (Or.inr (List.mem_singleton.mp h3)))

/-- Symmetry of `T2Split` in the query pair `(u, w)`. -/
theorem t2Split_symm {Q : Type} {x y z v u w : Q}
    (h : T2Split x y z v u w) : T2Split x y z v w u :=
  h.elim Or.inr Or.inl

/-- Swap fiber pairs `(x, y)` and `(z, v)` in `T2Split`. -/
theorem t2Split_swap_fibers {Q : Type} {x y z v u w : Q}
    (h : T2Split x y z v u w) : T2Split z v x y u w := by
  rcases h with h | h
  . exact Or.inr (And.intro h.2 h.1)
  . exact Or.inl (And.intro h.2 h.1)

/-- Type 1 step from `MSing u` with `u in [x, y, z]` gives `MPair x y`. -/
theorem mStep_t1_sing_in {A : BinSemiAut} {c : Bool} {x y z u : A.Q}
    (ht : IsType1 (fun q => A.step q c) x y z) (hu : LMem u [x, y, z]) :
    PredEq (mStep A (MSing u) c) (MPair x y) :=
  predEq_trans (predEq_mStep A (predEq_symm (predEq_mPair_self u)) c) (mStep_t1_pair_sub ht hu hu)

/-- Type 1 step from `MSing u` with `u notin [x, y, z]` yields 3 distinct missed states. -/
theorem mStep_t1_sing_out {A : BinSemiAut} {c : Bool} {x y z u : A.Q}
    (ht : IsType1 (fun q => A.step q c) x y z) (hu : Not (LMem u [x, y, z])) :
    Not (x = y) /\ Not (x = A.step u c) /\ Not (y = A.step u c) /\
      mStep A (MSing u) c x /\ mStep A (MSing u) c y /\ mStep A (MSing u) c (A.step u c) := by
  have h := mStep_t1_pair_out_free ht u u hu
  have heq := predEq_mStep A (predEq_mPair_self u) c
  exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1
    (And.intro ((heq x).mp h.2.2.2.1) (And.intro ((heq y).mp h.2.2.2.2.1) ((heq (A.step u c)).mp h.2.2.2.2.2)))))

/-- Type 2 step from `MSing u` with `u in [x, y, z, v]` gives `MPair x z`. -/
theorem mStep_t2_sing_in {A : BinSemiAut} {c : Bool} {x y z v u : A.Q}
    (ht : IsType2 (fun q => A.step q c) x y z v) (hu : LMem u [x, y, z, v]) :
    PredEq (mStep A (MSing u) c) (MPair x z) := by
  intro q
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqx : q = x
    . exact Or.inl hqx
    . by_cases hqz : q = z
      . exact Or.inr hqz
      . match isType2_surj_compl ht q hqx hqz with
        | Exists.intro q' hq' =>
          have hq'u : q' = u := h q' hq'
          subst hq'u
          rcases mem4_cases hu with rfl | rfl | rfl | rfl
          . exact False.elim (ht.1 (h y (by rw [<- hq']; exact ht.2.2.2.2.2.2.1.symm)).symm)
          . exact False.elim (ht.1 (h x (by rw [<- hq']; exact ht.2.2.2.2.2.2.1)))
          . exact False.elim (ht.2.2.2.2.2.1 (h v (by rw [<- hq']; exact ht.2.2.2.2.2.2.2.1.symm)).symm)
          . exact False.elim (ht.2.2.2.2.2.1 (h z (by rw [<- hq']; exact ht.2.2.2.2.2.2.2.1)))
  . rcases h with rfl | rfl
    . exact False.elim ((ht.2.2.2.2.2.2.2.2.2.1 q').1 hq')
    . exact False.elim ((ht.2.2.2.2.2.2.2.2.2.1 q').2 hq')

/-- Type 2 step from `MSing u` with `u notin [x, y, z, v]` yields 3 distinct missed states. -/
theorem mStep_t2_sing_out {A : BinSemiAut} {c : Bool} {x y z v u : A.Q}
    (ht : IsType2 (fun q => A.step q c) x y z v) (hu : Not (LMem u [x, y, z, v])) :
    Not (x = z) /\ Not (x = A.step u c) /\ Not (z = A.step u c) /\
      mStep A (MSing u) c x /\ mStep A (MSing u) c z /\ mStep A (MSing u) c (A.step u c) := by
  have h := mStep_t2_pair_out (u := u) ht hu
  have heq := predEq_mStep A (predEq_mPair_self u) c
  exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1
    (And.intro ((heq x).mp h.2.2.2.1) (And.intro ((heq z).mp h.2.2.2.2.1) ((heq (A.step u c)).mp h.2.2.2.2.2)))))

/-- Type 2 step from `MPair u w` under `T2Split x y z v u w` gives `MPair x z`. -/
theorem mStep_t2_pair_split_symm {A : BinSemiAut} {c : Bool} {x y z v u w : A.Q}
    (ht : IsType2 (fun q => A.step q c) x y z v) (hs : T2Split x y z v u w) :
    PredEq (mStep A (MPair u w) c) (MPair x z) := by
  rcases hs with h | h
  . exact mStep_t2_pair_split ht h.1 h.2
  . exact predEq_trans (predEq_mStep A (predEq_mPair_comm u w) c) (mStep_t2_pair_split ht h.1 h.2)

/-- Type 2 step from `MPair u w` with `u != w` and `Not (T2Split x y z v u w)` reaches `df >= 3`. -/
theorem mStep_t2_pair_bad {A : BinSemiAut} {c : Bool} {x y z v u w : A.Q}
    (ht : IsType2 (fun q => A.step q c) x y z v) (hne : Not (u = w))
    (hbad : Not (T2Split x y z v u w)) :
    Exists fun q3 : A.Q => Not (x = z) /\ Not (x = q3) /\ Not (z = q3) /\
      mStep A (MPair u w) c x /\ mStep A (MPair u w) c z /\ mStep A (MPair u w) c q3 := by
  classical
  by_cases hw : LMem w [x, y, z, v]
  . by_cases hu : LMem u [x, y, z, v]
    . have hcomm := predEq_mStep A (predEq_mPair_comm u w) c
      rcases mem4_cases hu with hu' | hu' | hu' | hu' <;> subst u
      . rcases mem4_cases hw with hw' | hw' | hw' | hw'
        . exact False.elim (hne hw'.symm)
        . subst w; exact Exists.intro (A.step x c) (mStep_t2_pair_same ht).1
        . subst w; exact False.elim (hbad (Or.inl (And.intro (by simp) (by simp))))
        . subst w; exact False.elim (hbad (Or.inl (And.intro (by simp) (by simp))))
      . rcases mem4_cases hw with hw' | hw' | hw' | hw'
        . subst w
          have h1 := (mStep_t2_pair_same ht).1
          exact Exists.intro (A.step x c) (And.intro h1.1 (And.intro h1.2.1 (And.intro h1.2.2.1
            (And.intro ((hcomm x).mpr h1.2.2.2.1)
              (And.intro ((hcomm z).mpr h1.2.2.2.2.1) ((hcomm (A.step x c)).mpr h1.2.2.2.2.2))))))
        . exact False.elim (hne hw'.symm)
        . subst w; exact False.elim (hbad (Or.inl (And.intro (by simp) (by simp))))
        . subst w; exact False.elim (hbad (Or.inl (And.intro (by simp) (by simp))))
      . rcases mem4_cases hw with hw' | hw' | hw' | hw'
        . subst w; exact False.elim (hbad (Or.inr (And.intro (by simp) (by simp))))
        . subst w; exact False.elim (hbad (Or.inr (And.intro (by simp) (by simp))))
        . exact False.elim (hne hw'.symm)
        . subst w; exact Exists.intro (A.step z c) (mStep_t2_pair_same ht).2
      . rcases mem4_cases hw with hw' | hw' | hw' | hw'
        . subst w; exact False.elim (hbad (Or.inr (And.intro (by simp) (by simp))))
        . subst w; exact False.elim (hbad (Or.inr (And.intro (by simp) (by simp))))
        . subst w
          have h2 := (mStep_t2_pair_same ht).2
          exact Exists.intro (A.step z c) (And.intro h2.1 (And.intro h2.2.1 (And.intro h2.2.2.1
            (And.intro ((hcomm x).mpr h2.2.2.2.1)
              (And.intro ((hcomm z).mpr h2.2.2.2.2.1) ((hcomm (A.step z c)).mpr h2.2.2.2.2.2))))))
        . exact False.elim (hne hw'.symm)
    . have h := mStep_t2_pair_out (u := w) ht hu
      have hcomm := predEq_mStep A (predEq_mPair_comm u w) c
      exact Exists.intro (A.step u c) (And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1
        (And.intro ((hcomm x).mpr h.2.2.2.1)
          (And.intro ((hcomm z).mpr h.2.2.2.2.1) ((hcomm (A.step u c)).mpr h.2.2.2.2.2))))))
  . exact Exists.intro (A.step w c) (mStep_t2_pair_out ht hw)

/-- Type 3 injectivity outside `{x, y}`. -/
theorem t3_inj_ne {Q : Type} {f : Q -> Q} {x y u v : Q}
    (ht : IsType3 f x y) (heq : f u = f v) (hne : Not (u = v)) :
    LMem u [x, y] /\ LMem v [x, y] :=
  (ht.2.2.2 u v heq).elim (fun h => False.elim (hne h)) id

/-- Type 4 injectivity outside `{x, y}`. -/
theorem t4_inj_ne {Q : Type} {f : Q -> Q} {x y z u v : Q}
    (ht : IsType4 f x y z) (heq : f u = f v) (hne : Not (u = v)) :
    LMem u [x, y] /\ LMem v [x, y] :=
  (ht.2.2.2.2.2.2 u v heq).elim (fun h => False.elim (hne h)) id

/-- For Type 4 (`[x, y] \ z`, `f z = x`), the unique preimage of `x` is `z`. -/
theorem t4_eq_z_of_eq_x {Q : Type} {f : Q -> Q} {x y z u : Q}
    (ht : IsType4 f x y z) (h : f u = x) : u = z := by
  rcases ht.2.2.2.2.2.2 u z (h.trans ht.2.2.2.2.1.symm) with rfl | hp
  . rfl
  . rcases mem2_cases hp.2 with hzx | hzy
    . exact False.elim (ht.2.1 hzx.symm)
    . exact False.elim (ht.2.2.1 hzy.symm)

/-- Type 3 step from `MPair u v` when `u in {x, y}` gives `MPair x (step v c)` uniformly. -/
theorem mStep_t3_pair_hit_left {A : BinSemiAut} {c : Bool} {x y u v : A.Q}
    (ht : IsType3 (fun q => A.step q c) x y) (hu : u = x \/ u = y) (hne : Not (u = v)) :
    PredEq (mStep A (MPair u v) c) (MPair x (A.step v c)) := by
  classical
  by_cases hvx : v = x
  . subst v
    rcases hu with hu' | hu'
    . exact False.elim (hne hu')
    . subst u
      exact predEq_trans (predEq_mStep A (predEq_mPair_comm y x) c) (mStep_t3_pair_xy ht)
  . by_cases hvy : v = y
    . subst v
      rcases hu with hu' | hu'
      . subst u
        have hxy : A.step x c = A.step y c := ht.2.1
        exact predEq_trans (mStep_t3_pair_xy ht) (fun q => by rw [hxy])
      . exact False.elim (hne hu')
    . exact mStep_t3_pair_one ht hu hvx hvy

/-- Type 3 step from `MPair u v` when `v in {x, y}` gives `MPair x (step u c)` uniformly. -/
theorem mStep_t3_pair_hit_right {A : BinSemiAut} {c : Bool} {x y u v : A.Q}
    (ht : IsType3 (fun q => A.step q c) x y) (hv : v = x \/ v = y) (hne : Not (u = v)) :
    PredEq (mStep A (MPair u v) c) (MPair x (A.step u c)) :=
  predEq_trans (predEq_mStep A (predEq_mPair_comm u v) c)
    (mStep_t3_pair_hit_left ht hv (Ne.symm hne))

/-- Type 4 step from `MPair u v` when `u in {x, y}` gives `MPair z (step v c)` uniformly. -/
theorem mStep_t4_pair_hit_left {A : BinSemiAut} {c : Bool} {x y z u v : A.Q}
    (ht : IsType4 (fun q => A.step q c) x y z) (hu : u = x \/ u = y) (hne : Not (u = v)) :
    PredEq (mStep A (MPair u v) c) (MPair z (A.step v c)) := by
  classical
  by_cases hvx : v = x
  . subst v
    rcases hu with hu' | hu'
    . exact False.elim (hne hu')
    . subst u
      exact predEq_trans (predEq_mStep A (predEq_mPair_comm y x) c) (mStep_t4_pair_xy ht)
  . by_cases hvy : v = y
    . subst v
      rcases hu with hu' | hu'
      . subst u
        have hxy : A.step x c = A.step y c := ht.2.2.2.1
        exact predEq_trans (mStep_t4_pair_xy ht) (fun q => by rw [hxy])
      . exact False.elim (hne hu')
    . exact mStep_t4_pair_one ht hu hvx hvy

/-- Type 4 step from `MPair u v` when `v in {x, y}` gives `MPair z (step u c)` uniformly. -/
theorem mStep_t4_pair_hit_right {A : BinSemiAut} {c : Bool} {x y z u v : A.Q}
    (ht : IsType4 (fun q => A.step q c) x y z) (hv : v = x \/ v = y) (hne : Not (u = v)) :
    PredEq (mStep A (MPair u v) c) (MPair z (A.step u c)) :=
  predEq_trans (predEq_mStep A (predEq_mPair_comm u v) c)
    (mStep_t4_pair_hit_left ht hv (Ne.symm hne))

/-- Type 3 step from any `MSing u` always satisfies `HasCardLe2`. -/
theorem hasCardLe2_t3_sing {A : BinSemiAut} {c : Bool} {x y : A.Q}
    (ht : IsType3 (fun q => A.step q c) x y) (u : A.Q) :
    HasCardLe2 A (mStep A (MSing u) c) := by
  classical
  by_cases hux : u = x
  . exact hasCardLe2_of_predEq A (mStep_t3_sing_in ht (Or.inl hux)) (hasCardLe2_mSing A x)
  . by_cases huy : u = y
    . exact hasCardLe2_of_predEq A (mStep_t3_sing_in ht (Or.inr huy)) (hasCardLe2_mSing A x)
    . exact hasCardLe2_of_predEq A (mStep_t3_sing_out ht hux huy) (hasCardLe2_mPair A x (A.step u c))

/-- Type 4 step from any `MSing u` always satisfies `HasCardLe2`. -/
theorem hasCardLe2_t4_sing {A : BinSemiAut} {c : Bool} {x y z : A.Q}
    (ht : IsType4 (fun q => A.step q c) x y z) (u : A.Q) :
    HasCardLe2 A (mStep A (MSing u) c) := by
  classical
  by_cases hux : u = x
  . exact hasCardLe2_of_predEq A (mStep_t4_sing_in ht (Or.inl hux)) (hasCardLe2_mSing A z)
  . by_cases huy : u = y
    . exact hasCardLe2_of_predEq A (mStep_t4_sing_in ht (Or.inr huy)) (hasCardLe2_mSing A z)
    . exact hasCardLe2_of_predEq A (mStep_t4_sing_out ht hux huy) (hasCardLe2_mPair A z (A.step u c))

/-- Type 3 step from `MPair u v` satisfies `HasCardLe2` whenever `u in {x, y}` or `v in {x, y}`. -/
theorem hasCardLe2_t3_pair_hit {A : BinSemiAut} {c : Bool} {x y u v : A.Q}
    (ht : IsType3 (fun q => A.step q c) x y) (h : LMem u [x, y] \/ LMem v [x, y]) :
    HasCardLe2 A (mStep A (MPair u v) c) := by
  classical
  by_cases huv : u = v
  . subst huv
    exact hasCardLe2_of_predEq A (predEq_mStep A (predEq_mPair_self u) c) (hasCardLe2_t3_sing ht u)
  . rcases h with hu | hv
    . exact hasCardLe2_of_predEq A (mStep_t3_pair_hit_left ht (mem2_cases hu) huv)
        (hasCardLe2_mPair A x (A.step v c))
    . exact hasCardLe2_of_predEq A (mStep_t3_pair_hit_right ht (mem2_cases hv) huv)
        (hasCardLe2_mPair A x (A.step u c))

/-- Type 4 step from `MPair u v` satisfies `HasCardLe2` whenever `u in {x, y}` or `v in {x, y}`. -/
theorem hasCardLe2_t4_pair_hit {A : BinSemiAut} {c : Bool} {x y z u v : A.Q}
    (ht : IsType4 (fun q => A.step q c) x y z) (h : LMem u [x, y] \/ LMem v [x, y]) :
    HasCardLe2 A (mStep A (MPair u v) c) := by
  classical
  by_cases huv : u = v
  . subst huv
    exact hasCardLe2_of_predEq A (predEq_mStep A (predEq_mPair_self u) c) (hasCardLe2_t4_sing ht u)
  . rcases h with hu | hv
    . exact hasCardLe2_of_predEq A (mStep_t4_pair_hit_left ht (mem2_cases hu) huv)
        (hasCardLe2_mPair A z (A.step v c))
    . exact hasCardLe2_of_predEq A (mStep_t4_pair_hit_right ht (mem2_cases hv) huv)
        (hasCardLe2_mPair A z (A.step u c))

/-- Depth-2 properness criterion: if steps `1..2` stay in `S1`/`S2` and step `3` from `S2` stays `<= 2`,
then every word of length `<= 3` has deficiency `< 3`. -/
theorem short_lt_3_of_step2 (A : BinSemiAut) (q0 : A.Q)
    (S1 S2 : (A.Q -> Prop) -> Prop)
    (h1 : forall c : Bool, S1 (mStep A MEmpty c))
    (h2 : forall P : A.Q -> Prop, forall c : Bool, S1 P -> S2 (mStep A P c))
    (hl1 : forall P : A.Q -> Prop, S1 P -> HasCardLe2 A P)
    (hl2 : forall P : A.Q -> Prop, S2 P -> HasCardLe2 A P)
    (hl3 : forall P : A.Q -> Prop, forall c : Bool, S2 P -> HasCardLe2 A (mStep A P c)) :
    forall w : BinWord, w.length <= 3 -> A.deficiency w < 3 := by
  intro w hlen
  refine Nat.lt_succ_of_le (deficiency_le_2_of_hasCardLe2 A w ?_)
  match w with
  | [] => exact hasCardLe2_mEmpty A q0
  | [c1] => exact hl1 _ (h1 c1)
  | [c1, c2] => exact hl2 _ (h2 _ c2 (h1 c1))
  | [c1, c2, c3] => exact hl3 _ c3 (h2 _ c2 (h1 c1))
  | _ :: _ :: _ :: _ :: rest =>
    have h4 : 4 <= (rest.length + 4) := Nat.le_add_left 4 rest.length
    have hle : rest.length + 4 <= 3 := hlen
    exact False.elim (Nat.not_succ_le_self 3 (Nat.le_trans h4 hle))

/-- Finite-list 3MSA refutation: if `L` contains `MEmpty`, all members have `HasCardLe2`, and `L`
is closed under `mStep` up to `PredEq`, then `A` is not `3`-compressible. -/
theorem not_3comp_of_list_inv (A : BinSemiAut) (L : List (A.Q -> Prop))
    (h0 : Exists fun P => LMem P L /\ PredEq MEmpty P)
    (hstep : forall P : A.Q -> Prop, LMem P L -> forall c : Bool,
      Exists fun P' => LMem P' L /\ PredEq (mStep A P c) P')
    (hle2 : forall P : A.Q -> Prop, LMem P L -> HasCardLe2 A P) :
    Not (IsKCompressible A 3) := by
  refine not_3compressible_of_missing_invariant A
    (fun Q => Exists fun P => LMem P L /\ PredEq Q P) h0 ?_ ?_
  . intro Q c hQ
    match hQ with
    | Exists.intro P (And.intro hPL hQP) =>
      match hstep P hPL c with
      | Exists.intro P' (And.intro hP'L hstepP') =>
        exact Exists.intro P' (And.intro hP'L (predEq_trans (predEq_mStep A hQP c) hstepP'))
  . intro Q hQ
    match hQ with
    | Exists.intro P (And.intro hPL hQP) =>
      exact hasCardLe2_of_predEq A hQP (hle2 P hPL)

/-- Convenience wrapper: `Not (IsKCompressible A 3)` refutes `IsProper3Compressible A`. -/
theorem not_proper_of_not_3comp (A : BinSemiAut) (h : Not (IsKCompressible A 3)) :
    Not (IsProper3Compressible A) :=
  fun hp => h hp.1

/-- `PredEq` helper when `q1 = q2` rewrites `MPair` in `mStep`. -/
theorem predEq_mPair_right {Q : Type} {a b c : Q} (h : b = c) :
    PredEq (MPair a b) (MPair a c) := by
  subst h; exact predEq_refl _

/-! ## Section 2: Proposition 12 (`(1, 1)`, `(1, 2)`, `(2, 2)`, `(1, 4)`, `(2, 4)`-Automata) -/

/-- Proposition 12, case `(1, 1)`: no `(1, 1)`-automaton is proper and 3-compressible. -/
theorem prop12_t11 (A : BinSemiAut) {s1 s2 s3 x y z : A.Q}
    (ha : IsType1 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsType1 (fun q => A.step q symB) x y z) :
    Not (IsProper3Compressible A) := by
  classical
  by_cases h1 : LMem s1 [x, y, z] /\ LMem s2 [x, y, z]
  . by_cases h2 : LMem x [s1, s2, s3] /\ LMem y [s1, s2, s3]
    . refine not_proper_of_not_3comp A (not_3comp_of_list_inv A [MEmpty, MPair s1 s2, MPair x y]
        (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
      . intro P hP c
        rcases mem3_cases hP with rfl | rfl | rfl
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_empty ha))
          . exact Exists.intro (MPair x y) (And.intro (by simp) (mStep_t1_empty hb))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_pair_xy ha))
          . exact Exists.intro (MPair x y) (And.intro (by simp) (mStep_t1_pair_sub hb h1.1 h1.2))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_pair_sub ha h2.1 h2.2))
          . exact Exists.intro (MPair x y) (And.intro (by simp) (mStep_t1_pair_xy hb))
      . intro P hP
        rcases mem3_cases hP with rfl | rfl | rfl
        . exact hasCardLe2_mEmpty A s1
        . exact hasCardLe2_mPair A s1 s2
        . exact hasCardLe2_mPair A x y
    . have hm : PredEq (mRun A MEmpty [symB]) (MPair x y) := mStep_t1_empty hb
      by_cases hx : LMem x [s1, s2, s3]
      . have hy : Not (LMem y [s1, s2, s3]) := fun hy => h2 (And.intro hx hy)
        exact not_proper_of_short A [symB, symA] (by decide)
          (deficiency_ge_3_of_step A [symB] symA hm (mStep_t1_pair_out_free ha x y hy))
      . exact not_proper_of_short A [symB, symA] (by decide)
          (deficiency_ge_3_of_step A [symB] symA (predEq_trans hm (predEq_mPair_comm x y))
            (mStep_t1_pair_out_free ha y x hx))
  . have hm : PredEq (mRun A MEmpty [symA]) (MPair s1 s2) := mStep_t1_empty ha
    by_cases hs1 : LMem s1 [x, y, z]
    . have hs2 : Not (LMem s2 [x, y, z]) := fun hs2 => h1 (And.intro hs1 hs2)
      exact not_proper_of_short A [symA, symB] (by decide)
        (deficiency_ge_3_of_step A [symA] symB hm (mStep_t1_pair_out_free hb s1 s2 hs2))
    . exact not_proper_of_short A [symA, symB] (by decide)
        (deficiency_ge_3_of_step A [symA] symB (predEq_trans hm (predEq_mPair_comm s1 s2))
          (mStep_t1_pair_out_free hb s2 s1 hs1))

/-- Proposition 12, case `(1, 2)`: no `(1, 2)`-automaton is proper and 3-compressible. -/
theorem prop12_t12 (A : BinSemiAut) {s1 s2 s3 x y z v : A.Q}
    (ha : IsType1 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsType2 (fun q => A.step q symB) x y z v) :
    Not (IsProper3Compressible A) := by
  classical
  by_cases h1 : T2Split x y z v s1 s2
  . by_cases h2 : LMem x [s1, s2, s3] /\ LMem z [s1, s2, s3]
    . refine not_proper_of_not_3comp A (not_3comp_of_list_inv A [MEmpty, MPair s1 s2, MPair x z]
        (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
      . intro P hP c
        rcases mem3_cases hP with rfl | rfl | rfl
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_empty ha))
          . exact Exists.intro (MPair x z) (And.intro (by simp) (mStep_t2_empty hb))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_pair_xy ha))
          . exact Exists.intro (MPair x z) (And.intro (by simp) (mStep_t2_pair_split_symm hb h1))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_pair_sub ha h2.1 h2.2))
          . exact Exists.intro (MPair x z) (And.intro (by simp)
              (mStep_t2_pair_split hb List.mem_cons_self List.mem_cons_self))
      . intro P hP
        rcases mem3_cases hP with rfl | rfl | rfl
        . exact hasCardLe2_mEmpty A s1
        . exact hasCardLe2_mPair A s1 s2
        . exact hasCardLe2_mPair A x z
    . have hm : PredEq (mRun A MEmpty [symB]) (MPair x z) := mStep_t2_empty hb
      by_cases hx : LMem x [s1, s2, s3]
      . have hz : Not (LMem z [s1, s2, s3]) := fun hz => h2 (And.intro hx hz)
        exact not_proper_of_short A [symB, symA] (by decide)
          (deficiency_ge_3_of_step A [symB] symA hm (mStep_t1_pair_out_free ha x z hz))
      . exact not_proper_of_short A [symB, symA] (by decide)
          (deficiency_ge_3_of_step A [symB] symA (predEq_trans hm (predEq_mPair_comm x z))
            (mStep_t1_pair_out_free ha z x hx))
  . match mStep_t2_pair_bad hb ha.1 h1 with
    | Exists.intro _ htri =>
      exact not_proper_of_short A [symA, symB] (by decide)
        (deficiency_ge_3_of_step A [symA] symB (mStep_t1_empty ha) htri)

/-- Proposition 12, case `(2, 2)`: no `(2, 2)`-automaton is proper and 3-compressible. -/
theorem prop12_t22 (A : BinSemiAut) {s1 s2 s3 s4 x y z v : A.Q}
    (ha : IsType2 (fun q => A.step q symA) s1 s2 s3 s4)
    (hb : IsType2 (fun q => A.step q symB) x y z v) :
    Not (IsProper3Compressible A) := by
  classical
  by_cases h1 : T2Split x y z v s1 s3
  . by_cases h2 : T2Split s1 s2 s3 s4 x z
    . refine not_proper_of_not_3comp A (not_3comp_of_list_inv A [MEmpty, MPair s1 s3, MPair x z]
        (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
      . intro P hP c
        rcases mem3_cases hP with rfl | rfl | rfl
        . cases c
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_empty ha))
          . exact Exists.intro (MPair x z) (And.intro (by simp) (mStep_t2_empty hb))
        . cases c
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
              (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self))
          . exact Exists.intro (MPair x z) (And.intro (by simp) (mStep_t2_pair_split_symm hb h1))
        . cases c
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_pair_split_symm ha h2))
          . exact Exists.intro (MPair x z) (And.intro (by simp)
              (mStep_t2_pair_split hb List.mem_cons_self List.mem_cons_self))
      . intro P hP
        rcases mem3_cases hP with rfl | rfl | rfl
        . exact hasCardLe2_mEmpty A s1
        . exact hasCardLe2_mPair A s1 s3
        . exact hasCardLe2_mPair A x z
    . match mStep_t2_pair_bad ha hb.2.1 h2 with
      | Exists.intro _ htri =>
        exact not_proper_of_short A [symB, symA] (by decide)
          (deficiency_ge_3_of_step A [symB] symA (mStep_t2_empty hb) htri)
  . match mStep_t2_pair_bad hb ha.2.1 h1 with
    | Exists.intro _ htri =>
      exact not_proper_of_short A [symA, symB] (by decide)
        (deficiency_ge_3_of_step A [symA] symB (mStep_t2_empty ha) htri)

/-- Helper for Proposition 12 `(1, 4)` when `{x, z} = {s1, s3}`. -/
private theorem prop12_t14_s1s3 (A : BinSemiAut) {s1 s2 s3 x y z : A.Q}
    (ha : IsType1 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsType4 (fun q => A.step q symB) x y z)
    (hxz : (x = s1 /\ z = s3) \/ (x = s3 /\ z = s1)) :
    Not (IsProper3Compressible A) := by
  classical
  have hm_a : PredEq (mRun A MEmpty [symA]) (MPair s1 s2) := mStep_t1_empty ha
  rcases hxz with hxz | hxz
  . have hx := hxz.1; have hz := hxz.2; subst x; subst z
    have hb2_ne_s1 : Not (A.step s2 symB = s1) := fun h => ha.2.2.1 (t4_eq_z_of_eq_x hb h)
    have hb2_ne_s3 : Not (A.step s2 symB = s3) := hb.2.2.2.2.2.1 s2
    have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair s3 (A.step s2 symB)) :=
      mRun_snoc_step A [symA] symB hm_a (mStep_t4_pair_hit_left hb (Or.inl rfl) ha.1)
    by_cases hb2 : A.step s2 symB = s2
    . by_cases hy2 : y = s2
      . subst y
        refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
          [MEmpty, MSing s3, MPair s1 s2, MPair s3 s1, MPair s3 s2]
          (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
        . intro P hP c
          rcases List.mem_cons.mp hP with rfl | h1
          . cases c
            . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_empty ha))
            . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t4_empty hb))
          . rcases List.mem_cons.mp h1 with rfl | h2
            . cases c
              . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_sing_in ha (by simp)))
              . exact Exists.intro (MPair s3 s1) (And.intro (by simp)
                  (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm hb.2.2.1))
                    (predEq_mPair_right hb.2.2.2.2.1)))
            . rcases List.mem_cons.mp h2 with rfl | h3
              . cases c
                . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_pair_xy ha))
                . exact Exists.intro (MPair s3 s2) (And.intro (by simp)
                    (predEq_trans (mStep_t4_pair_xy hb) (predEq_mPair_right (hb.2.2.2.1.trans hb2))))
              . rcases List.mem_cons.mp h3 with rfl | h4
                . cases c
                  . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                      (mStep_t1_pair_sub ha (by simp) (by simp)))
                  . exact Exists.intro (MPair s3 s1) (And.intro (by simp)
                      (predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) (Ne.symm ha.2.1))
                        (predEq_mPair_right hb.2.2.2.2.1)))
                . rcases List.mem_singleton.mp h4 with rfl
                  cases c
                  . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                      (mStep_t1_pair_sub ha (by simp) (by simp)))
                  . exact Exists.intro (MPair s3 s1) (And.intro (by simp)
                      (predEq_trans (mStep_t4_pair_hit_right hb (Or.inr rfl) (Ne.symm ha.2.2.1))
                        (predEq_mPair_right hb.2.2.2.2.1)))
        . intro P hP
          rcases List.mem_cons.mp hP with rfl | h1; exact hasCardLe2_mEmpty A s1
          rcases List.mem_cons.mp h1 with rfl | h2; exact hasCardLe2_mSing A s3
          rcases List.mem_cons.mp h2 with rfl | h3; exact hasCardLe2_mPair A s1 s2
          rcases List.mem_cons.mp h3 with rfl | h4; exact hasCardLe2_mPair A s3 s1
          rcases List.mem_singleton.mp h4 with rfl; exact hasCardLe2_mPair A s3 s2
      . have hm_ab' : PredEq (mRun A MEmpty [symA, symB]) (MPair s3 s2) :=
          predEq_trans hm_ab (predEq_mPair_right hb2)
        exact not_proper_of_short A [symA, symB, symB] (by decide)
          (deficiency_ge_3_of_step A [symA, symB] symB hm_ab'
            (mStep_t4_pair_out hb (Ne.symm ha.2.2.1) (Ne.symm ha.2.1) (Ne.symm hb.2.2.1)
              (Ne.symm ha.1) (Ne.symm hy2)))
    . have hnot : Not (LMem (A.step s2 symB) [s1, s2, s3]) := by
        intro hm
        rcases mem3_cases hm with h | h | h
        . exact hb2_ne_s1 h
        . exact hb2 h
        . exact hb2_ne_s3 h
      exact not_proper_of_short A [symA, symB, symA] (by decide)
        (deficiency_ge_3_of_step A [symA, symB] symA hm_ab (mStep_t1_pair_out_free ha s3 _ hnot))
  . have hx := hxz.1; have hz := hxz.2; subst x; subst z
    by_cases hy2 : y = s2
    . subst y
      refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
        [MEmpty, MSing s1, MPair s1 s2, MPair s1 s3]
        (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
      . intro P hP c
        rcases mem4_cases hP with rfl | rfl | rfl | rfl
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_empty ha))
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t4_empty hb))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_sing_in ha (by simp)))
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
              (predEq_trans (mStep_t4_sing_out hb ha.2.1 ha.1) (predEq_mPair_right hb.2.2.2.2.1)))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_pair_xy ha))
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
              (predEq_trans (mStep_t4_pair_hit_right hb (Or.inr rfl) ha.1)
                (predEq_mPair_right hb.2.2.2.2.1)))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
              (mStep_t1_pair_sub ha (by simp) (by simp)))
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
              (predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) ha.2.1)
                (predEq_mPair_right hb.2.2.2.2.1)))
      . intro P hP
        rcases mem4_cases hP with rfl | rfl | rfl | rfl
        . exact hasCardLe2_mEmpty A s1
        . exact hasCardLe2_mSing A s1
        . exact hasCardLe2_mPair A s1 s2
        . exact hasCardLe2_mPair A s1 s3
    . exact not_proper_of_short A [symA, symB] (by decide)
        (deficiency_ge_3_of_step A [symA] symB hm_a
          (mStep_t4_pair_out hb ha.1 ha.2.1 (Ne.symm hb.2.2.1) ha.2.2.1 (Ne.symm hy2)))

/-- Proposition 12, case `(1, 4)`: no `(1, 4)`-automaton is proper and 3-compressible. -/
theorem prop12_t14 (A : BinSemiAut) {s1 s2 s3 x y z : A.Q}
    (ha : IsType1 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsType4 (fun q => A.step q symB) x y z) :
    Not (IsProper3Compressible A) := by
  classical
  have hm_bb : PredEq (mRun A MEmpty [symB, symB]) (MPair z x) :=
    mRun_snoc_step A [symB] symB (mStep_t4_empty hb)
      (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm hb.2.2.1))
        (predEq_mPair_right hb.2.2.2.2.1))
  by_cases hxz : LMem x [s1, s2, s3] /\ LMem z [s1, s2, s3]
  . rcases mem3_cases hxz.1 with hx | hx | hx
    . subst x
      rcases mem3_cases hxz.2 with hz | hz | hz
      . exact False.elim (hb.2.1 hz.symm)
      . subst z
        refine not_proper_of_not_3comp A (not_3comp_of_list_inv A [MEmpty, MSing s2, MPair s1 s2]
          (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
        . intro P hP c
          rcases mem3_cases hP with rfl | rfl | rfl
          . cases c
            . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_empty ha))
            . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t4_empty hb))
          . cases c
            . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_sing_in ha (by simp)))
            . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                (predEq_trans (mStep_t4_sing_out hb (Ne.symm ha.1) (Ne.symm hb.2.2.1))
                  (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm s2 s1))))
          . cases c
            . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_pair_xy ha))
            . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                (predEq_trans (mStep_t4_pair_hit_left hb (Or.inl rfl) ha.1)
                  (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm s2 s1))))
        . intro P hP
          rcases mem3_cases hP with rfl | rfl | rfl
          . exact hasCardLe2_mEmpty A s1
          . exact hasCardLe2_mSing A s2
          . exact hasCardLe2_mPair A s1 s2
      . subst z; exact prop12_t14_s1s3 A ha hb (Or.inl (And.intro rfl rfl))
    . subst x
      rcases mem3_cases hxz.2 with hz | hz | hz
      . subst z
        refine not_proper_of_not_3comp A (not_3comp_of_list_inv A [MEmpty, MSing s1, MPair s1 s2]
          (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
        . intro P hP c
          rcases mem3_cases hP with rfl | rfl | rfl
          . cases c
            . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_empty ha))
            . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t4_empty hb))
          . cases c
            . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_sing_in ha (by simp)))
            . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                (predEq_trans (mStep_t4_sing_out hb ha.1 (Ne.symm hb.2.2.1))
                  (predEq_mPair_right hb.2.2.2.2.1)))
          . cases c
            . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_pair_xy ha))
            . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                (predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) ha.1)
                  (predEq_mPair_right hb.2.2.2.2.1)))
        . intro P hP
          rcases mem3_cases hP with rfl | rfl | rfl
          . exact hasCardLe2_mEmpty A s1
          . exact hasCardLe2_mSing A s1
          . exact hasCardLe2_mPair A s1 s2
      . exact False.elim (hb.2.1 hz.symm)
      . subst z; exact prop12_t14_s1s3 A (isType1_swap ha) hb (Or.inl (And.intro rfl rfl))
    . subst x
      rcases mem3_cases hxz.2 with hz | hz | hz
      . subst z; exact prop12_t14_s1s3 A ha hb (Or.inr (And.intro rfl rfl))
      . subst z; exact prop12_t14_s1s3 A (isType1_swap ha) hb (Or.inr (And.intro rfl rfl))
      . exact False.elim (hb.2.1 hz.symm)
  . by_cases hx : LMem x [s1, s2, s3]
    . have hz : Not (LMem z [s1, s2, s3]) := fun hz => hxz (And.intro hx hz)
      exact not_proper_of_short A [symB, symB, symA] (by decide)
        (deficiency_ge_3_of_step A [symB, symB] symA (predEq_trans hm_bb (predEq_mPair_comm z x))
          (mStep_t1_pair_out_free ha x z hz))
    . exact not_proper_of_short A [symB, symB, symA] (by decide)
        (deficiency_ge_3_of_step A [symB, symB] symA hm_bb (mStep_t1_pair_out_free ha z x hx))

/-- Helper for Proposition 12 `(2, 4)` when `{x, z} = {s1, s4}` and `{x, y} cap {s1, s3} != empty`. -/
private theorem prop12_t24_s1s4 (A : BinSemiAut) {s1 s2 s3 s4 x y z : A.Q}
    (ha : IsType2 (fun q => A.step q symA) s1 s2 s3 s4)
    (hb : IsType4 (fun q => A.step q symB) x y z)
    (hinter : LMem s1 [x, y] \/ LMem s3 [x, y])
    (hxz : (x = s1 /\ z = s4) \/ (x = s4 /\ z = s1)) :
    Not (IsProper3Compressible A) := by
  classical
  have hm_a : PredEq (mRun A MEmpty [symA]) (MPair s1 s3) := mStep_t2_empty ha
  rcases hxz with hxz | hxz
  . have hx := hxz.1; have hz := hxz.2; subst x; subst z
    have hb3_ne_s1 : Not (A.step s3 symB = s1) := fun h => ha.2.2.2.2.2.1 (t4_eq_z_of_eq_x hb h)
    have hb3_ne_s4 : Not (A.step s3 symB = s4) := hb.2.2.2.2.2.1 s3
    have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair s4 (A.step s3 symB)) :=
      mRun_snoc_step A [symA] symB hm_a (mStep_t4_pair_hit_left hb (Or.inl rfl) ha.2.1)
    by_cases hb3 : A.step s3 symB = s2
    . by_cases hy2 : y = s2
      . subst y
        refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
          [MEmpty, MSing s4, MPair s1 s3, MPair s4 s2, MPair s4 s1]
          (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
        . intro P hP c
          rcases List.mem_cons.mp hP with rfl | h1
          . cases c
            . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_empty ha))
            . exact Exists.intro (MSing s4) (And.intro (by simp) (mStep_t4_empty hb))
          . rcases List.mem_cons.mp h1 with rfl | h2
            . cases c
              . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_sing_in ha (by simp)))
              . exact Exists.intro (MPair s4 s1) (And.intro (by simp)
                  (predEq_trans (mStep_t4_sing_out hb (Ne.symm ha.2.2.1) (Ne.symm ha.2.2.2.2.1))
                    (predEq_mPair_right hb.2.2.2.2.1)))
            . rcases List.mem_cons.mp h2 with rfl | h3
              . cases c
                . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                    (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self))
                . exact Exists.intro (MPair s4 s2) (And.intro (by simp)
                    (predEq_trans (mStep_t4_pair_hit_left hb (Or.inl rfl) ha.2.1)
                      (predEq_mPair_right hb3)))
              . rcases List.mem_cons.mp h3 with rfl | h4
                . cases c
                  . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                      (mStep_t2_pair_split_symm ha (Or.inr (And.intro (by simp) (by simp)))))
                  . exact Exists.intro (MPair s4 s1) (And.intro (by simp)
                      (predEq_trans (mStep_t4_pair_hit_right hb (Or.inr rfl) (Ne.symm ha.2.2.2.2.1))
                        (predEq_mPair_right hb.2.2.2.2.1)))
                . rcases List.mem_singleton.mp h4 with rfl
                  cases c
                  . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                      (mStep_t2_pair_split_symm ha (Or.inr (And.intro (by simp) (by simp)))))
                  . exact Exists.intro (MPair s4 s1) (And.intro (by simp)
                      (predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) (Ne.symm ha.2.2.1))
                        (predEq_mPair_right hb.2.2.2.2.1)))
        . intro P hP
          rcases List.mem_cons.mp hP with rfl | h1; exact hasCardLe2_mEmpty A s1
          rcases List.mem_cons.mp h1 with rfl | h2; exact hasCardLe2_mSing A s4
          rcases List.mem_cons.mp h2 with rfl | h3; exact hasCardLe2_mPair A s1 s3
          rcases List.mem_cons.mp h3 with rfl | h4; exact hasCardLe2_mPair A s4 s2
          rcases List.mem_singleton.mp h4 with rfl; exact hasCardLe2_mPair A s4 s1
      . have hm_ab' : PredEq (mRun A MEmpty [symA, symB]) (MPair s4 s2) :=
          predEq_trans hm_ab (predEq_mPair_right hb3)
        exact not_proper_of_short A [symA, symB, symB] (by decide)
          (deficiency_ge_3_of_step A [symA, symB] symB hm_ab'
            (mStep_t4_pair_out hb (Ne.symm ha.2.2.2.2.1) (Ne.symm ha.2.2.1) (Ne.symm hb.2.2.1)
              (Ne.symm ha.1) (Ne.symm hy2)))
    . have hbad : Not (T2Split s1 s2 s3 s4 s4 (A.step s3 symB)) := by
        intro hs
        rcases hs with hs | hs
        . rcases mem2_cases hs.1 with h | h
          . exact ha.2.2.1 h.symm
          . exact ha.2.2.2.2.1 h.symm
        . rcases mem2_cases hs.1 with h | h
          . exact hb3_ne_s1 h
          . exact hb3 h
      match mStep_t2_pair_bad ha (Ne.symm hb3_ne_s4) hbad with
      | Exists.intro _ htri =>
        exact not_proper_of_short A [symA, symB, symA] (by decide)
          (deficiency_ge_3_of_step A [symA, symB] symA hm_ab htri)
  . have hx := hxz.1; have hz := hxz.2; subst x; subst z
    have hy3 : y = s3 := by
      rcases hinter with h1 | h3
      . rcases mem2_cases h1 with h | h
        . exact False.elim (ha.2.2.1 h)
        . exact False.elim (hb.2.2.1 h.symm)
      . rcases mem2_cases h3 with h | h
        . exact False.elim (ha.2.2.2.2.2.1 h)
        . exact h.symm
    subst y
    refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
      [MEmpty, MSing s1, MPair s1 s3, MPair s1 s4]
      (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
    . intro P hP c
      rcases mem4_cases hP with rfl | rfl | rfl | rfl
      . cases c
        . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_empty ha))
        . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t4_empty hb))
      . cases c
        . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_sing_in ha (by simp)))
        . exact Exists.intro (MPair s1 s4) (And.intro (by simp)
            (predEq_trans (mStep_t4_sing_out hb ha.2.2.1 ha.2.1) (predEq_mPair_right hb.2.2.2.2.1)))
      . cases c
        . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
            (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self))
        . exact Exists.intro (MPair s1 s4) (And.intro (by simp)
            (predEq_trans (mStep_t4_pair_hit_right hb (Or.inr rfl) ha.2.1)
              (predEq_mPair_right hb.2.2.2.2.1)))
      . cases c
        . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
            (mStep_t2_pair_split_symm ha (Or.inl (And.intro (by simp) (by simp)))))
        . exact Exists.intro (MPair s1 s4) (And.intro (by simp)
            (predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) ha.2.2.1)
              (predEq_mPair_right hb.2.2.2.2.1)))
    . intro P hP
      rcases mem4_cases hP with rfl | rfl | rfl | rfl
      . exact hasCardLe2_mEmpty A s1
      . exact hasCardLe2_mSing A s1
      . exact hasCardLe2_mPair A s1 s3
      . exact hasCardLe2_mPair A s1 s4

/-- Helper for Proposition 12 `(2, 4)` when `x = s2` and `z = s4`. -/
private theorem prop12_t24_s2s4 (A : BinSemiAut) {s1 s2 s3 s4 y : A.Q}
    (ha : IsType2 (fun q => A.step q symA) s1 s2 s3 s4)
    (hb : IsType4 (fun q => A.step q symB) s2 y s4)
    (hinter : LMem s1 [s2, y] \/ LMem s3 [s2, y]) :
    Not (IsProper3Compressible A) := by
  classical
  have hm_a : PredEq (mRun A MEmpty [symA]) (MPair s1 s3) := mStep_t2_empty ha
  have hy13 : y = s1 \/ y = s3 := by
    rcases hinter with h1 | h3
    . rcases mem2_cases h1 with h | h
      . exact False.elim (ha.1 h)
      . exact Or.inl h.symm
    . rcases mem2_cases h3 with h | h
      . exact False.elim (ha.2.2.2.1 h.symm)
      . exact Or.inr h.symm
  rcases hy13 with hy | hy <;> subst y
  . have hb3_ne_s2 : Not (A.step s3 symB = s2) := fun h => ha.2.2.2.2.2.1 (t4_eq_z_of_eq_x hb h)
    have hb3_ne_s4 : Not (A.step s3 symB = s4) := hb.2.2.2.2.2.1 s3
    have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair s4 (A.step s3 symB)) :=
      mRun_snoc_step A [symA] symB hm_a (mStep_t4_pair_hit_left hb (Or.inr rfl) ha.2.1)
    by_cases hb3 : A.step s3 symB = s1
    . refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
        [MEmpty, MSing s4, MPair s1 s3, MPair s4 s1, MPair s4 s2]
        (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
      . intro P hP c
        rcases List.mem_cons.mp hP with rfl | h1
        . cases c
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_empty ha))
          . exact Exists.intro (MSing s4) (And.intro (by simp) (mStep_t4_empty hb))
        . rcases List.mem_cons.mp h1 with rfl | h2
          . cases c
            . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_sing_in ha (by simp)))
            . exact Exists.intro (MPair s4 s2) (And.intro (by simp)
                (predEq_trans (mStep_t4_sing_out hb (Ne.symm ha.2.2.2.2.1) (Ne.symm ha.2.2.1))
                  (predEq_mPair_right hb.2.2.2.2.1)))
          . rcases List.mem_cons.mp h2 with rfl | h3
            . cases c
              . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                  (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self))
              . exact Exists.intro (MPair s4 s1) (And.intro (by simp)
                  (predEq_trans (mStep_t4_pair_hit_left hb (Or.inr rfl) ha.2.1)
                    (predEq_mPair_right hb3)))
            . rcases List.mem_cons.mp h3 with rfl | h4
              . cases c
                . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                    (mStep_t2_pair_split_symm ha (Or.inr (And.intro (by simp) (by simp)))))
                . exact Exists.intro (MPair s4 s2) (And.intro (by simp)
                    (predEq_trans (mStep_t4_pair_hit_right hb (Or.inr rfl) (Ne.symm ha.2.2.1))
                      (predEq_mPair_right hb.2.2.2.2.1)))
              . rcases List.mem_singleton.mp h4 with rfl
                cases c
                . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                    (mStep_t2_pair_split_symm ha (Or.inr (And.intro (by simp) (by simp)))))
                . exact Exists.intro (MPair s4 s2) (And.intro (by simp)
                    (predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) (Ne.symm ha.2.2.2.2.1))
                      (predEq_mPair_right hb.2.2.2.2.1)))
      . intro P hP
        rcases List.mem_cons.mp hP with rfl | h1; exact hasCardLe2_mEmpty A s1
        rcases List.mem_cons.mp h1 with rfl | h2; exact hasCardLe2_mSing A s4
        rcases List.mem_cons.mp h2 with rfl | h3; exact hasCardLe2_mPair A s1 s3
        rcases List.mem_cons.mp h3 with rfl | h4; exact hasCardLe2_mPair A s4 s1
        rcases List.mem_singleton.mp h4 with rfl; exact hasCardLe2_mPair A s4 s2
    . have hbad : Not (T2Split s1 s2 s3 s4 s4 (A.step s3 symB)) := by
        intro hs
        rcases hs with hs | hs
        . rcases mem2_cases hs.1 with h | h
          . exact ha.2.2.1 h.symm
          . exact ha.2.2.2.2.1 h.symm
        . rcases mem2_cases hs.1 with h | h
          . exact hb3 h
          . exact hb3_ne_s2 h
      match mStep_t2_pair_bad ha (Ne.symm hb3_ne_s4) hbad with
      | Exists.intro _ htri =>
        exact not_proper_of_short A [symA, symB, symA] (by decide)
          (deficiency_ge_3_of_step A [symA, symB] symA hm_ab htri)
  . have hb1_ne_s2 : Not (A.step s1 symB = s2) := fun h => ha.2.2.1 (t4_eq_z_of_eq_x hb h)
    have hb1_ne_s4 : Not (A.step s1 symB = s4) := hb.2.2.2.2.2.1 s1
    have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair s4 (A.step s1 symB)) :=
      mRun_snoc_step A [symA] symB hm_a (mStep_t4_pair_hit_right hb (Or.inr rfl) ha.2.1)
    by_cases hb1 : A.step s1 symB = s1
    . have hm_ab' : PredEq (mRun A MEmpty [symA, symB]) (MPair s4 s1) :=
        predEq_trans hm_ab (predEq_mPair_right hb1)
      exact not_proper_of_short A [symA, symB, symB] (by decide)
        (deficiency_ge_3_of_step A [symA, symB] symB hm_ab'
          (mStep_t4_pair_out hb (Ne.symm ha.2.2.1) (Ne.symm ha.2.2.2.2.1) (Ne.symm ha.2.2.2.2.2.1)
            ha.1 ha.2.1))
    . have hbad : Not (T2Split s1 s2 s3 s4 s4 (A.step s1 symB)) := by
        intro hs
        rcases hs with hs | hs
        . rcases mem2_cases hs.1 with h | h
          . exact ha.2.2.1 h.symm
          . exact ha.2.2.2.2.1 h.symm
        . rcases mem2_cases hs.1 with h | h
          . exact hb1 h
          . exact hb1_ne_s2 h
      match mStep_t2_pair_bad ha (Ne.symm hb1_ne_s4) hbad with
      | Exists.intro _ htri =>
        exact not_proper_of_short A [symA, symB, symA] (by decide)
          (deficiency_ge_3_of_step A [symA, symB] symA hm_ab htri)

/-- Proposition 12, case `(2, 4)`: no `(2, 4)`-automaton is proper and 3-compressible. -/
theorem prop12_t24 (A : BinSemiAut) {s1 s2 s3 s4 x y z : A.Q}
    (ha : IsType2 (fun q => A.step q symA) s1 s2 s3 s4)
    (hb : IsType4 (fun q => A.step q symB) x y z) :
    Not (IsProper3Compressible A) := by
  classical
  have hm_bb : PredEq (mRun A MEmpty [symB, symB]) (MPair z x) :=
    mRun_snoc_step A [symB] symB (mStep_t4_empty hb)
      (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm hb.2.2.1))
        (predEq_mPair_right hb.2.2.2.2.1))
  by_cases hspl : T2Split s1 s2 s3 s4 z x
  . by_cases hinter : LMem s1 [x, y] \/ LMem s3 [x, y]
    . have hinv_s1s3 : (x = s1 /\ z = s3) \/ (x = s3 /\ z = s1) -> Not (IsProper3Compressible A) := by
        intro h
        refine not_proper_of_not_3comp A (not_3comp_of_list_inv A [MEmpty, MSing z, MPair s1 s3]
          (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
        . intro P hP c
          rcases mem3_cases hP with rfl | rfl | rfl
          . cases c
            . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_empty ha))
            . exact Exists.intro (MSing z) (And.intro (by simp) (mStep_t4_empty hb))
          . cases c
            . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_sing_in ha (by
                rcases h with h | h <;> rw [h.2] <;> simp)))
            . refine Exists.intro (MPair s1 s3) (And.intro (by simp) ?_)
              have hs := predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm hb.2.2.1))
                (predEq_mPair_right hb.2.2.2.2.1)
              rcases h with h | h
              . have hx := h.1; have hz := h.2; subst x; subst z
                exact predEq_trans hs (predEq_mPair_comm s3 s1)
              . have hx := h.1; have hz := h.2; subst x; subst z
                exact hs
          . cases c
            . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self))
            . refine Exists.intro (MPair s1 s3) (And.intro (by simp) ?_)
              rcases h with h | h
              . have hx := h.1; have hz := h.2; subst x; subst z
                exact predEq_trans (mStep_t4_pair_hit_left hb (Or.inl rfl) ha.2.1)
                  (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm s3 s1))
              . have hx := h.1; have hz := h.2; subst x; subst z
                exact predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) ha.2.1)
                  (predEq_mPair_right hb.2.2.2.2.1)
        . intro P hP
          rcases mem3_cases hP with rfl | rfl | rfl
          . exact hasCardLe2_mEmpty A s1
          . exact hasCardLe2_mSing A z
          . exact hasCardLe2_mPair A s1 s3
      rcases hspl with hspl | hspl
      . rcases mem2_cases hspl.1 with hz | hz <;> subst z
        . rcases mem2_cases hspl.2 with hx | hx <;> subst x
          . exact hinv_s1s3 (Or.inr (And.intro rfl rfl))
          . exact prop12_t24_s1s4 A ha hb hinter (Or.inr (And.intro rfl rfl))
        . rcases mem2_cases hspl.2 with hx | hx <;> subst x
          . exact prop12_t24_s1s4 A (isType2_swap ha) hb (hinter.elim Or.inr Or.inl) (Or.inl (And.intro rfl rfl))
          . exact prop12_t24_s2s4 A (isType2_swap ha) hb (hinter.elim Or.inr Or.inl)
      . rcases mem2_cases hspl.1 with hx | hx <;> subst x
        . rcases mem2_cases hspl.2 with hz | hz <;> subst z
          . exact hinv_s1s3 (Or.inl (And.intro rfl rfl))
          . exact prop12_t24_s1s4 A ha hb hinter (Or.inl (And.intro rfl rfl))
        . rcases mem2_cases hspl.2 with hz | hz <;> subst z
          . exact prop12_t24_s1s4 A (isType2_swap ha) hb (hinter.elim Or.inr Or.inl) (Or.inr (And.intro rfl rfl))
          . exact prop12_t24_s2s4 A ha hb hinter
    . have hs1x : Not (s1 = x) := fun h => hinter (Or.inl (by rw [h]; exact List.mem_cons_self))
      have hs1y : Not (s1 = y) := fun h => hinter (Or.inl (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      have hs3x : Not (s3 = x) := fun h => hinter (Or.inr (by rw [h]; exact List.mem_cons_self))
      have hs3y : Not (s3 = y) := fun h => hinter (Or.inr (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      exact not_proper_of_short A [symA, symB] (by decide)
        (deficiency_ge_3_of_step A [symA] symB (mStep_t2_empty ha)
          (mStep_t4_pair_out hb ha.2.1 hs1x hs1y hs3x hs3y))
  . match mStep_t2_pair_bad ha (Ne.symm hb.2.1) hspl with
    | Exists.intro _ htri =>
      exact not_proper_of_short A [symB, symB, symA] (by decide)
        (deficiency_ge_3_of_step A [symB, symB] symA hm_bb htri)

/-! ## Section 3: Proposition 13 (`(1, 3)`-Automata) -/

/-- Exact characterization predicate of Proposition 13 (DMTCS 2017) for a `(1, 3)`-automaton. -/
def Prop13Cond (A : BinSemiAut) (s1 s2 s3 x y : A.Q) : Prop :=
  LMem x [s1, s2, s3] /\
    (LMem x [s1, s2] \/ LMem y [s1, s2]) /\
    (x = s1 -> LMem (A.step s2 symB) [s1, s2, s3] /\
      Not (OrbSub (fun q => A.step q symB) (MSing s2) (fun q => LMem q [s1, s2, s3]))) /\
    (x = s2 -> LMem (A.step s1 symB) [s1, s2, s3] /\
      Not (OrbSub (fun q => A.step q symB) (MSing s1) (fun q => LMem q [s1, s2, s3]))) /\
    (x = s3 ->
      (y = s1 -> LMem (A.step s2 symB) [s1, s2, s3] /\
        Not (OrbSub (fun q => A.step q symB) (MSing s2) (fun q => LMem q [s1, s2, s3]))) /\
      (y = s2 -> LMem (A.step s1 symB) [s1, s2, s3] /\
        Not (OrbSub (fun q => A.step q symB) (MSing s1) (fun q => LMem q [s1, s2, s3]))))

private theorem prop13_cond_swap (A : BinSemiAut) {s1 s2 s3 x y : A.Q}
    (hc : Prop13Cond A s1 s2 s3 x y) : Prop13Cond A s2 s1 s3 x y := by
  have hm3 : forall q : A.Q, LMem q [s1, s2, s3] <-> LMem q [s2, s1, s3] := fun q =>
    Iff.intro (fun h => by rcases mem3_cases h with rfl | rfl | rfl <;> simp)
      (fun h => by rcases mem3_cases h with rfl | rfl | rfl <;> simp)
  have horb : forall s : A.Q,
      Not (OrbSub (fun q => A.step q symB) (MSing s) (fun q => LMem q [s1, s2, s3])) ->
      Not (OrbSub (fun q => A.step q symB) (MSing s) (fun q => LMem q [s2, s1, s3])) :=
    fun s h ho => h (fun q hq => (hm3 q).mpr (ho q hq))
  refine And.intro ((hm3 x).mp hc.1) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . rcases hc.2.1 with hx | hy
    . exact Or.inl (by rcases mem2_cases hx with rfl | rfl <;> simp)
    . exact Or.inr (by rcases mem2_cases hy with rfl | rfl <;> simp)
  . intro hx; have h := hc.2.2.2.1 hx; exact And.intro ((hm3 _).mp h.1) (horb s1 h.2)
  . intro hx; have h := hc.2.2.1 hx; exact And.intro ((hm3 _).mp h.1) (horb s2 h.2)
  . intro hx
    refine And.intro (fun hy => ?_) (fun hy => ?_)
    . have h := (hc.2.2.2.2 hx).2 hy; exact And.intro ((hm3 _).mp h.1) (horb s1 h.2)
    . have h := (hc.2.2.2.2 hx).1 hy; exact And.intro ((hm3 _).mp h.1) (horb s2 h.2)

/-- Helper for Proposition 13 positive side when `x = s1`. -/
private theorem prop13_pos_x1 (A : BinSemiAut) {s1 s2 s3 y : A.Q}
    (ha : IsType1 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsType3 (fun q => A.step q symB) s1 y)
    (hb2_in : LMem (A.step s2 symB) [s1, s2, s3])
    (hno : Not (OrbSub (fun q => A.step q symB) (MSing s2) (fun q => LMem q [s1, s2, s3]))) :
    IsProper3Compressible A /\ 3 <= A.deficiency [symA, symB, symB, symA] := by
  have hb2_eq_s3 : A.step s2 symB = s3 := by
    rcases mem3_cases hb2_in with h | h | h
    . exact False.elim (hb.2.2.1 s2 h)
    . refine False.elim (hno (fun q hq => ?_))
      have hsub : OrbSub (fun q => A.step q symB) (MSing s2) (MSing s2) :=
        orbSub_of_closed (fun _ hs => hs) (fun r hr => by rw [hr]; exact h)
      rw [hsub q hq]; simp
    . exact h
  have hb3_out : Not (LMem (A.step s3 symB) [s1, s2, s3]) := by
    intro hm
    have hb3_23 : A.step s3 symB = s2 \/ A.step s3 symB = s3 := by
      rcases mem3_cases hm with h | h | h
      . exact False.elim (hb.2.2.1 s3 h)
      . exact Or.inl h
      . exact Or.inr h
    refine hno (fun q hq => ?_)
    have hsub : OrbSub (fun q => A.step q symB) (MSing s2) (MPair s2 s3) :=
      orbSub_of_closed (fun s hs => Or.inl hs) (fun r hr => by
        rcases hr with rfl | rfl
        . exact Or.inr hb2_eq_s3
        . exact hb3_23)
    rcases hsub q hq with rfl | rfl <;> simp
  have hm_a : PredEq (mRun A MEmpty [symA]) (MPair s1 s2) := mStep_t1_empty ha
  have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair s1 s3) :=
    mRun_snoc_step A [symA] symB hm_a
      (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.1) (predEq_mPair_right hb2_eq_s3))
  have hm_abb : PredEq (mRun A MEmpty [symA, symB, symB]) (MPair s1 (A.step s3 symB)) :=
    mRun_snoc_step A [symA, symB] symB hm_ab (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.2.1)
  have hdf : 3 <= A.deficiency [symA, symB, symB, symA] :=
    deficiency_ge_3_of_step A [symA, symB, symB] symA hm_abb
      (mStep_t1_pair_out_free ha s1 (A.step s3 symB) hb3_out)
  refine And.intro (And.intro (is3Comp_of_word A _ (by decide) hdf) ?_) hdf
  refine short_lt_3_of_step2 A s1
    (fun P => PredEq P (MPair s1 s2) \/ PredEq P (MSing s1))
    (fun P => PredEq P (MPair s1 s2) \/ PredEq P (MSing s1) \/ PredEq P (MPair s1 s3))
    ?_ ?_ ?_ ?_ ?_
  . intro c; cases c
    . exact Or.inl (mStep_t1_empty ha)
    . exact Or.inr (mStep_t3_empty hb)
  . intro P c hP
    rcases hP with h | h <;> cases c
    . exact Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t1_pair_xy ha))
    . exact Or.inr (Or.inr (predEq_trans (predEq_mStep A h symB)
        (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.1) (predEq_mPair_right hb2_eq_s3))))
    . exact Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t1_sing_in ha (by simp)))
    . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB) (mStep_t3_sing_in hb (Or.inl rfl))))
  . intro P hP
    rcases hP with h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s1 s2)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s1)
  . intro P hP
    rcases hP with h | h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s1 s2)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s1)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s1 s3)
  . intro P c hP
    rcases hP with h | h | h <;> cases c
    . exact hasCardLe2_of_predEq A (predEq_trans (predEq_mStep A h symA) (mStep_t1_pair_xy ha))
        (hasCardLe2_mPair A s1 s2)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_pair_hit hb (Or.inl (by simp)))
    . exact hasCardLe2_of_predEq A (predEq_trans (predEq_mStep A h symA) (mStep_t1_sing_in ha (by simp)))
        (hasCardLe2_mPair A s1 s2)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_sing hb s1)
    . exact hasCardLe2_of_predEq A (predEq_trans (predEq_mStep A h symA)
        (mStep_t1_pair_sub ha (by simp) (by simp))) (hasCardLe2_mPair A s1 s2)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_pair_hit hb (Or.inl (by simp)))

/-- Helper for Proposition 13 positive side when `x = s3` and `y = s1`. -/
private theorem prop13_pos_x3y1 (A : BinSemiAut) {s1 s2 s3 : A.Q}
    (ha : IsType1 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsType3 (fun q => A.step q symB) s3 s1)
    (hb2_in : LMem (A.step s2 symB) [s1, s2, s3])
    (hno : Not (OrbSub (fun q => A.step q symB) (MSing s2) (fun q => LMem q [s1, s2, s3]))) :
    IsProper3Compressible A /\ 3 <= A.deficiency [symA, symB, symB, symA] := by
  have hb2_eq_s1 : A.step s2 symB = s1 := by
    rcases mem3_cases hb2_in with h | h | h
    . exact h
    . refine False.elim (hno (fun q hq => ?_))
      have hsub : OrbSub (fun q => A.step q symB) (MSing s2) (MSing s2) :=
        orbSub_of_closed (fun _ hs => hs) (fun r hr => by rw [hr]; exact h)
      rw [hsub q hq]; simp
    . exact False.elim (hb.2.2.1 s2 h)
  have hb1_out : Not (LMem (A.step s1 symB) [s1, s2, s3]) := by
    intro hm
    have hb1_12 : A.step s1 symB = s1 \/ A.step s1 symB = s2 := by
      rcases mem3_cases hm with h | h | h
      . exact Or.inl h
      . exact Or.inr h
      . exact False.elim (hb.2.2.1 s1 h)
    refine hno (fun q hq => ?_)
    have hsub : OrbSub (fun q => A.step q symB) (MSing s2) (MPair s1 s2) :=
      orbSub_of_closed (fun s hs => Or.inr hs) (fun r hr => by
        rcases hr with rfl | rfl
        . exact hb1_12
        . exact Or.inl hb2_eq_s1)
    rcases hsub q hq with rfl | rfl <;> simp
  have hm_a : PredEq (mRun A MEmpty [symA]) (MPair s1 s2) := mStep_t1_empty ha
  have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair s3 s1) :=
    mRun_snoc_step A [symA] symB hm_a
      (predEq_trans (mStep_t3_pair_hit_left hb (Or.inr rfl) ha.1) (predEq_mPair_right hb2_eq_s1))
  have hm_abb : PredEq (mRun A MEmpty [symA, symB, symB]) (MPair s3 (A.step s1 symB)) :=
    mRun_snoc_step A [symA, symB] symB hm_ab (mStep_t3_pair_hit_left hb (Or.inl rfl) (Ne.symm ha.2.1))
  have hdf : 3 <= A.deficiency [symA, symB, symB, symA] :=
    deficiency_ge_3_of_step A [symA, symB, symB] symA hm_abb
      (mStep_t1_pair_out_free ha s3 (A.step s1 symB) hb1_out)
  refine And.intro (And.intro (is3Comp_of_word A _ (by decide) hdf) ?_) hdf
  refine short_lt_3_of_step2 A s1
    (fun P => PredEq P (MPair s1 s2) \/ PredEq P (MSing s3))
    (fun P => PredEq P (MPair s1 s2) \/ PredEq P (MSing s3) \/ PredEq P (MPair s3 s1))
    ?_ ?_ ?_ ?_ ?_
  . intro c; cases c
    . exact Or.inl (mStep_t1_empty ha)
    . exact Or.inr (mStep_t3_empty hb)
  . intro P c hP
    rcases hP with h | h <;> cases c
    . exact Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t1_pair_xy ha))
    . exact Or.inr (Or.inr (predEq_trans (predEq_mStep A h symB)
        (predEq_trans (mStep_t3_pair_hit_left hb (Or.inr rfl) ha.1) (predEq_mPair_right hb2_eq_s1))))
    . exact Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t1_sing_in ha (by simp)))
    . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB) (mStep_t3_sing_in hb (Or.inl rfl))))
  . intro P hP
    rcases hP with h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s1 s2)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s3)
  . intro P hP
    rcases hP with h | h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s1 s2)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s3)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s3 s1)
  . intro P c hP
    rcases hP with h | h | h <;> cases c
    . exact hasCardLe2_of_predEq A (predEq_trans (predEq_mStep A h symA) (mStep_t1_pair_xy ha))
        (hasCardLe2_mPair A s1 s2)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_pair_hit hb (Or.inl (by simp)))
    . exact hasCardLe2_of_predEq A (predEq_trans (predEq_mStep A h symA) (mStep_t1_sing_in ha (by simp)))
        (hasCardLe2_mPair A s1 s2)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_sing hb s3)
    . exact hasCardLe2_of_predEq A (predEq_trans (predEq_mStep A h symA)
        (mStep_t1_pair_sub ha (by simp) (by simp))) (hasCardLe2_mPair A s1 s2)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_pair_hit hb (Or.inl (by simp)))

/-- Helper for Proposition 13 negative side when `x = s1`. -/
private theorem prop13_neg_x1 (A : BinSemiAut) {s1 s2 s3 y : A.Q}
    (ha : IsType1 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsType3 (fun q => A.step q symB) s1 y)
    (hfail : Not (LMem (A.step s2 symB) [s1, s2, s3]) \/
      OrbSub (fun q => A.step q symB) (MSing s2) (fun q => LMem q [s1, s2, s3])) :
    Not (IsProper3Compressible A) := by
  have hm_a : PredEq (mRun A MEmpty [symA]) (MPair s1 s2) := mStep_t1_empty ha
  have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair s1 (A.step s2 symB)) :=
    mRun_snoc_step A [symA] symB hm_a (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.1)
  rcases hfail with hout | horb
  . exact not_proper_of_short A [symA, symB, symA] (by decide)
      (deficiency_ge_3_of_step A [symA, symB] symA hm_ab (mStep_t1_pair_out_free ha s1 _ hout))
  . have hb2_in : LMem (A.step s2 symB) [s1, s2, s3] :=
      horb (A.step s2 symB) (inOrbSet_step (inOrbSet_of_mem rfl))
    rcases mem3_cases hb2_in with h | hb2_2 | hb2_3
    . exact False.elim (hb.2.2.1 s2 h)
    . refine not_proper_of_not_3comp A (not_3comp_of_list_inv A [MEmpty, MSing s1, MPair s1 s2]
        (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
      . intro P hP c
        rcases mem3_cases hP with rfl | rfl | rfl
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_empty ha))
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty hb))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_sing_in ha (by simp)))
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in hb (Or.inl rfl)))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_pair_xy ha))
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
              (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.1) (predEq_mPair_right hb2_2)))
      . intro P hP
        rcases mem3_cases hP with rfl | rfl | rfl
        . exact hasCardLe2_mEmpty A s1
        . exact hasCardLe2_mSing A s1
        . exact hasCardLe2_mPair A s1 s2
    . have hb3_in : LMem (A.step s3 symB) [s1, s2, s3] := by
        have hr : LMem (A.step (A.step s2 symB) symB) [s1, s2, s3] :=
          horb _ (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem rfl)))
        rw [hb2_3] at hr; exact hr
      refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
        [MEmpty, MSing s1, MPair s1 s2, MPair s1 s3]
        (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
      . intro P hP c
        rcases mem4_cases hP with rfl | rfl | rfl | rfl
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_empty ha))
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty hb))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_sing_in ha (by simp)))
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in hb (Or.inl rfl)))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_pair_xy ha))
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
              (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.1) (predEq_mPair_right hb2_3)))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
              (mStep_t1_pair_sub ha (by simp) (by simp)))
          . rcases mem3_cases hb3_in with h | hb3_2 | hb3_3
            . exact False.elim (hb.2.2.1 s3 h)
            . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.2.1) (predEq_mPair_right hb3_2)))
            . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.2.1) (predEq_mPair_right hb3_3)))
      . intro P hP
        rcases mem4_cases hP with rfl | rfl | rfl | rfl
        . exact hasCardLe2_mEmpty A s1
        . exact hasCardLe2_mSing A s1
        . exact hasCardLe2_mPair A s1 s2
        . exact hasCardLe2_mPair A s1 s3

/-- Helper for Proposition 13 negative side when `x = s3` and `y = s1`. -/
private theorem prop13_neg_x3y1 (A : BinSemiAut) {s1 s2 s3 : A.Q}
    (ha : IsType1 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsType3 (fun q => A.step q symB) s3 s1)
    (hfail : Not (LMem (A.step s2 symB) [s1, s2, s3]) \/
      OrbSub (fun q => A.step q symB) (MSing s2) (fun q => LMem q [s1, s2, s3])) :
    Not (IsProper3Compressible A) := by
  have hm_a : PredEq (mRun A MEmpty [symA]) (MPair s1 s2) := mStep_t1_empty ha
  have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair s3 (A.step s2 symB)) :=
    mRun_snoc_step A [symA] symB hm_a (mStep_t3_pair_hit_left hb (Or.inr rfl) ha.1)
  rcases hfail with hout | horb
  . exact not_proper_of_short A [symA, symB, symA] (by decide)
      (deficiency_ge_3_of_step A [symA, symB] symA hm_ab (mStep_t1_pair_out_free ha s3 _ hout))
  . have hb2_in : LMem (A.step s2 symB) [s1, s2, s3] :=
      horb (A.step s2 symB) (inOrbSet_step (inOrbSet_of_mem rfl))
    rcases mem3_cases hb2_in with hb2_1 | hb2_2 | h
    . have hb1_in : LMem (A.step s1 symB) [s1, s2, s3] := by
        have hr : LMem (A.step (A.step s2 symB) symB) [s1, s2, s3] :=
          horb _ (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem rfl)))
        rw [hb2_1] at hr; exact hr
      refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
        [MEmpty, MSing s3, MPair s1 s2, MPair s3 s1, MPair s3 s2]
        (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
      . intro P hP c
        rcases List.mem_cons.mp hP with rfl | h1
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_empty ha))
          . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t3_empty hb))
        . rcases List.mem_cons.mp h1 with rfl | h2
          . cases c
            . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_sing_in ha (by simp)))
            . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t3_sing_in hb (Or.inl rfl)))
          . rcases List.mem_cons.mp h2 with rfl | h3
            . cases c
              . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_pair_xy ha))
              . exact Exists.intro (MPair s3 s1) (And.intro (by simp)
                  (predEq_trans (mStep_t3_pair_hit_left hb (Or.inr rfl) ha.1) (predEq_mPair_right hb2_1)))
            . rcases List.mem_cons.mp h3 with rfl | h4
              . cases c
                . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                    (mStep_t1_pair_sub ha (by simp) (by simp)))
                . rcases mem3_cases hb1_in with hb1_1 | hb1_2 | h3'
                  . exact Exists.intro (MPair s3 s1) (And.intro (by simp)
                      (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) (Ne.symm ha.2.1))
                        (predEq_mPair_right hb1_1)))
                  . exact Exists.intro (MPair s3 s2) (And.intro (by simp)
                      (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) (Ne.symm ha.2.1))
                        (predEq_mPair_right hb1_2)))
                  . exact False.elim (hb.2.2.1 s1 h3')
              . rcases List.mem_singleton.mp h4 with rfl
                cases c
                . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                    (mStep_t1_pair_sub ha (by simp) (by simp)))
                . exact Exists.intro (MPair s3 s1) (And.intro (by simp)
                    (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) (Ne.symm ha.2.2.1))
                      (predEq_mPair_right hb2_1)))
      . intro P hP
        rcases List.mem_cons.mp hP with rfl | h1; exact hasCardLe2_mEmpty A s1
        rcases List.mem_cons.mp h1 with rfl | h2; exact hasCardLe2_mSing A s3
        rcases List.mem_cons.mp h2 with rfl | h3; exact hasCardLe2_mPair A s1 s2
        rcases List.mem_cons.mp h3 with rfl | h4; exact hasCardLe2_mPair A s3 s1
        rcases List.mem_singleton.mp h4 with rfl; exact hasCardLe2_mPair A s3 s2
    . refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
        [MEmpty, MSing s3, MPair s1 s2, MPair s3 s2]
        (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
      . intro P hP c
        rcases mem4_cases hP with rfl | rfl | rfl | rfl
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_empty ha))
          . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t3_empty hb))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_sing_in ha (by simp)))
          . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t3_sing_in hb (Or.inl rfl)))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp) (mStep_t1_pair_xy ha))
          . exact Exists.intro (MPair s3 s2) (And.intro (by simp)
              (predEq_trans (mStep_t3_pair_hit_left hb (Or.inr rfl) ha.1) (predEq_mPair_right hb2_2)))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
              (mStep_t1_pair_sub ha (by simp) (by simp)))
          . exact Exists.intro (MPair s3 s2) (And.intro (by simp)
              (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) (Ne.symm ha.2.2.1))
                (predEq_mPair_right hb2_2)))
      . intro P hP
        rcases mem4_cases hP with rfl | rfl | rfl | rfl
        . exact hasCardLe2_mEmpty A s1
        . exact hasCardLe2_mSing A s3
        . exact hasCardLe2_mPair A s1 s2
        . exact hasCardLe2_mPair A s3 s2
    . exact False.elim (hb.2.2.1 s2 h)

/-- Proposition 13 witness: under `Prop13Cond`, `ab^2a` 3-compresses `A`. -/
theorem prop13_word (A : BinSemiAut) {s1 s2 s3 x y : A.Q}
    (ha : IsType1 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsType3 (fun q => A.step q symB) x y)
    (hc : Prop13Cond A s1 s2 s3 x y) :
    3 <= A.deficiency [symA, symB, symB, symA] := by
  rcases mem3_cases hc.1 with rfl | rfl | rfl
  . have h := hc.2.2.1 rfl
    exact (prop13_pos_x1 A ha hb h.1 h.2).2
  . have hc' := prop13_cond_swap A hc
    have h := hc'.2.2.1 rfl
    exact (prop13_pos_x1 A (isType1_swap ha) hb h.1 h.2).2
  . rcases hc.2.1 with hx | hy
    . rcases mem2_cases hx with h | h
      . exact False.elim (ha.2.1 h.symm)
      . exact False.elim (ha.2.2.1 h.symm)
    . rcases mem2_cases hy with rfl | rfl
      . have h := (hc.2.2.2.2 rfl).1 rfl
        exact (prop13_pos_x3y1 A ha hb h.1 h.2).2
      . have hc' := prop13_cond_swap A hc
        have h := (hc'.2.2.2.2 rfl).1 rfl
        exact (prop13_pos_x3y1 A (isType1_swap ha) hb h.1 h.2).2

/-- Proposition 13 (DMTCS 2017): exact characterization of proper 3-compressible `(1, 3)`-automata. -/
theorem prop13_iff (A : BinSemiAut) {s1 s2 s3 x y : A.Q}
    (ha : IsType1 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsType3 (fun q => A.step q symB) x y) :
    IsProper3Compressible A <-> Prop13Cond A s1 s2 s3 x y := by
  classical
  refine Iff.intro (fun hp => ?_) (fun hc => ?_)
  . have hx : LMem x [s1, s2, s3] := by
      by_cases h : LMem x [s1, s2, s3]
      . exact h
      . exact False.elim (not_proper_of_short A [symB, symA] (by decide)
          (deficiency_ge_3_of_step A [symB] symA (mStep_t3_empty hb) (mStep_t1_sing_out ha h)) hp)
    have hinter : LMem x [s1, s2] \/ LMem y [s1, s2] := by
      by_cases h : LMem x [s1, s2] \/ LMem y [s1, s2]
      . exact h
      . have hs1x : Not (s1 = x) := fun e => h (Or.inl (by rw [<- e]; exact List.mem_cons_self))
        have hs1y : Not (s1 = y) := fun e => h (Or.inr (by rw [<- e]; exact List.mem_cons_self))
        have hs2x : Not (s2 = x) := fun e => h (Or.inl (by rw [<- e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
        have hs2y : Not (s2 = y) := fun e => h (Or.inr (by rw [<- e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
        exact False.elim (not_proper_of_short A [symA, symB] (by decide)
          (deficiency_ge_3_of_step A [symA] symB (mStep_t1_empty ha)
            (mStep_t3_pair_out hb ha.1 hs1x hs1y hs2x hs2y)) hp)
    refine And.intro hx (And.intro hinter (And.intro ?_ (And.intro ?_ ?_)))
    . intro hx1; subst x
      by_cases h1 : LMem (A.step s2 symB) [s1, s2, s3]
      . by_cases h2 : OrbSub (fun q => A.step q symB) (MSing s2) (fun q => LMem q [s1, s2, s3])
        . exact False.elim (prop13_neg_x1 A ha hb (Or.inr h2) hp)
        . exact And.intro h1 h2
      . exact False.elim (prop13_neg_x1 A ha hb (Or.inl h1) hp)
    . intro hx2; subst x
      have ha' := isType1_swap ha
      by_cases h1 : LMem (A.step s1 symB) [s2, s1, s3]
      . by_cases h2 : OrbSub (fun q => A.step q symB) (MSing s1) (fun q => LMem q [s2, s1, s3])
        . exact False.elim (prop13_neg_x1 A ha' hb (Or.inr h2) hp)
        . refine And.intro (by rcases mem3_cases h1 with h | h | h <;> rw [h] <;> simp) ?_
          intro ho; exact h2 (fun q hq => by rcases mem3_cases (ho q hq) with h | h | h <;> rw [h] <;> simp)
      . exact False.elim (prop13_neg_x1 A ha' hb (Or.inl h1) hp)
    . intro hx3; subst x
      refine And.intro (fun hy1 => ?_) (fun hy2 => ?_)
      . subst y
        by_cases h1 : LMem (A.step s2 symB) [s1, s2, s3]
        . by_cases h2 : OrbSub (fun q => A.step q symB) (MSing s2) (fun q => LMem q [s1, s2, s3])
          . exact False.elim (prop13_neg_x3y1 A ha hb (Or.inr h2) hp)
          . exact And.intro h1 h2
        . exact False.elim (prop13_neg_x3y1 A ha hb (Or.inl h1) hp)
      . subst y
        have ha' := isType1_swap ha
        by_cases h1 : LMem (A.step s1 symB) [s2, s1, s3]
        . by_cases h2 : OrbSub (fun q => A.step q symB) (MSing s1) (fun q => LMem q [s2, s1, s3])
          . exact False.elim (prop13_neg_x3y1 A ha' hb (Or.inr h2) hp)
          . refine And.intro (by rcases mem3_cases h1 with h | h | h <;> rw [h] <;> simp) ?_
            intro ho; exact h2 (fun q hq => by rcases mem3_cases (ho q hq) with h | h | h <;> rw [h] <;> simp)
        . exact False.elim (prop13_neg_x3y1 A ha' hb (Or.inl h1) hp)
  . rcases mem3_cases hc.1 with rfl | rfl | rfl
    . have h := hc.2.2.1 rfl; exact (prop13_pos_x1 A ha hb h.1 h.2).1
    . have hc' := prop13_cond_swap A hc
      have h := hc'.2.2.1 rfl; exact (prop13_pos_x1 A (isType1_swap ha) hb h.1 h.2).1
    . rcases hc.2.1 with hx | hy
      . rcases mem2_cases hx with h | h
        . exact False.elim (ha.2.1 h.symm)
        . exact False.elim (ha.2.2.1 h.symm)
      . rcases mem2_cases hy with rfl | rfl
        . have h := (hc.2.2.2.2 rfl).1 rfl; exact (prop13_pos_x3y1 A ha hb h.1 h.2).1
        . have hc' := prop13_cond_swap A hc
          have h := (hc'.2.2.2.2 rfl).1 rfl; exact (prop13_pos_x3y1 A (isType1_swap ha) hb h.1 h.2).1

/-! ## Section 4: Proposition 14 (`(2, 3)`-Automata) -/

/-- Exact characterization predicate of Proposition 14 for a `(2, 3)`-automaton. -/
def Prop14Cond (A : BinSemiAut) (s1 s2 s3 s4 x y : A.Q) : Prop :=
  LMem x [s1, s2, s3, s4] /\
    (x = s1 -> A.step s3 symB = s4 /\
      Not (OrbSub (fun q => A.step q symB) (MSing s3) (MPair s3 s4))) /\
    (x = s2 -> LMem y [s1, s3] /\
      (y = s1 -> A.step s3 symB = s4 /\ Not (A.step s4 symB = s3)) /\
      (y = s3 -> LMem (A.step s1 symB) [s3, s4])) /\
    (x = s3 -> A.step s1 symB = s2 /\
      Not (OrbSub (fun q => A.step q symB) (MSing s1) (MPair s1 s2))) /\
    (x = s4 -> LMem y [s1, s3] /\
      (y = s1 -> LMem (A.step s3 symB) [s1, s2]) /\
      (y = s3 -> A.step s1 symB = s2 /\ Not (A.step s2 symB = s1)))

private theorem prop14_cond_swap (A : BinSemiAut) {s1 s2 s3 s4 x y : A.Q}
    (hc : Prop14Cond A s1 s2 s3 s4 x y) : Prop14Cond A s3 s4 s1 s2 x y := by
  have hm4 : LMem x [s3, s4, s1, s2] := by rcases mem4_cases hc.1 with rfl | rfl | rfl | rfl <;> simp
  have hy13 : LMem y [s1, s3] -> LMem y [s3, s1] := fun h => by rcases mem2_cases h with rfl | rfl <;> simp
  refine And.intro hm4 (And.intro hc.2.2.2.1 (And.intro ?_ (And.intro hc.2.1 ?_)))
  . intro hx; have h := hc.2.2.2.2 hx
    exact And.intro (hy13 h.1) (And.intro h.2.2 h.2.1)
  . intro hx; have h := hc.2.2.1 hx
    exact And.intro (hy13 h.1) (And.intro h.2.2 h.2.1)

/-- Helper for Proposition 14 positive side when `x = s1`. -/
private theorem prop14_pos_x1 (A : BinSemiAut) {s1 s2 s3 s4 y : A.Q}
    (ha : IsType2 (fun q => A.step q symA) s1 s2 s3 s4)
    (hb : IsType3 (fun q => A.step q symB) s1 y)
    (hb3 : A.step s3 symB = s4)
    (hno : Not (OrbSub (fun q => A.step q symB) (MSing s3) (MPair s3 s4))) :
    IsProper3Compressible A /\ 3 <= A.deficiency [symA, symB, symB, symA] := by
  have hb4_ne34 : Not (A.step s4 symB = s3) /\ Not (A.step s4 symB = s4) := by
    refine And.intro (fun h => hno (orbSub_of_closed (fun _ hs => Or.inl hs) (fun q hq => by
      rcases hq with rfl | rfl; exact Or.inr hb3; exact Or.inl h)))
      (fun h => hno (orbSub_of_closed (fun _ hs => Or.inl hs) (fun q hq => by
      rcases hq with rfl | rfl; exact Or.inr hb3; exact Or.inr h)))
  have hb4_ne1 : Not (A.step s4 symB = s1) := hb.2.2.1 s4
  have hm_a : PredEq (mRun A MEmpty [symA]) (MPair s1 s3) := mStep_t2_empty ha
  have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair s1 s4) :=
    mRun_snoc_step A [symA] symB hm_a
      (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.2.1) (predEq_mPair_right hb3))
  have hm_abb : PredEq (mRun A MEmpty [symA, symB, symB]) (MPair s1 (A.step s4 symB)) :=
    mRun_snoc_step A [symA, symB] symB hm_ab (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.2.2.1)
  have hbad : Not (T2Split s1 s2 s3 s4 s1 (A.step s4 symB)) := by
    intro hs
    rcases hs with hs | hs
    . rcases mem2_cases hs.2 with h | h
      . exact hb4_ne34.1 h
      . exact hb4_ne34.2 h
    . rcases mem2_cases hs.2 with h | h
      . exact ha.2.1 h
      . exact ha.2.2.1 h
  have hdf : 3 <= A.deficiency [symA, symB, symB, symA] := by
    match mStep_t2_pair_bad ha (Ne.symm hb4_ne1) hbad with
    | Exists.intro _ htri => exact deficiency_ge_3_of_step A [symA, symB, symB] symA hm_abb htri
  refine And.intro (And.intro (is3Comp_of_word A _ (by decide) hdf) ?_) hdf
  refine short_lt_3_of_step2 A s1
    (fun P => PredEq P (MPair s1 s3) \/ PredEq P (MSing s1))
    (fun P => PredEq P (MPair s1 s3) \/ PredEq P (MSing s1) \/ PredEq P (MPair s1 s4))
    ?_ ?_ ?_ ?_ ?_
  . intro c; cases c
    . exact Or.inl (mStep_t2_empty ha)
    . exact Or.inr (mStep_t3_empty hb)
  . intro P c hP
    rcases hP with h | h <;> cases c
    . exact Or.inl (predEq_trans (predEq_mStep A h symA)
        (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self))
    . exact Or.inr (Or.inr (predEq_trans (predEq_mStep A h symB)
        (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.2.1) (predEq_mPair_right hb3))))
    . exact Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t2_sing_in ha (by simp)))
    . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB) (mStep_t3_sing_in hb (Or.inl rfl))))
  . intro P hP
    rcases hP with h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s1)
  . intro P hP
    rcases hP with h | h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s1)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s1 s4)
  . intro P c hP
    rcases hP with h | h | h <;> cases c
    . exact hasCardLe2_of_predEq A (predEq_trans (predEq_mStep A h symA)
        (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self)) (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_pair_hit hb (Or.inl (by simp)))
    . exact hasCardLe2_of_predEq A (predEq_trans (predEq_mStep A h symA) (mStep_t2_sing_in ha (by simp)))
        (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_sing hb s1)
    . exact hasCardLe2_of_predEq A (predEq_trans (predEq_mStep A h symA)
        (mStep_t2_pair_split_symm ha (Or.inl (And.intro (by simp) (by simp))))) (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_pair_hit hb (Or.inl (by simp)))

/-- Helper for Proposition 14 positive side when `x = s2` and `y = s1`. -/
private theorem prop14_pos_x2y1 (A : BinSemiAut) {s1 s2 s3 s4 : A.Q}
    (ha : IsType2 (fun q => A.step q symA) s1 s2 s3 s4)
    (hb : IsType3 (fun q => A.step q symB) s2 s1)
    (hb3 : A.step s3 symB = s4)
    (hb4 : Not (A.step s4 symB = s3)) :
    IsProper3Compressible A /\ 3 <= A.deficiency [symA, symB, symB, symA] := by
  have hb4_ne4 : Not (A.step s4 symB = s4) := by
    intro h
    have hp := t3_inj_ne hb (h.trans hb3.symm) (Ne.symm ha.2.2.2.2.2.1)
    rcases mem2_cases hp.1 with h' | h'
    . exact ha.2.2.2.2.1 h'.symm
    . exact ha.2.2.1 h'.symm
  have hb4_ne2 : Not (A.step s4 symB = s2) := hb.2.2.1 s4
  have hm_a : PredEq (mRun A MEmpty [symA]) (MPair s1 s3) := mStep_t2_empty ha
  have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair s2 s4) :=
    mRun_snoc_step A [symA] symB hm_a
      (predEq_trans (mStep_t3_pair_hit_left hb (Or.inr rfl) ha.2.1) (predEq_mPair_right hb3))
  have hm_abb : PredEq (mRun A MEmpty [symA, symB, symB]) (MPair s2 (A.step s4 symB)) :=
    mRun_snoc_step A [symA, symB] symB hm_ab (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.2.2.2.2.1)
  have hbad : Not (T2Split s1 s2 s3 s4 s2 (A.step s4 symB)) := by
    intro hs
    rcases hs with hs | hs
    . rcases mem2_cases hs.2 with h | h
      . exact hb4 h
      . exact hb4_ne4 h
    . rcases mem2_cases hs.2 with h | h
      . exact ha.2.2.2.1 h
      . exact ha.2.2.2.2.1 h
  have hdf : 3 <= A.deficiency [symA, symB, symB, symA] := by
    match mStep_t2_pair_bad ha (Ne.symm hb4_ne2) hbad with
    | Exists.intro _ htri => exact deficiency_ge_3_of_step A [symA, symB, symB] symA hm_abb htri
  refine And.intro (And.intro (is3Comp_of_word A _ (by decide) hdf) ?_) hdf
  refine short_lt_3_of_step2 A s1
    (fun P => PredEq P (MPair s1 s3) \/ PredEq P (MSing s2))
    (fun P => PredEq P (MPair s1 s3) \/ PredEq P (MSing s2) \/ PredEq P (MPair s2 s4))
    ?_ ?_ ?_ ?_ ?_
  . intro c; cases c
    . exact Or.inl (mStep_t2_empty ha)
    . exact Or.inr (mStep_t3_empty hb)
  . intro P c hP
    rcases hP with h | h <;> cases c
    . exact Or.inl (predEq_trans (predEq_mStep A h symA)
        (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self))
    . exact Or.inr (Or.inr (predEq_trans (predEq_mStep A h symB)
        (predEq_trans (mStep_t3_pair_hit_left hb (Or.inr rfl) ha.2.1) (predEq_mPair_right hb3))))
    . exact Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t2_sing_in ha (by simp)))
    . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB) (mStep_t3_sing_in hb (Or.inl rfl))))
  . intro P hP
    rcases hP with h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s2)
  . intro P hP
    rcases hP with h | h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s2)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s2 s4)
  . intro P c hP
    rcases hP with h | h | h <;> cases c
    . exact hasCardLe2_of_predEq A (predEq_trans (predEq_mStep A h symA)
        (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self)) (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_pair_hit hb (Or.inl (by simp)))
    . exact hasCardLe2_of_predEq A (predEq_trans (predEq_mStep A h symA) (mStep_t2_sing_in ha (by simp)))
        (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_sing hb s2)
    . exact hasCardLe2_of_predEq A (predEq_trans (predEq_mStep A h symA)
        (mStep_t2_pair_split_symm ha (Or.inl (And.intro (by simp) (by simp))))) (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_pair_hit hb (Or.inl (by simp)))

/-- Helper for Proposition 14 positive side when `x = s2` and `y = s3`. -/
private theorem prop14_pos_x2y3 (A : BinSemiAut) {s1 s2 s3 s4 : A.Q}
    (ha : IsType2 (fun q => A.step q symA) s1 s2 s3 s4)
    (hb : IsType3 (fun q => A.step q symB) s2 s3)
    (hb1 : LMem (A.step s1 symB) [s3, s4]) :
    IsProper3Compressible A /\
      (3 <= A.deficiency [symA, symB, symB, symA] \/
        3 <= A.deficiency [symA, symB, symB, symB, symA]) := by
  classical
  have hm_a : PredEq (mRun A MEmpty [symA]) (MPair s1 s3) := mStep_t2_empty ha
  have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair s2 (A.step s1 symB)) :=
    mRun_snoc_step A [symA] symB hm_a (mStep_t3_pair_hit_right hb (Or.inr rfl) ha.2.1)
  have hb1_ne2 : Not (A.step s1 symB = s2) := hb.2.2.1 s1
  have hm_abb : PredEq (mRun A MEmpty [symA, symB, symB]) (MPair s2 (A.step (A.step s1 symB) symB)) :=
    mRun_snoc_step A [symA, symB] symB hm_ab (mStep_t3_pair_hit_left hb (Or.inl rfl) (Ne.symm hb1_ne2))
  have hwit : 3 <= A.deficiency [symA, symB, symB, symA] \/
      3 <= A.deficiency [symA, symB, symB, symB, symA] := by
    by_cases h2 : LMem (A.step (A.step s1 symB) symB) [s3, s4]
    . have hb2_ne2 : Not (A.step (A.step s1 symB) symB = s2) := hb.2.2.1 _
      have hm_abbb : PredEq (mRun A MEmpty [symA, symB, symB, symB])
          (MPair s2 (A.step (A.step (A.step s1 symB) symB) symB)) :=
        mRun_snoc_step A [symA, symB, symB] symB hm_abb
          (mStep_t3_pair_hit_left hb (Or.inl rfl) (Ne.symm hb2_ne2))
      have hb1_ne_b2 : Not (A.step s1 symB = A.step (A.step s1 symB) symB) := by
        intro heq
        have h1ne : Not (s1 = A.step s1 symB) := by
          rcases mem2_cases hb1 with h | h
          . rw [h]; exact ha.2.1
          . rw [h]; exact ha.2.2.1
        have hp := t3_inj_ne hb heq h1ne
        rcases mem2_cases hp.1 with h | h
        . exact ha.1 h
        . exact ha.2.1 h
      have hb3_out : Not (LMem (A.step (A.step (A.step s1 symB) symB) symB) [s3, s4]) := by
        intro hm3
        rcases mem2_cases hb1 with h1 | h1
        . rcases mem2_cases h2 with h2' | h2'
          . exact hb1_ne_b2 (h1.trans h2'.symm)
          . have h34 : A.step s3 symB = s4 := (congrArg (fun q => A.step q symB) h1).symm.trans h2'
            rcases mem2_cases hm3 with h3' | h3'
            . have h43 : A.step s4 symB = s3 := (congrArg (fun q => A.step q symB) h2').symm.trans h3'
              have hp := t3_inj_ne hb (h43.trans h1.symm) (Ne.symm ha.2.2.1)
              rcases mem2_cases hp.1 with h | h
              . exact ha.2.2.2.2.1 h.symm
              . exact ha.2.2.2.2.2.1 h.symm
            . have h44 : A.step s4 symB = s4 := (congrArg (fun q => A.step q symB) h2').symm.trans h3'
              have hp := t3_inj_ne hb (h44.trans h34.symm) (Ne.symm ha.2.2.2.2.2.1)
              rcases mem2_cases hp.1 with h | h
              . exact ha.2.2.2.2.1 h.symm
              . exact ha.2.2.2.2.2.1 h.symm
        . rcases mem2_cases h2 with h2' | h2'
          . have h43 : A.step s4 symB = s3 := (congrArg (fun q => A.step q symB) h1).symm.trans h2'
            rcases mem2_cases hm3 with h3' | h3'
            . have h33 : A.step s3 symB = s3 := (congrArg (fun q => A.step q symB) h2').symm.trans h3'
              have hp := t3_inj_ne hb (h33.trans h43.symm) ha.2.2.2.2.2.1
              rcases mem2_cases hp.2 with h | h
              . exact ha.2.2.2.2.1 h.symm
              . exact ha.2.2.2.2.2.1 h.symm
            . have h34 : A.step s3 symB = s4 := (congrArg (fun q => A.step q symB) h2').symm.trans h3'
              have hp := t3_inj_ne hb (h34.trans h1.symm) (Ne.symm ha.2.1)
              rcases mem2_cases hp.2 with h | h
              . exact ha.1 h
              . exact ha.2.1 h
          . exact hb1_ne_b2 (h1.trans h2'.symm)
      have hbad : Not (T2Split s1 s2 s3 s4 s2 (A.step (A.step (A.step s1 symB) symB) symB)) := by
        intro hs
        rcases hs with hs | hs
        . exact hb3_out hs.2
        . rcases mem2_cases hs.2 with h | h
          . exact ha.2.2.2.1 h
          . exact ha.2.2.2.2.1 h
      match mStep_t2_pair_bad ha (Ne.symm (hb.2.2.1 _)) hbad with
      | Exists.intro _ htri =>
        exact Or.inr (deficiency_ge_3_of_step A [symA, symB, symB, symB] symA hm_abbb htri)
    . have hbad : Not (T2Split s1 s2 s3 s4 s2 (A.step (A.step s1 symB) symB)) := by
        intro hs
        rcases hs with hs | hs
        . exact h2 hs.2
        . rcases mem2_cases hs.2 with h | h
          . exact ha.2.2.2.1 h
          . exact ha.2.2.2.2.1 h
      match mStep_t2_pair_bad ha (Ne.symm (hb.2.2.1 _)) hbad with
      | Exists.intro _ htri =>
        exact Or.inl (deficiency_ge_3_of_step A [symA, symB, symB] symA hm_abb htri)
  have hcomp : IsKCompressible A 3 :=
    hwit.elim (is3Comp_of_word A _ (by decide)) (is3Comp_of_word A _ (by decide))
  refine And.intro (And.intro hcomp ?_) hwit
  refine short_lt_3_of_step2 A s1
    (fun P => PredEq P (MPair s1 s3) \/ PredEq P (MSing s2))
    (fun P => PredEq P (MPair s1 s3) \/ PredEq P (MSing s2) \/ PredEq P (MPair s2 (A.step s1 symB)))
    ?_ ?_ ?_ ?_ ?_
  . intro c; cases c
    . exact Or.inl (mStep_t2_empty ha)
    . exact Or.inr (mStep_t3_empty hb)
  . intro P c hP
    rcases hP with h | h <;> cases c
    . exact Or.inl (predEq_trans (predEq_mStep A h symA)
        (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self))
    . exact Or.inr (Or.inr (predEq_trans (predEq_mStep A h symB)
        (mStep_t3_pair_hit_right hb (Or.inr rfl) ha.2.1)))
    . exact Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t2_sing_in ha (by simp)))
    . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB) (mStep_t3_sing_in hb (Or.inl rfl))))
  . intro P hP
    rcases hP with h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s2)
  . intro P hP
    rcases hP with h | h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s2)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s2 (A.step s1 symB))
  . intro P c hP
    rcases hP with h | h | h <;> cases c
    . exact hasCardLe2_of_predEq A (predEq_trans (predEq_mStep A h symA)
        (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self)) (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_pair_hit hb (Or.inr (by simp)))
    . exact hasCardLe2_of_predEq A (predEq_trans (predEq_mStep A h symA) (mStep_t2_sing_in ha (by simp)))
        (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_sing hb s2)
    . exact hasCardLe2_of_predEq A (predEq_trans (predEq_mStep A h symA)
        (mStep_t2_pair_split_symm ha (Or.inl (And.intro (by simp) hb1)))) (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_pair_hit hb (Or.inl (by simp)))

/-- Helper for Proposition 14 negative side when `x = s1`. -/
private theorem prop14_neg_x1 (A : BinSemiAut) {s1 s2 s3 s4 y : A.Q}
    (ha : IsType2 (fun q => A.step q symA) s1 s2 s3 s4)
    (hb : IsType3 (fun q => A.step q symB) s1 y)
    (hfail : Not (A.step s3 symB = s4) \/
      OrbSub (fun q => A.step q symB) (MSing s3) (MPair s3 s4)) :
    Not (IsProper3Compressible A) := by
  classical
  have hm_a : PredEq (mRun A MEmpty [symA]) (MPair s1 s3) := mStep_t2_empty ha
  have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair s1 (A.step s3 symB)) :=
    mRun_snoc_step A [symA] symB hm_a (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.2.1)
  by_cases hb3 : A.step s3 symB = s4
  . rcases hfail with hne | horb
    . exact False.elim (hne hb3)
    . have hb4 : A.step s4 symB = s3 \/ A.step s4 symB = s4 := by
        have hr : MPair s3 s4 (A.step (A.step s3 symB) symB) :=
          horb _ (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem rfl)))
        rw [hb3] at hr
        exact hr
      refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
        [MEmpty, MSing s1, MPair s1 s3, MPair s1 s4]
        (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
      . intro P hP c
        rcases mem4_cases hP with rfl | rfl | rfl | rfl
        . cases c
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_empty ha))
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty hb))
        . cases c
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_sing_in ha (by simp)))
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in hb (Or.inl rfl)))
        . cases c
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
              (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self))
          . exact Exists.intro (MPair s1 s4) (And.intro (by simp)
              (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.2.1) (predEq_mPair_right hb3)))
        . cases c
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
              (mStep_t2_pair_split_symm ha (Or.inl (And.intro (by simp) (by simp)))))
          . rcases hb4 with h | h
            . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.2.2.1) (predEq_mPair_right h)))
            . exact Exists.intro (MPair s1 s4) (And.intro (by simp)
                (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.2.2.1) (predEq_mPair_right h)))
      . intro P hP
        rcases mem4_cases hP with rfl | rfl | rfl | rfl
        . exact hasCardLe2_mEmpty A s1
        . exact hasCardLe2_mSing A s1
        . exact hasCardLe2_mPair A s1 s3
        . exact hasCardLe2_mPair A s1 s4
  . by_cases hb3_3 : A.step s3 symB = s3
    . refine not_proper_of_not_3comp A (not_3comp_of_list_inv A [MEmpty, MSing s1, MPair s1 s3]
        (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_)
      . intro P hP c
        rcases mem3_cases hP with rfl | rfl | rfl
        . cases c
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_empty ha))
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty hb))
        . cases c
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_sing_in ha (by simp)))
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in hb (Or.inl rfl)))
        . cases c
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
              (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self))
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
              (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.2.1) (predEq_mPair_right hb3_3)))
      . intro P hP
        rcases mem3_cases hP with rfl | rfl | rfl
        . exact hasCardLe2_mEmpty A s1
        . exact hasCardLe2_mSing A s1
        . exact hasCardLe2_mPair A s1 s3
    . have hbad : Not (T2Split s1 s2 s3 s4 s1 (A.step s3 symB)) := by
        intro hs
        rcases hs with hs | hs
        . rcases mem2_cases hs.2 with h | h; exact hb3_3 h; exact hb3 h
        . rcases mem2_cases hs.2 with h | h; exact ha.2.1 h; exact ha.2.2.1 h
      match mStep_t2_pair_bad ha (Ne.symm (hb.2.2.1 s3)) hbad with
      | Exists.intro _ htri =>
        exact not_proper_of_short A [symA, symB, symA] (by decide)
          (deficiency_ge_3_of_step A [symA, symB] symA hm_ab htri)

/-- Helper for Proposition 14 negative side when `x = s2`. -/
private theorem prop14_neg_x2 (A : BinSemiAut) {s1 s2 s3 s4 y : A.Q}
    (ha : IsType2 (fun q => A.step q symA) s1 s2 s3 s4)
    (hb : IsType3 (fun q => A.step q symB) s2 y)
    (hp : IsProper3Compressible A) :
    LMem y [s1, s3] /\
      (y = s1 -> A.step s3 symB = s4 /\ Not (A.step s4 symB = s3)) /\
      (y = s3 -> LMem (A.step s1 symB) [s3, s4]) := by
  classical
  have hm_a : PredEq (mRun A MEmpty [symA]) (MPair s1 s3) := mStep_t2_empty ha
  have hy13 : LMem y [s1, s3] := by
    by_cases h : LMem y [s1, s3]
    . exact h
    . have h1y : Not (s1 = y) := fun e => h (by rw [<- e]; exact List.mem_cons_self)
      have h3y : Not (s3 = y) := fun e => h (by rw [<- e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      exact False.elim (not_proper_of_short A [symA, symB] (by decide)
        (deficiency_ge_3_of_step A [symA] symB hm_a
          (mStep_t3_pair_out hb ha.2.1 ha.1 h1y (Ne.symm ha.2.2.2.1) h3y)) hp)
  refine And.intro hy13 (And.intro ?_ ?_)
  . intro hy1; subst y
    have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair s2 (A.step s3 symB)) :=
      mRun_snoc_step A [symA] symB hm_a (mStep_t3_pair_hit_left hb (Or.inr rfl) ha.2.1)
    have hb3 : A.step s3 symB = s4 := by
      by_cases h : A.step s3 symB = s4
      . exact h
      . by_cases h3 : A.step s3 symB = s3
        . exact False.elim (not_proper_of_not_3comp A (not_3comp_of_list_inv A
            [MEmpty, MSing s2, MPair s1 s3, MPair s2 s3]
            (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _)))
            (fun P hP c => by
              rcases mem4_cases hP with rfl | rfl | rfl | rfl
              . cases c
                . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_empty ha))
                . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t3_empty hb))
              . cases c
                . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_sing_in ha (by simp)))
                . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t3_sing_in hb (Or.inl rfl)))
              . cases c
                . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                    (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self))
                . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                    (predEq_trans (mStep_t3_pair_hit_left hb (Or.inr rfl) ha.2.1) (predEq_mPair_right h3)))
              . cases c
                . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                    (mStep_t2_pair_split_symm ha (Or.inl (And.intro (by simp) (by simp)))))
                . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                    (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.2.2.2.1) (predEq_mPair_right h3))))
            (fun P hP => by
              rcases mem4_cases hP with rfl | rfl | rfl | rfl
              . exact hasCardLe2_mEmpty A s1
              . exact hasCardLe2_mSing A s2
              . exact hasCardLe2_mPair A s1 s3
              . exact hasCardLe2_mPair A s2 s3)) hp)
        . have hbad : Not (T2Split s1 s2 s3 s4 s2 (A.step s3 symB)) := by
            intro hs
            rcases hs with hs | hs
            . rcases mem2_cases hs.2 with e | e; exact h3 e; exact h e
            . rcases mem2_cases hs.2 with e | e; exact ha.2.2.2.1 e; exact ha.2.2.2.2.1 e
          match mStep_t2_pair_bad ha (Ne.symm (hb.2.2.1 s3)) hbad with
          | Exists.intro _ htri =>
            exact False.elim (not_proper_of_short A [symA, symB, symA] (by decide)
              (deficiency_ge_3_of_step A [symA, symB] symA hm_ab htri) hp)
    refine And.intro hb3 (fun hb4 => ?_)
    refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
      [MEmpty, MSing s2, MPair s1 s3, MPair s2 s4, MPair s2 s3]
      (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
    . intro P hP c
      rcases List.mem_cons.mp hP with rfl | h1
      . cases c
        . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_empty ha))
        . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t3_empty hb))
      . rcases List.mem_cons.mp h1 with rfl | h2
        . cases c
          . exact Exists.intro (MPair s1 s3) (And.intro (by simp) (mStep_t2_sing_in ha (by simp)))
          . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t3_sing_in hb (Or.inl rfl)))
        . rcases List.mem_cons.mp h2 with rfl | h3
          . cases c
            . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self))
            . exact Exists.intro (MPair s2 s4) (And.intro (by simp)
                (predEq_trans (mStep_t3_pair_hit_left hb (Or.inr rfl) ha.2.1) (predEq_mPair_right hb3)))
          . rcases List.mem_cons.mp h3 with rfl | h4
            . cases c
              . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                  (mStep_t2_pair_split_symm ha (Or.inl (And.intro (by simp) (by simp)))))
              . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                  (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.2.2.2.2.1) (predEq_mPair_right hb4)))
            . rcases List.mem_singleton.mp h4 with rfl
              cases c
              . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                  (mStep_t2_pair_split_symm ha (Or.inl (And.intro (by simp) (by simp)))))
              . exact Exists.intro (MPair s2 s4) (And.intro (by simp)
                  (predEq_trans (mStep_t3_pair_hit_left hb (Or.inl rfl) ha.2.2.2.1) (predEq_mPair_right hb3)))
    . intro P hP
      rcases List.mem_cons.mp hP with rfl | h1; exact hasCardLe2_mEmpty A s1
      rcases List.mem_cons.mp h1 with rfl | h2; exact hasCardLe2_mSing A s2
      rcases List.mem_cons.mp h2 with rfl | h3; exact hasCardLe2_mPair A s1 s3
      rcases List.mem_cons.mp h3 with rfl | h4; exact hasCardLe2_mPair A s2 s4
      rcases List.mem_singleton.mp h4 with rfl; exact hasCardLe2_mPair A s2 s3
  . intro hy3; subst y
    by_cases hb1 : LMem (A.step s1 symB) [s3, s4]
    . exact hb1
    . have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair s2 (A.step s1 symB)) :=
        mRun_snoc_step A [symA] symB hm_a (mStep_t3_pair_hit_right hb (Or.inr rfl) ha.2.1)
      have hbad : Not (T2Split s1 s2 s3 s4 s2 (A.step s1 symB)) := by
        intro hs
        rcases hs with hs | hs
        . exact hb1 hs.2
        . rcases mem2_cases hs.2 with e | e; exact ha.2.2.2.1 e; exact ha.2.2.2.2.1 e
      match mStep_t2_pair_bad ha (Ne.symm (hb.2.2.1 s1)) hbad with
      | Exists.intro _ htri =>
        exact False.elim (not_proper_of_short A [symA, symB, symA] (by decide)
          (deficiency_ge_3_of_step A [symA, symB] symA hm_ab htri) hp)

/-- Proposition 14 witnesses: under `Prop14Cond`, either `ab^2a` or `ab^3a` 3-compresses `A`. -/
theorem prop14_words (A : BinSemiAut) {s1 s2 s3 s4 x y : A.Q}
    (ha : IsType2 (fun q => A.step q symA) s1 s2 s3 s4)
    (hb : IsType3 (fun q => A.step q symB) x y)
    (hc : Prop14Cond A s1 s2 s3 s4 x y) :
    3 <= A.deficiency [symA, symB, symB, symA] \/
      3 <= A.deficiency [symA, symB, symB, symB, symA] := by
  rcases mem4_cases hc.1 with rfl | rfl | rfl | rfl
  . have h := hc.2.1 rfl; exact Or.inl (prop14_pos_x1 A ha hb h.1 h.2).2
  . have h := hc.2.2.1 rfl
    rcases mem2_cases h.1 with rfl | rfl
    . have h1 := h.2.1 rfl; exact Or.inl (prop14_pos_x2y1 A ha hb h1.1 h1.2).2
    . exact (prop14_pos_x2y3 A ha hb (h.2.2 rfl)).2
  . have hc' := prop14_cond_swap A hc
    have h := hc'.2.1 rfl; exact Or.inl (prop14_pos_x1 A (isType2_swap ha) hb h.1 h.2).2
  . have hc' := prop14_cond_swap A hc
    have h := hc'.2.2.1 rfl
    rcases mem2_cases h.1 with rfl | rfl
    . have h1 := h.2.1 rfl; exact Or.inl (prop14_pos_x2y1 A (isType2_swap ha) hb h1.1 h1.2).2
    . exact (prop14_pos_x2y3 A (isType2_swap ha) hb (h.2.2 rfl)).2

/-- Proposition 14: exact characterization of proper 3-compressible `(2, 3)`-automata. -/
theorem prop14_iff (A : BinSemiAut) {s1 s2 s3 s4 x y : A.Q}
    (ha : IsType2 (fun q => A.step q symA) s1 s2 s3 s4)
    (hb : IsType3 (fun q => A.step q symB) x y) :
    IsProper3Compressible A <-> Prop14Cond A s1 s2 s3 s4 x y := by
  classical
  refine Iff.intro (fun hp => ?_) (fun hc => ?_)
  . have hx : LMem x [s1, s2, s3, s4] := by
      by_cases h : LMem x [s1, s2, s3, s4]
      . exact h
      . exact False.elim (not_proper_of_short A [symB, symA] (by decide)
          (deficiency_ge_3_of_step A [symB] symA (mStep_t3_empty hb) (mStep_t2_sing_out ha h)) hp)
    refine And.intro hx (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
    . intro hx1; subst x
      by_cases h1 : A.step s3 symB = s4
      . by_cases h2 : OrbSub (fun q => A.step q symB) (MSing s3) (MPair s3 s4)
        . exact False.elim (prop14_neg_x1 A ha hb (Or.inr h2) hp)
        . exact And.intro h1 h2
      . exact False.elim (prop14_neg_x1 A ha hb (Or.inl h1) hp)
    . intro hx2; subst x; exact prop14_neg_x2 A ha hb hp
    . intro hx3; subst x
      have ha' := isType2_swap ha
      by_cases h1 : A.step s1 symB = s2
      . by_cases h2 : OrbSub (fun q => A.step q symB) (MSing s1) (MPair s1 s2)
        . exact False.elim (prop14_neg_x1 A ha' hb (Or.inr h2) hp)
        . exact And.intro h1 h2
      . exact False.elim (prop14_neg_x1 A ha' hb (Or.inl h1) hp)
    . intro hx4; subst x
      have h := prop14_neg_x2 A (isType2_swap ha) hb hp
      exact And.intro (by rcases mem2_cases h.1 with rfl | rfl <;> simp) (And.intro h.2.2 h.2.1)
  . rcases mem4_cases hc.1 with rfl | rfl | rfl | rfl
    . have h := hc.2.1 rfl; exact (prop14_pos_x1 A ha hb h.1 h.2).1
    . have h := hc.2.2.1 rfl
      rcases mem2_cases h.1 with rfl | rfl
      . have h1 := h.2.1 rfl; exact (prop14_pos_x2y1 A ha hb h1.1 h1.2).1
      . exact (prop14_pos_x2y3 A ha hb (h.2.2 rfl)).1
    . have hc' := prop14_cond_swap A hc
      have h := hc'.2.1 rfl; exact (prop14_pos_x1 A (isType2_swap ha) hb h.1 h.2).1
    . have hc' := prop14_cond_swap A hc
      have h := hc'.2.2.1 rfl
      rcases mem2_cases h.1 with rfl | rfl
      . have h1 := h.2.1 rfl; exact (prop14_pos_x2y1 A (isType2_swap ha) hb h1.1 h1.2).1
      . exact (prop14_pos_x2y3 A (isType2_swap ha) hb (h.2.2 rfl)).1

end PNP.CherubiniFL17
