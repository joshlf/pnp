/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CherubiniFL17SemiautomataAndSauerStoneCore

/-!
# Proper 3-Compressible `(i, p)`-Automata (Cherubini, Frigeri, and Liu 2017, Section 3)

Pure-Lean (`ml = 0`, `R = 0`) formalization of Section 3 of:
- Alessandra Cherubini, Achille Frigeri, and Zuhua Liu,
  *"Composing short 3-compressing words on a 2-letter alphabet"*,
  *DMTCS* Vol. 19:1, Article 17 (2017), `doi:10.23638/dmtcs-19-1-17`, `arXiv:1406.1413`.

## Contents

1. **Predicate Equivalence, Missing-Set Step Calculus, and Orbit Helpers:**
   - `PredEq`, `SetPairEq`, `iterFun`, `InOrb`, `InOrbSet`, `OrbSub`, `HasOrbLen3`.
   - Composition lemmas for `mRun` and `deficiency_ge_3_of_step` for one-step P3MSA endings.
2. **Proposition 8 (`(1, p)`-Automata):**
   - `Prop8Cond`, `prop8_iff`, and `prop8_word` (`ab^2a`).
3. **Proposition 9 (`(2, p)`-Automata):**
   - `Prop9Cond`, `prop9_iff`, and `prop9_words` (`ab^2a`, `ab^3a`).
4. **Proposition 10 (`(3, p)`-Automata):**
   - `Prop10Cond`, `prop10_iff`, and `prop10_words` (the 9-word witness family).
5. **Proposition 11 (`(4, p)`-Automata):**
   - `Prop11Cond`, `prop11_iff`, and `prop11_words` (the 5-word witness family).
-/

set_option autoImplicit false

namespace PNP.CherubiniFL17

/-! ## Section 1: Predicate Extensionality, Iteration, Orbits, and Missing-Set Helpers -/

/-- Pointwise equivalence of state predicates. -/
def PredEq {Q : Type} (P1 P2 : Q -> Prop) : Prop :=
  forall q : Q, P1 q <-> P2 q

/-- Unordered pair equality `{u1, u2} = {v1, v2}`. -/
def SetPairEq {Q : Type} (u1 u2 v1 v2 : Q) : Prop :=
  (u1 = v1 /\ u2 = v2) \/ (u1 = v2 /\ u2 = v1)

/-- Reflexivity of `PredEq`. -/
theorem predEq_refl {Q : Type} (P : Q -> Prop) : PredEq P P :=
  fun _ => Iff.rfl

/-- Symmetry of `PredEq`. -/
theorem predEq_symm {Q : Type} {P1 P2 : Q -> Prop} (h : PredEq P1 P2) : PredEq P2 P1 :=
  fun q => (h q).symm

/-- Transitivity of `PredEq`. -/
theorem predEq_trans {Q : Type} {P1 P2 P3 : Q -> Prop} (h1 : PredEq P1 P2) (h2 : PredEq P2 P3) :
    PredEq P1 P3 :=
  fun q => (h1 q).trans (h2 q)

/-- Commutativity of `MPair` under `PredEq`. -/
theorem predEq_mPair_comm {Q : Type} (x y : Q) : PredEq (MPair x y) (MPair y x) :=
  fun q => MPair_symm x y q

/-- Idempotence of `MPair x x` as `MSing x`. -/
theorem predEq_mPair_self {Q : Type} (x : Q) : PredEq (MPair x x) (MSing x) :=
  fun _ => Iff.intro (fun h => h.elim id id) Or.inl

/-- `mStep` respects `PredEq`. -/
theorem predEq_mStep (A : BinSemiAut) {P1 P2 : A.Q -> Prop} (h : PredEq P1 P2) (c : Bool) :
    PredEq (mStep A P1 c) (mStep A P2 c) :=
  fun y => mStep_congr A h c y

/-- `mRun` respects `PredEq`. -/
theorem predEq_mRun (A : BinSemiAut) {P1 P2 : A.Q -> Prop} (h : PredEq P1 P2) (w : BinWord) :
    PredEq (mRun A P1 w) (mRun A P2 w) :=
  fun y => mRun_congr A h w y

/-- `HasCardLe2` transfers across `PredEq`. -/
theorem hasCardLe2_of_predEq (A : BinSemiAut) {P1 P2 : A.Q -> Prop}
    (h : PredEq P1 P2) (h2 : HasCardLe2 A P2) : HasCardLe2 A P1 := by
  match h2 with
  | Exists.intro q1 (Exists.intro q2 hq) =>
    exact Exists.intro q1 (Exists.intro q2 (fun y hy => hq y ((h y).mp hy)))

/-- Append one `mStep` to an existing `mRun` equivalence. -/
theorem mRun_snoc_step (A : BinSemiAut) {P0 P1 P2 : A.Q -> Prop} (w : BinWord) (c : Bool)
    (h1 : PredEq (mRun A P0 w) P1) (h2 : PredEq (mStep A P1 c) P2) :
    PredEq (mRun A P0 (w ++ [c])) P2 := by
  intro y
  rw [mRun_append]
  exact (predEq_mStep A h1 c y).trans (h2 y)

/-- Certify `deficiency >= 3` from a missing-set witness triple after one step. -/
theorem deficiency_ge_3_of_step (A : BinSemiAut) (w : BinWord) (c : Bool) {P : A.Q -> Prop}
    (hw : PredEq (mRun A MEmpty w) P) {u1 u2 u3 : A.Q}
    (htri : Not (u1 = u2) /\ Not (u1 = u3) /\ Not (u2 = u3) /\
      mStep A P c u1 /\ mStep A P c u2 /\ mStep A P c u3) :
    3 <= A.deficiency (w ++ [c]) := by
  have hm : forall q : A.Q, mStep A P c q -> mRun A MEmpty (w ++ [c]) q := by
    intro q hq
    rw [mRun_append]
    exact (predEq_mStep A (predEq_symm hw) c q).mp hq
  exact deficiency_ge_3_of_triple A (w ++ [c]) htri.1 htri.2.1 htri.2.2.1
    (hm u1 htri.2.2.2.1) (hm u2 htri.2.2.2.2.1) (hm u3 htri.2.2.2.2.2)

/-- Prove `IsKCompressible A 3` from a nonempty word and `3 <= A.deficiency w`. -/
theorem is3Comp_of_word (A : BinSemiAut) (w : BinWord) (hne : Not (w = []))
    (hdf : 3 <= A.deficiency w) : IsKCompressible A 3 :=
  Exists.intro w (And.intro hne hdf)

/-- Prove `Not (IsProper3Compressible A)` from a length `<= 3` word of deficiency `>= 3`. -/
theorem not_proper_of_short (A : BinSemiAut) (w : BinWord) (hlen : w.length <= 3)
    (hdf : 3 <= A.deficiency w) : Not (IsProper3Compressible A) := by
  intro hp
  have hlt := hp.2 w hlen
  omega

/-- Iterate a state function `k` times (`f^k(q)`). -/
def iterFun {Q : Type} (f : Q -> Q) : Nat -> Q -> Q
  | 0, q => q
  | k + 1, q => f (iterFun f k q)

/-- Single-state membership in the forward orbit `{f^k(s) | k >= 0}`. -/
def InOrb {Q : Type} (f : Q -> Q) (s q : Q) : Prop :=
  Exists fun k : Nat => iterFun f k s = q

/-- Subset membership in the forward orbit of a set predicate `S`. -/
def InOrbSet {Q : Type} (f : Q -> Q) (S : Q -> Prop) (q : Q) : Prop :=
  Exists fun s : Q => S s /\ InOrb f s q

/-- Forward orbit of `S` under `f` is contained in `T`. -/
def OrbSub {Q : Type} (f : Q -> Q) (S T : Q -> Prop) : Prop :=
  forall q : Q, InOrbSet f S q -> T q

/-- Cycle-length `3` predicate for a permutation `f` on `s`. -/
def HasOrbLen3 {Q : Type} (f : Q -> Q) (s : Q) : Prop :=
  Not (f s = s) /\ Not (f (f s) = s) /\ f (f (f s)) = s

/-- Every element lies in its own orbit. -/
theorem inOrb_refl {Q : Type} (f : Q -> Q) (s : Q) : InOrb f s s :=
  Exists.intro 0 rfl

/-- Orbit membership is closed under applying `f`. -/
theorem inOrb_step {Q : Type} {f : Q -> Q} {s q : Q} (h : InOrb f s q) : InOrb f s (f q) := by
  match h with
  | Exists.intro k hk => exact Exists.intro (k + 1) (congrArg f hk)

/-- Orbit membership from `S` starts at any member of `S`. -/
theorem inOrbSet_of_mem {Q : Type} {f : Q -> Q} {S : Q -> Prop} {s : Q} (hs : S s) :
    InOrbSet f S s :=
  Exists.intro s (And.intro hs (inOrb_refl f s))

/-- Set-orbit membership is closed under applying `f`. -/
theorem inOrbSet_step {Q : Type} {f : Q -> Q} {S : Q -> Prop} {q : Q} (hq : InOrbSet f S q) :
    InOrbSet f S (f q) := by
  match hq with
  | Exists.intro s (And.intro hs horb) => exact Exists.intro s (And.intro hs (inOrb_step horb))

/-- `OrbSub f S T` implies `S` is contained in `T`. -/
theorem orbSub_imp_mem {Q : Type} {f : Q -> Q} {S T : Q -> Prop}
    (h : OrbSub f S T) {s : Q} (hs : S s) : T s :=
  h s (inOrbSet_of_mem hs)

private theorem iterFun_closed {Q : Type} {f : Q -> Q} {T : Q -> Prop}
    (hT : forall q : Q, T q -> T (f q)) (k : Nat) (s : Q) (hs : T s) : T (iterFun f k s) := by
  induction k with
  | zero => exact hs
  | succ k ih => exact hT (iterFun f k s) ih

/-- If `T` contains `S` and is closed under `f`, then `OrbSub f S T` holds. -/
theorem orbSub_of_closed {Q : Type} {f : Q -> Q} {S T : Q -> Prop}
    (hS : forall s : Q, S s -> T s) (hT : forall q : Q, T q -> T (f q)) :
    OrbSub f S T := by
  intro q hq
  match hq with
  | Exists.intro s (And.intro hs (Exists.intro k hk)) =>
    rw [<- hk]
    exact iterFun_closed hT k s (hS s hs)

/-- Type 1 step from `MPair u v` reaches `df >= 3` whenever `v notin [x, y, z]`. -/
theorem mStep_t1_pair_out_free {A : BinSemiAut} {c : Bool} {x y z : A.Q}
    (ht : IsType1 (fun q => A.step q c) x y z) (u v : A.Q) (hv : Not (LMem v [x, y, z])) :
    Not (x = y) /\ Not (x = A.step v c) /\ Not (y = A.step v c) /\
      mStep A (MPair u v) c x /\ mStep A (MPair u v) c y /\ mStep A (MPair u v) c (A.step v c) := by
  refine And.intro ht.1 (And.intro (fun h => (ht.2.2.2.2.2.1 v).1 h.symm)
    (And.intro (fun h => (ht.2.2.2.2.2.1 v).2 h.symm) (And.intro ?_ (And.intro ?_ ?_))))
  . intro q hq; exact False.elim ((ht.2.2.2.2.2.1 q).1 hq)
  . intro q hq; exact False.elim ((ht.2.2.2.2.2.1 q).2 hq)
  . intro q hq
    rcases ht.2.2.2.2.2.2 q v hq with rfl | hp
    . exact Or.inr rfl
    . exact False.elim (hv hp.2)

/-- Permutation injectivity helper. -/
private theorem perm_ne {Q : Type} {f : Q -> Q} (hp : IsPerm f) {u v : Q} (hne : Not (u = v)) :
    Not (f u = f v) :=
  fun heq => hne (hp.1 u v heq)

/-- Two-letter `b`-step helper on `MPair` when `b` is a permutation. -/
private theorem mStep_perm_pair2 (A : BinSemiAut) (hb : IsPerm (fun q => A.step q symB))
    (u v : A.Q) : PredEq (mStep A (MPair u v) symB) (MPair (A.step u symB) (A.step v symB)) :=
  fun q => mStep_perm_pair hb u v q

/-- One-letter `b`-step helper on `MSing` when `b` is a permutation. -/
private theorem mStep_perm_sing1 (A : BinSemiAut) (hb : IsPerm (fun q => A.step q symB))
    (u : A.Q) : PredEq (mStep A (MSing u) symB) (MSing (A.step u symB)) :=
  fun q => mStep_perm_sing hb u q

/-- Split membership in `[x, y, z, v]` into 4 cases. -/
private theorem mem4_cases {Q : Type} {q x y z v : Q} (h : LMem q [x, y, z, v]) :
    q = x \/ q = y \/ q = z \/ q = v := by
  rcases List.mem_cons.mp h with rfl | h1
  . exact Or.inl rfl
  . rcases List.mem_cons.mp h1 with rfl | h2
    . exact Or.inr (Or.inl rfl)
    . rcases List.mem_cons.mp h2 with rfl | h3
      . exact Or.inr (Or.inr (Or.inl rfl))
      . exact Or.inr (Or.inr (Or.inr (List.mem_singleton.mp h3)))

/-- Uniform `mStep` helper for `IsType2` pairs across both fiber orderings. -/
private theorem t2_split_symm (A : BinSemiAut) {x y z v u w : A.Q}
    (ha : IsType2 (fun q => A.step q symA) x y z v)
    (h : (LMem u [x, y] /\ LMem w [z, v]) \/ (LMem w [x, y] /\ LMem u [z, v])) :
    PredEq (mStep A (MPair u w) symA) (MPair x z) := by
  rcases h with h | h
  . exact mStep_t2_pair_split ha h.1 h.2
  . exact predEq_trans (predEq_mStep A (predEq_mPair_comm u w) symA)
      (mStep_t2_pair_split ha h.1 h.2)

/-! ## Section 2: Proposition 8 (`(1, p)`-Automata) -/

/-- Exact characterization predicate of Proposition 8 for `a` of type `1` and `b` permutation. -/
def Prop8Cond (A : BinSemiAut) (x y z : A.Q) : Prop :=
  Not (OrbSub (fun q => A.step q symB) (MPair x y) (fun q => LMem q [x, y, z])) /\
    LMem (A.step x symB) [x, y, z] /\ LMem (A.step y symB) [x, y, z]

private theorem prop8_neg_orb (A : BinSemiAut) {x y z : A.Q}
    (ha : IsType1 (fun q => A.step q symA) x y z)
    (hb : IsPerm (fun q => A.step q symB))
    (horb : OrbSub (fun q => A.step q symB) (MPair x y) (fun q => LMem q [x, y, z])) :
    Not (IsKCompressible A 3) := by
  let b := fun q : A.Q => A.step q symB
  let Inv : (A.Q -> Prop) -> Prop := fun P =>
    PredEq P MEmpty \/
      Exists fun u : A.Q => Exists fun v : A.Q =>
        InOrbSet b (MPair x y) u /\ InOrbSet b (MPair x y) v /\ PredEq P (MPair u v)
  refine not_3compressible_of_missing_invariant A Inv (Or.inl (predEq_refl _)) ?_ ?_
  . intro P c hP
    rcases hP with hE | hPair
    . cases c with
      | false =>
          refine Or.inr (Exists.intro x (Exists.intro y (And.intro (inOrbSet_of_mem (Or.inl rfl))
            (And.intro (inOrbSet_of_mem (Or.inr rfl))
              (predEq_trans (predEq_mStep A hE symA) (mStep_t1_empty ha))))))
      | true =>
          exact Or.inl (predEq_trans (predEq_mStep A hE symB) (mStep_perm_empty hb))
    . match hPair with
      | Exists.intro u (Exists.intro v (And.intro hu (And.intro hv huv))) =>
        cases c with
        | false =>
            have hum : LMem u [x, y, z] := horb u hu
            have hvm : LMem v [x, y, z] := horb v hv
            refine Or.inr (Exists.intro x (Exists.intro y (And.intro (inOrbSet_of_mem (Or.inl rfl))
              (And.intro (inOrbSet_of_mem (Or.inr rfl))
                (predEq_trans (predEq_mStep A huv symA) (mStep_t1_pair_sub ha hum hvm))))))
        | true =>
            exact Or.inr (Exists.intro (b u) (Exists.intro (b v)
              (And.intro (inOrbSet_step hu) (And.intro (inOrbSet_step hv)
                (predEq_trans (predEq_mStep A huv symB) (mStep_perm_pair hb u v))))))
  . intro P hP
    rcases hP with hE | hPair
    . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A x)
    . match hPair with
      | Exists.intro u (Exists.intro v (And.intro _ (And.intro _ huv))) =>
        exact hasCardLe2_of_predEq A huv (hasCardLe2_mPair A u v)

private theorem prop8_neg_out (A : BinSemiAut) {x y z : A.Q}
    (ha : IsType1 (fun q => A.step q symA) x y z)
    (hb : IsPerm (fun q => A.step q symB))
    (hout : Not (LMem (A.step x symB) [x, y, z] /\ LMem (A.step y symB) [x, y, z])) :
    Not (IsProper3Compressible A) := by
  have hm1 : PredEq (mRun A MEmpty [symA]) (MPair x y) := mStep_t1_empty ha
  have hm2 : PredEq (mRun A MEmpty [symA, symB]) (MPair (A.step x symB) (A.step y symB)) :=
    mRun_snoc_step A [symA] symB hm1 (mStep_perm_pair2 A hb x y)
  by_cases hbx : LMem (A.step x symB) [x, y, z]
  . have hby : Not (LMem (A.step y symB) [x, y, z]) := fun hy => hout (And.intro hbx hy)
    have hge := deficiency_ge_3_of_step A [symA, symB] symA hm2
      (mStep_t1_pair_out_free ha (A.step x symB) (A.step y symB) hby)
    exact not_proper_of_short A [symA, symB, symA] (by simp) hge
  . have hm2' : PredEq (mRun A MEmpty [symA, symB]) (MPair (A.step y symB) (A.step x symB)) :=
      predEq_trans hm2 (predEq_mPair_comm _ _)
    have hge := deficiency_ge_3_of_step A [symA, symB] symA hm2'
      (mStep_t1_pair_out_free ha (A.step y symB) (A.step x symB) hbx)
    exact not_proper_of_short A [symA, symB, symA] (by simp) hge

private theorem prop8_step2_out (A : BinSemiAut) {x y z : A.Q}
    (hc : Prop8Cond A x y z) :
    Not (LMem (A.step (A.step x symB) symB) [x, y, z] /\
      LMem (A.step (A.step y symB) symB) [x, y, z]) := by
  intro hboth
  apply hc.1
  by_cases hxy_cl : LMem (A.step x symB) [x, y] /\ LMem (A.step y symB) [x, y]
  . have hsub : OrbSub (fun q => A.step q symB) (MPair x y) (MPair x y) := by
      refine orbSub_of_closed (fun _ h => h) (fun q hq => ?_)
      rcases hq with rfl | rfl
      . rcases List.mem_cons.mp hxy_cl.1 with h | h'
        . exact Or.inl h
        . exact Or.inr (List.mem_singleton.mp h')
      . rcases List.mem_cons.mp hxy_cl.2 with h | h'
        . exact Or.inl h
        . exact Or.inr (List.mem_singleton.mp h')
    intro q hq
    rcases hsub q hq with rfl | rfl
    . exact List.mem_cons_self
    . exact List.mem_cons_of_mem _ List.mem_cons_self
  . have hbz : LMem (A.step z symB) [x, y, z] := by
      by_cases hbx2 : LMem (A.step x symB) [x, y]
      . have hby2 : Not (LMem (A.step y symB) [x, y]) := fun hy => hxy_cl (And.intro hbx2 hy)
        have hbyz : A.step y symB = z := by
          rcases List.mem_cons.mp hc.2.2 with h | h1
          . exact False.elim (hby2 (by rw [h]; exact List.mem_cons_self))
          . rcases List.mem_cons.mp h1 with h | h2
            . exact False.elim (hby2 (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self))
            . exact List.mem_singleton.mp h2
        have hbv_eq : A.step z symB = A.step (A.step y symB) symB :=
          congrArg (fun q => A.step q symB) hbyz.symm
        change LMem (A.step z symB) [x, y, z]
        rw [hbv_eq]
        exact hboth.2
      . have hbxz : A.step x symB = z := by
          rcases List.mem_cons.mp hc.2.1 with h | h1
          . exact False.elim (hbx2 (by rw [h]; exact List.mem_cons_self))
          . rcases List.mem_cons.mp h1 with h | h2
            . exact False.elim (hbx2 (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self))
            . exact List.mem_singleton.mp h2
        have hbv_eq : A.step z symB = A.step (A.step x symB) symB :=
          congrArg (fun q => A.step q symB) hbxz.symm
        change LMem (A.step z symB) [x, y, z]
        rw [hbv_eq]
        exact hboth.1
    refine orbSub_of_closed (fun s hs => ?_) (fun q hq => ?_)
    . rcases hs with rfl | rfl
      . exact List.mem_cons_self
      . exact List.mem_cons_of_mem _ List.mem_cons_self
    . rcases List.mem_cons.mp hq with rfl | hq1
      . exact hc.2.1
      . rcases List.mem_cons.mp hq1 with rfl | hq2
        . exact hc.2.2
        . rcases List.mem_singleton.mp hq2 with rfl; exact hbz

/-- Positive witness of Proposition 8: under `Prop8Cond`, `ab^2a` 3-compresses `A`. -/
theorem prop8_word (A : BinSemiAut) {x y z : A.Q}
    (ha : IsType1 (fun q => A.step q symA) x y z)
    (hb : IsPerm (fun q => A.step q symB))
    (hc : Prop8Cond A x y z) :
    3 <= A.deficiency [symA, symB, symB, symA] := by
  have hm1 : PredEq (mRun A MEmpty [symA]) (MPair x y) := mStep_t1_empty ha
  have hm2 : PredEq (mRun A MEmpty [symA, symB]) (MPair (A.step x symB) (A.step y symB)) :=
    mRun_snoc_step A [symA] symB hm1 (mStep_perm_pair2 A hb x y)
  have hm3 : PredEq (mRun A MEmpty [symA, symB, symB])
      (MPair (A.step (A.step x symB) symB) (A.step (A.step y symB) symB)) :=
    mRun_snoc_step A [symA, symB] symB hm2 (mStep_perm_pair2 A hb _ _)
  have hout := prop8_step2_out A hc
  by_cases hb2x : LMem (A.step (A.step x symB) symB) [x, y, z]
  . have hb2y : Not (LMem (A.step (A.step y symB) symB) [x, y, z]) := fun hy => hout (And.intro hb2x hy)
    exact deficiency_ge_3_of_step A [symA, symB, symB] symA hm3
      (mStep_t1_pair_out_free ha _ _ hb2y)
  . have hm3' := predEq_trans hm3 (predEq_mPair_comm _ _)
    exact deficiency_ge_3_of_step A [symA, symB, symB] symA hm3'
      (mStep_t1_pair_out_free ha _ _ hb2x)

/-- Proposition 8: Exact characterization of proper `3`-compressible `(1, p)`-automata. -/
theorem prop8_iff (A : BinSemiAut) {x y z : A.Q}
    (ha : IsType1 (fun q => A.step q symA) x y z)
    (hb : IsPerm (fun q => A.step q symB)) :
    IsProper3Compressible A <-> Prop8Cond A x y z := by
  refine Iff.intro (fun hp => ?_) (fun hc => ?_)
  . exact Classical.byContradiction (fun hnc => by
      by_cases horb : OrbSub (fun q => A.step q symB) (MPair x y) (fun q => LMem q [x, y, z])
      . exact prop8_neg_orb A ha hb horb hp.1
      . exact prop8_neg_out A ha hb (fun hmem => hnc (And.intro horb hmem)) hp)
  . refine And.intro (is3Comp_of_word A [symA, symB, symB, symA] (by intro h; cases h)
      (prop8_word A ha hb hc)) (fun w hlen => ?_)
    have hinv_le3 : forall ws : BinWord, ws.length <= 3 ->
        (PredEq (mRun A MEmpty ws) MEmpty \/
         PredEq (mRun A MEmpty ws) (MPair x y) \/
         (ws.length = 2 /\ PredEq (mRun A MEmpty ws) (MPair (A.step x symB) (A.step y symB))) \/
         (ws.length = 3 /\ Exists fun u : A.Q => Exists fun v : A.Q =>
           PredEq (mRun A MEmpty ws) (MPair u v))) := by
      intro ws hwlen
      cases ws with
      | nil => exact Or.inl (predEq_refl _)
      | cons c1 ws1 =>
          cases ws1 with
          | nil =>
              cases c1 with
              | false => exact Or.inr (Or.inl (mStep_t1_empty ha))
              | true => exact Or.inl (mStep_perm_empty hb)
          | cons c2 ws2 =>
              cases ws2 with
              | nil =>
                  cases c1 with
                  | false =>
                      cases c2 with
                      | false =>
                          exact Or.inr (Or.inl (mRun_snoc_step A [symA] symA (mStep_t1_empty ha)
                            (mStep_t1_pair_xy ha)))
                      | true =>
                          exact Or.inr (Or.inr (Or.inl (And.intro rfl (mRun_snoc_step A [symA] symB
                            (mStep_t1_empty ha) (mStep_perm_pair2 A hb x y)))))
                  | true =>
                      cases c2 with
                      | false =>
                          exact Or.inr (Or.inl (mRun_snoc_step A [symB] symA (mStep_perm_empty hb)
                            (mStep_t1_empty ha)))
                      | true =>
                          exact Or.inl (mRun_snoc_step A [symB] symB (mStep_perm_empty hb)
                            (mStep_perm_empty hb))
              | cons c3 ws3 =>
                  cases ws3 with
                  | nil =>
                      cases c1 with
                      | false =>
                          cases c2 with
                          | false =>
                              have h2 : PredEq (mRun A MEmpty [symA, symA]) (MPair x y) :=
                                mRun_snoc_step A [symA] symA (mStep_t1_empty ha) (mStep_t1_pair_xy ha)
                              cases c3 with
                              | false =>
                                  exact Or.inr (Or.inl (mRun_snoc_step A [symA, symA] symA h2
                                    (mStep_t1_pair_xy ha)))
                              | true =>
                                  exact Or.inr (Or.inr (Or.inr (And.intro rfl (Exists.intro _
                                    (Exists.intro _ (mRun_snoc_step A [symA, symA] symB h2
                                      (mStep_perm_pair2 A hb x y)))))))
                          | true =>
                              have h2 : PredEq (mRun A MEmpty [symA, symB])
                                  (MPair (A.step x symB) (A.step y symB)) :=
                                mRun_snoc_step A [symA] symB (mStep_t1_empty ha)
                                  (mStep_perm_pair2 A hb x y)
                              cases c3 with
                              | false =>
                                  exact Or.inr (Or.inl (mRun_snoc_step A [symA, symB] symA h2
                                    (mStep_t1_pair_sub ha hc.2.1 hc.2.2)))
                              | true =>
                                  exact Or.inr (Or.inr (Or.inr (And.intro rfl (Exists.intro _
                                    (Exists.intro _ (mRun_snoc_step A [symA, symB] symB h2
                                      (mStep_perm_pair2 A hb _ _)))))))
                      | true =>
                          cases c2 with
                          | false =>
                              have h2 : PredEq (mRun A MEmpty [symB, symA]) (MPair x y) :=
                                mRun_snoc_step A [symB] symA (mStep_perm_empty hb)
                                  (mStep_t1_empty ha)
                              cases c3 with
                              | false =>
                                  exact Or.inr (Or.inl (mRun_snoc_step A [symB, symA] symA h2
                                    (mStep_t1_pair_xy ha)))
                              | true =>
                                  exact Or.inr (Or.inr (Or.inr (And.intro rfl (Exists.intro _
                                    (Exists.intro _ (mRun_snoc_step A [symB, symA] symB h2
                                      (mStep_perm_pair2 A hb x y)))))))
                          | true =>
                              have h2 : PredEq (mRun A MEmpty [symB, symB]) MEmpty :=
                                mRun_snoc_step A [symB] symB (mStep_perm_empty hb)
                                  (mStep_perm_empty hb)
                              cases c3 with
                              | false =>
                                  exact Or.inr (Or.inl (mRun_snoc_step A [symB, symB] symA h2
                                    (mStep_t1_empty ha)))
                              | true =>
                                  exact Or.inl (mRun_snoc_step A [symB, symB] symB h2
                                    (mStep_perm_empty hb))
                  | cons _ _ => simp at hwlen
    have hcard : HasCardLe2 A (mRun A MEmpty w) := by
      rcases hinv_le3 w hlen with hE | hP | h2 | h3
      . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A x)
      . exact hasCardLe2_of_predEq A hP (hasCardLe2_mPair A x y)
      . exact hasCardLe2_of_predEq A h2.2 (hasCardLe2_mPair A _ _)
      . match h3.2 with
        | Exists.intro u (Exists.intro v huv) => exact hasCardLe2_of_predEq A huv (hasCardLe2_mPair A u v)
    have hle2 := deficiency_le_2_of_hasCardLe2 A w hcard
    omega

/-! ## Section 3: Proposition 9 (`(2, p)`-Automata) -/

/-- Exact characterization predicate of Proposition 9 for `a` of type `2` and `b` permutation. -/
def Prop9Cond (A : BinSemiAut) (x y z v : A.Q) : Prop :=
  (SetPairEq (A.step x symB) (A.step z symB) y v /\
    Not (SetPairEq (A.step y symB) (A.step v symB) x z)) \/
    ((SetPairEq (A.step x symB) (A.step z symB) x v \/
      SetPairEq (A.step x symB) (A.step z symB) y z) /\
      (Not (OrbSub (fun q => A.step q symB) (MPair x z) (fun q => LMem q [x, y, z, v])) \/
        HasOrbLen3 (fun q => A.step q symB) x \/ HasOrbLen3 (fun q => A.step q symB) z))

/-- Negative `Prop 9` helper: closed missing-set invariant for `{x, z}` fixed or swapping with one pair. -/
private theorem prop9_neg_closed_2 (A : BinSemiAut) {x y z v : A.Q}
    (ha : IsType2 (fun q => A.step q symA) x y z v)
    (hb : IsPerm (fun q => A.step q symB))
    (u1 u2 : A.Q)
    (hb_xz : SetPairEq (A.step x symB) (A.step z symB) u1 u2)
    (hb_back : SetPairEq (A.step u1 symB) (A.step u2 symB) x z)
    (ha_back : PredEq (mStep A (MPair u1 u2) symA) (MPair x z)) :
    Not (IsKCompressible A 3) := by
  let Inv : (A.Q -> Prop) -> Prop := fun P =>
    PredEq P MEmpty \/ PredEq P (MPair x z) \/ PredEq P (MPair u1 u2)
  refine not_3compressible_of_missing_invariant A Inv (Or.inl (predEq_refl _)) ?_ ?_
  . intro P c hP
    rcases hP with hE | hXZ | hU
    . cases c with
      | false =>
          exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hE symA) (mStep_t2_empty ha)))
      | true =>
          exact Or.inl (predEq_trans (predEq_mStep A hE symB) (mStep_perm_empty hb))
    . cases c with
      | false =>
          exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hXZ symA)
            (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self)))
      | true =>
          refine Or.inr (Or.inr (predEq_trans (predEq_mStep A hXZ symB)
            (predEq_trans (mStep_perm_pair2 A hb x z) (fun q => ?_))))
          rcases hb_xz with h1 | h2
          . rw [h1.1, h1.2]
          . rw [h2.1, h2.2]; exact MPair_symm u2 u1 q
    . cases c with
      | false =>
          exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hU symA) ha_back))
      | true =>
          refine Or.inr (Or.inl (predEq_trans (predEq_mStep A hU symB)
            (predEq_trans (mStep_perm_pair2 A hb u1 u2) (fun q => ?_))))
          rcases hb_back with h1 | h2
          . rw [h1.1, h1.2]
          . rw [h2.1, h2.2]; exact MPair_symm z x q
  . intro P hP
    rcases hP with hE | hXZ | hU
    . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A x)
    . exact hasCardLe2_of_predEq A hXZ (hasCardLe2_mPair A x z)
    . exact hasCardLe2_of_predEq A hU (hasCardLe2_mPair A u1 u2)

/-- Negative `Prop 9` helper for 4-cycles `(1 4 2 3)\pi`, `(1 3 2 4)\pi`, `(2 3 1 4)\pi`, `(2 4 1 3)\pi`. -/
private theorem prop9_neg_4cycle (A : BinSemiAut) {x y z v : A.Q}
    (ha : IsType2 (fun q => A.step q symA) x y z v)
    (hb : IsPerm (fun q => A.step q symB))
    (p1a p1b p2a p2b p3a p3b : A.Q)
    (hs0 : SetPairEq (A.step x symB) (A.step z symB) p1a p1b)
    (hs1 : SetPairEq (A.step p1a symB) (A.step p1b symB) p2a p2b)
    (hs2 : SetPairEq (A.step p2a symB) (A.step p2b symB) p3a p3b)
    (hs3 : SetPairEq (A.step p3a symB) (A.step p3b symB) x z)
    (ha1 : PredEq (mStep A (MPair p1a p1b) symA) (MPair x z))
    (ha2 : PredEq (mStep A (MPair p2a p2b) symA) (MPair x z))
    (ha3 : PredEq (mStep A (MPair p3a p3b) symA) (MPair x z)) :
    Not (IsKCompressible A 3) := by
  let Inv : (A.Q -> Prop) -> Prop := fun P =>
    PredEq P MEmpty \/ PredEq P (MPair x z) \/ PredEq P (MPair p1a p1b) \/
      PredEq P (MPair p2a p2b) \/ PredEq P (MPair p3a p3b)
  have perm_step : forall a1 a2 c1 c2 : A.Q,
      SetPairEq (A.step a1 symB) (A.step a2 symB) c1 c2 ->
      PredEq (mStep A (MPair a1 a2) symB) (MPair c1 c2) := by
    intro a1 a2 c1 c2 h
    refine predEq_trans (mStep_perm_pair2 A hb a1 a2) (fun q => ?_)
    rcases h with h1 | h2
    . rw [h1.1, h1.2]
    . rw [h2.1, h2.2]; exact MPair_symm c2 c1 q
  refine not_3compressible_of_missing_invariant A Inv (Or.inl (predEq_refl _)) ?_ ?_
  . intro P c hP
    rcases hP with hE | h0 | h1 | h2 | h3
    . cases c with
      | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hE symA) (mStep_t2_empty ha)))
      | true => exact Or.inl (predEq_trans (predEq_mStep A hE symB) (mStep_perm_empty hb))
    . cases c with
      | false =>
          exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h0 symA)
            (mStep_t2_pair_split ha List.mem_cons_self List.mem_cons_self)))
      | true =>
          exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h0 symB) (perm_step _ _ _ _ hs0))))
    . cases c with
      | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h1 symA) ha1))
      | true =>
          exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h1 symB) (perm_step _ _ _ _ hs1)))))
    . cases c with
      | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h2 symA) ha2))
      | true =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (predEq_trans (predEq_mStep A h2 symB) (perm_step _ _ _ _ hs2)))))
    . cases c with
      | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h3 symA) ha3))
      | true => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h3 symB) (perm_step _ _ _ _ hs3)))
  . intro P hP
    rcases hP with hE | h0 | h1 | h2 | h3
    . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A x)
    . exact hasCardLe2_of_predEq A h0 (hasCardLe2_mPair A x z)
    . exact hasCardLe2_of_predEq A h1 (hasCardLe2_mPair A p1a p1b)
    . exact hasCardLe2_of_predEq A h2 (hasCardLe2_mPair A p2a p2b)
    . exact hasCardLe2_of_predEq A h3 (hasCardLe2_mPair A p3a p3b)

/-- Helper: `aba` hits `df >= 3` when `{bx, bz}` equals `{x, y}` or `{z, v}` or leaves `{x, y, z, v}`. -/
private theorem prop9_aba_bad (A : BinSemiAut) {x y z v : A.Q}
    (ha : IsType2 (fun q => A.step q symA) x y z v)
    (hb : IsPerm (fun q => A.step q symB))
    (hbad : Not (LMem (A.step x symB) [x, y, z, v] /\ LMem (A.step z symB) [x, y, z, v]) \/
      SetPairEq (A.step x symB) (A.step z symB) x y \/
      SetPairEq (A.step x symB) (A.step z symB) z v) :
    Not (IsProper3Compressible A) := by
  have hm1 : PredEq (mRun A MEmpty [symA]) (MPair x z) := mStep_t2_empty ha
  have hm2 : PredEq (mRun A MEmpty [symA, symB]) (MPair (A.step x symB) (A.step z symB)) :=
    mRun_snoc_step A [symA] symB hm1 (mStep_perm_pair2 A hb x z)
  rcases hbad with hout | hxy | hzv
  . by_cases hbx : LMem (A.step x symB) [x, y, z, v]
    . have hbz : Not (LMem (A.step z symB) [x, y, z, v]) := fun hz => hout (And.intro hbx hz)
      exact not_proper_of_short A [symA, symB, symA] (by simp)
        (deficiency_ge_3_of_step A [symA, symB] symA hm2 (mStep_t2_pair_out ha hbz))
    . have hm2' := predEq_trans hm2 (predEq_mPair_comm _ _)
      exact not_proper_of_short A [symA, symB, symA] (by simp)
        (deficiency_ge_3_of_step A [symA, symB] symA hm2' (mStep_t2_pair_out ha hbx))
  . rcases hxy with h1 | h2
    . have hm2' : PredEq (mRun A MEmpty [symA, symB]) (MPair x y) :=
        predEq_trans hm2 (fun q => by rw [h1.1, h1.2])
      exact not_proper_of_short A [symA, symB, symA] (by simp)
        (deficiency_ge_3_of_step A [symA, symB] symA hm2' (mStep_t2_pair_same ha).1)
    . have hm2' : PredEq (mRun A MEmpty [symA, symB]) (MPair x y) :=
        predEq_trans hm2 (predEq_trans (predEq_mPair_comm _ _) (fun q => by rw [h2.1, h2.2]))
      exact not_proper_of_short A [symA, symB, symA] (by simp)
        (deficiency_ge_3_of_step A [symA, symB] symA hm2' (mStep_t2_pair_same ha).1)
  . rcases hzv with h1 | h2
    . have hm2' : PredEq (mRun A MEmpty [symA, symB]) (MPair z v) :=
        predEq_trans hm2 (fun q => by rw [h1.1, h1.2])
      exact not_proper_of_short A [symA, symB, symA] (by simp)
        (deficiency_ge_3_of_step A [symA, symB] symA hm2' (mStep_t2_pair_same ha).2)
    . have hm2' : PredEq (mRun A MEmpty [symA, symB]) (MPair z v) :=
        predEq_trans hm2 (predEq_trans (predEq_mPair_comm _ _) (fun q => by rw [h2.1, h2.2]))
      exact not_proper_of_short A [symA, symB, symA] (by simp)
        (deficiency_ge_3_of_step A [symA, symB] symA hm2' (mStep_t2_pair_same ha).2)

/-- Positive witness of Proposition 9: under `Prop9Cond`, `ab^2a` or `ab^3a` 3-compresses `A`. -/
theorem prop9_words (A : BinSemiAut) {x y z v : A.Q}
    (ha : IsType2 (fun q => A.step q symA) x y z v)
    (hb : IsPerm (fun q => A.step q symB))
    (hc : Prop9Cond A x y z v) :
    3 <= A.deficiency [symA, symB, symB, symA] \/ 3 <= A.deficiency [symA, symB, symB, symB, symA] := by
  have hm1 : PredEq (mRun A MEmpty [symA]) (MPair x z) := mStep_t2_empty ha
  have hm2 : PredEq (mRun A MEmpty [symA, symB]) (MPair (A.step x symB) (A.step z symB)) :=
    mRun_snoc_step A [symA] symB hm1 (mStep_perm_pair2 A hb x z)
  have hm3 : PredEq (mRun A MEmpty [symA, symB, symB])
      (MPair (A.step (A.step x symB) symB) (A.step (A.step z symB) symB)) :=
    mRun_snoc_step A [symA, symB] symB hm2 (mStep_perm_pair2 A hb _ _)
  have hm4 : PredEq (mRun A MEmpty [symA, symB, symB, symB])
      (MPair (A.step (A.step (A.step x symB) symB) symB) (A.step (A.step (A.step z symB) symB) symB)) :=
    mRun_snoc_step A [symA, symB, symB] symB hm3 (mStep_perm_pair2 A hb _ _)
  have h2_out : forall w1 w2 : A.Q,
      PredEq (mRun A MEmpty [symA, symB, symB]) (MPair w1 w2) ->
      Not (LMem w1 [x, y, z, v] /\ LMem w2 [x, y, z, v]) ->
      3 <= A.deficiency [symA, symB, symB, symA] := by
    intro w1 w2 hpw hno
    by_cases hw1 : LMem w1 [x, y, z, v]
    . have hw2 : Not (LMem w2 [x, y, z, v]) := fun h => hno (And.intro hw1 h)
      exact deficiency_ge_3_of_step A [symA, symB, symB] symA hpw (mStep_t2_pair_out ha hw2)
    . exact deficiency_ge_3_of_step A [symA, symB, symB] symA
        (predEq_trans hpw (predEq_mPair_comm _ _)) (mStep_t2_pair_out ha hw1)
  have h3_out : forall w1 w2 : A.Q,
      PredEq (mRun A MEmpty [symA, symB, symB, symB]) (MPair w1 w2) ->
      Not (LMem w1 [x, y, z, v] /\ LMem w2 [x, y, z, v]) ->
      3 <= A.deficiency [symA, symB, symB, symB, symA] := by
    intro w1 w2 hpw hno
    by_cases hw1 : LMem w1 [x, y, z, v]
    . have hw2 : Not (LMem w2 [x, y, z, v]) := fun h => hno (And.intro hw1 h)
      exact deficiency_ge_3_of_step A [symA, symB, symB, symB] symA hpw (mStep_t2_pair_out ha hw2)
    . exact deficiency_ge_3_of_step A [symA, symB, symB, symB] symA
        (predEq_trans hpw (predEq_mPair_comm _ _)) (mStep_t2_pair_out ha hw1)
  have h2_same : forall w1 w2 : A.Q,
      PredEq (mRun A MEmpty [symA, symB, symB]) (MPair w1 w2) ->
      (SetPairEq w1 w2 x y \/ SetPairEq w1 w2 z v) ->
      3 <= A.deficiency [symA, symB, symB, symA] := by
    intro w1 w2 hpw hs
    rcases hs with hxy | hzv
    . rcases hxy with h1 | h2
      . exact deficiency_ge_3_of_step A [symA, symB, symB] symA
          (predEq_trans hpw (fun q => by rw [h1.1, h1.2])) (mStep_t2_pair_same ha).1
      . exact deficiency_ge_3_of_step A [symA, symB, symB] symA
          (predEq_trans hpw (predEq_trans (predEq_mPair_comm _ _) (fun q => by rw [h2.1, h2.2])))
          (mStep_t2_pair_same ha).1
    . rcases hzv with h1 | h2
      . exact deficiency_ge_3_of_step A [symA, symB, symB] symA
          (predEq_trans hpw (fun q => by rw [h1.1, h1.2])) (mStep_t2_pair_same ha).2
      . exact deficiency_ge_3_of_step A [symA, symB, symB] symA
          (predEq_trans hpw (predEq_trans (predEq_mPair_comm _ _) (fun q => by rw [h2.1, h2.2])))
          (mStep_t2_pair_same ha).2
  rcases hc with hcl | hcr
  . have hyv := hcl.1
    have hne := hcl.2
    have hbb : SetPairEq (A.step (A.step x symB) symB) (A.step (A.step z symB) symB)
        (A.step y symB) (A.step v symB) := by
      rcases hyv with hp | hp
      . exact Or.inl (And.intro (congrArg (fun q => A.step q symB) hp.1)
          (congrArg (fun q => A.step q symB) hp.2))
      . exact Or.inr (And.intro (congrArg (fun q => A.step q symB) hp.1)
          (congrArg (fun q => A.step q symB) hp.2))
    have hm3' : PredEq (mRun A MEmpty [symA, symB, symB]) (MPair (A.step y symB) (A.step v symB)) := by
      refine predEq_trans hm3 (fun q => ?_)
      rcases hbb with hp | hp
      . rw [hp.1, hp.2]
      . rw [hp.1, hp.2]; exact MPair_symm _ _ q
    by_cases hmem : LMem (A.step y symB) [x, y, z, v] /\ LMem (A.step v symB) [x, y, z, v]
    . have hne_yv : forall q : A.Q, (q = y \/ q = v) ->
          Not (A.step q symB = A.step x symB) /\ Not (A.step q symB = A.step z symB) := by
        intro q hq
        rcases hq with rfl | rfl
        . exact And.intro (perm_ne hb (fun h => ha.1 h.symm)) (perm_ne hb ha.2.2.2.1)
        . exact And.intro (perm_ne hb (fun h => ha.2.2.1 h.symm)) (perm_ne hb (fun h => ha.2.2.2.2.2.1 h.symm))
      have hby_xz : A.step y symB = x \/ A.step y symB = z := by
        rcases mem4_cases hmem.1 with h | h | h | h
        . exact Or.inl h
        . exfalso; rcases hyv with hp | hp
          . exact (hne_yv y (Or.inl rfl)).1 (h.trans hp.1.symm)
          . exact (hne_yv y (Or.inl rfl)).2 (h.trans hp.2.symm)
        . exact Or.inr h
        . exfalso; rcases hyv with hp | hp
          . exact (hne_yv y (Or.inl rfl)).2 (h.trans hp.2.symm)
          . exact (hne_yv y (Or.inl rfl)).1 (h.trans hp.1.symm)
      have hbv_xz : A.step v symB = x \/ A.step v symB = z := by
        rcases mem4_cases hmem.2 with h | h | h | h
        . exact Or.inl h
        . exfalso; rcases hyv with hp | hp
          . exact (hne_yv v (Or.inr rfl)).1 (h.trans hp.1.symm)
          . exact (hne_yv v (Or.inr rfl)).2 (h.trans hp.2.symm)
        . exact Or.inr h
        . exfalso; rcases hyv with hp | hp
          . exact (hne_yv v (Or.inr rfl)).2 (h.trans hp.2.symm)
          . exact (hne_yv v (Or.inr rfl)).1 (h.trans hp.1.symm)
      have hne_bv : Not (A.step y symB = A.step v symB) := perm_ne hb ha.2.2.2.2.1
      exfalso; apply hne
      rcases hby_xz with hby | hby <;> rcases hbv_xz with hbv | hbv
      . exact False.elim (hne_bv (hby.trans hbv.symm))
      . exact Or.inl (And.intro hby hbv)
      . exact Or.inr (And.intro hby hbv)
      . exact False.elim (hne_bv (hby.trans hbv.symm))
    . exact Or.inl (h2_out (A.step y symB) (A.step v symB) hm3' hmem)
  . have hcases := hcr.1
    have hsub := hcr.2
    rcases hcases with hxv | hyz
    . rcases hxv with hp | hp
      . have hbx := hp.1
        have hbz := hp.2
        have hb2_xz : A.step (A.step x symB) symB = x /\ A.step (A.step z symB) symB = A.step v symB :=
          And.intro (by rw [hbx, hbx]) (by rw [hbz])
        have hm3' : PredEq (mRun A MEmpty [symA, symB, symB]) (MPair x (A.step v symB)) :=
          predEq_trans hm3 (fun q => by rw [hb2_xz.1, hb2_xz.2])
        by_cases hbv_mem : LMem (A.step v symB) [x, y, z, v]
        . have hbv_ne_x : Not (A.step v symB = x) := fun h => ha.2.2.1 (hb.1 v x (h.trans hbx.symm)).symm
          have hbv_ne_v : Not (A.step v symB = v) := fun h => ha.2.2.2.2.2.1 (hb.1 v z (h.trans hbz.symm)).symm
          rcases mem4_cases hbv_mem with h | h | h | h
          . exact False.elim (hbv_ne_x h)
          . exact Or.inl (h2_same x (A.step v symB) hm3' (Or.inl (Or.inl (And.intro rfl h))))
          . exfalso
            have hsub3 : OrbSub (fun q => A.step q symB) (MPair x z) (fun t => t = x \/ t = z \/ t = v) :=
              orbSub_of_closed (fun s hs => by
                rcases hs with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
                (fun t ht => by
                  rcases ht with rfl | rfl | rfl
                  . exact Or.inl hbx
                  . exact Or.inr (Or.inr hbz)
                  . exact Or.inr (Or.inl h))
            rcases hsub with hnot | hlx | hlz
            . exact hnot (fun t ht => by
                rcases hsub3 t ht with rfl | rfl | rfl
                . exact List.mem_cons_self
                . exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                . exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            . exact hlx.1 hbx
            . exact hlz.2.1 (by change A.step (A.step z symB) symB = z; rw [hbz, h])
          . exact False.elim (hbv_ne_v h)
        . exact Or.inl (h2_out x (A.step v symB) hm3' (fun h => hbv_mem h.2))
      . have hbx := hp.1
        have hbz := hp.2
        have hb2_xz : A.step (A.step x symB) symB = A.step v symB /\ A.step (A.step z symB) symB = v :=
          And.intro (by rw [hbx]) (by rw [hbz, hbx])
        have hm3_eq : PredEq (mRun A MEmpty [symA, symB, symB]) (MPair (A.step v symB) v) :=
          predEq_trans hm3 (fun q => by rw [hb2_xz.1, hb2_xz.2])
        by_cases hbv_mem : LMem (A.step v symB) [x, y, z, v]
        . have hbv_ne_v : Not (A.step v symB = v) := fun h => ha.2.2.1 (hb.1 v x (h.trans hbx.symm)).symm
          have hbv_ne_x : Not (A.step v symB = x) := fun h => ha.2.2.2.2.2.1 (hb.1 v z (h.trans hbz.symm)).symm
          rcases mem4_cases hbv_mem with h | h | h | h
          . exact False.elim (hbv_ne_x h)
          . have hm4_y : PredEq (mRun A MEmpty [symA, symB, symB, symB]) (MPair (A.step y symB) y) :=
              predEq_trans hm4 (fun q => by rw [hb2_xz.1, hb2_xz.2, h])
            by_cases hby_mem : LMem (A.step y symB) [x, y, z, v]
            . have hby_ne_v : Not (A.step y symB = v) := fun k => ha.1 (hb.1 y x (k.trans hbx.symm)).symm
              have hby_ne_x : Not (A.step y symB = x) := fun k => ha.2.2.2.1 (hb.1 y z (k.trans hbz.symm))
              have hby_ne_y : Not (A.step y symB = y) := fun k => ha.2.2.2.2.1 (hb.1 y v (k.trans h.symm))
              rcases mem4_cases hby_mem with k | k | k | k
              . exact False.elim (hby_ne_x k)
              . exact False.elim (hby_ne_y k)
              . exfalso
                have horb : OrbSub (fun q => A.step q symB) (MPair x z) (fun q => LMem q [x, y, z, v]) :=
                  orbSub_of_closed (fun s hs => by
                    rcases hs with rfl | rfl; exact List.mem_cons_self
                    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    (fun q hq => by
                      rcases mem4_cases hq with rfl | rfl | rfl | rfl
                      . rw [hbx]
                        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ List.mem_cons_self))
                      . rw [k]
                        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                      . rw [hbz]; exact List.mem_cons_self
                      . rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                rcases hsub with hnot | hlx | hlz
                . exact hnot horb
                . exact False.elim (ha.2.1 (hlx.2.2.symm.trans (by
                    change A.step (A.step (A.step x symB) symB) symB = z; rw [hb2_xz.1, h, k])))
                . exact False.elim (ha.2.2.2.1 ((by
                    change A.step (A.step (A.step z symB) symB) symB = y; rw [hb2_xz.2, h] :
                    (fun q => A.step q symB)
                      ((fun q => A.step q symB) ((fun q => A.step q symB) z)) = y).symm.trans hlz.2.2))
              . exact False.elim (hby_ne_v k)
            . exact Or.inr (h3_out (A.step y symB) y hm4_y (fun k => hby_mem k.1))
          . exact Or.inl (h2_same (A.step v symB) v hm3_eq (Or.inr (Or.inl (And.intro h rfl))))
          . exact False.elim (hbv_ne_v h)
        . exact Or.inl (h2_out (A.step v symB) v hm3_eq (fun h => hbv_mem h.1))
    . rcases hyz with hp | hp
      . have hbx := hp.1
        have hbz := hp.2
        have hb2_xz : A.step (A.step x symB) symB = A.step y symB /\ A.step (A.step z symB) symB = z :=
          And.intro (by rw [hbx]) (by rw [hbz, hbz])
        have hm3_eq : PredEq (mRun A MEmpty [symA, symB, symB]) (MPair (A.step y symB) z) :=
          predEq_trans hm3 (fun q => by rw [hb2_xz.1, hb2_xz.2])
        by_cases hby_mem : LMem (A.step y symB) [x, y, z, v]
        . have hby_ne_z : Not (A.step y symB = z) := fun h => ha.2.2.2.1 (hb.1 y z (h.trans hbz.symm))
          have hby_ne_y : Not (A.step y symB = y) := fun h => ha.1 (hb.1 y x (h.trans hbx.symm)).symm
          rcases mem4_cases hby_mem with h | h | h | h
          . exfalso
            have hsub3 : OrbSub (fun q => A.step q symB) (MPair x z) (fun t => t = x \/ t = y \/ t = z) :=
              orbSub_of_closed (fun s hs => by
                rcases hs with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
                (fun t ht => by
                  rcases ht with rfl | rfl | rfl
                  . exact Or.inr (Or.inl hbx)
                  . exact Or.inl h
                  . exact Or.inr (Or.inr hbz))
            rcases hsub with hnot | hlx | hlz
            . exact hnot (fun t ht => by
                rcases hsub3 t ht with rfl | rfl | rfl
                . exact List.mem_cons_self
                . exact List.mem_cons_of_mem _ List.mem_cons_self
                . exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            . exact hlx.2.1 (by change A.step (A.step x symB) symB = x; rw [hb2_xz.1, h])
            . exact hlz.1 hbz
          . exact False.elim (hby_ne_y h)
          . exact False.elim (hby_ne_z h)
          . exact Or.inl (h2_same (A.step y symB) z hm3_eq (Or.inr (Or.inr (And.intro h rfl))))
        . exact Or.inl (h2_out (A.step y symB) z hm3_eq (fun h => hby_mem h.1))
      . have hbx := hp.1
        have hbz := hp.2
        have hb2_xz : A.step (A.step x symB) symB = y /\ A.step (A.step z symB) symB = A.step y symB :=
          And.intro (by rw [hbx, hbz]) (by rw [hbz])
        have hm3_eq : PredEq (mRun A MEmpty [symA, symB, symB]) (MPair y (A.step y symB)) :=
          predEq_trans hm3 (fun q => by rw [hb2_xz.1, hb2_xz.2])
        by_cases hby_mem : LMem (A.step y symB) [x, y, z, v]
        . have hby_ne_y : Not (A.step y symB = y) := fun h => ha.2.2.2.1 (hb.1 y z (h.trans hbz.symm))
          have hby_ne_z : Not (A.step y symB = z) := fun h => ha.1 (hb.1 y x (h.trans hbx.symm)).symm
          rcases mem4_cases hby_mem with h | h | h | h
          . exact Or.inl (h2_same y (A.step y symB) hm3_eq (Or.inl (Or.inr (And.intro rfl h))))
          . exact False.elim (hby_ne_y h)
          . exact False.elim (hby_ne_z h)
          . have hm4_v : PredEq (mRun A MEmpty [symA, symB, symB, symB]) (MPair v (A.step v symB)) :=
              predEq_trans hm4 (fun q => by rw [hb2_xz.1, hb2_xz.2, h])
            by_cases hbv_mem : LMem (A.step v symB) [x, y, z, v]
            . have hbv_ne_y : Not (A.step v symB = y) := fun k => ha.2.2.2.2.2.1 (hb.1 z v (hbz.trans k.symm))
              have hbv_ne_z : Not (A.step v symB = z) := fun k => ha.2.2.1 (hb.1 v x (k.trans hbx.symm)).symm
              have hbv_ne_v : Not (A.step v symB = v) := fun k => ha.2.2.2.2.1 (hb.1 y v (h.trans k.symm))
              rcases mem4_cases hbv_mem with k | k | k | k
              . exfalso
                have horb : OrbSub (fun q => A.step q symB) (MPair x z) (fun q => LMem q [x, y, z, v]) :=
                  orbSub_of_closed (fun s hs => by
                    rcases hs with rfl | rfl; exact List.mem_cons_self
                    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    (fun q hq => by
                      rcases mem4_cases hq with rfl | rfl | rfl | rfl
                      . rw [hbx]
                        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                      . rw [h]
                        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ List.mem_cons_self))
                      . rw [hbz]; exact List.mem_cons_of_mem _ List.mem_cons_self
                      . rw [k]; exact List.mem_cons_self)
                rcases hsub with hnot | hlx | hlz
                . exact hnot horb
                . exact False.elim (ha.2.2.1 (hlx.2.2.symm.trans (by
                    change A.step (A.step (A.step x symB) symB) symB = v; rw [hb2_xz.1, h])))
                . exact False.elim (ha.2.1 ((by
                    change A.step (A.step (A.step z symB) symB) symB = x; rw [hb2_xz.2, h, k] :
                    (fun q => A.step q symB)
                      ((fun q => A.step q symB) ((fun q => A.step q symB) z)) = x).symm.trans hlz.2.2))
              . exact False.elim (hbv_ne_y k)
              . exact False.elim (hbv_ne_z k)
              . exact False.elim (hbv_ne_v k)
            . exact Or.inr (h3_out v (A.step v symB) hm4_v (fun k => hbv_mem k.2))
        . exact Or.inl (h2_out y (A.step y symB) hm3_eq (fun h => hby_mem h.2))

private theorem prop9_neg_xv_1 (A : BinSemiAut) {x y z v : A.Q}
    (ha : IsType2 (fun q => A.step q symA) x y z v)
    (hb : IsPerm (fun q => A.step q symB))
    (hbx : A.step x symB = x) (hbz : A.step z symB = v)
    (horb : OrbSub (fun q => A.step q symB) (MPair x z) (fun q => LMem q [x, y, z, v]))
    (hlz : Not (HasOrbLen3 (fun q => A.step q symB) z)) :
    Not (IsKCompressible A 3) := by
  have hbv_mem : LMem (A.step v symB) [x, y, z, v] := by
    have heq : A.step v symB = A.step (A.step z symB) symB :=
      congrArg (fun q => A.step q symB) hbz.symm
    change LMem (A.step v symB) [x, y, z, v]
    rw [heq]
    exact horb _ (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem (Or.inr rfl))))
  have hbv_ne_x : Not (A.step v symB = x) := fun k => ha.2.2.1 (hb.1 x v (hbx.trans k.symm))
  have hbv_ne_v : Not (A.step v symB = v) := fun k => ha.2.2.2.2.2.1 (hb.1 z v (hbz.trans k.symm))
  rcases mem4_cases hbv_mem with k | k | k | k
  . exact False.elim (hbv_ne_x k)
  . exfalso
    have hby_mem : LMem (A.step y symB) [x, y, z, v] := by
      have heq : A.step y symB = A.step (A.step (A.step z symB) symB) symB := by
        rw [hbz, k]
      change LMem (A.step y symB) [x, y, z, v]
      rw [heq]
      exact horb _ (inOrbSet_step (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem (Or.inr rfl)))))
    have hby_ne_x : Not (A.step y symB = x) := fun m => ha.1 (hb.1 x y (hbx.trans m.symm))
    have hby_ne_v : Not (A.step y symB = v) := fun m => ha.2.2.2.1 (hb.1 y z (m.trans hbz.symm))
    have hby_ne_y : Not (A.step y symB = y) := fun m => ha.2.2.2.2.1 (hb.1 y v (m.trans k.symm))
    rcases mem4_cases hby_mem with m | m | m | m
    . exact hby_ne_x m
    . exact hby_ne_y m
    . exact hlz (And.intro (by change A.step z symB = z -> False; rw [hbz]; exact fun e => ha.2.2.2.2.2.1 e.symm)
        (And.intro (by change A.step (A.step z symB) symB = z -> False; rw [hbz, k]; exact ha.2.2.2.1)
          (by change A.step (A.step (A.step z symB) symB) symB = z; rw [hbz, k, m])))
    . exact hby_ne_v m
  . exact prop9_neg_closed_2 A ha hb x v (Or.inl (And.intro hbx hbz)) (Or.inl (And.intro hbx k))
      (t2_split_symm A ha (Or.inl (And.intro List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))))
  . exact False.elim (hbv_ne_v k)

private theorem prop9_neg_xv_2 (A : BinSemiAut) {x y z v : A.Q}
    (ha : IsType2 (fun q => A.step q symA) x y z v)
    (hb : IsPerm (fun q => A.step q symB))
    (hbx : A.step x symB = v) (hbz : A.step z symB = x)
    (horb : OrbSub (fun q => A.step q symB) (MPair x z) (fun q => LMem q [x, y, z, v]))
    (hlx : Not (HasOrbLen3 (fun q => A.step q symB) x)) :
    Not (IsKCompressible A 3) := by
  have hbv_mem : LMem (A.step v symB) [x, y, z, v] := by
    have heq : A.step v symB = A.step (A.step x symB) symB :=
      congrArg (fun q => A.step q symB) hbx.symm
    change LMem (A.step v symB) [x, y, z, v]
    rw [heq]
    exact horb _ (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem (Or.inl rfl))))
  have hbv_ne_v : Not (A.step v symB = v) := fun k => ha.2.2.1 (hb.1 x v (hbx.trans k.symm))
  have hbv_ne_x : Not (A.step v symB = x) := fun k => ha.2.2.2.2.2.1 (hb.1 z v (hbz.trans k.symm))
  rcases mem4_cases hbv_mem with k | k | k | k
  . exact False.elim (hbv_ne_x k)
  . have hby_mem : LMem (A.step y symB) [x, y, z, v] := by
      have heq : A.step y symB = A.step (A.step (A.step x symB) symB) symB := by
        rw [hbx, k]
      change LMem (A.step y symB) [x, y, z, v]
      rw [heq]
      exact horb _ (inOrbSet_step (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem (Or.inl rfl)))))
    have hby_ne_v : Not (A.step y symB = v) := fun m => ha.1 (hb.1 x y (hbx.trans m.symm))
    have hby_ne_x : Not (A.step y symB = x) := fun m => ha.2.2.2.1 (hb.1 y z (m.trans hbz.symm))
    have hby_ne_y : Not (A.step y symB = y) := fun m => ha.2.2.2.2.1 (hb.1 y v (m.trans k.symm))
    rcases mem4_cases hby_mem with m | m | m | m
    . exact False.elim (hby_ne_x m)
    . exact False.elim (hby_ne_y m)
    . have ha_vx := t2_split_symm A ha
        (Or.inr (And.intro List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)))
      have ha_yv := t2_split_symm A ha (Or.inl (And.intro (List.mem_cons_of_mem _ List.mem_cons_self)
        (List.mem_cons_of_mem _ List.mem_cons_self)))
      have ha_zy := t2_split_symm A ha
        (Or.inr (And.intro (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
      exact prop9_neg_4cycle A ha hb v x y v z y
        (Or.inl (And.intro hbx hbz)) (Or.inl (And.intro k hbx)) (Or.inl (And.intro m k))
        (Or.inl (And.intro hbz m)) ha_vx ha_yv ha_zy
    . exact False.elim (hby_ne_v m)
  . exact False.elim (hlx (And.intro (by change A.step x symB = x -> False; rw [hbx]; exact fun e => ha.2.2.1 e.symm)
      (And.intro (by change A.step (A.step x symB) symB = x -> False; rw [hbx, k]; exact fun e => ha.2.1 e.symm)
        (by change A.step (A.step (A.step x symB) symB) symB = x; rw [hbx, k, hbz]))))
  . exact False.elim (hbv_ne_v k)

private theorem prop9_neg_yz_1 (A : BinSemiAut) {x y z v : A.Q}
    (ha : IsType2 (fun q => A.step q symA) x y z v)
    (hb : IsPerm (fun q => A.step q symB))
    (hbx : A.step x symB = y) (hbz : A.step z symB = z)
    (horb : OrbSub (fun q => A.step q symB) (MPair x z) (fun q => LMem q [x, y, z, v]))
    (hlx : Not (HasOrbLen3 (fun q => A.step q symB) x)) :
    Not (IsKCompressible A 3) := by
  have hby_mem : LMem (A.step y symB) [x, y, z, v] := by
    have heq : A.step y symB = A.step (A.step x symB) symB :=
      congrArg (fun q => A.step q symB) hbx.symm
    change LMem (A.step y symB) [x, y, z, v]
    rw [heq]
    exact horb _ (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem (Or.inl rfl))))
  have hby_ne_z : Not (A.step y symB = z) := fun k => ha.2.2.2.1 (hb.1 y z (k.trans hbz.symm))
  have hby_ne_y : Not (A.step y symB = y) := fun k => ha.1 (hb.1 x y (hbx.trans k.symm))
  rcases mem4_cases hby_mem with k | k | k | k
  . exact prop9_neg_closed_2 A ha hb y z (Or.inl (And.intro hbx hbz)) (Or.inl (And.intro k hbz))
      (t2_split_symm A ha (Or.inl (And.intro (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)))
  . exact False.elim (hby_ne_y k)
  . exact False.elim (hby_ne_z k)
  . exfalso
    have hbv_mem : LMem (A.step v symB) [x, y, z, v] := by
      have heq : A.step v symB = A.step (A.step (A.step x symB) symB) symB := by
        rw [hbx, k]
      change LMem (A.step v symB) [x, y, z, v]
      rw [heq]
      exact horb _ (inOrbSet_step (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem (Or.inl rfl)))))
    have hbv_ne_z : Not (A.step v symB = z) := fun m => ha.2.2.2.2.2.1 (hb.1 z v (hbz.trans m.symm))
    have hbv_ne_y : Not (A.step v symB = y) := fun m => ha.2.2.1 (hb.1 x v (hbx.trans m.symm))
    have hbv_ne_v : Not (A.step v symB = v) := fun m => ha.2.2.2.2.1 (hb.1 y v (k.trans m.symm))
    rcases mem4_cases hbv_mem with m | m | m | m
    . exact hlx (And.intro (by change A.step x symB = x -> False; rw [hbx]; exact fun e => ha.1 e.symm)
        (And.intro (by change A.step (A.step x symB) symB = x -> False; rw [hbx, k]; exact fun e => ha.2.2.1 e.symm)
          (by change A.step (A.step (A.step x symB) symB) symB = x; rw [hbx, k, m])))
    . exact hbv_ne_y m
    . exact hbv_ne_z m
    . exact hbv_ne_v m

private theorem prop9_neg_yz_2 (A : BinSemiAut) {x y z v : A.Q}
    (ha : IsType2 (fun q => A.step q symA) x y z v)
    (hb : IsPerm (fun q => A.step q symB))
    (hbx : A.step x symB = z) (hbz : A.step z symB = y)
    (horb : OrbSub (fun q => A.step q symB) (MPair x z) (fun q => LMem q [x, y, z, v]))
    (hlz : Not (HasOrbLen3 (fun q => A.step q symB) z)) :
    Not (IsKCompressible A 3) := by
  have hby_mem : LMem (A.step y symB) [x, y, z, v] := by
    have heq : A.step y symB = A.step (A.step z symB) symB :=
      congrArg (fun q => A.step q symB) hbz.symm
    change LMem (A.step y symB) [x, y, z, v]
    rw [heq]
    exact horb _ (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem (Or.inr rfl))))
  have hby_ne_y : Not (A.step y symB = y) := fun k => ha.2.2.2.1 (hb.1 y z (k.trans hbz.symm))
  have hby_ne_z : Not (A.step y symB = z) := fun k => ha.1 (hb.1 x y (hbx.trans k.symm))
  rcases mem4_cases hby_mem with k | k | k | k
  . exact False.elim (hlz (And.intro (by change A.step z symB = z -> False; rw [hbz]; exact ha.2.2.2.1)
      (And.intro (by change A.step (A.step z symB) symB = z -> False; rw [hbz, k]; exact ha.2.1)
        (by change A.step (A.step (A.step z symB) symB) symB = z; rw [hbz, k, hbx]))))
  . exact False.elim (hby_ne_y k)
  . exact False.elim (hby_ne_z k)
  . have hbv_mem : LMem (A.step v symB) [x, y, z, v] := by
      have heq : A.step v symB = A.step (A.step (A.step z symB) symB) symB := by
        rw [hbz, k]
      change LMem (A.step v symB) [x, y, z, v]
      rw [heq]
      exact horb _ (inOrbSet_step (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem (Or.inr rfl)))))
    have hbv_ne_y : Not (A.step v symB = y) := fun m => ha.2.2.2.2.2.1 (hb.1 z v (hbz.trans m.symm))
    have hbv_ne_z : Not (A.step v symB = z) := fun m => ha.2.2.1 (hb.1 x v (hbx.trans m.symm))
    have hbv_ne_v : Not (A.step v symB = v) := fun m => ha.2.2.2.2.1 (hb.1 y v (k.trans m.symm))
    rcases mem4_cases hbv_mem with m | m | m | m
    . have ha_zy := t2_split_symm A ha
        (Or.inr (And.intro (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
      have ha_yv := t2_split_symm A ha (Or.inl (And.intro (List.mem_cons_of_mem _ List.mem_cons_self)
        (List.mem_cons_of_mem _ List.mem_cons_self)))
      have ha_vx := t2_split_symm A ha
        (Or.inr (And.intro List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)))
      exact prop9_neg_4cycle A ha hb z y y v v x
        (Or.inl (And.intro hbx hbz)) (Or.inl (And.intro hbz k)) (Or.inl (And.intro k m))
        (Or.inl (And.intro m hbx)) ha_zy ha_yv ha_vx
    . exact False.elim (hbv_ne_y m)
    . exact False.elim (hbv_ne_z m)
    . exact False.elim (hbv_ne_v m)

/-- Proposition 9: Exact characterization of proper `3`-compressible `(2, p)`-automata. -/
theorem prop9_iff (A : BinSemiAut) {x y z v : A.Q}
    (ha : IsType2 (fun q => A.step q symA) x y z v)
    (hb : IsPerm (fun q => A.step q symB)) :
    IsProper3Compressible A <-> Prop9Cond A x y z v := by
  refine Iff.intro (fun hp => ?_) (fun hc => ?_)
  . exact Classical.byContradiction (fun hnc => by
      by_cases hmem : LMem (A.step x symB) [x, y, z, v] /\ LMem (A.step z symB) [x, y, z, v]
      . have hne_xz : Not (A.step x symB = A.step z symB) := perm_ne hb ha.2.1
        rcases mem4_cases hmem.1 with hbx | hbx | hbx | hbx <;>
          rcases mem4_cases hmem.2 with hbz | hbz | hbz | hbz
        . exact hne_xz (hbx.trans hbz.symm)
        . exact prop9_aba_bad A ha hb (Or.inr (Or.inl (Or.inl (And.intro hbx hbz)))) hp
        . exact prop9_neg_closed_2 A ha hb x z (Or.inl (And.intro hbx hbz))
            (Or.inl (And.intro hbx hbz))
            (t2_split_symm A ha (Or.inl (And.intro List.mem_cons_self List.mem_cons_self))) hp.1
        . exact prop9_neg_xv_1 A ha hb hbx hbz
            (Classical.byContradiction (fun hn =>
              hnc (Or.inr (And.intro (Or.inl (Or.inl (And.intro hbx hbz))) (Or.inl hn)))))
            (fun h => hnc (Or.inr (And.intro (Or.inl (Or.inl (And.intro hbx hbz))) (Or.inr (Or.inr h))))) hp.1
        . exact prop9_aba_bad A ha hb (Or.inr (Or.inl (Or.inr (And.intro hbx hbz)))) hp
        . exact hne_xz (hbx.trans hbz.symm)
        . exact prop9_neg_yz_1 A ha hb hbx hbz
            (Classical.byContradiction (fun hn =>
              hnc (Or.inr (And.intro (Or.inr (Or.inl (And.intro hbx hbz))) (Or.inl hn)))))
            (fun h => hnc (Or.inr (And.intro (Or.inr (Or.inl (And.intro hbx hbz))) (Or.inr (Or.inl h))))) hp.1
        . have hyv_back : SetPairEq (A.step y symB) (A.step v symB) x z :=
            Classical.byContradiction (fun hn => hnc (Or.inl (And.intro (Or.inl (And.intro hbx hbz)) hn)))
          exact prop9_neg_closed_2 A ha hb y v (Or.inl (And.intro hbx hbz)) hyv_back
            (t2_split_symm A ha (Or.inl (And.intro (List.mem_cons_of_mem _ List.mem_cons_self)
              (List.mem_cons_of_mem _ List.mem_cons_self)))) hp.1
        . exact prop9_neg_closed_2 A ha hb x z (Or.inr (And.intro hbx hbz))
            (Or.inr (And.intro hbx hbz))
            (t2_split_symm A ha (Or.inl (And.intro List.mem_cons_self List.mem_cons_self))) hp.1
        . exact prop9_neg_yz_2 A ha hb hbx hbz
            (Classical.byContradiction (fun hn =>
              hnc (Or.inr (And.intro (Or.inr (Or.inr (And.intro hbx hbz))) (Or.inl hn)))))
            (fun h => hnc (Or.inr (And.intro (Or.inr (Or.inr (And.intro hbx hbz))) (Or.inr (Or.inr h))))) hp.1
        . exact hne_xz (hbx.trans hbz.symm)
        . exact prop9_aba_bad A ha hb (Or.inr (Or.inr (Or.inl (And.intro hbx hbz)))) hp
        . exact prop9_neg_xv_2 A ha hb hbx hbz
            (Classical.byContradiction (fun hn =>
              hnc (Or.inr (And.intro (Or.inl (Or.inr (And.intro hbx hbz))) (Or.inl hn)))))
            (fun h => hnc (Or.inr (And.intro (Or.inl (Or.inr (And.intro hbx hbz))) (Or.inr (Or.inl h))))) hp.1
        . have hyv_back : SetPairEq (A.step y symB) (A.step v symB) x z :=
            Classical.byContradiction (fun hn => hnc (Or.inl (And.intro (Or.inr (And.intro hbx hbz)) hn)))
          exact prop9_neg_closed_2 A ha hb y v (Or.inr (And.intro hbx hbz)) hyv_back
            (t2_split_symm A ha (Or.inl (And.intro (List.mem_cons_of_mem _ List.mem_cons_self)
              (List.mem_cons_of_mem _ List.mem_cons_self)))) hp.1
        . exact prop9_aba_bad A ha hb (Or.inr (Or.inr (Or.inr (And.intro hbx hbz)))) hp
        . exact hne_xz (hbx.trans hbz.symm)
      . exact prop9_aba_bad A ha hb (Or.inl hmem) hp)
  . have hcomp : IsKCompressible A 3 := by
      rcases prop9_words A ha hb hc with h | h
      . exact is3Comp_of_word A [symA, symB, symB, symA] (by intro e; cases e) h
      . exact is3Comp_of_word A [symA, symB, symB, symB, symA] (by intro e; cases e) h
    have ha_bxz : PredEq (mStep A (MPair (A.step x symB) (A.step z symB)) symA) (MPair x z) := by
      have hsplit : forall u1 u2 : A.Q,
          (SetPairEq u1 u2 y v \/ SetPairEq u1 u2 x v \/ SetPairEq u1 u2 y z) ->
          PredEq (mStep A (MPair u1 u2) symA) (MPair x z) := by
        intro u1 u2 hs
        rcases hs with h1 | h2 | h3
        . rcases h1 with hp | hp <;> cases hp with | intro e1 e2 =>
            subst e1; subst e2
            first
              | exact t2_split_symm A ha (Or.inl (And.intro (List.mem_cons_of_mem _ List.mem_cons_self)
                  (List.mem_cons_of_mem _ List.mem_cons_self)))
              | exact t2_split_symm A ha (Or.inr (And.intro (List.mem_cons_of_mem _ List.mem_cons_self)
                  (List.mem_cons_of_mem _ List.mem_cons_self)))
        . rcases h2 with hp | hp <;> cases hp with | intro e1 e2 =>
            subst e1; subst e2
            first
              | exact t2_split_symm A ha (Or.inl (And.intro List.mem_cons_self
                  (List.mem_cons_of_mem _ List.mem_cons_self)))
              | exact t2_split_symm A ha (Or.inr (And.intro List.mem_cons_self
                  (List.mem_cons_of_mem _ List.mem_cons_self)))
        . rcases h3 with hp | hp <;> cases hp with | intro e1 e2 =>
            subst e1; subst e2
            first
              | exact t2_split_symm A ha (Or.inl (And.intro (List.mem_cons_of_mem _ List.mem_cons_self)
                  List.mem_cons_self))
              | exact t2_split_symm A ha (Or.inr (And.intro (List.mem_cons_of_mem _ List.mem_cons_self)
                  List.mem_cons_self))
      rcases hc with hcl | hcr
      . exact hsplit _ _ (Or.inl hcl.1)
      . rcases hcr.1 with hxv | hyz
        . exact hsplit _ _ (Or.inr (Or.inl hxv))
        . exact hsplit _ _ (Or.inr (Or.inr hyz))
    refine And.intro hcomp (fun w hlen => ?_)
    have ha_xz : PredEq (mStep A (MPair x z) symA) (MPair x z) :=
      t2_split_symm A ha (Or.inl (And.intro List.mem_cons_self List.mem_cons_self))
    have hinv_le3 : forall ws : BinWord, ws.length <= 3 ->
        (PredEq (mRun A MEmpty ws) MEmpty \/
         PredEq (mRun A MEmpty ws) (MPair x z) \/
         PredEq (mRun A MEmpty ws) (MPair (A.step x symB) (A.step z symB)) \/
         PredEq (mRun A MEmpty ws) (MPair (A.step (A.step x symB) symB) (A.step (A.step z symB) symB))) := by
      intro ws hwlen
      cases ws with
      | nil => exact Or.inl (predEq_refl _)
      | cons c1 ws1 =>
          cases ws1 with
          | nil =>
              cases c1 with
              | false => exact Or.inr (Or.inl (mStep_t2_empty ha))
              | true => exact Or.inl (mStep_perm_empty hb)
          | cons c2 ws2 =>
              cases ws2 with
              | nil =>
                  cases c1 with
                  | false =>
                      cases c2 with
                      | false => exact Or.inr (Or.inl (mRun_snoc_step A [symA] symA (mStep_t2_empty ha) ha_xz))
                      | true => exact Or.inr (Or.inr (Or.inl (mRun_snoc_step A [symA] symB
                          (mStep_t2_empty ha) (mStep_perm_pair2 A hb x z))))
                  | true =>
                      cases c2 with
                      | false => exact Or.inr (Or.inl (mRun_snoc_step A [symB] symA (mStep_perm_empty hb)
                          (mStep_t2_empty ha)))
                      | true => exact Or.inl (mRun_snoc_step A [symB] symB (mStep_perm_empty hb)
                          (mStep_perm_empty hb))
              | cons c3 ws3 =>
                  cases ws3 with
                  | nil =>
                      cases c1 with
                      | false =>
                          cases c2 with
                          | false =>
                              have h2 : PredEq (mRun A MEmpty [symA, symA]) (MPair x z) :=
                                mRun_snoc_step A [symA] symA (mStep_t2_empty ha) ha_xz
                              cases c3 with
                              | false => exact Or.inr (Or.inl (mRun_snoc_step A [symA, symA] symA h2 ha_xz))
                              | true => exact Or.inr (Or.inr (Or.inl (mRun_snoc_step A [symA, symA] symB h2
                                  (mStep_perm_pair2 A hb x z))))
                          | true =>
                              have h2 : PredEq (mRun A MEmpty [symA, symB]) (MPair (A.step x symB) (A.step z symB)) :=
                                mRun_snoc_step A [symA] symB (mStep_t2_empty ha) (mStep_perm_pair2 A hb x z)
                              cases c3 with
                              | false => exact Or.inr (Or.inl (mRun_snoc_step A [symA, symB] symA h2 ha_bxz))
                              | true => exact Or.inr (Or.inr (Or.inr (mRun_snoc_step A [symA, symB] symB h2
                                  (mStep_perm_pair2 A hb _ _))))
                      | true =>
                          cases c2 with
                          | false =>
                              have h2 : PredEq (mRun A MEmpty [symB, symA]) (MPair x z) :=
                                mRun_snoc_step A [symB] symA (mStep_perm_empty hb) (mStep_t2_empty ha)
                              cases c3 with
                              | false => exact Or.inr (Or.inl (mRun_snoc_step A [symB, symA] symA h2 ha_xz))
                              | true => exact Or.inr (Or.inr (Or.inl (mRun_snoc_step A [symB, symA] symB h2
                                  (mStep_perm_pair2 A hb x z))))
                          | true =>
                              have h2 : PredEq (mRun A MEmpty [symB, symB]) MEmpty :=
                                mRun_snoc_step A [symB] symB (mStep_perm_empty hb) (mStep_perm_empty hb)
                              cases c3 with
                              | false => exact Or.inr (Or.inl (mRun_snoc_step A [symB, symB] symA h2
                                  (mStep_t2_empty ha)))
                              | true => exact Or.inl (mRun_snoc_step A [symB, symB] symB h2
                                  (mStep_perm_empty hb))
                  | cons _ _ => simp at hwlen
    have hcard : HasCardLe2 A (mRun A MEmpty w) := by
      rcases hinv_le3 w hlen with hE | h1 | h2 | h3
      . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A x)
      . exact hasCardLe2_of_predEq A h1 (hasCardLe2_mPair A x z)
      . exact hasCardLe2_of_predEq A h2 (hasCardLe2_mPair A (A.step x symB) (A.step z symB))
      . exact hasCardLe2_of_predEq A h3
          (hasCardLe2_mPair A (A.step (A.step x symB) symB) (A.step (A.step z symB) symB))
    have hle2 := deficiency_le_2_of_hasCardLe2 A w hcard
    omega

/-! ## Section 4: Proposition 10 (`(3, p)`-Automata) -/

/-- Exact characterization predicate of Proposition 10 for `a` of type `3` and `b` permutation. -/
def Prop10Cond (A : BinSemiAut) (s1 s2 : A.Q) : Prop :=
  Not (A.step s1 symB = s1) /\
    Not (SetPairEq (A.step s1 symB) (A.step s2 symB) s1 s2) /\
    (forall s3 : A.Q, Not (s3 = s1) -> A.step s1 symB = s3 -> A.step s3 symB = s1 ->
      Not (A.step s3 symA = s3) /\
        (A.step s3 symA = s2 -> Not (A.step s2 symB = s2) \/ Not (A.step s2 symA = s3)) /\
        (A.step s3 symA = A.step s2 symB -> Not (A.step s2 symB = s2) -> Not (A.step s2 symB = s3) ->
          Not (A.step (A.step s2 symB) symB = s2) \/ Not (A.step (A.step s2 symB) symA = s3))) /\
    (forall s3 : A.Q, Not (s3 = s1) -> Not (s3 = s2) ->
      ((A.step s1 symB = s2 /\ A.step s2 symB = s3 /\ A.step s3 symB = s1) \/
        (A.step s1 symB = s3 /\ A.step s3 symB = s2 /\ A.step s2 symB = s1)) ->
      Not (SetPairEq (A.step s2 symA) (A.step s3 symA) s2 s3)) /\
    (forall s3 s4 : A.Q, Not (s3 = s1) -> Not (s3 = s2) -> Not (s4 = s1) ->
      Not (s4 = s2) -> Not (s3 = s4) ->
      A.step s1 symB = s3 -> A.step s3 symB = s2 -> A.step s2 symB = s4 -> A.step s4 symB = s1 ->
      Not (SetPairEq (A.step s3 symA) (A.step s4 symA) s3 s4))

private theorem t3_ne_miss {A : BinSemiAut} {s1 s2 : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2) (q : A.Q) : Not (A.step q symA = s1) :=
  ha.2.2.1 q

private theorem t3_inj_ne {A : BinSemiAut} {s1 s2 u v : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (huv : Not (u = v)) (hv1 : Not (v = s1)) (hv2 : Not (v = s2)) :
    Not (A.step u symA = A.step v symA) := by
  intro heq
  rcases ha.2.2.2 u v heq with rfl | hp
  . exact huv rfl
  . rcases List.mem_cons.mp hp.2 with h1 | h2
    . exact hv1 h1
    . exact hv2 (List.mem_singleton.mp h2)

private theorem t3_pair_out_finish (A : BinSemiAut) {s1 s2 : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (w : BinWord) {u v : A.Q}
    (hw : PredEq (mRun A MEmpty w) (MPair u v))
    (huv : Not (u = v)) (hu1 : Not (u = s1)) (hu2 : Not (u = s2))
    (hv1 : Not (v = s1)) (hv2 : Not (v = s2)) :
    3 <= A.deficiency (w ++ [symA]) :=
  deficiency_ge_3_of_step A w symA hw (mStep_t3_pair_out ha huv hu1 hu2 hv1 hv2)

private theorem prop10_neg_1 (A : BinSemiAut) {s1 s2 : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsPerm (fun q => A.step q symB))
    (h1 : A.step s1 symB = s1 \/ SetPairEq (A.step s1 symB) (A.step s2 symB) s1 s2) :
    Not (IsKCompressible A 3) := by
  rcases h1 with hfix | hswap
  . let Inv : (A.Q -> Prop) -> Prop := fun P => PredEq P MEmpty \/ PredEq P (MSing s1)
    refine not_3compressible_of_missing_invariant A Inv (Or.inl (predEq_refl _)) ?_ ?_
    . intro P c hP
      rcases hP with hE | hS
      . cases c with
        | false => exact Or.inr (predEq_trans (predEq_mStep A hE symA) (mStep_t3_empty ha))
        | true => exact Or.inl (predEq_trans (predEq_mStep A hE symB) (mStep_perm_empty hb))
      . cases c with
        | false => exact Or.inr (predEq_trans (predEq_mStep A hS symA) (mStep_t3_sing_in ha (Or.inl rfl)))
        | true =>
            exact Or.inr (predEq_trans (predEq_mStep A hS symB)
              (predEq_trans (mStep_perm_sing1 A hb s1) (fun q => by rw [hfix])))
    . intro P hP
      rcases hP with hE | hS
      . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A s1)
      . exact hasCardLe2_of_predEq A hS (hasCardLe2_mSing A s1)
  . have h12 : A.step s1 symB = s2 /\ A.step s2 symB = s1 \/
        (A.step s1 symB = s1 /\ A.step s2 symB = s2) :=
      hswap.elim (fun h => Or.inr h) (fun h => Or.inl h)
    let Inv : (A.Q -> Prop) -> Prop := fun P =>
      PredEq P MEmpty \/ PredEq P (MSing s1) \/ PredEq P (MSing s2)
    refine not_3compressible_of_missing_invariant A Inv (Or.inl (predEq_refl _)) ?_ ?_
    . intro P c hP
      rcases hP with hE | hS1 | hS2
      . cases c with
        | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hE symA) (mStep_t3_empty ha)))
        | true => exact Or.inl (predEq_trans (predEq_mStep A hE symB) (mStep_perm_empty hb))
      . cases c with
        | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hS1 symA) (mStep_t3_sing_in ha (Or.inl rfl))))
        | true =>
            rcases h12 with hp | hp
            . exact Or.inr (Or.inr (predEq_trans (predEq_mStep A hS1 symB)
                (predEq_trans (mStep_perm_sing1 A hb s1) (fun q => by rw [hp.1]))))
            . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hS1 symB)
                (predEq_trans (mStep_perm_sing1 A hb s1) (fun q => by rw [hp.1]))))
      . cases c with
        | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hS2 symA) (mStep_t3_sing_in ha (Or.inr rfl))))
        | true =>
            rcases h12 with hp | hp
            . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hS2 symB)
                (predEq_trans (mStep_perm_sing1 A hb s2) (fun q => by rw [hp.2]))))
            . exact Or.inr (Or.inr (predEq_trans (predEq_mStep A hS2 symB)
                (predEq_trans (mStep_perm_sing1 A hb s2) (fun q => by rw [hp.2]))))
    . intro P hP
      rcases hP with hE | hS1 | hS2
      . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A s1)
      . exact hasCardLe2_of_predEq A hS1 (hasCardLe2_mSing A s1)
      . exact hasCardLe2_of_predEq A hS2 (hasCardLe2_mSing A s2)

private theorem prop10_neg_2a (A : BinSemiAut) {s1 s2 s3 : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsPerm (fun q => A.step q symB))
    (hs31 : Not (s3 = s1)) (hs32 : Not (s3 = s2))
    (hb1 : A.step s1 symB = s3) (hb3 : A.step s3 symB = s1) (ha3 : A.step s3 symA = s3) :
    Not (IsKCompressible A 3) := by
  let Inv : (A.Q -> Prop) -> Prop := fun P =>
    PredEq P MEmpty \/ PredEq P (MSing s1) \/ PredEq P (MSing s3) \/ PredEq P (MPair s1 s3)
  refine not_3compressible_of_missing_invariant A Inv (Or.inl (predEq_refl _)) ?_ ?_
  . intro P c hP
    rcases hP with hE | hS1 | hS3 | hP13
    . cases c with
      | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hE symA) (mStep_t3_empty ha)))
      | true => exact Or.inl (predEq_trans (predEq_mStep A hE symB) (mStep_perm_empty hb))
    . cases c with
      | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hS1 symA) (mStep_t3_sing_in ha (Or.inl rfl))))
      | true =>
          exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hS1 symB)
            (predEq_trans (mStep_perm_sing1 A hb s1) (fun q => by rw [hb1])))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (predEq_trans (predEq_mStep A hS3 symA)
            (predEq_trans (mStep_t3_sing_out ha hs31 hs32) (fun q => by rw [ha3])))))
      | true =>
          exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hS3 symB)
            (predEq_trans (mStep_perm_sing1 A hb s3) (fun q => by rw [hb3]))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (predEq_trans (predEq_mStep A hP13 symA)
            (predEq_trans (mStep_t3_pair_one ha (Or.inl rfl) hs31 hs32) (fun q => by rw [ha3])))))
      | true =>
          exact Or.inr (Or.inr (Or.inr (predEq_trans (predEq_mStep A hP13 symB)
            (predEq_trans (mStep_perm_pair2 A hb s1 s3) (fun q => by rw [hb1, hb3]; exact MPair_symm s3 s1 q)))))
  . intro P hP
    rcases hP with hE | hS1 | hS3 | hP13
    . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A s1)
    . exact hasCardLe2_of_predEq A hS1 (hasCardLe2_mSing A s1)
    . exact hasCardLe2_of_predEq A hS3 (hasCardLe2_mSing A s3)
    . exact hasCardLe2_of_predEq A hP13 (hasCardLe2_mPair A s1 s3)

private theorem prop10_neg_2bc (A : BinSemiAut) {s1 s2 s3 u : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsPerm (fun q => A.step q symB))
    (hs31 : Not (s3 = s1)) (hs32 : Not (s3 = s2)) (hu1 : Not (u = s1))
    (hb1 : A.step s1 symB = s3) (hb3 : A.step s3 symB = s1)
    (hb2 : A.step s2 symB = u) (hbu : A.step u symB = s2)
    (ha3 : A.step s3 symA = u) (hau : A.step u symA = s3) :
    Not (IsKCompressible A 3) := by
  let Inv : (A.Q -> Prop) -> Prop := fun P =>
    PredEq P MEmpty \/ PredEq P (MSing s1) \/ PredEq P (MSing s3) \/
      PredEq P (MPair s1 u) \/ PredEq P (MPair s3 s2) \/ PredEq P (MPair s1 s3)
  have ha_u : PredEq (mStep A (MPair s1 u) symA) (MPair s1 s3) := by
    by_cases hu2 : u = s2
    . subst hu2
      exact predEq_trans (mStep_t3_pair_xy ha)
        (fun q => by rw [show A.step s1 symA = A.step u symA from ha.2.1, hau])
    . exact predEq_trans (mStep_t3_pair_one ha (Or.inl rfl) hu1 hu2) (fun q => by rw [hau])
  refine not_3compressible_of_missing_invariant A Inv (Or.inl (predEq_refl _)) ?_ ?_
  . intro P c hP
    rcases hP with hE | hS1 | hS3 | hP1u | hP32 | hP13
    . cases c with
      | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hE symA) (mStep_t3_empty ha)))
      | true => exact Or.inl (predEq_trans (predEq_mStep A hE symB) (mStep_perm_empty hb))
    . cases c with
      | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hS1 symA) (mStep_t3_sing_in ha (Or.inl rfl))))
      | true =>
          exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hS1 symB)
            (predEq_trans (mStep_perm_sing1 A hb s1) (fun q => by rw [hb1])))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hS3 symA)
            (predEq_trans (mStep_t3_sing_out ha hs31 hs32) (fun q => by rw [ha3]))))))
      | true =>
          exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hS3 symB)
            (predEq_trans (mStep_perm_sing1 A hb s3) (fun q => by rw [hb3]))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (predEq_trans (predEq_mStep A hP1u symA) ha_u)))))
      | true =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hP1u symB)
            (predEq_trans (mStep_perm_pair2 A hb s1 u) (fun q => by rw [hb1, hbu])))))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hP32 symA)
            (predEq_trans (predEq_mStep A (predEq_mPair_comm s3 s2) symA)
              (predEq_trans (mStep_t3_pair_one ha (Or.inr rfl) hs31 hs32) (fun q => by rw [ha3])))))))
      | true =>
          exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hP32 symB)
            (predEq_trans (mStep_perm_pair2 A hb s3 s2) (fun q => by rw [hb3, hb2]))))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hP13 symA)
            (predEq_trans (mStep_t3_pair_one ha (Or.inl rfl) hs31 hs32) (fun q => by rw [ha3]))))))
      | true =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (predEq_trans (predEq_mStep A hP13 symB)
            (predEq_trans (mStep_perm_pair2 A hb s1 s3) (fun q => by rw [hb1, hb3]; exact MPair_symm s3 s1 q)))))))
  . intro P hP
    rcases hP with hE | hS1 | hS3 | hP1u | hP32 | hP13
    . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A s1)
    . exact hasCardLe2_of_predEq A hS1 (hasCardLe2_mSing A s1)
    . exact hasCardLe2_of_predEq A hS3 (hasCardLe2_mSing A s3)
    . exact hasCardLe2_of_predEq A hP1u (hasCardLe2_mPair A s1 u)
    . exact hasCardLe2_of_predEq A hP32 (hasCardLe2_mPair A s3 s2)
    . exact hasCardLe2_of_predEq A hP13 (hasCardLe2_mPair A s1 s3)

private theorem prop10_neg_3 (A : BinSemiAut) {s1 s2 s3 : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsPerm (fun q => A.step q symB))
    (hs31 : Not (s3 = s1)) (hs32 : Not (s3 = s2))
    (hb_cyc : (A.step s1 symB = s2 /\ A.step s2 symB = s3 /\ A.step s3 symB = s1) \/
      (A.step s1 symB = s3 /\ A.step s3 symB = s2 /\ A.step s2 symB = s1))
    (ha23 : SetPairEq (A.step s2 symA) (A.step s3 symA) s2 s3) :
    Not (IsKCompressible A 3) := by
  let Inv : (A.Q -> Prop) -> Prop := fun P =>
    PredEq P MEmpty \/ PredEq P (MSing s1) \/ PredEq P (MSing s2) \/ PredEq P (MSing s3) \/
      PredEq P (MPair s1 s2) \/ PredEq P (MPair s1 s3) \/ PredEq P (MPair s2 s3)
  have ha_step_23 : forall q : A.Q, q = s2 \/ q = s3 ->
      PredEq (MPair s1 q) (MPair s1 s2) \/ PredEq (MPair s1 q) (MPair s1 s3) := by
    intro q hq
    rcases hq with rfl | rfl
    . exact Or.inl (predEq_refl _)
    . exact Or.inr (predEq_refl _)
  have ha2_in : A.step s2 symA = s2 \/ A.step s2 symA = s3 := by
    rcases ha23 with h | h
    . exact Or.inl h.1
    . exact Or.inr h.1
  have ha3_in : A.step s3 symA = s2 \/ A.step s3 symA = s3 := by
    rcases ha23 with h | h
    . exact Or.inr h.2
    . exact Or.inl h.2
  have hb_sing : forall u : A.Q, (u = s1 \/ u = s2 \/ u = s3) ->
      (A.step u symB = s1 \/ A.step u symB = s2 \/ A.step u symB = s3) := by
    intro u hu
    rcases hb_cyc with h | h <;> rcases hu with rfl | rfl | rfl
    . exact Or.inr (Or.inl h.1)
    . exact Or.inr (Or.inr h.2.1)
    . exact Or.inl h.2.2
    . exact Or.inr (Or.inr h.1)
    . exact Or.inl h.2.2
    . exact Or.inr (Or.inl h.2.1)
  have hb_pair : forall u v : A.Q, Not (u = v) ->
      (u = s1 \/ u = s2 \/ u = s3) -> (v = s1 \/ v = s2 \/ v = s3) ->
      Inv (MPair (A.step u symB) (A.step v symB)) := by
    intro u v huv hu hv
    have hne : Not (A.step u symB = A.step v symB) := perm_ne hb huv
    rcases hb_sing u hu with hu' | hu' | hu' <;> rcases hb_sing v hv with hv' | hv' | hv'
    all_goals first
      | exact False.elim (hne (hu'.trans hv'.symm))
      | (rw [hu', hv']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _))))))
      | (rw [hu', hv']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_mPair_comm _ _))))))
      | (rw [hu', hv']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _)))))))
      | (rw [hu', hv']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_mPair_comm _ _)))))))
      | (rw [hu', hv']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (predEq_refl _)))))))
      | (rw [hu', hv']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (predEq_mPair_comm _ _)))))))
  have inv_mono : forall P Q : A.Q -> Prop, PredEq P Q -> Inv Q -> Inv P := by
    intro P Q hpq hq
    rcases hq with h | h | h | h | h | h | h
    . exact Or.inl (predEq_trans hpq h)
    . exact Or.inr (Or.inl (predEq_trans hpq h))
    . exact Or.inr (Or.inr (Or.inl (predEq_trans hpq h)))
    . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans hpq h))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans hpq h)))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans hpq h))))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (predEq_trans hpq h))))))
  refine not_3compressible_of_missing_invariant A Inv (Or.inl (predEq_refl _)) ?_ ?_
  . intro P c hP
    rcases hP with hE | hS1 | hS2 | hS3 | hP12 | hP13 | hP23
    . cases c with
      | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hE symA) (mStep_t3_empty ha)))
      | true => exact Or.inl (predEq_trans (predEq_mStep A hE symB) (mStep_perm_empty hb))
    . cases c with
      | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hS1 symA) (mStep_t3_sing_in ha (Or.inl rfl))))
      | true =>
          rcases hb_sing s1 (Or.inl rfl) with hb' | hb' | hb' <;>
            refine inv_mono _ _ (predEq_trans (predEq_mStep A hS1 symB)
              (predEq_trans (mStep_perm_sing1 A hb s1) (fun q => by rw [hb']))) ?_
          . exact Or.inr (Or.inl (predEq_refl _))
          . exact Or.inr (Or.inr (Or.inl (predEq_refl _)))
          . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _))))
    . cases c with
      | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hS2 symA) (mStep_t3_sing_in ha (Or.inr rfl))))
      | true =>
          rcases hb_sing s2 (Or.inr (Or.inl rfl)) with hb' | hb' | hb' <;>
            refine inv_mono _ _ (predEq_trans (predEq_mStep A hS2 symB)
              (predEq_trans (mStep_perm_sing1 A hb s2) (fun q => by rw [hb']))) ?_
          . exact Or.inr (Or.inl (predEq_refl _))
          . exact Or.inr (Or.inr (Or.inl (predEq_refl _)))
          . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _))))
    . cases c with
      | false =>
          rcases ha3_in with ha' | ha'
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hS3 symA)
              (predEq_trans (mStep_t3_sing_out ha hs31 hs32) (fun q => by rw [ha'])))))))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hS3 symA)
              (predEq_trans (mStep_t3_sing_out ha hs31 hs32) (fun q => by rw [ha']))))))))
      | true =>
          rcases hb_sing s3 (Or.inr (Or.inr rfl)) with hb' | hb' | hb' <;>
            refine inv_mono _ _ (predEq_trans (predEq_mStep A hS3 symB)
              (predEq_trans (mStep_perm_sing1 A hb s3) (fun q => by rw [hb']))) ?_
          . exact Or.inr (Or.inl (predEq_refl _))
          . exact Or.inr (Or.inr (Or.inl (predEq_refl _)))
          . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _))))
    . cases c with
      | false =>
          rcases ha2_in with ha' | ha'
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hP12 symA)
              (predEq_trans (mStep_t3_pair_xy ha)
                (fun q => by rw [show A.step s1 symA = A.step s2 symA from ha.2.1, ha'])))))))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hP12 symA)
              (predEq_trans (mStep_t3_pair_xy ha)
                (fun q => by rw [show A.step s1 symA = A.step s2 symA from ha.2.1, ha']))))))))
      | true =>
          exact inv_mono _ _ (predEq_trans (predEq_mStep A hP12 symB) (mStep_perm_pair2 A hb s1 s2))
            (hb_pair s1 s2 ha.1 (Or.inl rfl) (Or.inr (Or.inl rfl)))
    . cases c with
      | false =>
          rcases ha3_in with ha' | ha'
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hP13 symA)
              (predEq_trans (mStep_t3_pair_one ha (Or.inl rfl) hs31 hs32) (fun q => by rw [ha'])))))))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hP13 symA)
              (predEq_trans (mStep_t3_pair_one ha (Or.inl rfl) hs31 hs32) (fun q => by rw [ha']))))))))
      | true =>
          exact inv_mono _ _ (predEq_trans (predEq_mStep A hP13 symB) (mStep_perm_pair2 A hb s1 s3))
            (hb_pair s1 s3 (fun e => hs31 e.symm) (Or.inl rfl) (Or.inr (Or.inr rfl)))
    . cases c with
      | false =>
          rcases ha3_in with ha' | ha'
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hP23 symA)
              (predEq_trans (mStep_t3_pair_one ha (Or.inr rfl) hs31 hs32) (fun q => by rw [ha'])))))))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hP23 symA)
              (predEq_trans (mStep_t3_pair_one ha (Or.inr rfl) hs31 hs32) (fun q => by rw [ha']))))))))
      | true =>
          exact inv_mono _ _ (predEq_trans (predEq_mStep A hP23 symB) (mStep_perm_pair2 A hb s2 s3))
            (hb_pair s2 s3 (fun e => hs32 e.symm) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
  . intro P hP
    rcases hP with hE | hS1 | hS2 | hS3 | hP12 | hP13 | hP23
    . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A s1)
    . exact hasCardLe2_of_predEq A hS1 (hasCardLe2_mSing A s1)
    . exact hasCardLe2_of_predEq A hS2 (hasCardLe2_mSing A s2)
    . exact hasCardLe2_of_predEq A hS3 (hasCardLe2_mSing A s3)
    . exact hasCardLe2_of_predEq A hP12 (hasCardLe2_mPair A s1 s2)
    . exact hasCardLe2_of_predEq A hP13 (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A hP23 (hasCardLe2_mPair A s2 s3)

private theorem prop10_neg_4 (A : BinSemiAut) {s1 s2 s3 s4 : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsPerm (fun q => A.step q symB))
    (hs31 : Not (s3 = s1)) (hs32 : Not (s3 = s2)) (hs41 : Not (s4 = s1)) (hs42 : Not (s4 = s2))
    (hb1 : A.step s1 symB = s3) (hb3 : A.step s3 symB = s2)
    (hb2 : A.step s2 symB = s4) (hb4 : A.step s4 symB = s1)
    (ha34 : SetPairEq (A.step s3 symA) (A.step s4 symA) s3 s4) :
    Not (IsKCompressible A 3) := by
  let Inv : (A.Q -> Prop) -> Prop := fun P =>
    PredEq P MEmpty \/ PredEq P (MSing s1) \/ PredEq P (MSing s2) \/ PredEq P (MSing s3) \/
      PredEq P (MSing s4) \/ PredEq P (MPair s1 s3) \/ PredEq P (MPair s1 s4) \/
      PredEq P (MPair s2 s3) \/ PredEq P (MPair s2 s4)
  have ha3_in : A.step s3 symA = s3 \/ A.step s3 symA = s4 := by
    rcases ha34 with h | h
    . exact Or.inl h.1
    . exact Or.inr h.1
  have ha4_in : A.step s4 symA = s3 \/ A.step s4 symA = s4 := by
    rcases ha34 with h | h
    . exact Or.inr h.2
    . exact Or.inl h.2
  refine not_3compressible_of_missing_invariant A Inv (Or.inl (predEq_refl _)) ?_ ?_
  . intro P c hP
    rcases hP with hE | h1 | h2 | h3 | h4 | h13 | h14 | h23 | h24
    . cases c with
      | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A hE symA) (mStep_t3_empty ha)))
      | true => exact Or.inl (predEq_trans (predEq_mStep A hE symB) (mStep_perm_empty hb))
    . cases c with
      | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h1 symA) (mStep_t3_sing_in ha (Or.inl rfl))))
      | true =>
          exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h1 symB)
            (predEq_trans (mStep_perm_sing1 A hb s1) (fun q => by rw [hb1]))))))
    . cases c with
      | false => exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h2 symA) (mStep_t3_sing_in ha (Or.inr rfl))))
      | true =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h2 symB)
            (predEq_trans (mStep_perm_sing1 A hb s2) (fun q => by rw [hb2])))))))
    . cases c with
      | false =>
          rcases ha3_in with h | h
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h3 symA)
              (predEq_trans (mStep_t3_sing_out ha hs31 hs32) (fun q => by rw [h]))))))))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h3 symA)
              (predEq_trans (mStep_t3_sing_out ha hs31 hs32) (fun q => by rw [h])))))))))
      | true =>
          exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h3 symB)
            (predEq_trans (mStep_perm_sing1 A hb s3) (fun q => by rw [hb3])))))
    . cases c with
      | false =>
          rcases ha4_in with h | h
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h4 symA)
              (predEq_trans (mStep_t3_sing_out ha hs41 hs42) (fun q => by rw [h]))))))))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h4 symA)
              (predEq_trans (mStep_t3_sing_out ha hs41 hs42) (fun q => by rw [h])))))))))
      | true =>
          exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h4 symB)
            (predEq_trans (mStep_perm_sing1 A hb s4) (fun q => by rw [hb4]))))
    . cases c with
      | false =>
          rcases ha3_in with h | h
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h13 symA)
              (predEq_trans (mStep_t3_pair_one ha (Or.inl rfl) hs31 hs32) (fun q => by rw [h]))))))))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h13 symA)
              (predEq_trans (mStep_t3_pair_one ha (Or.inl rfl) hs31 hs32) (fun q => by rw [h])))))))))
      | true =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h13 symB)
            (predEq_trans (mStep_perm_pair2 A hb s1 s3) (fun q => by rw [hb1, hb3]; exact MPair_symm s3 s2 q))))))))))
    . cases c with
      | false =>
          rcases ha4_in with h | h
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h14 symA)
              (predEq_trans (mStep_t3_pair_one ha (Or.inl rfl) hs41 hs42) (fun q => by rw [h]))))))))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h14 symA)
              (predEq_trans (mStep_t3_pair_one ha (Or.inl rfl) hs41 hs42) (fun q => by rw [h])))))))))
      | true =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h14 symB)
            (predEq_trans (mStep_perm_pair2 A hb s1 s4) (fun q => by rw [hb1, hb4]; exact MPair_symm s3 s1 q))))))))
    . cases c with
      | false =>
          rcases ha3_in with h | h
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h23 symA)
              (predEq_trans (mStep_t3_pair_one ha (Or.inr rfl) hs31 hs32) (fun q => by rw [h]))))))))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h23 symA)
              (predEq_trans (mStep_t3_pair_one ha (Or.inr rfl) hs31 hs32) (fun q => by rw [h])))))))))
      | true =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (predEq_trans (predEq_mStep A h23 symB)
            (predEq_trans (mStep_perm_pair2 A hb s2 s3) (fun q => by rw [hb2, hb3]; exact MPair_symm s4 s2 q))))))))))
    . cases c with
      | false =>
          rcases ha4_in with h | h
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h24 symA)
              (predEq_trans (mStep_t3_pair_one ha (Or.inr rfl) hs41 hs42) (fun q => by rw [h]))))))))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h24 symA)
              (predEq_trans (mStep_t3_pair_one ha (Or.inr rfl) hs41 hs42) (fun q => by rw [h])))))))))
      | true =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h24 symB)
            (predEq_trans (mStep_perm_pair2 A hb s2 s4) (fun q => by rw [hb2, hb4]; exact MPair_symm s4 s1 q)))))))))
  . intro P hP
    rcases hP with hE | h1 | h2 | h3 | h4 | h13 | h14 | h23 | h24
    . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A s1)
    . exact hasCardLe2_of_predEq A h1 (hasCardLe2_mSing A s1)
    . exact hasCardLe2_of_predEq A h2 (hasCardLe2_mSing A s2)
    . exact hasCardLe2_of_predEq A h3 (hasCardLe2_mSing A s3)
    . exact hasCardLe2_of_predEq A h4 (hasCardLe2_mSing A s4)
    . exact hasCardLe2_of_predEq A h13 (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A h14 (hasCardLe2_mPair A s1 s4)
    . exact hasCardLe2_of_predEq A h23 (hasCardLe2_mPair A s2 s3)
    . exact hasCardLe2_of_predEq A h24 (hasCardLe2_mPair A s2 s4)

/-- Any `(3, p)`-automaton has deficiency `< 3` on all words of length `<= 3`. -/
theorem type3_perm_proper (A : BinSemiAut) {s1 s2 : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsPerm (fun q => A.step q symB)) :
    forall w : BinWord, w.length <= 3 -> A.deficiency w < 3 := by
  intro w hlen
  have hinv : forall ws : BinWord, ws.length <= 3 ->
      PredEq (mRun A MEmpty ws) MEmpty \/
      (Exists fun u : A.Q => PredEq (mRun A MEmpty ws) (MSing u)) \/
      (ws.length = 3 /\ Exists fun u : A.Q => Exists fun v : A.Q =>
        PredEq (mRun A MEmpty ws) (MPair u v)) := by
    intro ws hw
    cases ws with
    | nil => exact Or.inl (predEq_refl _)
    | cons c1 ws1 =>
        cases ws1 with
        | nil =>
            cases c1 with
            | false => exact Or.inr (Or.inl (Exists.intro s1 (mStep_t3_empty ha)))
            | true => exact Or.inl (mStep_perm_empty hb)
        | cons c2 ws2 =>
            cases ws2 with
            | nil =>
                cases c1 with
                | false =>
                    cases c2 with
                    | false =>
                        exact Or.inr (Or.inl (Exists.intro s1 (mRun_snoc_step A [symA] symA
                          (mStep_t3_empty ha) (mStep_t3_sing_in ha (Or.inl rfl)))))
                    | true =>
                        exact Or.inr (Or.inl (Exists.intro (A.step s1 symB) (mRun_snoc_step A [symA] symB
                          (mStep_t3_empty ha) (mStep_perm_sing1 A hb s1))))
                | true =>
                    cases c2 with
                    | false =>
                        exact Or.inr (Or.inl (Exists.intro s1 (mRun_snoc_step A [symB] symA
                          (mStep_perm_empty hb) (mStep_t3_empty ha))))
                    | true =>
                        exact Or.inl (mRun_snoc_step A [symB] symB (mStep_perm_empty hb) (mStep_perm_empty hb))
            | cons c3 ws3 =>
                cases ws3 with
                | nil =>
                    cases c1 with
                    | false =>
                        cases c2 with
                        | false =>
                            have h2 : PredEq (mRun A MEmpty [symA, symA]) (MSing s1) :=
                              mRun_snoc_step A [symA] symA (mStep_t3_empty ha) (mStep_t3_sing_in ha (Or.inl rfl))
                            cases c3 with
                            | false =>
                                exact Or.inr (Or.inl (Exists.intro s1 (mRun_snoc_step A [symA, symA] symA h2
                                  (mStep_t3_sing_in ha (Or.inl rfl)))))
                            | true =>
                                exact Or.inr (Or.inl (Exists.intro (A.step s1 symB)
                                  (mRun_snoc_step A [symA, symA] symB h2 (mStep_perm_sing1 A hb s1))))
                        | true =>
                            have h2 : PredEq (mRun A MEmpty [symA, symB]) (MSing (A.step s1 symB)) :=
                              mRun_snoc_step A [symA] symB (mStep_t3_empty ha) (mStep_perm_sing1 A hb s1)
                            cases c3 with
                            | false =>
                                by_cases hb12 : A.step s1 symB = s1 \/ A.step s1 symB = s2
                                . exact Or.inr (Or.inl (Exists.intro s1 (mRun_snoc_step A [symA, symB] symA h2
                                    (mStep_t3_sing_in ha hb12))))
                                . exact Or.inr (Or.inr (And.intro rfl (Exists.intro s1
                                    (Exists.intro (A.step (A.step s1 symB) symA)
                                      (mRun_snoc_step A [symA, symB] symA h2
                                        (mStep_t3_sing_out ha
                                          (fun h => hb12 (Or.inl h)) (fun h => hb12 (Or.inr h))))))))
                            | true =>
                                exact Or.inr (Or.inl (Exists.intro (A.step (A.step s1 symB) symB)
                                  (mRun_snoc_step A [symA, symB] symB h2 (mStep_perm_sing1 A hb _))))
                    | true =>
                        cases c2 with
                        | false =>
                            have h2 : PredEq (mRun A MEmpty [symB, symA]) (MSing s1) :=
                              mRun_snoc_step A [symB] symA (mStep_perm_empty hb) (mStep_t3_empty ha)
                            cases c3 with
                            | false =>
                                exact Or.inr (Or.inl (Exists.intro s1 (mRun_snoc_step A [symB, symA] symA h2
                                  (mStep_t3_sing_in ha (Or.inl rfl)))))
                            | true =>
                                exact Or.inr (Or.inl (Exists.intro (A.step s1 symB)
                                  (mRun_snoc_step A [symB, symA] symB h2 (mStep_perm_sing1 A hb s1))))
                        | true =>
                            have h2 : PredEq (mRun A MEmpty [symB, symB]) MEmpty :=
                              mRun_snoc_step A [symB] symB (mStep_perm_empty hb) (mStep_perm_empty hb)
                            cases c3 with
                            | false =>
                                exact Or.inr (Or.inl (Exists.intro s1 (mRun_snoc_step A [symB, symB] symA h2
                                  (mStep_t3_empty ha))))
                            | true =>
                                exact Or.inl (mRun_snoc_step A [symB, symB] symB h2 (mStep_perm_empty hb))
                | cons _ _ => simp at hw
  have hcard : HasCardLe2 A (mRun A MEmpty w) := by
    rcases hinv w hlen with hE | hS | hP
    . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A s1)
    . cases hS with
      | intro u hu => exact hasCardLe2_of_predEq A hu (hasCardLe2_mSing A u)
    . cases hP with
      | intro _ hp =>
        cases hp with
        | intro u hp2 =>
          cases hp2 with
          | intro v huv => exact hasCardLe2_of_predEq A huv (hasCardLe2_mPair A u v)
  have hle2 := deficiency_le_2_of_hasCardLe2 A w hcard
  omega

/-- Positive witness of Proposition 10: under `Prop10Cond`, one of the 9 words 3-compresses `A`. -/
theorem prop10_words (A : BinSemiAut) {s1 s2 : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsPerm (fun q => A.step q symB))
    (hc : Prop10Cond A s1 s2) :
    3 <= A.deficiency [symA, symB, symA, symB, symA] \/
    3 <= A.deficiency [symA, symB, symA, symA, symB, symA] \/
    3 <= A.deficiency [symA, symB, symB, symA, symB, symB, symA] \/
    3 <= A.deficiency [symA, symB, symB, symA, symA, symB, symB, symA] \/
    3 <= A.deficiency [symA, symB, symB, symA, symB, symA, symB, symB, symA] \/
    3 <= A.deficiency [symA, symB, symA, symB, symB, symA, symB, symA] \/
    3 <= A.deficiency [symA, symB, symB, symB, symA, symB, symA] \/
    3 <= A.deficiency [symA, symB, symA, symB, symB, symB, symA] \/
    3 <= A.deficiency [symA, symB, symB, symB, symA, symB, symB, symB, symA] := by
  let s3 := A.step s1 symB
  have hs31 : Not (s3 = s1) := hc.1
  have hm_a : PredEq (mRun A MEmpty [symA]) (MSing s1) := mStep_t3_empty ha
  have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MSing s3) :=
    mRun_snoc_step A [symA] symB hm_a (mStep_perm_sing1 A hb s1)
  have hpref5 : 3 <= A.deficiency [symA, symB, symA, symB, symB, symA] ->
      3 <= A.deficiency [symA, symB, symA, symB, symB, symA, symB, symA] :=
    fun h => Nat.le_trans h (A.deficiency_le_append_left [symA, symB, symA, symB, symB, symA] [symB, symA])
  have hsuff5 : 3 <= A.deficiency [symA, symB, symB, symA, symB, symA] ->
      3 <= A.deficiency [symA, symB, symA, symB, symB, symA, symB, symA] :=
    fun h => Nat.le_trans h (A.deficiency_le_append_right [symA, symB] [symA, symB, symB, symA, symB, symA])
  have hs3_eq : A.step s1 symB = s3 := rfl
  by_cases hs32 : s3 = s2
  . -- Branch 1: `b s1 = s2` (`s3 = s2`)
    let q3 := A.step s2 symB
    have hb12 : A.step s1 symB = s2 := hs32
    have hq31 : Not (q3 = s1) := fun h => hc.2.1 (Or.inr (And.intro hs32 h))
    have hq32 : Not (q3 = s2) := fun h => ha.1 (hb.1 s1 s2 (hs32.trans h.symm))
    have hm_abb : PredEq (mRun A MEmpty [symA, symB, symB]) (MSing q3) :=
      mRun_snoc_step A [symA, symB] symB hm_ab
        (predEq_trans (mStep_perm_sing1 A hb s3) (fun q => by rw [hs32]))
    let u0 := A.step q3 symA
    have hu01 : Not (u0 = s1) := t3_ne_miss ha q3
    have hm_abba : PredEq (mRun A MEmpty [symA, symB, symB, symA]) (MPair s1 u0) :=
      mRun_snoc_step A [symA, symB, symB] symA hm_abb (mStep_t3_sing_out ha hq31 hq32)
    have h_bba : forall (w : BinWord) {x : A.Q},
        PredEq (mRun A MEmpty w) (MPair s1 x) ->
        Not (x = s1) -> Not (A.step x symB = s1) -> Not (A.step (A.step x symB) symB = s1) ->
        3 <= A.deficiency (w ++ [symB, symB, symA]) := by
      intro w x hw hx1 hbx1 hbbx1
      have hwb : PredEq (mRun A MEmpty (w ++ [symB])) (MPair s2 (A.step x symB)) :=
        mRun_snoc_step A w symB hw (predEq_trans (mStep_perm_pair2 A hb s1 x) (fun q => by rw [hb12]))
      have hwbb : PredEq (mRun A MEmpty ((w ++ [symB]) ++ [symB]))
          (MPair q3 (A.step (A.step x symB) symB)) :=
        mRun_snoc_step A (w ++ [symB]) symB hwb (mStep_perm_pair2 A hb s2 (A.step x symB))
      have hne : Not (q3 = A.step (A.step x symB) symB) :=
        fun e => hx1 (hb.1 x s1 ((hb.1 (A.step x symB) s2 e.symm).trans hb12.symm))
      have hbbx2 : Not (A.step (A.step x symB) symB = s2) :=
        fun e => hbx1 (hb.1 (A.step x symB) s1 (e.trans hb12.symm))
      have hfin := t3_pair_out_finish A ha ((w ++ [symB]) ++ [symB]) hwbb hne hq31 hq32 hbbx1 hbbx2
      rw [List.append_assoc, List.append_assoc] at hfin
      exact hfin
    by_cases hbq3 : A.step q3 symB = s1
    . -- Case 1.1: `b q3 = s1` (3-cycle `s1 -> s2 -> q3 -> s1`)
      by_cases hu02 : u0 = s2
      . let u1 := A.step s2 symA
        have hu11 : Not (u1 = s1) := t3_ne_miss ha s2
        have hu12 : Not (u1 = s2) := fun e =>
          t3_inj_ne ha (fun h => hq32 h.symm) hq31 hq32 (e.trans hu02.symm)
        have hu13 : Not (u1 = q3) := fun e =>
          hc.2.2.2.1 q3 hq31 hq32 (Or.inl (And.intro hb12 (And.intro rfl hbq3))) (Or.inr (And.intro e hu02))
        have hwa : PredEq (mRun A MEmpty [symA, symB, symB, symA, symA]) (MPair s1 u1) :=
          mRun_snoc_step A [symA, symB, symB, symA] symA hm_abba
            (predEq_trans (predEq_mStep A (fun q => by rw [hu02]) symA)
              (predEq_trans (mStep_t3_pair_xy ha)
                (fun q => by rw [show A.step s1 symA = A.step s2 symA from ha.2.1])))
        have hbx1 : Not (A.step u1 symB = s1) := fun e => hu13 (hb.1 u1 q3 (e.trans hbq3.symm))
        have hbbx1 : Not (A.step (A.step u1 symB) symB = s1) :=
          fun e => hu12 (hb.1 u1 s2 (hb.1 (A.step u1 symB) q3 (e.trans hbq3.symm)))
        exact Or.inr (Or.inr (Or.inr (Or.inl (h_bba [symA, symB, symB, symA, symA] hwa hu11 hbx1 hbbx1))))
      . by_cases hu03 : u0 = q3
        . let u2 := A.step s2 symA
          have hu21 : Not (u2 = s1) := t3_ne_miss ha s2
          have hu23 : Not (u2 = q3) := fun e =>
            t3_inj_ne ha (fun h => hq32 h.symm) hq31 hq32 (e.trans hu03.symm)
          have hu22 : Not (u2 = s2) := fun e =>
            hc.2.2.2.1 q3 hq31 hq32 (Or.inl (And.intro hb12 (And.intro rfl hbq3))) (Or.inl (And.intro e hu03))
          have hwb : PredEq (mRun A MEmpty [symA, symB, symB, symA, symB]) (MPair s2 s1) :=
            mRun_snoc_step A [symA, symB, symB, symA] symB hm_abba
              (predEq_trans (mStep_perm_pair2 A hb s1 u0) (fun q => by rw [hb12, hu03, hbq3]))
          have hwba : PredEq (mRun A MEmpty [symA, symB, symB, symA, symB, symA]) (MPair s1 u2) :=
            mRun_snoc_step A [symA, symB, symB, symA, symB] symA hwb
              (predEq_trans (predEq_mStep A (predEq_mPair_comm s2 s1) symA)
                (predEq_trans (mStep_t3_pair_xy ha)
                  (fun q => by rw [show A.step s1 symA = A.step s2 symA from ha.2.1])))
          have hbx1 : Not (A.step u2 symB = s1) := fun e => hu23 (hb.1 u2 q3 (e.trans hbq3.symm))
          have hbbx1 : Not (A.step (A.step u2 symB) symB = s1) :=
            fun e => hu22 (hb.1 u2 s2 (hb.1 (A.step u2 symB) q3 (e.trans hbq3.symm)))
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (h_bba [symA, symB, symB, symA, symB, symA] hwba hu21 hbx1 hbbx1)))))
        . have hbx1 : Not (A.step u0 symB = s1) := fun e => hu03 (hb.1 u0 q3 (e.trans hbq3.symm))
          have hbbx1 : Not (A.step (A.step u0 symB) symB = s1) :=
            fun e => hu02 (hb.1 u0 s2 (hb.1 (A.step u0 symB) q3 (e.trans hbq3.symm)))
          exact Or.inr (Or.inr (Or.inl (h_bba [symA, symB, symB, symA] hm_abba hu01 hbx1 hbbx1)))
    . -- Case 1.2: `b q3 != s1`
      let q4 := A.step q3 symB
      have hq41 : Not (q4 = s1) := hbq3
      have hq42 : Not (q4 = s2) := fun e => hq31 (hb.1 q3 s1 (e.trans hb12.symm))
      have hq43 : Not (q4 = q3) := fun e => hq32 (hb.1 q3 s2 e)
      by_cases hbq4 : A.step q4 symB = s1
      . -- Subcase 1.2a: `b q4 = s1` (4-cycle `s1 -> s2 -> q3 -> q4 -> s1`)
        let u4 := A.step q4 symA
        have hu41 : Not (u4 = s1) := t3_ne_miss ha q4
        have h_abbba_win : Not (u4 = s2) -> Not (u4 = q3) ->
            3 <= A.deficiency [symA, symB, symB, symB, symA, symB, symB, symB, symA] := by
          intro hu42 hu43
          have hm_abbb : PredEq (mRun A MEmpty [symA, symB, symB, symB]) (MSing q4) :=
            mRun_snoc_step A [symA, symB, symB] symB hm_abb (mStep_perm_sing1 A hb q3)
          have hm_abbba : PredEq (mRun A MEmpty [symA, symB, symB, symB, symA]) (MPair s1 u4) :=
            mRun_snoc_step A [symA, symB, symB, symB] symA hm_abbb (mStep_t3_sing_out ha hq41 hq42)
          have hw1 : PredEq (mRun A MEmpty [symA, symB, symB, symB, symA, symB]) (MPair s2 (A.step u4 symB)) :=
            mRun_snoc_step A [symA, symB, symB, symB, symA] symB hm_abbba
              (predEq_trans (mStep_perm_pair2 A hb s1 u4) (fun q => by rw [hb12]))
          have hw2 : PredEq (mRun A MEmpty [symA, symB, symB, symB, symA, symB, symB])
              (MPair q3 (A.step (A.step u4 symB) symB)) :=
            mRun_snoc_step A [symA, symB, symB, symB, symA, symB] symB hw1
              (mStep_perm_pair2 A hb s2 (A.step u4 symB))
          have hw3 : PredEq (mRun A MEmpty [symA, symB, symB, symB, symA, symB, symB, symB])
              (MPair q4 (A.step (A.step (A.step u4 symB) symB) symB)) :=
            mRun_snoc_step A [symA, symB, symB, symB, symA, symB, symB] symB hw2
              (mStep_perm_pair2 A hb q3 (A.step (A.step u4 symB) symB))
          have hne : Not (q4 = A.step (A.step (A.step u4 symB) symB) symB) := by
            intro e
            exact hu41 (hb.1 u4 s1
              ((hb.1 (A.step u4 symB) s2 (hb.1 (A.step (A.step u4 symB) symB) q3 e.symm)).trans hb12.symm))
          have hbbb1 : Not (A.step (A.step (A.step u4 symB) symB) symB = s1) :=
            fun e => hu42 (hb.1 u4 s2 (hb.1 (A.step u4 symB) q3 (hb.1 (A.step (A.step u4 symB) symB) q4
              (e.trans hbq4.symm))))
          have hbbb2 : Not (A.step (A.step (A.step u4 symB) symB) symB = s2) :=
            fun e => hu43 (hb.1 u4 q3 (hb.1 (A.step u4 symB) q4
              ((hb.1 (A.step (A.step u4 symB) symB) s1 (e.trans hb12.symm)).trans hbq4.symm)))
          exact t3_pair_out_finish A ha _ hw3 hne hq41 hq42 hbbb1 hbbb2
        by_cases hu03 : u0 = q3
        . have hu43 : Not (u4 = q3) := fun e => t3_inj_ne ha hq43 hq31 hq32 (e.trans hu03.symm)
          by_cases hu42 : u4 = s2
          . have hwb : PredEq (mRun A MEmpty [symA, symB, symB, symA, symB]) (MPair s2 q4) :=
              mRun_snoc_step A [symA, symB, symB, symA] symB hm_abba
                (predEq_trans (mStep_perm_pair2 A hb s1 u0) (fun q => by rw [hb12, hu03]))
            have hwba : PredEq (mRun A MEmpty [symA, symB, symB, symA, symB, symA]) (MPair s1 u4) :=
              mRun_snoc_step A [symA, symB, symB, symA, symB] symA hwb
                (mStep_t3_pair_one ha (Or.inr rfl) hq41 hq42)
            have hbx1 : Not (A.step u4 symB = s1) := by
              rw [hu42]
              exact hq31
            have hbbx1 : Not (A.step (A.step u4 symB) symB = s1) := by
              rw [hu42]
              exact hq41
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (h_bba [symA, symB, symB, symA, symB, symA] hwba hu41 hbx1 hbbx1)))))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h_abbba_win hu42 hu43))))))))
        . by_cases hu04 : u0 = q4
          . by_cases hu42 : u4 = s2
            . have hwa : PredEq (mRun A MEmpty [symA, symB, symB, symA, symA]) (MPair s1 u4) :=
                mRun_snoc_step A [symA, symB, symB, symA] symA hm_abba
                  (predEq_trans (predEq_mStep A (fun q => by rw [hu04]) symA)
                    (mStep_t3_pair_one ha (Or.inl rfl) hq41 hq42))
              have hbx1 : Not (A.step u4 symB = s1) := by
                rw [hu42]
                exact hq31
              have hbbx1 : Not (A.step (A.step u4 symB) symB = s1) := by
                rw [hu42]
                exact hq41
              exact Or.inr (Or.inr (Or.inr (Or.inl (h_bba [symA, symB, symB, symA, symA] hwa hu41 hbx1 hbbx1))))
            . by_cases hu43 : u4 = q3
              . let u2 := A.step s2 symA
                have hu21 : Not (u2 = s1) := t3_ne_miss ha s2
                have hu23 : Not (u2 = q3) := fun e =>
                  t3_inj_ne ha (fun h => hq42 h.symm) hq41 hq42 (e.trans hu43.symm)
                have hu24 : Not (u2 = q4) := fun e =>
                  t3_inj_ne ha (fun h => hq32 h.symm) hq31 hq32 (e.trans hu04.symm)
                have hwb : PredEq (mRun A MEmpty [symA, symB, symB, symA, symB]) (MPair s2 s1) :=
                  mRun_snoc_step A [symA, symB, symB, symA] symB hm_abba
                    (predEq_trans (mStep_perm_pair2 A hb s1 u0) (fun q => by rw [hb12, hu04, hbq4]))
                have hwba : PredEq (mRun A MEmpty [symA, symB, symB, symA, symB, symA]) (MPair s1 u2) :=
                  mRun_snoc_step A [symA, symB, symB, symA, symB] symA hwb
                    (predEq_trans (predEq_mStep A (predEq_mPair_comm s2 s1) symA)
                      (predEq_trans (mStep_t3_pair_xy ha)
                        (fun q => by rw [show A.step s1 symA = A.step s2 symA from ha.2.1])))
                have hbx1 : Not (A.step u2 symB = s1) := fun e => hu24 (hb.1 u2 q4 (e.trans hbq4.symm))
                have hbbx1 : Not (A.step (A.step u2 symB) symB = s1) :=
                  fun e => hu23 (hb.1 u2 q3 (hb.1 (A.step u2 symB) q4 (e.trans hbq4.symm)))
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  (h_bba [symA, symB, symB, symA, symB, symA] hwba hu21 hbx1 hbbx1)))))
              . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h_abbba_win hu42 hu43))))))))
          . have hbx1 : Not (A.step u0 symB = s1) := fun e => hu04 (hb.1 u0 q4 (e.trans hbq4.symm))
            have hbbx1 : Not (A.step (A.step u0 symB) symB = s1) :=
              fun e => hu03 (hb.1 u0 q3 (hb.1 (A.step u0 symB) q4 (e.trans hbq4.symm)))
            exact Or.inr (Or.inr (Or.inl (h_bba [symA, symB, symB, symA] hm_abba hu01 hbx1 hbbx1)))
      . -- Subcase 1.2b: `b q4 != s1`
        let Bad2 : A.Q -> Prop := fun x => A.step x symB = s1 \/ A.step (A.step x symB) symB = s1
        by_cases hbad0 : Bad2 u0
        . have hu02 : Not (u0 = s2) := by
            intro e
            rcases hbad0 with h | h <;> rw [e] at h
            . exact hq31 h
            . exact hq41 h
          have hu03 : Not (u0 = q3) := by
            intro e
            rcases hbad0 with h | h <;> rw [e] at h
            . exact hq41 h
            . exact hbq4 h
          let x1 := A.step u0 symA
          have hx11 : Not (x1 = s1) := t3_ne_miss ha u0
          have hx1_ne_u0 : Not (x1 = u0) := t3_inj_ne ha hu03 hq31 hq32
          have hwa : PredEq (mRun A MEmpty [symA, symB, symB, symA, symA]) (MPair s1 x1) :=
            mRun_snoc_step A [symA, symB, symB, symA] symA hm_abba
              (mStep_t3_pair_one ha (Or.inl rfl) hu01 hu02)
          by_cases hbu0 : A.step u0 symB = s1
          . let x2 := A.step s2 symA
            have hx21 : Not (x2 = s1) := t3_ne_miss ha s2
            have hwb : PredEq (mRun A MEmpty [symA, symB, symB, symA, symB]) (MPair s2 s1) :=
              mRun_snoc_step A [symA, symB, symB, symA] symB hm_abba
                (predEq_trans (mStep_perm_pair2 A hb s1 u0) (fun q => by rw [hb12, hbu0]))
            have hwba : PredEq (mRun A MEmpty [symA, symB, symB, symA, symB, symA]) (MPair s1 x2) :=
              mRun_snoc_step A [symA, symB, symB, symA, symB] symA hwb
                (predEq_trans (predEq_mStep A (predEq_mPair_comm s2 s1) symA)
                  (predEq_trans (mStep_t3_pair_xy ha)
                    (fun q => by rw [show A.step s1 symA = A.step s2 symA from ha.2.1])))
            have hx2_ne_u0 : Not (x2 = u0) := t3_inj_ne ha (fun e => hq32 e.symm) hq31 hq32
            have hx1_ne_x2 : Not (x1 = x2) := fun e => t3_inj_ne ha (fun h => hu02 h.symm) hu01 hu02 e.symm
            by_cases hbbx1 : A.step (A.step x1 symB) symB = s1
            . have hbbx2 : Not (A.step (A.step x2 symB) symB = s1) :=
                fun e => hx1_ne_x2 (hb.1 x1 x2 (hb.1 (A.step x1 symB) (A.step x2 symB) (hbbx1.trans e.symm)))
              have hbx2 : Not (A.step x2 symB = s1) :=
                fun e => hx2_ne_u0 (hb.1 x2 u0 (e.trans hbu0.symm))
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (h_bba [symA, symB, symB, symA, symB, symA] hwba hx21 hbx2 hbbx2)))))
            . have hbx1 : Not (A.step x1 symB = s1) :=
                fun e => hx1_ne_u0 (hb.1 x1 u0 (e.trans hbu0.symm))
              exact Or.inr (Or.inr (Or.inr (Or.inl
                (h_bba [symA, symB, symB, symA, symA] hwa hx11 hbx1 hbbx1))))
          . have hbbu0 : A.step (A.step u0 symB) symB = s1 := hbad0.resolve_left hbu0
            let v := A.step u0 symB
            have hbv : A.step v symB = s1 := hbbu0
            have hv1 : Not (v = s1) := fun e =>
              ha.1 (hbv.symm.trans ((congrArg (fun t => A.step t symB) e).trans hb12))
            have hv2 : Not (v = s2) := fun e => hu01 (hb.1 u0 s1 (e.trans hb12.symm))
            have hv3 : Not (v = q3) := fun e => hu02 (hb.1 u0 s2 e)
            have hvu0 : Not (v = u0) := fun e => hbu0 (by rw [<- e]; exact hbv)
            let x2 := A.step v symA
            have hx21 : Not (x2 = s1) := t3_ne_miss ha v
            have hx2_ne_u0 : Not (x2 = u0) := t3_inj_ne ha hv3 hq31 hq32
            have hx1_ne_x2 : Not (x1 = x2) := fun e => t3_inj_ne ha (fun h => hvu0 h.symm) hv1 hv2 e
            have hwb : PredEq (mRun A MEmpty [symA, symB, symB, symA, symB]) (MPair s2 v) :=
              mRun_snoc_step A [symA, symB, symB, symA] symB hm_abba
                (predEq_trans (mStep_perm_pair2 A hb s1 u0) (fun q => by rw [hb12]))
            have hwba : PredEq (mRun A MEmpty [symA, symB, symB, symA, symB, symA]) (MPair s1 x2) :=
              mRun_snoc_step A [symA, symB, symB, symA, symB] symA hwb
                (mStep_t3_pair_one ha (Or.inr rfl) hv1 hv2)
            by_cases hbx1 : A.step x1 symB = s1
            . have hbx2 : Not (A.step x2 symB = s1) := fun e => hx1_ne_x2 (hb.1 x1 x2 (hbx1.trans e.symm))
              have hbbx2 : Not (A.step (A.step x2 symB) symB = s1) :=
                fun e => hx2_ne_u0 (hb.1 x2 u0 (hb.1 (A.step x2 symB) (A.step u0 symB) (e.trans hbbu0.symm)))
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (h_bba [symA, symB, symB, symA, symB, symA] hwba hx21 hbx2 hbbx2)))))
            . have hbbx1 : Not (A.step (A.step x1 symB) symB = s1) :=
                fun e => hx1_ne_u0 (hb.1 x1 u0 (hb.1 (A.step x1 symB) (A.step u0 symB) (e.trans hbbu0.symm)))
              exact Or.inr (Or.inr (Or.inr (Or.inl
                (h_bba [symA, symB, symB, symA, symA] hwa hx11 hbx1 hbbx1))))
        . have hbx1 : Not (A.step u0 symB = s1) := fun e => hbad0 (Or.inl e)
          have hbbx1 : Not (A.step (A.step u0 symB) symB = s1) := fun e => hbad0 (Or.inr e)
          exact Or.inr (Or.inr (Or.inl (h_bba [symA, symB, symB, symA] hm_abba hu01 hbx1 hbbx1)))
  . -- Branch 2: `b s1 = s3 != s1, s2`
    let z1 := A.step s3 symA
    have hz11 : Not (z1 = s1) := t3_ne_miss ha s3
    have hm_aba : PredEq (mRun A MEmpty [symA, symB, symA]) (MPair s1 z1) :=
      mRun_snoc_step A [symA, symB] symA hm_ab (mStep_t3_sing_out ha hs31 hs32)
    have h_ababa_finish : forall (w : BinWord) {x : A.Q},
        PredEq (mRun A MEmpty w) (MPair s1 x) ->
        Not (x = s1) -> Not (A.step x symB = s1) -> Not (A.step x symB = s2) ->
        3 <= A.deficiency (w ++ [symB, symA]) := by
      intro w x hw hx1 hbx1 hbx2
      have hwb : PredEq (mRun A MEmpty (w ++ [symB])) (MPair s3 (A.step x symB)) :=
        mRun_snoc_step A w symB hw (predEq_trans (mStep_perm_pair2 A hb s1 x) (fun q => by rw [hs3_eq]))
      have hne : Not (s3 = A.step x symB) := fun e => hx1 (hb.1 x s1 (e.symm.trans hs3_eq))
      have hfin := t3_pair_out_finish A ha (w ++ [symB]) hwb hne hs31 hs32 hbx1 hbx2
      rw [List.append_assoc] at hfin
      exact hfin
    by_cases hz12 : z1 = s2
    . -- Case 2.1: `a s3 = s2`
      have hm_aba12 : PredEq (mRun A MEmpty [symA, symB, symA]) (MPair s1 s2) :=
        predEq_trans hm_aba (fun q => by rw [hz12])
      have ha2_ne_2 : Not (A.step s2 symA = s2) := fun e =>
        t3_inj_ne ha (fun h => hs32 h.symm) hs31 hs32 (e.trans hz12.symm)
      by_cases hb21 : A.step s2 symB = s1
      . by_cases hb32 : A.step s3 symB = s2
        . have ha2_ne_3 : Not (A.step s2 symA = s3) := fun e =>
            hc.2.2.2.1 s3 hs31 hs32 (Or.inr (And.intro hs3_eq (And.intro hb32 hb21))) (Or.inr (And.intro e hz12))
          have hwa : PredEq (mRun A MEmpty [symA, symB, symA, symA]) (MPair s1 (A.step s2 symA)) :=
            mRun_snoc_step A [symA, symB, symA] symA hm_aba12
              (predEq_trans (mStep_t3_pair_xy ha) (fun q => by rw [show A.step s1 symA = A.step s2 symA from ha.2.1]))
          have hb1_1 : Not (A.step (A.step s2 symA) symB = s1) := fun e => ha2_ne_2 (hb.1 _ s2 (e.trans hb21.symm))
          have hb1_2 : Not (A.step (A.step s2 symA) symB = s2) := fun e => ha2_ne_3 (hb.1 _ s3 (e.trans hb32.symm))
          exact Or.inr (Or.inl (h_ababa_finish [symA, symB, symA, symA] hwa (t3_ne_miss ha s2) hb1_1 hb1_2))
        . let q4 := A.step s3 symB
          have hq41 : Not (q4 = s1) := fun e => hs32 (hb.1 s3 s2 (e.trans hb21.symm))
          have hq42 : Not (q4 = s2) := hb32
          have hq43 : Not (q4 = s3) := fun e => hs31 (hb.1 s3 s1 (e.trans hs3_eq.symm))
          have haq4_ne_2 : Not (A.step q4 symA = s2) :=
            fun e => t3_inj_ne ha hq43 hs31 hs32 (e.trans hz12.symm)
          by_cases hbaq4 : A.step (A.step q4 symA) symB = s2
          . have hba2_ne_2 : Not (A.step (A.step s2 symA) symB = s2) := fun e =>
              t3_inj_ne ha (fun h => hq42 h.symm) hq41 hq42 (hb.1 _ _ (e.trans hbaq4.symm))
            have hba2_ne_1 : Not (A.step (A.step s2 symA) symB = s1) :=
              fun e => ha2_ne_2 (hb.1 _ s2 (e.trans hb21.symm))
            have hwa : PredEq (mRun A MEmpty [symA, symB, symA, symA]) (MPair s1 (A.step s2 symA)) :=
              mRun_snoc_step A [symA, symB, symA] symA hm_aba12
                (predEq_trans (mStep_t3_pair_xy ha)
                  (fun q => by rw [show A.step s1 symA = A.step s2 symA from ha.2.1]))
            exact Or.inr (Or.inl (h_ababa_finish [symA, symB, symA, symA] hwa (t3_ne_miss ha s2) hba2_ne_1 hba2_ne_2))
          . have hm_abb : PredEq (mRun A MEmpty [symA, symB, symB]) (MSing q4) :=
              mRun_snoc_step A [symA, symB] symB hm_ab (mStep_perm_sing1 A hb s3)
            have hm_abba : PredEq (mRun A MEmpty [symA, symB, symB, symA]) (MPair s1 (A.step q4 symA)) :=
              mRun_snoc_step A [symA, symB, symB] symA hm_abb (mStep_t3_sing_out ha hq41 hq42)
            have hbaq4_ne_1 : Not (A.step (A.step q4 symA) symB = s1) :=
              fun e => haq4_ne_2 (hb.1 _ s2 (e.trans hb21.symm))
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsuff5
              (h_ababa_finish [symA, symB, symB, symA] hm_abba (t3_ne_miss ha q4) hbaq4_ne_1 hbaq4)))))))
      . by_cases hb22 : A.step s2 symB = s2
        . by_cases hb31 : A.step s3 symB = s1
          . have ha2_ne_3 : Not (A.step s2 symA = s3) :=
              (hc.2.2.1 s3 hs31 hs3_eq hb31).2.1 hz12 |> fun h => h.resolve_left (fun e => e hb22)
            have hwa : PredEq (mRun A MEmpty [symA, symB, symA, symA]) (MPair s1 (A.step s2 symA)) :=
              mRun_snoc_step A [symA, symB, symA] symA hm_aba12
                (predEq_trans (mStep_t3_pair_xy ha)
                  (fun q => by rw [show A.step s1 symA = A.step s2 symA from ha.2.1]))
            have hb1_1 : Not (A.step (A.step s2 symA) symB = s1) := fun e => ha2_ne_3 (hb.1 _ s3 (e.trans hb31.symm))
            have hb1_2 : Not (A.step (A.step s2 symA) symB = s2) := fun e => ha2_ne_2 (hb.1 _ s2 (e.trans hb22.symm))
            exact Or.inr (Or.inl (h_ababa_finish [symA, symB, symA, symA] hwa (t3_ne_miss ha s2) hb1_1 hb1_2))
          . let q4 := A.step s3 symB
            have hq41 : Not (q4 = s1) := hb31
            have hq42 : Not (q4 = s2) := fun e => hs32 (hb.1 s3 s2 (e.trans hb22.symm))
            have hq43 : Not (q4 = s3) := fun e => hs31 (hb.1 s3 s1 (e.trans hs3_eq.symm))
            have haq4_ne_2 : Not (A.step q4 symA = s2) :=
              fun e => t3_inj_ne ha hq43 hs31 hs32 (e.trans hz12.symm)
            by_cases hbaq4 : A.step (A.step q4 symA) symB = s1
            . have hba2_ne_1 : Not (A.step (A.step s2 symA) symB = s1) :=
                fun e => t3_inj_ne ha (fun h => hq42 h.symm) hq41 hq42 (hb.1 _ _ (e.trans hbaq4.symm))
              have hba2_ne_2 : Not (A.step (A.step s2 symA) symB = s2) :=
                fun e => ha2_ne_2 (hb.1 _ s2 (e.trans hb22.symm))
              have hwa : PredEq (mRun A MEmpty [symA, symB, symA, symA]) (MPair s1 (A.step s2 symA)) :=
                mRun_snoc_step A [symA, symB, symA] symA hm_aba12
                  (predEq_trans (mStep_t3_pair_xy ha)
                  (fun q => by rw [show A.step s1 symA = A.step s2 symA from ha.2.1]))
              exact Or.inr (Or.inl (h_ababa_finish [symA, symB, symA, symA] hwa (t3_ne_miss ha s2) hba2_ne_1 hba2_ne_2))
            . have hm_abb : PredEq (mRun A MEmpty [symA, symB, symB]) (MSing q4) :=
                mRun_snoc_step A [symA, symB] symB hm_ab (mStep_perm_sing1 A hb s3)
              have hm_abba : PredEq (mRun A MEmpty [symA, symB, symB, symA]) (MPair s1 (A.step q4 symA)) :=
                mRun_snoc_step A [symA, symB, symB] symA hm_abb (mStep_t3_sing_out ha hq41 hq42)
              have hbaq4_ne_2 : Not (A.step (A.step q4 symA) symB = s2) :=
                fun e => haq4_ne_2 (hb.1 _ s2 (e.trans hb22.symm))
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsuff5
                (h_ababa_finish [symA, symB, symB, symA] hm_abba (t3_ne_miss ha q4) hbaq4 hbaq4_ne_2)))))))
        . exact Or.inl (h_ababa_finish [symA, symB, symA] hm_aba12 (fun e => ha.1 e.symm) hb21 hb22)
    . -- Case 2.2: `a s3 != s2` (`z1 != s1, s2`)
      by_cases hbz11 : A.step z1 symB = s1
      . have hb31 : Not (A.step s3 symB = s1) := fun e =>
          (hc.2.2.1 s3 hs31 hs3_eq e).1 (hb.1 z1 s3 (hbz11.trans e.symm))
        by_cases hb32 : A.step s3 symB = s2
        . have hz13 : Not (z1 = s3) := fun e => hb31 (by rw [<- e]; exact hbz11)
          have haz1_ne_z1 : Not (A.step z1 symA = z1) := t3_inj_ne ha hz13 hs31 hs32
          have hbaz1_1 : Not (A.step (A.step z1 symA) symB = s1) :=
            fun e => haz1_ne_z1 (hb.1 _ z1 (e.trans hbz11.symm))
          by_cases hbaz1_2 : A.step (A.step z1 symA) symB = s2
          . have haz1_eq_3 : A.step z1 symA = s3 := hb.1 _ s3 (hbaz1_2.trans hb32.symm)
            have hb21 : Not (A.step s2 symB = s1) := fun e => hz12 (hb.1 z1 s2 (hbz11.trans e.symm))
            let q4 := A.step s2 symB
            have hq41 : Not (q4 = s1) := hb21
            have hq42 : Not (q4 = s2) := fun e => hs32 (hb.1 s2 s3 (e.trans hb32.symm)).symm
            have hq43 : Not (q4 = s3) := fun e => ha.1 (hb.1 s2 s1 (e.trans hs3_eq.symm)).symm
            have hq4z1 : Not (q4 = z1) := by
              intro e
              have hbq4 : A.step q4 symB = s1 := by rw [e]; exact hbz11
              have haq4 : A.step q4 symA = s3 := by rw [e]; exact haz1_eq_3
              exact hc.2.2.2.2 s3 q4 hs31 hs32 hq41 hq42 (fun h => hq43 h.symm)
                hs3_eq hb32 rfl hbq4 (Or.inr (And.intro e.symm haq4))
            have hm_abb : PredEq (mRun A MEmpty [symA, symB, symB]) (MSing s2) :=
              mRun_snoc_step A [symA, symB] symB hm_ab (predEq_trans (mStep_perm_sing1 A hb s3) (fun q => by rw [hb32]))
            have hm_abbb : PredEq (mRun A MEmpty [symA, symB, symB, symB]) (MSing q4) :=
              mRun_snoc_step A [symA, symB, symB] symB hm_abb (mStep_perm_sing1 A hb s2)
            have hm_abbba : PredEq (mRun A MEmpty [symA, symB, symB, symB, symA]) (MPair s1 (A.step q4 symA)) :=
              mRun_snoc_step A [symA, symB, symB, symB] symA hm_abbb (mStep_t3_sing_out ha hq41 hq42)
            have haq4_ne_z1 : Not (A.step q4 symA = z1) := t3_inj_ne ha hq43 hs31 hs32
            have haq4_ne_3 : Not (A.step q4 symA = s3) :=
              fun e => t3_inj_ne ha hq4z1 hz11 hz12 (e.trans haz1_eq_3.symm)
            have hbaq4_1 : Not (A.step (A.step q4 symA) symB = s1) :=
              fun e => haq4_ne_z1 (hb.1 _ z1 (e.trans hbz11.symm))
            have hbaq4_2 : Not (A.step (A.step q4 symA) symB = s2) :=
              fun e => haq4_ne_3 (hb.1 _ s3 (e.trans hb32.symm))
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (h_ababa_finish [symA, symB, symB, symB, symA] hm_abbba (t3_ne_miss ha q4) hbaq4_1 hbaq4_2)))))))
          . have hwa : PredEq (mRun A MEmpty [symA, symB, symA, symA]) (MPair s1 (A.step z1 symA)) :=
              mRun_snoc_step A [symA, symB, symA] symA hm_aba (mStep_t3_pair_one ha (Or.inl rfl) hz11 hz12)
            exact Or.inr (Or.inl (h_ababa_finish [symA, symB, symA, symA] hwa (t3_ne_miss ha z1) hbaz1_1 hbaz1_2))
        . have hw1 : PredEq (mRun A MEmpty [symA, symB, symA, symB]) (MPair s3 s1) :=
            mRun_snoc_step A [symA, symB, symA] symB hm_aba
              (predEq_trans (mStep_perm_pair2 A hb s1 z1) (fun q => by rw [hs3_eq, hbz11]))
          have hw2 : PredEq (mRun A MEmpty [symA, symB, symA, symB, symB]) (MPair (A.step s3 symB) s3) :=
            mRun_snoc_step A [symA, symB, symA, symB] symB hw1
              (predEq_trans (mStep_perm_pair2 A hb s3 s1) (fun q => by rw [hs3_eq]))
          have hne : Not (A.step s3 symB = s3) := fun e => hs31 (hb.1 s3 s1 (e.trans hs3_eq.symm))
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpref5
            (t3_pair_out_finish A ha _ hw2 hne hb31 hb32 hs31 hs32)))))))
      . by_cases hbz12 : A.step z1 symB = s2
        . by_cases hz13 : z1 = s3
          . have hb32 : A.step s3 symB = s2 := by rw [<- hz13]; exact hbz12
            by_cases hb21 : A.step s2 symB = s1
            . have ha2_ne_2 : Not (A.step s2 symA = s2) :=
                fun e => hc.2.2.2.1 s3 hs31 hs32 (Or.inr (And.intro hs3_eq (And.intro hb32 hb21)))
                  (Or.inl (And.intro e hz13))
              have ha2_ne_3 : Not (A.step s2 symA = s3) :=
                fun e => t3_inj_ne ha (fun h => hs32 h.symm) hs31 hs32 (e.trans hz13.symm)
              have hw1 : PredEq (mRun A MEmpty [symA, symB, symA, symB]) (MPair s3 s2) :=
                mRun_snoc_step A [symA, symB, symA] symB hm_aba
                  (predEq_trans (mStep_perm_pair2 A hb s1 z1) (fun q => by rw [hs3_eq, hbz12]))
              have hw2 : PredEq (mRun A MEmpty [symA, symB, symA, symB, symB]) (MPair s2 s1) :=
                mRun_snoc_step A [symA, symB, symA, symB] symB hw1
                  (predEq_trans (mStep_perm_pair2 A hb s3 s2) (fun q => by rw [hb32, hb21]))
              have hw3 : PredEq (mRun A MEmpty [symA, symB, symA, symB, symB, symA]) (MPair s1 (A.step s2 symA)) :=
                mRun_snoc_step A [symA, symB, symA, symB, symB] symA hw2
                  (predEq_trans (predEq_mStep A (predEq_mPair_comm s2 s1) symA)
                    (predEq_trans (mStep_t3_pair_xy ha)
                      (fun q => by rw [show A.step s1 symA = A.step s2 symA from ha.2.1])))
              have hba2_1 : Not (A.step (A.step s2 symA) symB = s1) := fun e => ha2_ne_2 (hb.1 _ s2 (e.trans hb21.symm))
              have hba2_2 : Not (A.step (A.step s2 symA) symB = s2) := fun e => ha2_ne_3 (hb.1 _ s3 (e.trans hb32.symm))
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (h_ababa_finish [symA, symB, symA, symB, symB, symA] hw3 (t3_ne_miss ha s2) hba2_1 hba2_2))))))
            . let q4 := A.step s2 symB
              have hq41 : Not (q4 = s1) := hb21
              have hq42 : Not (q4 = s2) := fun e => hs32 (hb.1 s2 s3 (e.trans hb32.symm)).symm
              have hq43 : Not (q4 = s3) := fun e => ha.1 (hb.1 s2 s1 (e.trans hs3_eq.symm)).symm
              by_cases hbq4 : A.step q4 symB = s1
              . have haq4_ne_4 : Not (A.step q4 symA = q4) := fun e =>
                  hc.2.2.2.2 s3 q4 hs31 hs32 hq41 hq42 (fun h => hq43 h.symm) hs3_eq hb32 rfl hbq4
                    (Or.inl (And.intro hz13 e))
                have haq4_ne_3 : Not (A.step q4 symA = s3) :=
                  fun e => t3_inj_ne ha hq43 hs31 hs32 (e.trans hz13.symm)
                have hw1 : PredEq (mRun A MEmpty [symA, symB, symA, symB]) (MPair s3 s2) :=
                  mRun_snoc_step A [symA, symB, symA] symB hm_aba
                    (predEq_trans (mStep_perm_pair2 A hb s1 z1) (fun q => by rw [hs3_eq, hbz12]))
                have hw2 : PredEq (mRun A MEmpty [symA, symB, symA, symB, symB]) (MPair s2 q4) :=
                  mRun_snoc_step A [symA, symB, symA, symB] symB hw1
                    (predEq_trans (mStep_perm_pair2 A hb s3 s2) (fun q => by rw [hb32]))
                have hw3 : PredEq (mRun A MEmpty [symA, symB, symA, symB, symB, symA]) (MPair s1 (A.step q4 symA)) :=
                  mRun_snoc_step A [symA, symB, symA, symB, symB] symA hw2
                    (mStep_t3_pair_one ha (Or.inr rfl) hq41 hq42)
                have hbaq4_1 : Not (A.step (A.step q4 symA) symB = s1) :=
                  fun e => haq4_ne_4 (hb.1 _ q4 (e.trans hbq4.symm))
                have hbaq4_2 : Not (A.step (A.step q4 symA) symB = s2) :=
                  fun e => haq4_ne_3 (hb.1 _ s3 (e.trans hb32.symm))
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  (h_ababa_finish [symA, symB, symA, symB, symB, symA] hw3 (t3_ne_miss ha q4) hbaq4_1 hbaq4_2))))))
              . let q5 := A.step q4 symB
                have hq51 : Not (q5 = s1) := hbq4
                have hq52 : Not (q5 = s2) := fun e => hq43 (hb.1 q4 s3 (e.trans hb32.symm))
                have hw1 : PredEq (mRun A MEmpty [symA, symB, symA, symB]) (MPair s3 s2) :=
                  mRun_snoc_step A [symA, symB, symA] symB hm_aba
                    (predEq_trans (mStep_perm_pair2 A hb s1 z1) (fun q => by rw [hs3_eq, hbz12]))
                have hw2 : PredEq (mRun A MEmpty [symA, symB, symA, symB, symB]) (MPair s2 q4) :=
                  mRun_snoc_step A [symA, symB, symA, symB] symB hw1
                    (predEq_trans (mStep_perm_pair2 A hb s3 s2) (fun q => by rw [hb32]))
                have hw3 : PredEq (mRun A MEmpty [symA, symB, symA, symB, symB, symB]) (MPair q4 q5) :=
                  mRun_snoc_step A [symA, symB, symA, symB, symB] symB hw2 (mStep_perm_pair2 A hb s2 q4)
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  (t3_pair_out_finish A ha _ hw3 (perm_ne hb (fun h => hq42 h.symm)) hq41 hq42 hq51 hq52))))))))
          . -- `z1 != s3` and `b z1 = s2`
            have hbaz1_2 : Not (A.step (A.step z1 symA) symB = s2) :=
              fun e => (t3_inj_ne ha hz13 hs31 hs32) (hb.1 _ z1 (e.trans hbz12.symm))
            by_cases hbaz1_1 : A.step (A.step z1 symA) symB = s1
            . by_cases hb31 : A.step s3 symB = s1
              . have haz1_eq_3 : A.step z1 symA = s3 := hb.1 _ s3 (hbaz1_1.trans hb31.symm)
                have h22 : Not (A.step s2 symB = s2) := fun e => hz12 (hb.1 z1 s2 (hbz12.trans e.symm))
                have h23 : Not (A.step s2 symB = s3) := fun e => ha.1 (hb.1 s2 s1 (e.trans hs3_eq.symm)).symm
                let q4 := A.step s2 symB
                have hq41 : Not (q4 = s1) := fun e => hs32 (hb.1 s2 s3 (e.trans hb31.symm)).symm
                have hq42 : Not (q4 = s2) := h22
                have hq43 : Not (q4 = s3) := h23
                have hq4_ne_z1 : Not (q4 = z1) := by
                  intro e
                  have hq : A.step s2 symB = z1 := e
                  have h1 : A.step (A.step s2 symB) symB = s2 := by rw [hq]; exact hbz12
                  have h2 : A.step (A.step s2 symB) symA = s3 := by rw [hq]; exact haz1_eq_3
                  rcases (hc.2.2.1 s3 hs31 hs3_eq hb31).2.2 e.symm hq42 hq43 with h | h
                  . exact h h1
                  . exact h h2
                have hw1 : PredEq (mRun A MEmpty [symA, symB, symA, symB]) (MPair s3 s2) :=
                  mRun_snoc_step A [symA, symB, symA] symB hm_aba
                    (predEq_trans (mStep_perm_pair2 A hb s1 z1) (fun q => by rw [hs3_eq, hbz12]))
                have hw2 : PredEq (mRun A MEmpty [symA, symB, symA, symB, symB]) (MPair s1 q4) :=
                  mRun_snoc_step A [symA, symB, symA, symB] symB hw1
                    (predEq_trans (mStep_perm_pair2 A hb s3 s2) (fun q => by rw [hb31]))
                have hw3 : PredEq (mRun A MEmpty [symA, symB, symA, symB, symB, symA]) (MPair s1 (A.step q4 symA)) :=
                  mRun_snoc_step A [symA, symB, symA, symB, symB] symA hw2
                    (mStep_t3_pair_one ha (Or.inl rfl) hq41 hq42)
                have hbaq4_1 : Not (A.step (A.step q4 symA) symB = s1) :=
                  fun e => t3_inj_ne ha hq4_ne_z1 hz11 hz12 (hb.1 _ s3 (e.trans hb31.symm) |>.trans haz1_eq_3.symm)
                have hbaq4_2 : Not (A.step (A.step q4 symA) symB = s2) :=
                  fun e => t3_inj_ne ha hq43 hs31 hs32 (hb.1 _ z1 (e.trans hbz12.symm))
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  (h_ababa_finish [symA, symB, symA, symB, symB, symA] hw3 (t3_ne_miss ha q4) hbaq4_1 hbaq4_2))))))
              . let r := A.step s3 symB
                have hr1 : Not (r = s1) := hb31
                have hr2 : Not (r = s2) := fun e => hz13 (hb.1 s3 z1 (e.trans hbz12.symm)).symm
                have hr3 : Not (r = s3) := fun e => hs31 (hb.1 s3 s1 (e.trans hs3_eq.symm))
                have hb22 : Not (A.step s2 symB = s2) := fun e => hz12 (hb.1 z1 s2 (hbz12.trans e.symm))
                have hb2r : Not (r = A.step s2 symB) := fun e => hs32 (hb.1 s3 s2 e)
                by_cases hb21 : A.step s2 symB = s1
                . have haz1_eq_2 : A.step z1 symA = s2 := hb.1 _ s2 (hbaz1_1.trans hb21.symm)
                  by_cases hrz1 : r = z1
                  . have hm_abb : PredEq (mRun A MEmpty [symA, symB, symB]) (MSing z1) :=
                      mRun_snoc_step A [symA, symB] symB hm_ab
                        (predEq_trans (mStep_perm_sing1 A hb s3) (fun q => by rw [show A.step s3 symB = z1 from hrz1]))
                    have hm_abba : PredEq (mRun A MEmpty [symA, symB, symB, symA]) (MPair s1 s2) :=
                      mRun_snoc_step A [symA, symB, symB] symA hm_abb
                        (predEq_trans (mStep_t3_sing_out ha hz11 hz12) (fun q => by rw [haz1_eq_2]))
                    have hw1 : PredEq (mRun A MEmpty [symA, symB, symB, symA, symB]) (MPair s3 s1) :=
                      mRun_snoc_step A [symA, symB, symB, symA] symB hm_abba
                        (predEq_trans (mStep_perm_pair2 A hb s1 s2) (fun q => by rw [hs3_eq, hb21]))
                    have hw2 : PredEq (mRun A MEmpty [symA, symB, symB, symA, symB, symB]) (MPair z1 s3) :=
                      mRun_snoc_step A [symA, symB, symB, symA, symB] symB hw1
                        (predEq_trans (mStep_perm_pair2 A hb s3 s1)
                          (fun q => by rw [show A.step s3 symB = z1 from hrz1, hs3_eq]))
                    exact Or.inr (Or.inr (Or.inl
                      (t3_pair_out_finish A ha _ hw2 hz13 hz11 hz12 hs31 hs32)))
                  . have hw1 : PredEq (mRun A MEmpty [symA, symB, symA, symB]) (MPair s3 s2) :=
                      mRun_snoc_step A [symA, symB, symA] symB hm_aba
                        (predEq_trans (mStep_perm_pair2 A hb s1 z1) (fun q => by rw [hs3_eq, hbz12]))
                    have hw2 : PredEq (mRun A MEmpty [symA, symB, symA, symB, symB]) (MPair r s1) :=
                      mRun_snoc_step A [symA, symB, symA, symB] symB hw1
                        (predEq_trans (mStep_perm_pair2 A hb s3 s2) (fun q => by rw [hb21]))
                    have hw3 : PredEq (mRun A MEmpty [symA, symB, symA, symB, symB, symA]) (MPair s1 (A.step r symA)) :=
                      mRun_snoc_step A [symA, symB, symA, symB, symB] symA hw2
                        (predEq_trans (predEq_mStep A (predEq_mPair_comm r s1) symA)
                          (mStep_t3_pair_one ha (Or.inl rfl) hr1 hr2))
                    have hbar_1 : Not (A.step (A.step r symA) symB = s1) :=
                      fun e => t3_inj_ne ha hrz1 hz11 hz12 (hb.1 _ s2 (e.trans hb21.symm) |>.trans haz1_eq_2.symm)
                    have hbar_2 : Not (A.step (A.step r symA) symB = s2) :=
                      fun e => t3_inj_ne ha hr3 hs31 hs32 (hb.1 _ z1 (e.trans hbz12.symm))
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                      (h_ababa_finish [symA, symB, symA, symB, symB, symA] hw3 (t3_ne_miss ha r) hbar_1 hbar_2))))))
                . have hw1 : PredEq (mRun A MEmpty [symA, symB, symA, symB]) (MPair s3 s2) :=
                    mRun_snoc_step A [symA, symB, symA] symB hm_aba
                      (predEq_trans (mStep_perm_pair2 A hb s1 z1) (fun q => by rw [hs3_eq, hbz12]))
                  have hw2 : PredEq (mRun A MEmpty [symA, symB, symA, symB, symB]) (MPair r (A.step s2 symB)) :=
                    mRun_snoc_step A [symA, symB, symA, symB] symB hw1 (mStep_perm_pair2 A hb s3 s2)
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpref5
                    (t3_pair_out_finish A ha _ hw2 hb2r hr1 hr2 hb21 hb22)))))))
            . have hwa : PredEq (mRun A MEmpty [symA, symB, symA, symA]) (MPair s1 (A.step z1 symA)) :=
                mRun_snoc_step A [symA, symB, symA] symA hm_aba (mStep_t3_pair_one ha (Or.inl rfl) hz11 hz12)
              exact Or.inr (Or.inl (h_ababa_finish [symA, symB, symA, symA] hwa (t3_ne_miss ha z1) hbaz1_1 hbaz1_2))
        . exact Or.inl (h_ababa_finish [symA, symB, symA] hm_aba hz11 hbz11 hbz12)

/-- Proposition 10: a proper `(3, p)`-automaton is `3`-compressible iff `Prop10Cond` holds. -/
theorem prop10_iff (A : BinSemiAut) {s1 s2 : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsPerm (fun q => A.step q symB)) :
    IsKCompressible A 3 <-> Prop10Cond A s1 s2 := by
  refine Iff.intro (fun hcomp => ?_) (fun hcond => ?_)
  . refine Classical.byContradiction (fun hnot => ?_)
    by_cases h1 : A.step s1 symB = s1
    . exact prop10_neg_1 A ha hb (Or.inl h1) hcomp
    . by_cases h2 : SetPairEq (A.step s1 symB) (A.step s2 symB) s1 s2
      . exact prop10_neg_1 A ha hb (Or.inr h2) hcomp
      . by_cases h3 : forall s3 : A.Q, Not (s3 = s1) -> A.step s1 symB = s3 -> A.step s3 symB = s1 ->
            Not (A.step s3 symA = s3) /\
              (A.step s3 symA = s2 -> Not (A.step s2 symB = s2) \/ Not (A.step s2 symA = s3)) /\
              (A.step s3 symA = A.step s2 symB -> Not (A.step s2 symB = s2) -> Not (A.step s2 symB = s3) ->
                Not (A.step (A.step s2 symB) symB = s2) \/ Not (A.step (A.step s2 symB) symA = s3))
        . by_cases h4 : forall s3 : A.Q, Not (s3 = s1) -> Not (s3 = s2) ->
              ((A.step s1 symB = s2 /\ A.step s2 symB = s3 /\ A.step s3 symB = s1) \/
                (A.step s1 symB = s3 /\ A.step s3 symB = s2 /\ A.step s2 symB = s1)) ->
              Not (SetPairEq (A.step s2 symA) (A.step s3 symA) s2 s3)
          . have h5 : Not (forall s3 s4 : A.Q, Not (s3 = s1) -> Not (s3 = s2) -> Not (s4 = s1) ->
                Not (s4 = s2) -> Not (s3 = s4) ->
                A.step s1 symB = s3 -> A.step s3 symB = s2 -> A.step s2 symB = s4 -> A.step s4 symB = s1 ->
                Not (SetPairEq (A.step s3 symA) (A.step s4 symA) s3 s4)) :=
              fun h5ok => hnot (And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 h5ok))))
            cases Classical.not_forall.mp h5 with
            | intro s3 hs3 =>
              cases Classical.not_forall.mp hs3 with
              | intro s4 hs4 =>
                have p1 := Classical.not_imp.mp hs4
                have p2 := Classical.not_imp.mp p1.2
                have p3 := Classical.not_imp.mp p2.2
                have p4 := Classical.not_imp.mp p3.2
                have p5 := Classical.not_imp.mp p4.2
                have p6 := Classical.not_imp.mp p5.2
                have p7 := Classical.not_imp.mp p6.2
                have p8 := Classical.not_imp.mp p7.2
                have p9 := Classical.not_imp.mp p8.2
                exact prop10_neg_4 A ha hb p1.1 p2.1 p3.1 p4.1 p6.1 p7.1 p8.1 p9.1
                  (Classical.not_not.mp p9.2) hcomp
          . cases Classical.not_forall.mp h4 with
            | intro s3 hs3 =>
              have p1 := Classical.not_imp.mp hs3
              have p2 := Classical.not_imp.mp p1.2
              have p3 := Classical.not_imp.mp p2.2
              exact prop10_neg_3 A ha hb p1.1 p2.1 p3.1 (Classical.not_not.mp p3.2) hcomp
        . cases Classical.not_forall.mp h3 with
          | intro s3 hs3 =>
            have p1 := Classical.not_imp.mp hs3
            have p2 := Classical.not_imp.mp p1.2
            have p3 := Classical.not_imp.mp p2.2
            have hs31 := p1.1
            have hb1 := p2.1
            have hb3 := p3.1
            have hs3_rest := p3.2
            have hs32 : Not (s3 = s2) := fun e => h2 (Or.inr (And.intro (hb1.trans e) (by rw [<- e]; exact hb3)))
            by_cases ha3 : A.step s3 symA = s3
            . exact prop10_neg_2a A ha hb hs31 hs32 hb1 hb3 ha3 hcomp
            . by_cases h2b_eq : A.step s3 symA = s2 /\ A.step s2 symB = s2 /\ A.step s2 symA = s3
              . exact prop10_neg_2bc A ha hb hs31 hs32 (fun e => ha.1 e.symm) hb1 hb3
                  h2b_eq.2.1 h2b_eq.2.1 h2b_eq.1 h2b_eq.2.2 hcomp
              . by_cases h2c_eq : A.step s3 symA = A.step s2 symB /\ Not (A.step s2 symB = s2) /\
                    Not (A.step s2 symB = s3) /\ A.step (A.step s2 symB) symB = s2 /\
                    A.step (A.step s2 symB) symA = s3
                . have hu1 : Not (A.step s2 symB = s1) := fun e => hs32 (hb.1 s3 s2 (hb3.trans e.symm))
                  exact prop10_neg_2bc A ha hb hs31 hs32 hu1 hb1 hb3
                    rfl h2c_eq.2.2.2.1 h2c_eq.1 h2c_eq.2.2.2.2 hcomp
                . apply hs3_rest
                  refine And.intro ha3 (And.intro (fun h32 => ?_) (fun h3b h22 h23 => ?_))
                  . by_cases hb22 : A.step s2 symB = s2
                    . exact Or.inr (fun ha23 => h2b_eq (And.intro h32 (And.intro hb22 ha23)))
                    . exact Or.inl hb22
                  . by_cases hbb2 : A.step (A.step s2 symB) symB = s2
                    . exact Or.inr (fun hab3 =>
                        h2c_eq (And.intro h3b (And.intro h22 (And.intro h23 (And.intro hbb2 hab3)))))
                    . exact Or.inl hbb2
  . rcases prop10_words A ha hb hcond with h | h | h | h | h | h | h | h | h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h

/-! ## Section 5: Proposition 11 (`(4, p)`-Automata) -/

/-- Exact characterization predicate of Proposition 11 for `a` of type `4` and `b` permutation. -/
def Prop11Cond (A : BinSemiAut) (s1 s2 s3 : A.Q) : Prop :=
  Not (SetPairEq (A.step s1 symB) (A.step s3 symB) s1 s3) /\
    Not (A.step s1 symB = s2 /\ A.step s2 symB = s1 /\ A.step s3 symB = s3) /\
    (((A.step s1 symB = s1 /\ A.step s2 symB = s3 /\ A.step s3 symB = s2) \/
      (A.step s1 symB = s2 /\ A.step s2 symB = s3 /\ A.step s3 symB = s1) \/
      (A.step s1 symB = s3 /\ A.step s3 symB = s2 /\ A.step s2 symB = s1)) ->
      Not (A.step s2 symA = s2)) /\
    (forall s4 : A.Q, Not (s4 = s1) -> Not (s4 = s2) -> Not (s4 = s3) ->
      ((A.step s1 symB = s1 /\ A.step s2 symB = s2 /\ A.step s3 symB = s4 /\ A.step s4 symB = s3) \/
       (A.step s1 symB = s2 /\ A.step s2 symB = s1 /\ A.step s3 symB = s4 /\ A.step s4 symB = s3) \/
       (A.step s1 symB = s4 /\ A.step s4 symB = s1 /\ A.step s2 symB = s3 /\ A.step s3 symB = s2) \/
       (A.step s1 symB = s4 /\ A.step s4 symB = s2 /\ A.step s2 symB = s3 /\ A.step s3 symB = s1) \/
       (A.step s1 symB = s3 /\ A.step s3 symB = s2 /\ A.step s2 symB = s4 /\ A.step s4 symB = s1)) ->
      Not (A.step s4 symA = s2))

private theorem t4_ne_miss {A : BinSemiAut} {s1 s2 s3 : A.Q}
    (ha : IsType4 (fun q => A.step q symA) s1 s2 s3) (q : A.Q) : Not (A.step q symA = s3) :=
  ha.2.2.2.2.2.1 q

private theorem t4_inj_ne {A : BinSemiAut} {s1 s2 s3 u v : A.Q}
    (ha : IsType4 (fun q => A.step q symA) s1 s2 s3)
    (huv : Not (u = v)) (hv1 : Not (v = s1)) (hv2 : Not (v = s2)) :
    Not (A.step u symA = A.step v symA) := by
  intro heq
  rcases ha.2.2.2.2.2.2 u v heq with rfl | hp
  . exact huv rfl
  . rcases List.mem_cons.mp hp.2 with h1 | h2
    . exact hv1 h1
    . exact hv2 (List.mem_singleton.mp h2)

private theorem t4_pair_out_finish (A : BinSemiAut) {s1 s2 s3 : A.Q}
    (ha : IsType4 (fun q => A.step q symA) s1 s2 s3)
    (w : BinWord) {u v : A.Q}
    (hw : PredEq (mRun A MEmpty w) (MPair u v))
    (huv : Not (u = v)) (hu1 : Not (u = s1)) (hu2 : Not (u = s2))
    (hv1 : Not (v = s1)) (hv2 : Not (v = s2)) :
    3 <= A.deficiency (w ++ [symA]) :=
  deficiency_ge_3_of_step A w symA hw (mStep_t4_pair_out ha huv hu1 hu2 hv1 hv2)

private theorem prop11_neg_1 (A : BinSemiAut) {s1 s2 s3 : A.Q}
    (ha : IsType4 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsPerm (fun q => A.step q symB))
    (h : SetPairEq (A.step s1 symB) (A.step s3 symB) s1 s3) :
    Not (IsKCompressible A 3) := by
  have hb1 : A.step s1 symB = s1 \/ A.step s1 symB = s3 := by
    rcases h with hp | hp
    . exact Or.inl hp.1
    . exact Or.inr hp.1
  have hb3 : A.step s3 symB = s1 \/ A.step s3 symB = s3 := by
    rcases h with hp | hp
    . exact Or.inr hp.2
    . exact Or.inl hp.2
  let Inv : (A.Q -> Prop) -> Prop := fun P =>
    PredEq P MEmpty \/ PredEq P (MSing s1) \/ PredEq P (MSing s3) \/ PredEq P (MPair s1 s3)
  refine not_3compressible_of_missing_invariant A Inv (Or.inl (predEq_refl _)) ?_ ?_
  . intro P c hP
    rcases hP with hE | h1 | h3 | h13
    . cases c with
      | false => exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hE symA) (mStep_t4_empty ha))))
      | true => exact Or.inl (predEq_trans (predEq_mStep A hE symB) (mStep_perm_empty hb))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inl
            (predEq_trans (predEq_mStep A h1 symA) (mStep_t4_sing_in ha (Or.inl rfl)))))
      | true =>
          rcases hb1 with hb1' | hb1'
          . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h1 symB)
              (predEq_trans (mStep_perm_sing1 A hb s1) (fun q => by rw [hb1']))))
          . exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h1 symB)
              (predEq_trans (mStep_perm_sing1 A hb s1) (fun q => by rw [hb1'])))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (predEq_trans (predEq_mStep A h3 symA)
            (predEq_trans (mStep_t4_sing_out ha (fun e => ha.2.1 e.symm) (fun e => ha.2.2.1 e.symm))
              (fun q => by rw [show A.step s3 symA = s1 from ha.2.2.2.2.1]; exact MPair_symm s3 s1 q)))))
      | true =>
          rcases hb3 with hb3' | hb3'
          . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h3 symB)
              (predEq_trans (mStep_perm_sing1 A hb s3) (fun q => by rw [hb3']))))
          . exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h3 symB)
              (predEq_trans (mStep_perm_sing1 A hb s3) (fun q => by rw [hb3'])))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (predEq_trans (predEq_mStep A h13 symA)
            (predEq_trans (mStep_t4_pair_one ha (Or.inl rfl) (fun e => ha.2.1 e.symm) (fun e => ha.2.2.1 e.symm))
              (fun q => by rw [show A.step s3 symA = s1 from ha.2.2.2.2.1]; exact MPair_symm s3 s1 q)))))
      | true =>
          rcases h with hp | hp
          . exact Or.inr (Or.inr (Or.inr (predEq_trans (predEq_mStep A h13 symB)
              (predEq_trans (mStep_perm_pair2 A hb s1 s3) (fun q => by rw [hp.1, hp.2])))))
          . exact Or.inr (Or.inr (Or.inr (predEq_trans (predEq_mStep A h13 symB)
              (predEq_trans (mStep_perm_pair2 A hb s1 s3)
                (fun q => by rw [hp.1, hp.2]; exact MPair_symm s3 s1 q)))))
  . intro P hP
    rcases hP with hE | h1 | h3 | h13
    . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A s1)
    . exact hasCardLe2_of_predEq A h1 (hasCardLe2_mSing A s1)
    . exact hasCardLe2_of_predEq A h3 (hasCardLe2_mSing A s3)
    . exact hasCardLe2_of_predEq A h13 (hasCardLe2_mPair A s1 s3)

private theorem prop11_neg_2 (A : BinSemiAut) {s1 s2 s3 : A.Q}
    (ha : IsType4 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsPerm (fun q => A.step q symB))
    (hb1 : A.step s1 symB = s2) (hb2 : A.step s2 symB = s1) (hb3 : A.step s3 symB = s3) :
    Not (IsKCompressible A 3) := by
  let Inv : (A.Q -> Prop) -> Prop := fun P =>
    PredEq P MEmpty \/ PredEq P (MSing s1) \/ PredEq P (MSing s2) \/ PredEq P (MSing s3) \/
      PredEq P (MPair s1 s3) \/ PredEq P (MPair s2 s3)
  refine not_3compressible_of_missing_invariant A Inv (Or.inl (predEq_refl _)) ?_ ?_
  . intro P c hP
    rcases hP with hE | h1 | h2 | h3 | h13 | h23
    . cases c with
      | false => exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hE symA) (mStep_t4_empty ha)))))
      | true => exact Or.inl (predEq_trans (predEq_mStep A hE symB) (mStep_perm_empty hb))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (predEq_trans (predEq_mStep A h1 symA) (mStep_t4_sing_in ha (Or.inl rfl))))))
      | true =>
          exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h1 symB)
            (predEq_trans (mStep_perm_sing1 A hb s1) (fun q => by rw [hb1])))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (predEq_trans (predEq_mStep A h2 symA) (mStep_t4_sing_in ha (Or.inr rfl))))))
      | true =>
          exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h2 symB)
            (predEq_trans (mStep_perm_sing1 A hb s2) (fun q => by rw [hb2]))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h3 symA)
            (predEq_trans (mStep_t4_sing_out ha (fun e => ha.2.1 e.symm) (fun e => ha.2.2.1 e.symm))
              (fun q => by rw [show A.step s3 symA = s1 from ha.2.2.2.2.1]; exact MPair_symm s3 s1 q)))))))
      | true =>
          exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h3 symB)
            (predEq_trans (mStep_perm_sing1 A hb s3) (fun q => by rw [hb3]))))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h13 symA)
            (predEq_trans (mStep_t4_pair_one ha (Or.inl rfl) (fun e => ha.2.1 e.symm) (fun e => ha.2.2.1 e.symm))
              (fun q => by rw [show A.step s3 symA = s1 from ha.2.2.2.2.1]; exact MPair_symm s3 s1 q)))))))
      | true =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (predEq_trans (predEq_mStep A h13 symB)
            (predEq_trans (mStep_perm_pair2 A hb s1 s3) (fun q => by rw [hb1, hb3])))))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h23 symA)
            (predEq_trans (mStep_t4_pair_one ha (Or.inr rfl) (fun e => ha.2.1 e.symm) (fun e => ha.2.2.1 e.symm))
              (fun q => by rw [show A.step s3 symA = s1 from ha.2.2.2.2.1]; exact MPair_symm s3 s1 q)))))))
      | true =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h23 symB)
            (predEq_trans (mStep_perm_pair2 A hb s2 s3) (fun q => by rw [hb2, hb3])))))))
  . intro P hP
    rcases hP with hE | h1 | h2 | h3 | h13 | h23
    . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A s1)
    . exact hasCardLe2_of_predEq A h1 (hasCardLe2_mSing A s1)
    . exact hasCardLe2_of_predEq A h2 (hasCardLe2_mSing A s2)
    . exact hasCardLe2_of_predEq A h3 (hasCardLe2_mSing A s3)
    . exact hasCardLe2_of_predEq A h13 (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A h23 (hasCardLe2_mPair A s2 s3)

private theorem prop11_neg_3 (A : BinSemiAut) {s1 s2 s3 : A.Q}
    (ha : IsType4 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsPerm (fun q => A.step q symB))
    (hcyc : (A.step s1 symB = s1 /\ A.step s2 symB = s3 /\ A.step s3 symB = s2) \/
      (A.step s1 symB = s2 /\ A.step s2 symB = s3 /\ A.step s3 symB = s1) \/
      (A.step s1 symB = s3 /\ A.step s3 symB = s2 /\ A.step s2 symB = s1))
    (ha2 : A.step s2 symA = s2) :
    Not (IsKCompressible A 3) := by
  let Inv : (A.Q -> Prop) -> Prop := fun P =>
    PredEq P MEmpty \/ PredEq P (MSing s1) \/ PredEq P (MSing s2) \/ PredEq P (MSing s3) \/
      PredEq P (MPair s1 s2) \/ PredEq P (MPair s1 s3) \/ PredEq P (MPair s2 s3)
  have hb_sing : forall u : A.Q, (u = s1 \/ u = s2 \/ u = s3) ->
      (A.step u symB = s1 \/ A.step u symB = s2 \/ A.step u symB = s3) := by
    intro u hu
    rcases hcyc with hc1 | hc2 | hc3 <;> rcases hu with rfl | rfl | rfl
    . exact Or.inl hc1.1
    . exact Or.inr (Or.inr hc1.2.1)
    . exact Or.inr (Or.inl hc1.2.2)
    . exact Or.inr (Or.inl hc2.1)
    . exact Or.inr (Or.inr hc2.2.1)
    . exact Or.inl hc2.2.2
    . exact Or.inr (Or.inr hc3.1)
    . exact Or.inl hc3.2.2
    . exact Or.inr (Or.inl hc3.2.1)
  have hb_pair : forall u v : A.Q, Not (u = v) ->
      (u = s1 \/ u = s2 \/ u = s3) -> (v = s1 \/ v = s2 \/ v = s3) ->
      Inv (MPair (A.step u symB) (A.step v symB)) := by
    intro u v huv hu hv
    have hne : Not (A.step u symB = A.step v symB) := perm_ne hb huv
    rcases hb_sing u hu with hu' | hu' | hu' <;> rcases hb_sing v hv with hv' | hv' | hv'
    all_goals first
      | exact False.elim (hne (hu'.trans hv'.symm))
      | (rw [hu', hv']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _))))))
      | (rw [hu', hv']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_mPair_comm _ _))))))
      | (rw [hu', hv']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _)))))))
      | (rw [hu', hv']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_mPair_comm _ _)))))))
      | (rw [hu', hv']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (predEq_refl _)))))))
      | (rw [hu', hv']; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (predEq_mPair_comm _ _)))))))
  have inv_mono : forall P Q : A.Q -> Prop, PredEq P Q -> Inv Q -> Inv P := by
    intro P Q hpq hq
    rcases hq with h | h | h | h | h | h | h
    . exact Or.inl (predEq_trans hpq h)
    . exact Or.inr (Or.inl (predEq_trans hpq h))
    . exact Or.inr (Or.inr (Or.inl (predEq_trans hpq h)))
    . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans hpq h))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans hpq h)))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans hpq h))))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (predEq_trans hpq h))))))
  refine not_3compressible_of_missing_invariant A Inv (Or.inl (predEq_refl _)) ?_ ?_
  . intro P c hP
    rcases hP with hE | h1 | h2 | h3 | h12 | h13 | h23
    . cases c with
      | false => exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hE symA) (mStep_t4_empty ha)))))
      | true => exact Or.inl (predEq_trans (predEq_mStep A hE symB) (mStep_perm_empty hb))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (predEq_trans (predEq_mStep A h1 symA) (mStep_t4_sing_in ha (Or.inl rfl))))))
      | true =>
          rcases hb_sing s1 (Or.inl rfl) with hb' | hb' | hb' <;>
            refine inv_mono _ _ (predEq_trans (predEq_mStep A h1 symB)
              (predEq_trans (mStep_perm_sing1 A hb s1) (fun q => by rw [hb']))) ?_
          . exact Or.inr (Or.inl (predEq_refl _))
          . exact Or.inr (Or.inr (Or.inl (predEq_refl _)))
          . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (predEq_trans (predEq_mStep A h2 symA) (mStep_t4_sing_in ha (Or.inr rfl))))))
      | true =>
          rcases hb_sing s2 (Or.inr (Or.inl rfl)) with hb' | hb' | hb' <;>
            refine inv_mono _ _ (predEq_trans (predEq_mStep A h2 symB)
              (predEq_trans (mStep_perm_sing1 A hb s2) (fun q => by rw [hb']))) ?_
          . exact Or.inr (Or.inl (predEq_refl _))
          . exact Or.inr (Or.inr (Or.inl (predEq_refl _)))
          . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h3 symA)
            (predEq_trans (mStep_t4_sing_out ha (fun e => ha.2.1 e.symm) (fun e => ha.2.2.1 e.symm))
              (fun q => by rw [show A.step s3 symA = s1 from ha.2.2.2.2.1]; exact MPair_symm s3 s1 q))))))))
      | true =>
          rcases hb_sing s3 (Or.inr (Or.inr rfl)) with hb' | hb' | hb' <;>
            refine inv_mono _ _ (predEq_trans (predEq_mStep A h3 symB)
              (predEq_trans (mStep_perm_sing1 A hb s3) (fun q => by rw [hb']))) ?_
          . exact Or.inr (Or.inl (predEq_refl _))
          . exact Or.inr (Or.inr (Or.inl (predEq_refl _)))
          . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (predEq_trans (predEq_mStep A h12 symA)
            (predEq_trans (mStep_t4_pair_xy ha) (fun q => by
              rw [show A.step s1 symA = A.step s2 symA from ha.2.2.2.1, ha2]
              exact MPair_symm s3 s2 q))))))))
      | true =>
          exact inv_mono _ _ (predEq_trans (predEq_mStep A h12 symB) (mStep_perm_pair2 A hb s1 s2))
            (hb_pair s1 s2 ha.1 (Or.inl rfl) (Or.inr (Or.inl rfl)))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h13 symA)
            (predEq_trans (mStep_t4_pair_one ha (Or.inl rfl) (fun e => ha.2.1 e.symm) (fun e => ha.2.2.1 e.symm))
              (fun q => by rw [show A.step s3 symA = s1 from ha.2.2.2.2.1]; exact MPair_symm s3 s1 q))))))))
      | true =>
          exact inv_mono _ _ (predEq_trans (predEq_mStep A h13 symB) (mStep_perm_pair2 A hb s1 s3))
            (hb_pair s1 s3 ha.2.1 (Or.inl rfl) (Or.inr (Or.inr rfl)))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h23 symA)
            (predEq_trans (mStep_t4_pair_one ha (Or.inr rfl) (fun e => ha.2.1 e.symm) (fun e => ha.2.2.1 e.symm))
              (fun q => by rw [show A.step s3 symA = s1 from ha.2.2.2.2.1]; exact MPair_symm s3 s1 q))))))))
      | true =>
          exact inv_mono _ _ (predEq_trans (predEq_mStep A h23 symB) (mStep_perm_pair2 A hb s2 s3))
            (hb_pair s2 s3 ha.2.2.1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
  . intro P hP
    rcases hP with hE | h1 | h2 | h3 | h12 | h13 | h23
    . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A s1)
    . exact hasCardLe2_of_predEq A h1 (hasCardLe2_mSing A s1)
    . exact hasCardLe2_of_predEq A h2 (hasCardLe2_mSing A s2)
    . exact hasCardLe2_of_predEq A h3 (hasCardLe2_mSing A s3)
    . exact hasCardLe2_of_predEq A h12 (hasCardLe2_mPair A s1 s2)
    . exact hasCardLe2_of_predEq A h13 (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A h23 (hasCardLe2_mPair A s2 s3)

private theorem prop11_neg_4 (A : BinSemiAut) {s1 s2 s3 s4 : A.Q}
    (ha : IsType4 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsPerm (fun q => A.step q symB))
    (hs41 : Not (s4 = s1)) (hs42 : Not (s4 = s2)) (hs43 : Not (s4 = s3))
    (hcyc : (A.step s1 symB = s1 /\ A.step s2 symB = s2 /\ A.step s3 symB = s4 /\ A.step s4 symB = s3) \/
      (A.step s1 symB = s2 /\ A.step s2 symB = s1 /\ A.step s3 symB = s4 /\ A.step s4 symB = s3) \/
      (A.step s1 symB = s4 /\ A.step s4 symB = s1 /\ A.step s2 symB = s3 /\ A.step s3 symB = s2) \/
      (A.step s1 symB = s4 /\ A.step s4 symB = s2 /\ A.step s2 symB = s3 /\ A.step s3 symB = s1) \/
      (A.step s1 symB = s3 /\ A.step s3 symB = s2 /\ A.step s2 symB = s4 /\ A.step s4 symB = s1))
    (ha4 : A.step s4 symA = s2) :
    Not (IsKCompressible A 3) := by
  let Inv : (A.Q -> Prop) -> Prop := fun P =>
    PredEq P MEmpty \/ PredEq P (MSing s1) \/ PredEq P (MSing s2) \/ PredEq P (MSing s3) \/
      PredEq P (MSing s4) \/ PredEq P (MPair s1 s3) \/ PredEq P (MPair s1 s4) \/
      PredEq P (MPair s2 s3) \/ PredEq P (MPair s2 s4)
  have hb_sing : forall u : A.Q, (u = s1 \/ u = s2 \/ u = s3 \/ u = s4) ->
      (A.step u symB = s1 \/ A.step u symB = s2 \/ A.step u symB = s3 \/ A.step u symB = s4) := by
    intro u hu
    rcases hcyc with hc1 | hc2 | hc3 | hc4 | hc5
    . rcases hu with rfl | rfl | rfl | rfl
      . exact Or.inl hc1.1
      . exact Or.inr (Or.inl hc1.2.1)
      . exact Or.inr (Or.inr (Or.inr hc1.2.2.1))
      . exact Or.inr (Or.inr (Or.inl hc1.2.2.2))
    . rcases hu with rfl | rfl | rfl | rfl
      . exact Or.inr (Or.inl hc2.1)
      . exact Or.inl hc2.2.1
      . exact Or.inr (Or.inr (Or.inr hc2.2.2.1))
      . exact Or.inr (Or.inr (Or.inl hc2.2.2.2))
    . rcases hu with rfl | rfl | rfl | rfl
      . exact Or.inr (Or.inr (Or.inr hc3.1))
      . exact Or.inr (Or.inr (Or.inl hc3.2.2.1))
      . exact Or.inr (Or.inl hc3.2.2.2)
      . exact Or.inl hc3.2.1
    . rcases hu with rfl | rfl | rfl | rfl
      . exact Or.inr (Or.inr (Or.inr hc4.1))
      . exact Or.inr (Or.inr (Or.inl hc4.2.2.1))
      . exact Or.inl hc4.2.2.2
      . exact Or.inr (Or.inl hc4.2.1)
    . rcases hu with rfl | rfl | rfl | rfl
      . exact Or.inr (Or.inr (Or.inl hc5.1))
      . exact Or.inr (Or.inr (Or.inr hc5.2.2.1))
      . exact Or.inr (Or.inl hc5.2.1)
      . exact Or.inl hc5.2.2.2
  have hb_pair : forall u v : A.Q, (u = s1 \/ u = s2) -> (v = s3 \/ v = s4) ->
      Inv (MPair (A.step u symB) (A.step v symB)) := by
    intro u v hu hv
    have h_pair_mem : forall x y : A.Q,
        ((x = s1 \/ x = s2) /\ (y = s3 \/ y = s4)) \/
        ((x = s3 \/ x = s4) /\ (y = s1 \/ y = s2)) -> Inv (MPair x y) := by
      intro x y hxy
      rcases hxy with hp | hp
      . rcases hp.1 with rfl | rfl <;> rcases hp.2 with rfl | rfl
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _))))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _)))))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _))))))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (predEq_refl _))))))))
      . rcases hp.1 with rfl | rfl <;> rcases hp.2 with rfl | rfl
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_mPair_comm _ _))))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_mPair_comm _ _))))))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_mPair_comm _ _)))))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (predEq_mPair_comm _ _))))))))
    apply h_pair_mem
    rcases hcyc with hc1 | hc2 | hc3 | hc4 | hc5 <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    . exact Or.inl (And.intro (Or.inl hc1.1) (Or.inr hc1.2.2.1))
    . exact Or.inl (And.intro (Or.inl hc1.1) (Or.inl hc1.2.2.2))
    . exact Or.inl (And.intro (Or.inr hc1.2.1) (Or.inr hc1.2.2.1))
    . exact Or.inl (And.intro (Or.inr hc1.2.1) (Or.inl hc1.2.2.2))
    . exact Or.inl (And.intro (Or.inr hc2.1) (Or.inr hc2.2.2.1))
    . exact Or.inl (And.intro (Or.inr hc2.1) (Or.inl hc2.2.2.2))
    . exact Or.inl (And.intro (Or.inl hc2.2.1) (Or.inr hc2.2.2.1))
    . exact Or.inl (And.intro (Or.inl hc2.2.1) (Or.inl hc2.2.2.2))
    . exact Or.inr (And.intro (Or.inr hc3.1) (Or.inr hc3.2.2.2))
    . exact Or.inr (And.intro (Or.inr hc3.1) (Or.inl hc3.2.1))
    . exact Or.inr (And.intro (Or.inl hc3.2.2.1) (Or.inr hc3.2.2.2))
    . exact Or.inr (And.intro (Or.inl hc3.2.2.1) (Or.inl hc3.2.1))
    . exact Or.inr (And.intro (Or.inr hc4.1) (Or.inl hc4.2.2.2))
    . exact Or.inr (And.intro (Or.inr hc4.1) (Or.inr hc4.2.1))
    . exact Or.inr (And.intro (Or.inl hc4.2.2.1) (Or.inl hc4.2.2.2))
    . exact Or.inr (And.intro (Or.inl hc4.2.2.1) (Or.inr hc4.2.1))
    . exact Or.inr (And.intro (Or.inl hc5.1) (Or.inr hc5.2.1))
    . exact Or.inr (And.intro (Or.inl hc5.1) (Or.inl hc5.2.2.2))
    . exact Or.inr (And.intro (Or.inr hc5.2.2.1) (Or.inr hc5.2.1))
    . exact Or.inr (And.intro (Or.inr hc5.2.2.1) (Or.inl hc5.2.2.2))
  have inv_mono : forall P Q : A.Q -> Prop, PredEq P Q -> Inv Q -> Inv P := by
    intro P Q hpq hq
    rcases hq with h | h | h | h | h | h | h | h | h
    . exact Or.inl (predEq_trans hpq h)
    . exact Or.inr (Or.inl (predEq_trans hpq h))
    . exact Or.inr (Or.inr (Or.inl (predEq_trans hpq h)))
    . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans hpq h))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans hpq h)))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans hpq h))))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans hpq h)))))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans hpq h))))))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (predEq_trans hpq h))))))))
  refine not_3compressible_of_missing_invariant A Inv (Or.inl (predEq_refl _)) ?_ ?_
  . intro P c hP
    rcases hP with hE | h1 | h2 | h3 | h4 | h13 | h14 | h23 | h24
    . cases c with
      | false => exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A hE symA) (mStep_t4_empty ha)))))
      | true => exact Or.inl (predEq_trans (predEq_mStep A hE symB) (mStep_perm_empty hb))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (predEq_trans (predEq_mStep A h1 symA) (mStep_t4_sing_in ha (Or.inl rfl))))))
      | true =>
          rcases hb_sing s1 (Or.inl rfl) with hb' | hb' | hb' | hb' <;>
            refine inv_mono _ _ (predEq_trans (predEq_mStep A h1 symB)
              (predEq_trans (mStep_perm_sing1 A hb s1) (fun q => by rw [hb']))) ?_
          . exact Or.inr (Or.inl (predEq_refl _))
          . exact Or.inr (Or.inr (Or.inl (predEq_refl _)))
          . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _))))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _)))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (predEq_trans (predEq_mStep A h2 symA) (mStep_t4_sing_in ha (Or.inr rfl))))))
      | true =>
          rcases hb_sing s2 (Or.inr (Or.inl rfl)) with hb' | hb' | hb' | hb' <;>
            refine inv_mono _ _ (predEq_trans (predEq_mStep A h2 symB)
              (predEq_trans (mStep_perm_sing1 A hb s2) (fun q => by rw [hb']))) ?_
          . exact Or.inr (Or.inl (predEq_refl _))
          . exact Or.inr (Or.inr (Or.inl (predEq_refl _)))
          . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _))))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _)))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h3 symA)
            (predEq_trans (mStep_t4_sing_out ha (fun e => ha.2.1 e.symm) (fun e => ha.2.2.1 e.symm))
              (fun q => by rw [show A.step s3 symA = s1 from ha.2.2.2.2.1]; exact MPair_symm s3 s1 q))))))))
      | true =>
          rcases hb_sing s3 (Or.inr (Or.inr (Or.inl rfl))) with hb' | hb' | hb' | hb' <;>
            refine inv_mono _ _ (predEq_trans (predEq_mStep A h3 symB)
              (predEq_trans (mStep_perm_sing1 A hb s3) (fun q => by rw [hb']))) ?_
          . exact Or.inr (Or.inl (predEq_refl _))
          . exact Or.inr (Or.inr (Or.inl (predEq_refl _)))
          . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _))))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _)))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h4 symA)
            (predEq_trans (mStep_t4_sing_out ha hs41 hs42)
              (fun q => by rw [ha4]; exact MPair_symm s3 s2 q))))))))))
      | true =>
          rcases hb_sing s4 (Or.inr (Or.inr (Or.inr rfl))) with hb' | hb' | hb' | hb' <;>
            refine inv_mono _ _ (predEq_trans (predEq_mStep A h4 symB)
              (predEq_trans (mStep_perm_sing1 A hb s4) (fun q => by rw [hb']))) ?_
          . exact Or.inr (Or.inl (predEq_refl _))
          . exact Or.inr (Or.inr (Or.inl (predEq_refl _)))
          . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _))))
          . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_refl _)))))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h13 symA)
            (predEq_trans (mStep_t4_pair_one ha (Or.inl rfl) (fun e => ha.2.1 e.symm) (fun e => ha.2.2.1 e.symm))
              (fun q => by rw [show A.step s3 symA = s1 from ha.2.2.2.2.1]; exact MPair_symm s3 s1 q))))))))
      | true =>
          exact inv_mono _ _ (predEq_trans (predEq_mStep A h13 symB) (mStep_perm_pair2 A hb s1 s3))
            (hb_pair s1 s3 (Or.inl rfl) (Or.inl rfl))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h14 symA)
            (predEq_trans (mStep_t4_pair_one ha (Or.inl rfl) hs41 hs42)
              (fun q => by rw [ha4]; exact MPair_symm s3 s2 q))))))))))
      | true =>
          exact inv_mono _ _ (predEq_trans (predEq_mStep A h14 symB) (mStep_perm_pair2 A hb s1 s4))
            (hb_pair s1 s4 (Or.inl rfl) (Or.inr rfl))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h23 symA)
            (predEq_trans (mStep_t4_pair_one ha (Or.inr rfl) (fun e => ha.2.1 e.symm) (fun e => ha.2.2.1 e.symm))
              (fun q => by rw [show A.step s3 symA = s1 from ha.2.2.2.2.1]; exact MPair_symm s3 s1 q))))))))
      | true =>
          exact inv_mono _ _ (predEq_trans (predEq_mStep A h23 symB) (mStep_perm_pair2 A hb s2 s3))
            (hb_pair s2 s3 (Or.inr rfl) (Or.inl rfl))
    . cases c with
      | false =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h24 symA)
            (predEq_trans (mStep_t4_pair_one ha (Or.inr rfl) hs41 hs42)
              (fun q => by rw [ha4]; exact MPair_symm s3 s2 q))))))))))
      | true =>
          exact inv_mono _ _ (predEq_trans (predEq_mStep A h24 symB) (mStep_perm_pair2 A hb s2 s4))
            (hb_pair s2 s4 (Or.inr rfl) (Or.inr rfl))
  . intro P hP
    rcases hP with hE | h1 | h2 | h3 | h4 | h13 | h14 | h23 | h24
    . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A s1)
    . exact hasCardLe2_of_predEq A h1 (hasCardLe2_mSing A s1)
    . exact hasCardLe2_of_predEq A h2 (hasCardLe2_mSing A s2)
    . exact hasCardLe2_of_predEq A h3 (hasCardLe2_mSing A s3)
    . exact hasCardLe2_of_predEq A h4 (hasCardLe2_mSing A s4)
    . exact hasCardLe2_of_predEq A h13 (hasCardLe2_mPair A s1 s3)
    . exact hasCardLe2_of_predEq A h14 (hasCardLe2_mPair A s1 s4)
    . exact hasCardLe2_of_predEq A h23 (hasCardLe2_mPair A s2 s3)
    . exact hasCardLe2_of_predEq A h24 (hasCardLe2_mPair A s2 s4)

/-- Any `(4, p)`-automaton has deficiency `< 3` on all words of length `<= 3`. -/
theorem type4_perm_proper (A : BinSemiAut) {s1 s2 s3 : A.Q}
    (ha : IsType4 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsPerm (fun q => A.step q symB)) :
    forall w : BinWord, w.length <= 3 -> A.deficiency w < 3 := by
  intro w hlen
  have hinv : forall ws : BinWord, ws.length <= 3 ->
      PredEq (mRun A MEmpty ws) MEmpty \/
      (Exists fun u : A.Q => PredEq (mRun A MEmpty ws) (MSing u)) \/
      (Exists fun u : A.Q => Exists fun v : A.Q =>
        PredEq (mRun A MEmpty ws) (MPair u v)) := by
    intro ws hw
    cases ws with
    | nil => exact Or.inl (predEq_refl _)
    | cons c1 ws1 =>
        cases ws1 with
        | nil =>
            cases c1 with
            | false => exact Or.inr (Or.inl (Exists.intro s3 (mStep_t4_empty ha)))
            | true => exact Or.inl (mStep_perm_empty hb)
        | cons c2 ws2 =>
            cases ws2 with
            | nil =>
                cases c1 with
                | false =>
                    cases c2 with
                    | false =>
                        exact Or.inr (Or.inr (Exists.intro s3 (Exists.intro s1 (mRun_snoc_step A [symA] symA
                          (mStep_t4_empty ha) (predEq_trans (mStep_t4_sing_out ha (fun e => ha.2.1 e.symm)
                          (fun e => ha.2.2.1 e.symm))
                          (fun q => by rw [show A.step s3 symA = s1 from ha.2.2.2.2.1]))))))
                    | true =>
                        exact Or.inr (Or.inl (Exists.intro (A.step s3 symB) (mRun_snoc_step A [symA] symB
                          (mStep_t4_empty ha) (mStep_perm_sing1 A hb s3))))
                | true =>
                    cases c2 with
                    | false =>
                        exact Or.inr (Or.inl (Exists.intro s3 (mRun_snoc_step A [symB] symA
                          (mStep_perm_empty hb) (mStep_t4_empty ha))))
                    | true =>
                        exact Or.inl (mRun_snoc_step A [symB] symB (mStep_perm_empty hb) (mStep_perm_empty hb))
            | cons c3 ws3 =>
                cases ws3 with
                | nil =>
                    cases c1 with
                    | false =>
                        cases c2 with
                        | false =>
                            have h2 : PredEq (mRun A MEmpty [symA, symA]) (MPair s3 s1) :=
                              mRun_snoc_step A [symA] symA (mStep_t4_empty ha)
                                (predEq_trans (mStep_t4_sing_out ha (fun e => ha.2.1 e.symm)
                                  (fun e => ha.2.2.1 e.symm))
                                  (fun q => by rw [show A.step s3 symA = s1 from ha.2.2.2.2.1]))
                            cases c3 with
                            | false =>
                                exact Or.inr (Or.inr (Exists.intro s3 (Exists.intro s1
                                  (mRun_snoc_step A [symA, symA] symA h2
                                    (predEq_trans (predEq_mStep A (predEq_mPair_comm s3 s1) symA)
                                      (predEq_trans (mStep_t4_pair_one ha (Or.inl rfl)
                                        (fun e => ha.2.1 e.symm) (fun e => ha.2.2.1 e.symm))
                                        (fun q => by rw [show A.step s3 symA = s1 from ha.2.2.2.2.1])))))))
                            | true =>
                                exact Or.inr (Or.inr (Exists.intro (A.step s3 symB)
                                  (Exists.intro (A.step s1 symB) (mRun_snoc_step A [symA, symA] symB h2
                                    (mStep_perm_pair2 A hb s3 s1)))))
                        | true =>
                            have h2 : PredEq (mRun A MEmpty [symA, symB]) (MSing (A.step s3 symB)) :=
                              mRun_snoc_step A [symA] symB (mStep_t4_empty ha) (mStep_perm_sing1 A hb s3)
                            cases c3 with
                            | false =>
                                by_cases hb3 : A.step s3 symB = s1 \/ A.step s3 symB = s2
                                . exact Or.inr (Or.inl (Exists.intro s3 (mRun_snoc_step A [symA, symB] symA h2
                                    (mStep_t4_sing_in ha hb3))))
                                . exact Or.inr (Or.inr (Exists.intro s3
                                    (Exists.intro (A.step (A.step s3 symB) symA)
                                      (mRun_snoc_step A [symA, symB] symA h2
                                        (mStep_t4_sing_out ha (fun h => hb3 (Or.inl h)) (fun h => hb3 (Or.inr h)))))))
                            | true =>
                                exact Or.inr (Or.inl (Exists.intro (A.step (A.step s3 symB) symB)
                                  (mRun_snoc_step A [symA, symB] symB h2 (mStep_perm_sing1 A hb _))))
                    | true =>
                        cases c2 with
                        | false =>
                            have h2 : PredEq (mRun A MEmpty [symB, symA]) (MSing s3) :=
                              mRun_snoc_step A [symB] symA (mStep_perm_empty hb) (mStep_t4_empty ha)
                            cases c3 with
                            | false =>
                                exact Or.inr (Or.inr (Exists.intro s3 (Exists.intro s1
                                  (mRun_snoc_step A [symB, symA] symA h2
                                    (predEq_trans (mStep_t4_sing_out ha (fun e => ha.2.1 e.symm)
                                      (fun e => ha.2.2.1 e.symm))
                                      (fun q => by rw [show A.step s3 symA = s1 from ha.2.2.2.2.1]))))))
                            | true =>
                                exact Or.inr (Or.inl (Exists.intro (A.step s3 symB)
                                  (mRun_snoc_step A [symB, symA] symB h2 (mStep_perm_sing1 A hb s3))))
                        | true =>
                            have h2 : PredEq (mRun A MEmpty [symB, symB]) MEmpty :=
                              mRun_snoc_step A [symB] symB (mStep_perm_empty hb) (mStep_perm_empty hb)
                            cases c3 with
                            | false =>
                                exact Or.inr (Or.inl (Exists.intro s3 (mRun_snoc_step A [symB, symB] symA h2
                                  (mStep_t4_empty ha))))
                            | true =>
                                exact Or.inl (mRun_snoc_step A [symB, symB] symB h2 (mStep_perm_empty hb))
                | cons _ _ => simp at hw
  have hcard : HasCardLe2 A (mRun A MEmpty w) := by
    rcases hinv w hlen with hE | hS | hP
    . exact hasCardLe2_of_predEq A hE (hasCardLe2_mEmpty A s1)
    . cases hS with
      | intro u hu => exact hasCardLe2_of_predEq A hu (hasCardLe2_mSing A u)
    . cases hP with
      | intro u hp =>
        cases hp with
        | intro v huv => exact hasCardLe2_of_predEq A huv (hasCardLe2_mPair A u v)
  have hle2 := deficiency_le_2_of_hasCardLe2 A w hcard
  omega

/-- Positive witness of Proposition 11: under `Prop11Cond`, one of the 5 words 3-compresses `A`. -/
theorem prop11_words (A : BinSemiAut) {s1 s2 s3 : A.Q}
    (ha : IsType4 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsPerm (fun q => A.step q symB))
    (hc : Prop11Cond A s1 s2 s3) :
    3 <= A.deficiency [symA, symA, symB, symA, symA] \/
    3 <= A.deficiency [symA, symA, symB, symB, symA, symA] \/
    3 <= A.deficiency [symA, symA, symB, symB, symB, symA] \/
    3 <= A.deficiency [symA, symA, symB, symA, symB, symA, symA] \/
    3 <= A.deficiency [symA, symB, symB, symB, symA, symB, symB, symB, symA] := by
  have hs31 : Not (s3 = s1) := fun e => ha.2.1 e.symm
  have hs32 : Not (s3 = s2) := fun e => ha.2.2.1 e.symm
  have ha3 : A.step s3 symA = s1 := ha.2.2.2.2.1
  have hm_a : PredEq (mRun A MEmpty [symA]) (MSing s3) := mStep_t4_empty ha
  have hm_aa : PredEq (mRun A MEmpty [symA, symA]) (MPair s3 s1) :=
    mRun_snoc_step A [symA] symA hm_a
      (predEq_trans (mStep_t4_sing_out ha hs31 hs32) (fun q => by rw [ha3]))
  let b1 := A.step s1 symB
  let b3 := A.step s3 symB
  have hb13 : Not (b1 = b3) := perm_ne hb ha.2.1
  have hm_aab : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair b3 b1) :=
    mRun_snoc_step A [symA, symA] symB hm_aa (mStep_perm_pair2 A hb s3 s1)
  have hp0 : 3 <= A.deficiency [symA, symA, symB, symA] ->
      3 <= A.deficiency [symA, symA, symB, symA, symA] :=
    fun h => Nat.le_trans h (A.deficiency_le_append_left [symA, symA, symB, symA] [symA])
  have hp1 : 3 <= A.deficiency [symA, symA, symB, symB, symA] ->
      3 <= A.deficiency [symA, symA, symB, symB, symA, symA] :=
    fun h => Nat.le_trans h (A.deficiency_le_append_left [symA, symA, symB, symB, symA] [symA])
  have hp3 : 3 <= A.deficiency [symA, symA, symB, symA, symB, symA] ->
      3 <= A.deficiency [symA, symA, symB, symA, symB, symA, symA] :=
    fun h => Nat.le_trans h (A.deficiency_le_append_left [symA, symA, symB, symA, symB, symA] [symA])
  have h_fin3a : forall (w : BinWord) {q : A.Q},
      PredEq (mRun A MEmpty w) (MPair s3 (A.step q symA)) ->
      Not (A.step q symA = s1) -> Not (A.step q symA = s2) ->
      3 <= A.deficiency (w ++ [symA]) := by
    intro w q hw h1 h2
    exact t4_pair_out_finish A ha w hw (fun e => t4_ne_miss ha q e.symm) hs31 hs32 h1 h2
  by_cases hb1_1 : b1 = s1
  . have hb3_1 : Not (b3 = s1) := fun e => hb13 (hb1_1.trans e.symm)
    have hb3_3 : Not (b3 = s3) := fun e => hc.1 (Or.inl (And.intro hb1_1 e))
    by_cases hb3_2 : b3 = s2
    . have hm_aab12 : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair s1 s2) :=
        predEq_trans hm_aab (fun q => by rw [hb3_2, hb1_1]; exact MPair_symm s2 s1 q)
      have hm_aaba : PredEq (mRun A MEmpty [symA, symA, symB, symA]) (MPair s3 (A.step s2 symA)) :=
        mRun_snoc_step A [symA, symA, symB] symA hm_aab12
          (predEq_trans (mStep_t4_pair_xy ha)
            (fun q => by rw [show A.step s1 symA = A.step s2 symA from ha.2.2.2.1]))
      have ha2_1 : Not (A.step s2 symA = s1) :=
        fun e => t4_inj_ne ha (fun h => hs32 h.symm) hs31 hs32 (e.trans ha3.symm)
      by_cases ha2_2 : A.step s2 symA = s2
      . have hb2_3 : Not (A.step s2 symB = s3) := fun e =>
          hc.2.2.1 (Or.inl (And.intro hb1_1 (And.intro e hb3_2))) ha2_2
        have hb2_1 : Not (A.step s2 symB = s1) := fun e => ha.1 (hb.1 s2 s1 (e.trans hb1_1.symm)).symm
        have hb2_2 : Not (A.step s2 symB = s2) := fun e => hs32 (hb.1 s2 s3 (e.trans hb3_2.symm)).symm
        have hm_aabab : PredEq (mRun A MEmpty [symA, symA, symB, symA, symB]) (MPair s2 (A.step s2 symB)) :=
          mRun_snoc_step A [symA, symA, symB, symA] symB hm_aaba
            (predEq_trans (mStep_perm_pair2 A hb s3 (A.step s2 symA))
              (fun q => by rw [show A.step s3 symB = s2 from hb3_2, ha2_2]))
        have hm_aababa : PredEq (mRun A MEmpty [symA, symA, symB, symA, symB, symA])
            (MPair s3 (A.step (A.step s2 symB) symA)) :=
          mRun_snoc_step A [symA, symA, symB, symA, symB] symA hm_aabab
            (mStep_t4_pair_one ha (Or.inr rfl) hb2_1 hb2_2)
        have hab2_1 : Not (A.step (A.step s2 symB) symA = s1) :=
          fun e => t4_inj_ne ha hb2_3 hs31 hs32 (e.trans ha3.symm)
        have hab2_2 : Not (A.step (A.step s2 symB) symA = s2) :=
          fun e => t4_inj_ne ha (fun h => hb2_2 h.symm) hb2_1 hb2_2 (ha2_2.trans e.symm)
        exact Or.inr (Or.inr (Or.inr (Or.inl (h_fin3a _ hm_aababa hab2_1 hab2_2))))
      . exact Or.inl (h_fin3a _ hm_aaba ha2_1 ha2_2)
    . have hm_aab1 : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair s1 b3) :=
        predEq_trans hm_aab (fun q => by rw [hb1_1]; exact MPair_symm b3 s1 q)
      have hm_aaba : PredEq (mRun A MEmpty [symA, symA, symB, symA]) (MPair s3 (A.step b3 symA)) :=
        mRun_snoc_step A [symA, symA, symB] symA hm_aab1 (mStep_t4_pair_one ha (Or.inl rfl) hb3_1 hb3_2)
      have hab3_1 : Not (A.step b3 symA = s1) := fun e => t4_inj_ne ha hb3_3 hs31 hs32 (e.trans ha3.symm)
      by_cases hab3_2 : A.step b3 symA = s2
      . have hb2_1 : Not (A.step s2 symB = s1) := fun e => ha.1 (hb.1 s2 s1 (e.trans hb1_1.symm)).symm
        by_cases hb2_2 : A.step s2 symB = s2
        . have hbb3_3 : Not (A.step b3 symB = s3) := fun e =>
            hc.2.2.2 b3 hb3_1 hb3_2 hb3_3 (Or.inl (And.intro hb1_1 (And.intro hb2_2 (And.intro rfl e)))) hab3_2
          have hbb3_1 : Not (A.step b3 symB = s1) := fun e => hb3_1 (hb.1 b3 s1 (e.trans hb1_1.symm))
          have hbb3_2 : Not (A.step b3 symB = s2) := fun e => hb3_2 (hb.1 b3 s2 (e.trans hb2_2.symm))
          have hm_aabb : PredEq (mRun A MEmpty [symA, symA, symB, symB]) (MPair s1 (A.step b3 symB)) :=
            mRun_snoc_step A [symA, symA, symB] symB hm_aab1
              (predEq_trans (mStep_perm_pair2 A hb s1 b3) (fun q => by rw [show A.step s1 symB = s1 from hb1_1]))
          have hm_aabba : PredEq (mRun A MEmpty [symA, symA, symB, symB, symA])
              (MPair s3 (A.step (A.step b3 symB) symA)) :=
            mRun_snoc_step A [symA, symA, symB, symB] symA hm_aabb (mStep_t4_pair_one ha (Or.inl rfl) hbb3_1 hbb3_2)
          have habb3_1 : Not (A.step (A.step b3 symB) symA = s1) :=
            fun e => t4_inj_ne ha hbb3_3 hs31 hs32 (e.trans ha3.symm)
          have habb3_2 : Not (A.step (A.step b3 symB) symA = s2) :=
            fun e =>
              let hne : Not (b3 = A.step b3 symB) := fun h => hb3_3 (hb.1 s3 b3 h).symm
              t4_inj_ne ha hne hbb3_1 hbb3_2 (hab3_2.trans e.symm)
          exact Or.inr (Or.inl (h_fin3a _ hm_aabba habb3_1 habb3_2))
        . have hm_aabab : PredEq (mRun A MEmpty [symA, symA, symB, symA, symB]) (MPair b3 (A.step s2 symB)) :=
            mRun_snoc_step A [symA, symA, symB, symA] symB hm_aaba
              (predEq_trans (mStep_perm_pair2 A hb s3 (A.step b3 symA)) (fun q => by rw [hab3_2]))
          exact Or.inr (Or.inr (Or.inr (Or.inl (hp3
            (t4_pair_out_finish A ha _ hm_aabab (perm_ne hb hs32) hb3_1 hb3_2 hb2_1 hb2_2)))))
      . exact Or.inl (h_fin3a _ hm_aaba hab3_1 hab3_2)
  . by_cases hb1_2 : b1 = s2
    . by_cases hb3_1 : b3 = s1
      . have hm_aab12 : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair s1 s2) :=
          predEq_trans hm_aab (fun q => by rw [hb3_1, hb1_2])
        have hm_aaba : PredEq (mRun A MEmpty [symA, symA, symB, symA]) (MPair s3 (A.step s2 symA)) :=
          mRun_snoc_step A [symA, symA, symB] symA hm_aab12
            (predEq_trans (mStep_t4_pair_xy ha)
              (fun q => by rw [show A.step s1 symA = A.step s2 symA from ha.2.2.2.1]))
        have ha2_1 : Not (A.step s2 symA = s1) :=
          fun e => t4_inj_ne ha (fun h => hs32 h.symm) hs31 hs32 (e.trans ha3.symm)
        by_cases ha2_2 : A.step s2 symA = s2
        . have hb2_2 : Not (A.step s2 symB = s2) := fun e => ha.1 (hb.1 s2 s1 (e.trans hb1_2.symm)).symm
          have hb2_1 : Not (A.step s2 symB = s1) := fun e => ha.2.2.1 (hb.1 s2 s3 (e.trans hb3_1.symm))
          have hb2_3 : Not (A.step s2 symB = s3) := fun e =>
            hc.2.2.1 (Or.inr (Or.inl (And.intro hb1_2 (And.intro e hb3_1)))) ha2_2
          have hm_aabab : PredEq (mRun A MEmpty [symA, symA, symB, symA, symB]) (MPair s1 (A.step s2 symB)) :=
            mRun_snoc_step A [symA, symA, symB, symA] symB hm_aaba
              (predEq_trans (mStep_perm_pair2 A hb s3 (A.step s2 symA))
                (fun q => by rw [show A.step s3 symB = s1 from hb3_1, ha2_2]))
          have hm_aababa : PredEq (mRun A MEmpty [symA, symA, symB, symA, symB, symA])
              (MPair s3 (A.step (A.step s2 symB) symA)) :=
            mRun_snoc_step A [symA, symA, symB, symA, symB] symA hm_aabab
              (mStep_t4_pair_one ha (Or.inl rfl) hb2_1 hb2_2)
          have hab2_1 : Not (A.step (A.step s2 symB) symA = s1) :=
            fun e => t4_inj_ne ha hb2_3 hs31 hs32 (e.trans ha3.symm)
          have hab2_2 : Not (A.step (A.step s2 symB) symA = s2) :=
            fun e => t4_inj_ne ha (fun h => hb2_2 h.symm) hb2_1 hb2_2 (ha2_2.trans e.symm)
          exact Or.inr (Or.inr (Or.inr (Or.inl (h_fin3a _ hm_aababa hab2_1 hab2_2))))
        . exact Or.inl (h_fin3a _ hm_aaba ha2_1 ha2_2)
      . have hb3_2 : Not (b3 = s2) := fun e => hb13 (hb1_2.trans e.symm)
        by_cases hb3_3 : b3 = s3
        . have hb2_2 : Not (A.step s2 symB = s2) := fun e => ha.1 (hb.1 s2 s1 (e.trans hb1_2.symm)).symm
          have hb2_3 : Not (A.step s2 symB = s3) := fun e => ha.2.2.1 (hb.1 s2 s3 (e.trans hb3_3.symm))
          have hb2_1 : Not (A.step s2 symB = s1) := fun e => hc.2.1 (And.intro hb1_2 (And.intro e hb3_3))
          have hm_aab2 : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair s2 s3) :=
            predEq_trans hm_aab (fun q => by rw [hb3_3, hb1_2]; exact MPair_symm s3 s2 q)
          have hm_aabb : PredEq (mRun A MEmpty [symA, symA, symB, symB]) (MPair (A.step s2 symB) s3) :=
            mRun_snoc_step A [symA, symA, symB] symB hm_aab2
              (predEq_trans (mStep_perm_pair2 A hb s2 s3) (fun q => by rw [show A.step s3 symB = s3 from hb3_3]))
          exact Or.inr (Or.inl (hp1 (t4_pair_out_finish A ha _ hm_aabb hb2_3 hb2_1 hb2_2 hs31 hs32)))
        . have hm_aab2 : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair s2 b3) :=
            predEq_trans hm_aab (fun q => by rw [hb1_2]; exact MPair_symm b3 s2 q)
          have hm_aaba : PredEq (mRun A MEmpty [symA, symA, symB, symA]) (MPair s3 (A.step b3 symA)) :=
            mRun_snoc_step A [symA, symA, symB] symA hm_aab2 (mStep_t4_pair_one ha (Or.inr rfl) hb3_1 hb3_2)
          have hab3_1 : Not (A.step b3 symA = s1) := fun e => t4_inj_ne ha hb3_3 hs31 hs32 (e.trans ha3.symm)
          by_cases hab3_2 : A.step b3 symA = s2
          . have hb2_2 : Not (A.step s2 symB = s2) := fun e => ha.1 (hb.1 s2 s1 (e.trans hb1_2.symm)).symm
            by_cases hb2_1 : A.step s2 symB = s1
            . have hbb3_3 : Not (A.step b3 symB = s3) := fun e =>
                hc.2.2.2 b3 hb3_1 hb3_2 hb3_3
                  (Or.inr (Or.inl (And.intro hb1_2 (And.intro hb2_1 (And.intro rfl e))))) hab3_2
              have hbb3_1 : Not (A.step b3 symB = s1) := fun e => hb3_2 (hb.1 b3 s2 (e.trans hb2_1.symm))
              have hbb3_2 : Not (A.step b3 symB = s2) := fun e => hb3_1 (hb.1 b3 s1 (e.trans hb1_2.symm))
              have hm_aabb : PredEq (mRun A MEmpty [symA, symA, symB, symB]) (MPair s1 (A.step b3 symB)) :=
                mRun_snoc_step A [symA, symA, symB] symB hm_aab2
                  (predEq_trans (mStep_perm_pair2 A hb s2 b3) (fun q => by rw [hb2_1]))
              have hm_aabba : PredEq (mRun A MEmpty [symA, symA, symB, symB, symA])
                  (MPair s3 (A.step (A.step b3 symB) symA)) :=
                mRun_snoc_step A [symA, symA, symB, symB] symA hm_aabb
                  (mStep_t4_pair_one ha (Or.inl rfl) hbb3_1 hbb3_2)
              have habb3_1 : Not (A.step (A.step b3 symB) symA = s1) :=
                fun e => t4_inj_ne ha hbb3_3 hs31 hs32 (e.trans ha3.symm)
              have habb3_2 : Not (A.step (A.step b3 symB) symA = s2) :=
                fun e =>
                  let hne : Not (b3 = A.step b3 symB) := fun h => hb3_3 (hb.1 s3 b3 h).symm
                  t4_inj_ne ha hne hbb3_1 hbb3_2 (hab3_2.trans e.symm)
              exact Or.inr (Or.inl (h_fin3a _ hm_aabba habb3_1 habb3_2))
            . have hm_aabab : PredEq (mRun A MEmpty [symA, symA, symB, symA, symB]) (MPair b3 (A.step s2 symB)) :=
                mRun_snoc_step A [symA, symA, symB, symA] symB hm_aaba
                  (predEq_trans (mStep_perm_pair2 A hb s3 (A.step b3 symA)) (fun q => by rw [hab3_2]))
              exact Or.inr (Or.inr (Or.inr (Or.inl (hp3
                (t4_pair_out_finish A ha _ hm_aabab (perm_ne hb hs32) hb3_1 hb3_2 hb2_1 hb2_2)))))
          . exact Or.inl (h_fin3a _ hm_aaba hab3_1 hab3_2)
    . by_cases hb3_1 : b3 = s1
      . have hb1_3 : Not (b1 = s3) := fun e => hc.1 (Or.inr (And.intro e hb3_1))
        have hm_aab1 : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair s1 b1) :=
          predEq_trans hm_aab (fun q => by rw [hb3_1])
        have hm_aaba : PredEq (mRun A MEmpty [symA, symA, symB, symA]) (MPair s3 (A.step b1 symA)) :=
          mRun_snoc_step A [symA, symA, symB] symA hm_aab1 (mStep_t4_pair_one ha (Or.inl rfl) hb1_1 hb1_2)
        have hab1_1 : Not (A.step b1 symA = s1) := fun e => t4_inj_ne ha hb1_3 hs31 hs32 (e.trans ha3.symm)
        by_cases hab1_2 : A.step b1 symA = s2
        . have hb2_1 : Not (A.step s2 symB = s1) := fun e => hs32 (hb.1 s2 s3 (e.trans hb3_1.symm)).symm
          by_cases hb2_2 : A.step s2 symB = s2
          . have hbb1_1 : Not (A.step b1 symB = s1) := fun e => hb1_3 (hb.1 b1 s3 (e.trans hb3_1.symm))
            have hbb1_2 : Not (A.step b1 symB = s2) := fun e => hb1_2 (hb.1 b1 s2 (e.trans hb2_2.symm))
            have hbb1_b1 : Not (A.step b1 symB = b1) := fun e => hb1_1 (hb.1 b1 s1 e)
            have hm_aabb : PredEq (mRun A MEmpty [symA, symA, symB, symB]) (MPair b1 (A.step b1 symB)) :=
              mRun_snoc_step A [symA, symA, symB] symB hm_aab1 (mStep_perm_pair2 A hb s1 b1)
            exact Or.inr (Or.inl (hp1
              (t4_pair_out_finish A ha _ hm_aabb (fun e => hbb1_b1 e.symm) hb1_1 hb1_2 hbb1_1 hbb1_2)))
          . by_cases hb2_3 : A.step s2 symB = s3
            . have hbb1_2 : Not (A.step b1 symB = s2) := fun e =>
                hc.2.2.2 b1 hb1_1 hb1_2 hb1_3
                  (Or.inr (Or.inr (Or.inr (Or.inl (And.intro rfl (And.intro e (And.intro hb2_3 hb3_1))))))) hab1_2
              have hbb1_1 : Not (A.step b1 symB = s1) := fun e => hb1_3 (hb.1 b1 s3 (e.trans hb3_1.symm))
              have hbb1_b1 : Not (A.step b1 symB = b1) := fun e => hb1_1 (hb.1 b1 s1 e)
              have hm_aabb : PredEq (mRun A MEmpty [symA, symA, symB, symB]) (MPair b1 (A.step b1 symB)) :=
                mRun_snoc_step A [symA, symA, symB] symB hm_aab1 (mStep_perm_pair2 A hb s1 b1)
              exact Or.inr (Or.inl (hp1
                (t4_pair_out_finish A ha _ hm_aabb (fun e => hbb1_b1 e.symm) hb1_1 hb1_2 hbb1_1 hbb1_2)))
            . have hm_aabab : PredEq (mRun A MEmpty [symA, symA, symB, symA, symB]) (MPair s1 (A.step s2 symB)) :=
                mRun_snoc_step A [symA, symA, symB, symA] symB hm_aaba
                  (predEq_trans (mStep_perm_pair2 A hb s3 (A.step b1 symA))
                    (fun q => by rw [show A.step s3 symB = s1 from hb3_1, hab1_2]))
              have hm_aababa : PredEq (mRun A MEmpty [symA, symA, symB, symA, symB, symA])
                  (MPair s3 (A.step (A.step s2 symB) symA)) :=
                mRun_snoc_step A [symA, symA, symB, symA, symB] symA hm_aabab
                  (mStep_t4_pair_one ha (Or.inl rfl) hb2_1 hb2_2)
              have hab2_1 : Not (A.step (A.step s2 symB) symA = s1) :=
                fun e => t4_inj_ne ha hb2_3 hs31 hs32 (e.trans ha3.symm)
              have hab2_2 : Not (A.step (A.step s2 symB) symA = s2) :=
                fun e =>
                  let hne : Not (b1 = A.step s2 symB) := fun h => ha.1 (hb.1 s1 s2 h)
                  t4_inj_ne ha hne hb2_1 hb2_2 (hab1_2.trans e.symm)
              exact Or.inr (Or.inr (Or.inr (Or.inl (h_fin3a _ hm_aababa hab2_1 hab2_2))))
        . exact Or.inl (h_fin3a _ hm_aaba hab1_1 hab1_2)
      . by_cases hb3_2 : b3 = s2
        . by_cases hb1_3 : b1 = s3
          . by_cases hb2_1 : A.step s2 symB = s1
            . have ha2_1 : Not (A.step s2 symA = s1) :=
                fun e => t4_inj_ne ha (fun h => hs32 h.symm) hs31 hs32 (e.trans ha3.symm)
              have ha2_2 : Not (A.step s2 symA = s2) := fun e =>
                hc.2.2.1 (Or.inr (Or.inr (And.intro hb1_3 (And.intro hb3_2 hb2_1)))) e
              have hm_aab2 : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair s2 s3) :=
                predEq_trans hm_aab (fun q => by rw [hb3_2, hb1_3])
              have hm_aabb : PredEq (mRun A MEmpty [symA, symA, symB, symB]) (MPair s1 s2) :=
                mRun_snoc_step A [symA, symA, symB] symB hm_aab2
                  (predEq_trans (mStep_perm_pair2 A hb s2 s3)
                    (fun q => by rw [hb2_1, show A.step s3 symB = s2 from hb3_2]))
              have hm_aabba : PredEq (mRun A MEmpty [symA, symA, symB, symB, symA]) (MPair s3 (A.step s2 symA)) :=
                mRun_snoc_step A [symA, symA, symB, symB] symA hm_aabb
                  (predEq_trans (mStep_t4_pair_xy ha)
                    (fun q => by rw [show A.step s1 symA = A.step s2 symA from ha.2.2.2.1]))
              exact Or.inr (Or.inl (h_fin3a _ hm_aabba ha2_1 ha2_2))
            . have hb2_2 : Not (A.step s2 symB = s2) := fun e => hs32 (hb.1 s2 s3 (e.trans hb3_2.symm)).symm
              have hb2_3 : Not (A.step s2 symB = s3) := fun e => ha.1 (hb.1 s2 s1 (e.trans hb1_3.symm)).symm
              let s4 := A.step s2 symB
              have hm_aab2 : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair s2 s3) :=
                predEq_trans hm_aab (fun q => by rw [hb3_2, hb1_3])
              have hm_aabb : PredEq (mRun A MEmpty [symA, symA, symB, symB]) (MPair s4 s2) :=
                mRun_snoc_step A [symA, symA, symB] symB hm_aab2
                  (predEq_trans (mStep_perm_pair2 A hb s2 s3) (fun q => by rw [show A.step s3 symB = s2 from hb3_2]))
              have hm_aabba : PredEq (mRun A MEmpty [symA, symA, symB, symB, symA]) (MPair s3 (A.step s4 symA)) :=
                mRun_snoc_step A [symA, symA, symB, symB] symA hm_aabb
                  (predEq_trans (predEq_mStep A (predEq_mPair_comm s4 s2) symA)
                    (mStep_t4_pair_one ha (Or.inr rfl) hb2_1 hb2_2))
              have has4_1 : Not (A.step s4 symA = s1) := fun e => t4_inj_ne ha hb2_3 hs31 hs32 (e.trans ha3.symm)
              by_cases has4_2 : A.step s4 symA = s2
              . have hbs4_1 : Not (A.step s4 symB = s1) := fun e =>
                  hc.2.2.2 s4 hb2_1 hb2_2 hb2_3
                    (Or.inr (Or.inr (Or.inr (Or.inr (And.intro hb1_3 (And.intro hb3_2 (And.intro rfl e))))))) has4_2
                have hbs4_2 : Not (A.step s4 symB = s2) := fun e => hb2_3 (hb.1 s4 s3 (e.trans hb3_2.symm))
                have hbs4_s4 : Not (A.step s4 symB = s4) := fun e => hb2_2 (hb.1 s4 s2 e)
                have hm_aabbb : PredEq (mRun A MEmpty [symA, symA, symB, symB, symB]) (MPair (A.step s4 symB) s4) :=
                  mRun_snoc_step A [symA, symA, symB, symB] symB hm_aabb (mStep_perm_pair2 A hb s4 s2)
                exact Or.inr (Or.inr (Or.inl
                  (t4_pair_out_finish A ha _ hm_aabbb hbs4_s4 hbs4_1 hbs4_2 hb2_1 hb2_2)))
              . exact Or.inr (Or.inl (h_fin3a _ hm_aabba has4_1 has4_2))
          . have hm_aab2 : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair s2 b1) :=
              predEq_trans hm_aab (fun q => by rw [hb3_2])
            have hm_aaba : PredEq (mRun A MEmpty [symA, symA, symB, symA]) (MPair s3 (A.step b1 symA)) :=
              mRun_snoc_step A [symA, symA, symB] symA hm_aab2
                (mStep_t4_pair_one ha (Or.inr rfl) hb1_1 hb1_2)
            have hab1_1 : Not (A.step b1 symA = s1) := fun e => t4_inj_ne ha hb1_3 hs31 hs32 (e.trans ha3.symm)
            by_cases hab1_2 : A.step b1 symA = s2
            . have ha2_1 : Not (A.step s2 symA = s1) :=
                fun e => t4_inj_ne ha (fun h => hs32 h.symm) hs31 hs32 (e.trans ha3.symm)
              have ha2_2 : Not (A.step s2 symA = s2) := fun e =>
                t4_inj_ne ha (fun h => hb1_2 h.symm) hb1_1 hb1_2 (e.trans hab1_2.symm)
              by_cases hb2_1 : A.step s2 symB = s1
              . have hm_aabab : PredEq (mRun A MEmpty [symA, symA, symB, symA, symB]) (MPair s2 s1) :=
                  mRun_snoc_step A [symA, symA, symB, symA] symB hm_aaba
                    (predEq_trans (mStep_perm_pair2 A hb s3 (A.step b1 symA))
                      (fun q => by rw [show A.step s3 symB = s2 from hb3_2, hab1_2, hb2_1]))
                have hm_aababa : PredEq (mRun A MEmpty [symA, symA, symB, symA, symB, symA])
                    (MPair s3 (A.step s2 symA)) :=
                  mRun_snoc_step A [symA, symA, symB, symA, symB] symA hm_aabab
                    (predEq_trans (predEq_mStep A (predEq_mPair_comm s2 s1) symA)
                      (predEq_trans (mStep_t4_pair_xy ha)
                        (fun q => by rw [show A.step s1 symA = A.step s2 symA from ha.2.2.2.1])))
                exact Or.inr (Or.inr (Or.inr (Or.inl (h_fin3a _ hm_aababa ha2_1 ha2_2))))
              . have hb2_2 : Not (A.step s2 symB = s2) := fun e => hs32 (hb.1 s2 s3 (e.trans hb3_2.symm)).symm
                by_cases hb2_3 : A.step s2 symB = s3
                . have hbb1_1 : Not (A.step b1 symB = s1) := fun e =>
                    hc.2.2.2 b1 hb1_1 hb1_2 hb1_3
                      (Or.inr (Or.inr (Or.inl (And.intro rfl (And.intro e (And.intro hb2_3 hb3_2)))))) hab1_2
                  have hbb1_2 : Not (A.step b1 symB = s2) := fun e => hb1_3 (hb.1 b1 s3 (e.trans hb3_2.symm))
                  have hbb1_3 : Not (A.step b1 symB = s3) := fun e => hb1_2 (hb.1 b1 s2 (e.trans hb2_3.symm))
                  have hm_aabb : PredEq (mRun A MEmpty [symA, symA, symB, symB]) (MPair s3 (A.step b1 symB)) :=
                    mRun_snoc_step A [symA, symA, symB] symB hm_aab2
                      (predEq_trans (mStep_perm_pair2 A hb s2 b1) (fun q => by rw [hb2_3]))
                  exact Or.inr (Or.inl (hp1
                    (t4_pair_out_finish A ha _ hm_aabb (fun e => hbb1_3 e.symm) hs31 hs32 hbb1_1 hbb1_2)))
                . have hbb1_2 : Not (A.step b1 symB = s2) := fun e => hb1_3 (hb.1 b1 s3 (e.trans hb3_2.symm))
                  have hbb1_b2 : Not (A.step s2 symB = A.step b1 symB) := perm_ne hb (fun h => hb1_2 h.symm)
                  by_cases hbb1_1 : A.step b1 symB = s1
                  . have hm_aabb : PredEq (mRun A MEmpty [symA, symA, symB, symB]) (MPair s1 (A.step s2 symB)) :=
                      mRun_snoc_step A [symA, symA, symB] symB hm_aab2
                        (predEq_trans (mStep_perm_pair2 A hb s2 b1) (fun q => by rw [hbb1_1]; exact MPair_symm _ s1 q))
                    have hm_aabba : PredEq (mRun A MEmpty [symA, symA, symB, symB, symA])
                        (MPair s3 (A.step (A.step s2 symB) symA)) :=
                      mRun_snoc_step A [symA, symA, symB, symB] symA hm_aabb
                        (mStep_t4_pair_one ha (Or.inl rfl) hb2_1 hb2_2)
                    have hab2_1 : Not (A.step (A.step s2 symB) symA = s1) :=
                      fun e => t4_inj_ne ha hb2_3 hs31 hs32 (e.trans ha3.symm)
                    have hab2_2 : Not (A.step (A.step s2 symB) symA = s2) :=
                      fun e =>
                        let hne : Not (b1 = A.step s2 symB) := fun h => ha.1 (hb.1 s1 s2 h)
                        t4_inj_ne ha hne hb2_1 hb2_2 (hab1_2.trans e.symm)
                    exact Or.inr (Or.inl (h_fin3a _ hm_aabba hab2_1 hab2_2))
                  . have hm_aabb : PredEq (mRun A MEmpty [symA, symA, symB, symB])
                        (MPair (A.step s2 symB) (A.step b1 symB)) :=
                      mRun_snoc_step A [symA, symA, symB] symB hm_aab2 (mStep_perm_pair2 A hb s2 b1)
                    exact Or.inr (Or.inl (hp1
                      (t4_pair_out_finish A ha _ hm_aabb hbb1_b2 hb2_1 hb2_2 hbb1_1 hbb1_2)))
            . exact Or.inl (h_fin3a _ hm_aaba hab1_1 hab1_2)
        . exact Or.inl (hp0 (t4_pair_out_finish A ha _ hm_aab (fun e => hb13 e.symm) hb3_1 hb3_2 hb1_1 hb1_2))

/-- Proposition 11: a proper `(4, p)`-automaton is `3`-compressible iff `Prop11Cond` holds. -/
theorem prop11_iff (A : BinSemiAut) {s1 s2 s3 : A.Q}
    (ha : IsType4 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsPerm (fun q => A.step q symB)) :
    IsKCompressible A 3 <-> Prop11Cond A s1 s2 s3 := by
  refine Iff.intro (fun hcomp => ?_) (fun hcond => ?_)
  . refine Classical.byContradiction (fun hnot => ?_)
    by_cases h1 : SetPairEq (A.step s1 symB) (A.step s3 symB) s1 s3
    . exact prop11_neg_1 A ha hb h1 hcomp
    . by_cases h2 : A.step s1 symB = s2 /\ A.step s2 symB = s1 /\ A.step s3 symB = s3
      . exact prop11_neg_2 A ha hb h2.1 h2.2.1 h2.2.2 hcomp
      . by_cases h3 : ((A.step s1 symB = s1 /\ A.step s2 symB = s3 /\ A.step s3 symB = s2) \/
            (A.step s1 symB = s2 /\ A.step s2 symB = s3 /\ A.step s3 symB = s1) \/
            (A.step s1 symB = s3 /\ A.step s3 symB = s2 /\ A.step s2 symB = s1)) ->
            Not (A.step s2 symA = s2)
        . have h4 : Not (forall s4 : A.Q, Not (s4 = s1) -> Not (s4 = s2) -> Not (s4 = s3) ->
              ((A.step s1 symB = s1 /\ A.step s2 symB = s2 /\ A.step s3 symB = s4 /\ A.step s4 symB = s3) \/
               (A.step s1 symB = s2 /\ A.step s2 symB = s1 /\ A.step s3 symB = s4 /\ A.step s4 symB = s3) \/
               (A.step s1 symB = s4 /\ A.step s4 symB = s1 /\ A.step s2 symB = s3 /\ A.step s3 symB = s2) \/
               (A.step s1 symB = s4 /\ A.step s4 symB = s2 /\ A.step s2 symB = s3 /\ A.step s3 symB = s1) \/
               (A.step s1 symB = s3 /\ A.step s3 symB = s2 /\ A.step s2 symB = s4 /\ A.step s4 symB = s1)) ->
              Not (A.step s4 symA = s2)) :=
            fun h4ok => hnot (And.intro h1 (And.intro h2 (And.intro h3 h4ok)))
          cases Classical.not_forall.mp h4 with
          | intro s4 hs4 =>
            have p1 := Classical.not_imp.mp hs4
            have p2 := Classical.not_imp.mp p1.2
            have p3 := Classical.not_imp.mp p2.2
            have p4 := Classical.not_imp.mp p3.2
            exact prop11_neg_4 A ha hb p1.1 p2.1 p3.1 p4.1 (Classical.not_not.mp p4.2) hcomp
        . have p1 := Classical.not_imp.mp h3
          exact prop11_neg_3 A ha hb p1.1 (Classical.not_not.mp p1.2) hcomp
  . rcases prop11_words A ha hb hcond with h | h | h | h | h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h

end PNP.CherubiniFL17
