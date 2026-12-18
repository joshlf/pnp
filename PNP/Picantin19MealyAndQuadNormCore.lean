/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LhoteMS19SemigroupCore
import PNP.BaudruDLMRT22RationallyAdditiveCore

/-!
# Mealy Automata, Automaton Semigroups, and Quadratic Normalisations (Picantin 2019)

This module builds the zero-Mathlib algebraic foundations for Matthieu Picantin,
*"Automatic Semigroups vs Automaton Semigroups"* (*ICALP 2019*, LIPIcs Vol. 132, Art. 124,
pp. 124:1-124:15, `doi:10.4230/LIPIcs.ICALP.2019.124`; full version `arXiv:1609.09364v5`,
`doi:10.48550/arXiv.1609.09364`):

1. **Finite Maps and Length-Preserving Prefix Endomorphisms (`EndLen`):**
   - `FinMap k` table representation of finite maps `Fin k -> Fin k` with `FinType`.
   - `EndLen Sigma L`: the finite semigroup `End_{len}(Sigma^{<= L})` of length-preserving
     endomorphisms on words of length at most `L`.
2. **Complete Mealy Automata and Duality (`Definition 1`, `Definition 2`):**
   - `MealyAuto Q Sigma` with dual `MealyAuto.dual` satisfying `A.dual.dual = A`.
   - Left-to-right word action `sigmaWord : List Q -> List Sigma -> List Sigma` forming a
     monoid homomorphism into `End(Sigma^*)^{op}`, dual `tauWord`, and the full
     cross-diagram input-concatenation decomposition.
   - Generated automaton monoid `AutomatonMonoid A` and semigroup `AutomatonSemigroup A`,
     with a constructive zero-black-box proof of residual finiteness via `EndLen`.
3. **Normalisations, Quadratic Normalisations, and Breadth (`Definitions 4-6` / `5-7`):**
   - `Normalisation Q`, `QuadNorm Q`, `CondOne` (`(1)`), `CondDiamond` (`(diamond)`), and
     breadth `(d, p)`.
   - Two-cycle lemma: any quadratic normalisation with `N_{121} = N_{2121}` satisfies
     `N_{121} = N` on `Q^3`, hence `p <= 3` and `CondDiamond`.
   - Constructive extension theorem (`QuadNorm.ofCondDiamond`): any idempotent length-two map
     satisfying `CondDiamond` extends via right-to-left insertion to a full `QuadNorm Q`.
   - Quotient congruence `EqN1` (`Q^* / equiv_{N,1}`) for monoids under `CondOne`.
-/

set_option autoImplicit false

namespace PNP.Picantin19

/-! ## Section 1: Pure-Init Helpers, Word Enumerations, and `EndLen` -/

/-- Reduce an `if`-expression when its condition holds. -/
theorem ite_true_of {alpha : Type} {P : Prop} [d : Decidable P] (h : P) (a b : alpha) :
    (if P then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

/-- Reduce an `if`-expression when its condition fails. -/
theorem ite_false_of {alpha : Type} {P : Prop} [d : Decidable P] (h : Not P) (a b : alpha) :
    (if P then a else b) = b := by
  cases d with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

/-- Reduce a `dite`-expression when its condition holds. -/
theorem dite_true_of {alpha : Type} {P : Prop} [d : Decidable P] (h : P)
    (a : P -> alpha) (b : Not P -> alpha) :
    (if hp : P then a hp else b hp) = a h := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

/-- Reduce a `dite`-expression when its condition fails. -/
theorem dite_false_of {alpha : Type} {P : Prop} [d : Decidable P] (h : Not P)
    (a : P -> alpha) (b : Not P -> alpha) :
    (if hp : P then a hp else b hp) = b h := by
  cases d with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private def quotLift2 {alpha beta : Type} {sa : Setoid alpha}
    (f : alpha -> alpha -> beta)
    (h : forall a1 b1 a2 b2 : alpha, sa.r a1 a2 -> sa.r b1 b2 -> f a1 b1 = f a2 b2) :
    Quotient sa -> Quotient sa -> beta :=
  Quotient.lift
    (fun a => Quotient.lift (fun b => f a b)
      (fun b1 b2 hb => h a b1 a b2 (sa.iseqv.refl a) hb))
    (fun a1 a2 ha => funext (fun q =>
      @Quotient.ind alpha sa
        (fun q0 => Quotient.lift (fun b0 => f a1 b0)
            (fun b1 b2 hb => h a1 b1 a1 b2 (sa.iseqv.refl a1) hb) q0 =
          Quotient.lift (fun b0 => f a2 b0)
            (fun b1 b2 hb => h a2 b1 a2 b2 (sa.iseqv.refl a2) hb) q0)
        (fun b => h a1 b a2 b ha (sa.iseqv.refl b))
        q))

/-- Convert a `LhoteMS19.FinType` to a `Baudru21.FinAlpha`. -/
@[instance_reducible]
def finAlphaOfFinType {alpha : Type} (F : LhoteMS19.FinType alpha) : Baudru21.FinAlpha alpha where
  univ := F.elems
  mem_univ := F.complete
  nodup_univ := F.nodup

/-- Convert a `Baudru21.FinAlpha` to a `LhoteMS19.FinType`. -/
@[instance_reducible]
def finTypeOfFinAlpha {alpha : Type} (F : Baudru21.FinAlpha alpha) : LhoteMS19.FinType alpha where
  elems := F.univ
  nodup := F.nodup_univ
  complete := F.mem_univ

/-- Enumerate all words of exact length `n` over an element list `elems`. -/
def wordsOfLen {alpha : Type} (elems : List alpha) : Nat -> List (List alpha)
  | 0 => [[]]
  | n + 1 => elems.flatMap (fun a => (wordsOfLen elems n).map (fun w => a :: w))

/-- Every word in `wordsOfLen elems n` has length `n`. -/
theorem length_mem_wordsOfLen {alpha : Type} (elems : List alpha) :
    forall (n : Nat) (w : List alpha), Membership.mem (wordsOfLen elems n) w -> w.length = n
  | 0, w, hw => by
      simp only [wordsOfLen, List.mem_singleton] at hw
      subst hw
      rfl
  | n + 1, w, hw => by
      simp only [wordsOfLen, List.mem_flatMap, List.mem_map] at hw
      match hw with
      | Exists.intro a (And.intro _ (Exists.intro w' (And.intro hw' heq))) =>
        rw [<- heq, List.length_cons, length_mem_wordsOfLen elems n w' hw']

/-- Completeness of `wordsOfLen` when `elems` covers `alpha`. -/
theorem mem_wordsOfLen_of_length {alpha : Type} {elems : List alpha}
    (hcomp : forall a : alpha, Membership.mem elems a) :
    forall (n : Nat) (w : List alpha), w.length = n -> Membership.mem (wordsOfLen elems n) w
  | 0, [], _ => by simp [wordsOfLen]
  | 0, _ :: _, h => by cases h
  | n + 1, [], h => by cases h
  | n + 1, a :: w, h => by
      simp only [wordsOfLen, List.mem_flatMap, List.mem_map]
      refine Exists.intro a (And.intro (hcomp a) (Exists.intro w (And.intro ?_ rfl)))
      exact mem_wordsOfLen_of_length hcomp n w (Nat.succ.inj h)

/-- Duplicate-freeness of `wordsOfLen` when `elems` is `Nodup`. -/
theorem wordsOfLen_nodup {alpha : Type} {elems : List alpha} (hnd : elems.Nodup) :
    forall n : Nat, (wordsOfLen elems n).Nodup
  | 0 => by simp [wordsOfLen]
  | n + 1 => by
      simp only [wordsOfLen]
      apply LhoteMS19.nodup_flatMap_disjoint hnd
      . intro a _
        exact LhoteMS19.nodup_map_inj (fun _ _ h => (List.cons.inj h).2) (wordsOfLen_nodup hnd n)
      . intro a1 a2 _ _ hne w hw1 hw2
        simp only [List.mem_map] at hw1 hw2
        match hw1, hw2 with
        | Exists.intro _ (And.intro _ h1), Exists.intro _ (And.intro _ h2) =>
          rw [<- h1] at h2
          exact hne (List.cons.inj h2).1.symm

/-- Enumerate all words over `elems` of length at most `L`. -/
def wordsLe {alpha : Type} (elems : List alpha) : Nat -> List (List alpha)
  | 0 => wordsOfLen elems 0
  | L + 1 => wordsLe elems L ++ wordsOfLen elems (L + 1)

/-- `wordsLe elems L` contains precisely words of length `<= L` when `elems` is complete. -/
theorem mem_wordsLe_iff {alpha : Type} {elems : List alpha}
    (hcomp : forall a : alpha, Membership.mem elems a) :
    forall (L : Nat) (w : List alpha), Membership.mem (wordsLe elems L) w <-> w.length <= L
  | 0, w => by
      constructor
      . intro hw
        exact Nat.le_of_eq (length_mem_wordsOfLen elems 0 w hw)
      . intro hle
        exact mem_wordsOfLen_of_length hcomp 0 w (Nat.eq_zero_of_le_zero hle)
  | L + 1, w => by
      simp only [wordsLe, List.mem_append]
      rw [mem_wordsLe_iff hcomp L w]
      constructor
      . intro hw
        cases hw with
        | inl hle => exact Nat.le_trans hle (Nat.le_succ L)
        | inr hlen => exact Nat.le_of_eq (length_mem_wordsOfLen elems (L + 1) w hlen)
      . intro hle
        cases Nat.eq_or_lt_of_le hle with
        | inl heq => exact Or.inr (mem_wordsOfLen_of_length hcomp (L + 1) w heq)
        | inr hlt => exact Or.inl (Nat.lt_succ_iff.mp hlt)

/-- Duplicate-freeness of `wordsLe` when `elems` is `Nodup`. -/
theorem wordsLe_nodup {alpha : Type} {elems : List alpha} (hnd : elems.Nodup) :
    forall L : Nat, (wordsLe elems L).Nodup
  | 0 => wordsOfLen_nodup hnd 0
  | L + 1 => by
      simp only [wordsLe]
      apply List.nodup_append.mpr
      refine And.intro (wordsLe_nodup hnd L) (And.intro (wordsOfLen_nodup hnd (L + 1)) ?_)
      intro w1 hw1 w2 hw2 heq
      subst heq
      have hl : w1.length <= L := by
        clear hw2
        induction L with
        | zero => exact Nat.le_of_eq (length_mem_wordsOfLen elems 0 w1 hw1)
        | succ m ih =>
            simp only [wordsLe, List.mem_append] at hw1
            cases hw1 with
            | inl ha => exact Nat.le_trans (ih ha) (Nat.le_succ m)
            | inr hb => exact Nat.le_of_eq (length_mem_wordsOfLen elems (m + 1) w1 hb)
      have heq1 := length_mem_wordsOfLen elems (L + 1) w1 hw2
      rw [heq1] at hl
      exact Nat.not_succ_le_self L hl

/-- Dependent enumeration of all `n`-element lists over `Fin m`. -/
def allFinVecs (m : Nat) : (n : Nat) -> List { xs : List (Fin m) // xs.length = n }
  | 0 => [Subtype.mk [] rfl]
  | n + 1 =>
      (List.finRange m).flatMap (fun a =>
        (allFinVecs m n).map (fun v => Subtype.mk (a :: v.1) (congrArg Nat.succ v.2)))

/-- `allFinVecs m n` is duplicate-free. -/
theorem allFinVecs_nodup (m : Nat) : forall n : Nat, (allFinVecs m n).Nodup
  | 0 => by simp [allFinVecs]
  | n + 1 => by
      simp only [allFinVecs]
      apply LhoteMS19.nodup_flatMap_disjoint (List.nodup_finRange m)
      . intro a _
        exact LhoteMS19.nodup_map_inj
          (fun v1 v2 h => Subtype.ext (List.cons.inj (congrArg Subtype.val h)).2)
          (allFinVecs_nodup m n)
      . intro a1 a2 _ _ hne v hv1 hv2
        simp only [List.mem_map] at hv1 hv2
        match hv1, hv2 with
        | Exists.intro _ (And.intro _ h1), Exists.intro _ (And.intro _ h2) =>
          have hcons : Subtype.val v = Subtype.val v := rfl
          rw [<- h1] at h2
          exact hne (List.cons.inj (congrArg Subtype.val h2)).1.symm

/-- Every length-`n` list of `Fin m` appears in `allFinVecs m n`. -/
theorem mem_allFinVecs (m : Nat) :
    forall (n : Nat) (v : { xs : List (Fin m) // xs.length = n }),
      Membership.mem (allFinVecs m n) v
  | 0, Subtype.mk [] _ => by simp [allFinVecs]
  | 0, Subtype.mk (_ :: _) h => by cases h
  | n + 1, Subtype.mk [] h => by cases h
  | n + 1, Subtype.mk (a :: xs) h => by
      simp only [allFinVecs, List.mem_flatMap, List.mem_map]
      refine Exists.intro a (And.intro (List.mem_finRange a) ?_)
      refine Exists.intro (Subtype.mk xs (Nat.succ.inj h)) ?_
      exact And.intro (mem_allFinVecs m n (Subtype.mk xs (Nat.succ.inj h))) rfl

/-- Finite table representing a function `Fin k -> Fin k`. -/
abbrev FinMap (k : Nat) : Type := { xs : List (Fin k) // xs.length = k }

/-- `FinType` instance for `FinMap k`. -/
instance instFinTypeFinMap (k : Nat) : LhoteMS19.FinType (FinMap k) where
  elems := allFinVecs k k
  nodup := allFinVecs_nodup k k
  complete := mem_allFinVecs k k

/-- Apply a `FinMap k` table at index `i : Fin k`. -/
def FinMap.apply {k : Nat} (f : FinMap k) (i : Fin k) : Fin k :=
  f.1[i.val]'(by rw [f.2]; exact i.isLt)

/-- Build a `FinMap k` from a function `Fin k -> Fin k`. -/
def FinMap.ofFn {k : Nat} (f : Fin k -> Fin k) : FinMap k :=
  Subtype.mk ((List.finRange k).map f) (by simp)

/-- Evaluating `FinMap.ofFn f` at `i` yields `f i`. -/
theorem FinMap.ofFn_apply {k : Nat} (f : Fin k -> Fin k) (i : Fin k) :
    (FinMap.ofFn f).apply i = f i := by
  simp [FinMap.apply, FinMap.ofFn]

/-- Extensionality for `FinMap k`. -/
theorem FinMap.ext {k : Nat} {f g : FinMap k}
    (h : forall i : Fin k, f.apply i = g.apply i) : f = g := by
  apply Subtype.ext
  apply List.ext_getElem (by rw [f.2, g.2])
  intro i hi1 hi2
  exact h (Fin.mk i (by rw [<- f.2]; exact hi1))

/-- Identity `FinMap k`. -/
def FinMap.id (k : Nat) : FinMap k := FinMap.ofFn (fun i => i)

/-- Left-to-right composition `(f * g)(i) = g(f(i))` on `FinMap k`. -/
def FinMap.comp {k : Nat} (f g : FinMap k) : FinMap k :=
  FinMap.ofFn (fun i => g.apply (f.apply i))

/-- Left-to-right composition on `FinMap k` is associative. -/
theorem FinMap.comp_assoc {k : Nat} (f g h : FinMap k) :
    FinMap.comp (FinMap.comp f g) h = FinMap.comp f (FinMap.comp g h) := by
  apply FinMap.ext
  intro i
  simp [FinMap.comp, FinMap.ofFn_apply]

/-- `FinMap.id k` is a left identity for `FinMap.comp`. -/
theorem FinMap.id_comp {k : Nat} (f : FinMap k) : FinMap.comp (FinMap.id k) f = f := by
  apply FinMap.ext
  intro i
  simp [FinMap.comp, FinMap.id, FinMap.ofFn_apply]

/-- `FinMap.id k` is a right identity for `FinMap.comp`. -/
theorem FinMap.comp_id {k : Nat} (f : FinMap k) : FinMap.comp f (FinMap.id k) = f := by
  apply FinMap.ext
  intro i
  simp [FinMap.comp, FinMap.id, FinMap.ofFn_apply]

/-- The finite semigroup of all maps `Fin k -> Fin k` when `k > 0`. -/
def finMapSemigroup (k : Nat) : LhoteMS19.FinSemigroup where
  carrier := FinMap k
  decEq := inferInstance
  fin := instFinTypeFinMap k
  mul := FinMap.comp
  mul_assoc := FinMap.comp_assoc
  nonempty := by
    intro hnil
    have hmem := (instFinTypeFinMap k).complete (FinMap.id k)
    rw [hnil] at hmem
    exact List.not_mem_nil hmem

/-- Boolean predicate testing whether `f : FinMap W.length` preserves word lengths in `W`. -/
def isLenPreservingBool {alpha : Type} (W : List (List alpha)) (f : FinMap W.length) : Bool :=
  (List.finRange W.length).all (fun i => decide ((W[(f.apply i).val]).length = (W[i.val]).length))

/-- Prop-level length-preservation predicate for `f : FinMap W.length`. -/
def IsLenPreserving {alpha : Type} (W : List (List alpha)) (f : FinMap W.length) : Prop :=
  isLenPreservingBool W f = true

/-- Decidability of `IsLenPreserving`. -/
instance instDecidableIsLenPreserving {alpha : Type} (W : List (List alpha)) :
    DecidablePred (IsLenPreserving W) :=
  fun f => inferInstanceAs (Decidable (isLenPreservingBool W f = true))

/-- Equivalent universal characterization of `IsLenPreserving`. -/
theorem isLenPreserving_iff {alpha : Type} (W : List (List alpha)) (f : FinMap W.length) :
    IsLenPreserving W f <-> forall i : Fin W.length, (W[(f.apply i).val]).length = (W[i.val]).length := by
  simp only [IsLenPreserving, isLenPreservingBool, List.all_eq_true, decide_eq_true_eq]
  constructor
  . intro h i
    exact h i (List.mem_finRange i)
  . intro h i _
    exact h i

/-- `FinMap.id` preserves lengths. -/
theorem isLenPreserving_id {alpha : Type} (W : List (List alpha)) :
    IsLenPreserving W (FinMap.id W.length) := by
  rw [isLenPreserving_iff]
  intro i
  simp [FinMap.id, FinMap.ofFn_apply]

/-- `IsLenPreserving` is closed under `FinMap.comp`. -/
theorem isLenPreserving_comp {alpha : Type} (W : List (List alpha)) {f g : FinMap W.length}
    (hf : IsLenPreserving W f) (hg : IsLenPreserving W g) :
    IsLenPreserving W (FinMap.comp f g) := by
  rw [isLenPreserving_iff] at hf hg
  rw [isLenPreserving_iff]
  intro i
  simp only [FinMap.comp, FinMap.ofFn_apply]
  exact (hg (f.apply i)).trans (hf i)

/-- The finite semigroup `End_{len}(Sigma^{<= L})` of length-preserving endomorphisms. -/
def EndLen (Sigma : Type) [LhoteMS19.FinType Sigma] (L : Nat) : LhoteMS19.FinSemigroup :=
  let W := wordsLe (LhoteMS19.FinType.elems : List Sigma) L
  @LhoteMS19.subFinSemigroup (finMapSemigroup W.length) (IsLenPreserving W)
    (instDecidableIsLenPreserving W)
    (fun _ _ ha hb => isLenPreserving_comp W ha hb)
    (Exists.intro (FinMap.id W.length) (isLenPreserving_id W))

/-- Locate the index of a word `w` in `W` when `w` is a member of `W`. -/
def findWordIdx {alpha : Type} [DecidableEq alpha] :
    (W : List alpha) -> (w : alpha) -> Membership.mem W w -> Fin W.length
  | [], _, hw => False.elim (List.not_mem_nil hw)
  | a :: W, w, hw =>
      if heq : a = w then
        Fin.mk 0 (Nat.zero_lt_succ W.length)
      else
        let hmem : Membership.mem W w :=
          (List.mem_cons.mp hw).resolve_left (fun h => heq h.symm)
        (findWordIdx W w hmem).succ

private theorem findWordIdx_eq_left {alpha : Type} [DecidableEq alpha] (a : alpha)
    (W : List alpha) (w : alpha) (hw : Membership.mem (a :: W) w) (h : a = w) :
    findWordIdx (a :: W) w hw = Fin.mk 0 (Nat.zero_lt_succ W.length) := by
  simp only [findWordIdx]
  exact dite_true_of h _ _

private theorem findWordIdx_eq_right {alpha : Type} [DecidableEq alpha] (a : alpha)
    (W : List alpha) (w : alpha) (hw : Membership.mem (a :: W) w) (h : Not (a = w)) :
    findWordIdx (a :: W) w hw =
      (findWordIdx W w ((List.mem_cons.mp hw).resolve_left (fun h0 => h h0.symm))).succ := by
  simp only [findWordIdx]
  exact dite_false_of h _ _

/-- Indexing into `W` at `findWordIdx W w hw` recovers `w`. -/
theorem getElem_findWordIdx {alpha : Type} [dec : DecidableEq alpha] :
    forall (W : List alpha) (w : alpha) (hw : Membership.mem W w),
      W[(findWordIdx W w hw).val] = w
  | [], _, hw => False.elim (List.not_mem_nil hw)
  | a :: W, w, hw =>
      match dec a w with
      | isTrue heq => by
          have hi : findWordIdx (a :: W) w hw = Fin.mk 0 (Nat.zero_lt_succ W.length) :=
            findWordIdx_eq_left a W w hw heq
          have hg : (a :: W)[(findWordIdx (a :: W) w hw).val] =
              (a :: W)[(Fin.mk 0 (Nat.zero_lt_succ W.length) : Fin (a :: W).length).val] :=
            congrArg (fun j : Fin (a :: W).length => (a :: W)[j.val]) hi
          exact hg.trans heq
      | isFalse hne => by
          have hi := findWordIdx_eq_right a W w hw hne
          have hg : (a :: W)[(findWordIdx (a :: W) w hw).val] =
              W[(findWordIdx W w ((List.mem_cons.mp hw).resolve_left (fun h0 => hne h0.symm))).val] :=
            congrArg (fun j : Fin (a :: W).length => (a :: W)[j.val]) hi
          exact hg.trans (getElem_findWordIdx W w _)

/-- Recover the index of `W[i]` under `findWordIdx` when `W` is `Nodup`. -/
theorem findWordIdx_getElem {alpha : Type} [DecidableEq alpha] :
    forall {W : List alpha}, W.Nodup -> forall (i : Fin W.length)
      (hm : Membership.mem W W[i.val]), findWordIdx W W[i.val] hm = i
  | [], _, Fin.mk _ h, _ => False.elim (Nat.not_lt_zero _ h)
  | a :: W, _, Fin.mk 0 _, hm =>
      findWordIdx_eq_left a W (a :: W)[0] hm rfl
  | a :: W, hnd, Fin.mk (k + 1) hk, hm => by
      have hp := List.nodup_cons.mp hnd
      have hklt : k < W.length := Nat.lt_of_succ_lt_succ hk
      have hne : Not (a = W[k]'hklt) := fun h => hp.1 (by rw [h]; exact List.getElem_mem hklt)
      exact (findWordIdx_eq_right a W (a :: W)[k + 1] hm hne).trans
        (congrArg Fin.succ (findWordIdx_getElem hp.2 (Fin.mk k hklt) _))

/-! ## Section 2: Complete Mealy Automata, Dual, and Cross-Diagrams (`Def 1`, `Def 2`) -/

/-- A complete deterministic Mealy automaton `(Q, Sigma, tau, sigma)` (`Definition 1`). -/
structure MealyAuto (Q Sigma : Type) where
  tau : Sigma -> Q -> Q
  sigma : Q -> Sigma -> Sigma

/-- The dual Mealy automaton `d(A) = (Sigma, Q, sigma, tau)` swapping states and letters. -/
def MealyAuto.dual {Q Sigma : Type} (A : MealyAuto Q Sigma) : MealyAuto Sigma Q where
  tau := A.sigma
  sigma := A.tau

/-- Duality on Mealy automata is strictly involutive (`d(d(A)) = A`). -/
theorem MealyAuto.dual_dual {Q Sigma : Type} (A : MealyAuto Q Sigma) :
    A.dual.dual = A := rfl

/-- Single-state production function `sigma_x : Sigma^* -> Sigma^*`. -/
def sigmaLetter {Q Sigma : Type} (A : MealyAuto Q Sigma) : Q -> List Sigma -> List Sigma
  | _, [] => []
  | x, i :: s => A.sigma x i :: sigmaLetter A (A.tau i x) s

/-- State transition run `tau_s(x)` along input word `s : List Sigma`. -/
def tauRun {Q Sigma : Type} (A : MealyAuto Q Sigma) : Q -> List Sigma -> Q
  | x, [] => x
  | x, i :: s => tauRun A (A.tau i x) s

/-- `sigmaLetter` preserves word length. -/
theorem sigmaLetter_length {Q Sigma : Type} (A : MealyAuto Q Sigma) :
    forall (x : Q) (s : List Sigma), (sigmaLetter A x s).length = s.length
  | _, [] => rfl
  | x, i :: s => by
      simp only [sigmaLetter, List.length_cons]
      exact congrArg Nat.succ (sigmaLetter_length A (A.tau i x) s)

/-- `tauRun` decomposes over input concatenation. -/
theorem tauRun_append {Q Sigma : Type} (A : MealyAuto Q Sigma) :
    forall (x : Q) (u v : List Sigma), tauRun A x (u ++ v) = tauRun A (tauRun A x u) v
  | _, [], _ => rfl
  | x, i :: u, v => tauRun_append A (A.tau i x) u v

/-- `sigmaLetter` decomposes over input concatenation via `tauRun`. -/
theorem sigmaLetter_append {Q Sigma : Type} (A : MealyAuto Q Sigma) :
    forall (x : Q) (u v : List Sigma),
      sigmaLetter A x (u ++ v) = sigmaLetter A x u ++ sigmaLetter A (tauRun A x u) v
  | _, [], _ => rfl
  | x, i :: u, v => by
      simp only [List.cons_append, sigmaLetter, tauRun]
      exact congrArg (fun t => A.sigma x i :: t) (sigmaLetter_append A (A.tau i x) u v)

/-- Left-to-right word action `sigma_{x_1 ... x_n} = sigma_{x_n} o ... o sigma_{x_1}`
    (`End(Sigma^*)^{op}`). -/
def sigmaWord {Q Sigma : Type} (A : MealyAuto Q Sigma) : List Q -> List Sigma -> List Sigma
  | [], s => s
  | x :: w, s => sigmaWord A w (sigmaLetter A x s)

/-- `sigmaWord` on the empty state word is the identity. -/
theorem sigmaWord_nil {Q Sigma : Type} (A : MealyAuto Q Sigma) (s : List Sigma) :
    sigmaWord A [] s = s := rfl

/-- `sigmaWord` on a singleton `[x]` coincides with `sigmaLetter A x`. -/
theorem sigmaWord_singleton {Q Sigma : Type} (A : MealyAuto Q Sigma) (x : Q) (s : List Sigma) :
    sigmaWord A [x] s = sigmaLetter A x s := rfl

/-- `sigmaWord` on `[]` input returns `[]`. -/
theorem sigmaWord_nil_input {Q Sigma : Type} (A : MealyAuto Q Sigma) :
    forall w : List Q, sigmaWord A w [] = []
  | [] => rfl
  | x :: w => by simp [sigmaWord, sigmaLetter, sigmaWord_nil_input A w]

/-- Left-to-right composition law: `sigma_{u ++ v}(s) = sigma_v(sigma_u(s))`. -/
theorem sigmaWord_append {Q Sigma : Type} (A : MealyAuto Q Sigma) :
    forall (u v : List Q) (s : List Sigma),
      sigmaWord A (u ++ v) s = sigmaWord A v (sigmaWord A u s)
  | [], _, _ => rfl
  | x :: u, v, s => sigmaWord_append A u v (sigmaLetter A x s)

/-- `sigmaWord` preserves word length. -/
theorem sigmaWord_length {Q Sigma : Type} (A : MealyAuto Q Sigma) :
    forall (w : List Q) (s : List Sigma), (sigmaWord A w s).length = s.length
  | [], _ => rfl
  | x :: w, s => by
      simp only [sigmaWord]
      exact (sigmaWord_length A w (sigmaLetter A x s)).trans (sigmaLetter_length A x s)

/-- Dual single-letter transition action `tau_i = sigmaLetter A.dual i : Q^* -> Q^*`. -/
def tauLetter {Q Sigma : Type} (A : MealyAuto Q Sigma) (i : Sigma) (w : List Q) : List Q :=
  sigmaLetter A.dual i w

/-- Dual word action `tau_s = sigmaWord A.dual s : Q^* -> Q^*`. -/
def tauWord {Q Sigma : Type} (A : MealyAuto Q Sigma) (s : List Sigma) (w : List Q) : List Q :=
  sigmaWord A.dual s w

/-- `tauWord` satisfies left-to-right composition over `s = u ++ v`. -/
theorem tauWord_append {Q Sigma : Type} (A : MealyAuto Q Sigma)
    (u v : List Sigma) (w : List Q) :
    tauWord A (u ++ v) w = tauWord A v (tauWord A u w) :=
  sigmaWord_append A.dual u v w

/-- `tauWord` preserves state-word length. -/
theorem tauWord_length {Q Sigma : Type} (A : MealyAuto Q Sigma)
    (s : List Sigma) (w : List Q) : (tauWord A s w).length = w.length :=
  sigmaWord_length A.dual s w

/-- Cross-diagram single-letter split for `sigmaWord`. -/
theorem sigmaWord_cons_input {Q Sigma : Type} (A : MealyAuto Q Sigma) :
    forall (w : List Q) (i : Sigma) (s : List Sigma),
      sigmaWord A w (i :: s) = sigmaWord A w [i] ++ sigmaWord A (tauLetter A i w) s
  | [], i, s => rfl
  | x :: w, i, s => by
      simp only [sigmaWord, sigmaLetter, tauLetter, MealyAuto.dual]
      exact sigmaWord_cons_input A w (A.sigma x i) (sigmaLetter A (A.tau i x) s)

/-- Cross-diagram input-concatenation decomposition:
    `sigma_w(u ++ v) = sigma_w(u) ++ sigma_{tau_u(w)}(v)`. -/
theorem sigmaWord_input_append {Q Sigma : Type} (A : MealyAuto Q Sigma) :
    forall (u v : List Sigma) (w : List Q),
      sigmaWord A w (u ++ v) = sigmaWord A w u ++ sigmaWord A (tauWord A u w) v
  | [], v, w => by simp [sigmaWord_nil_input, tauWord, sigmaWord]
  | i :: u, v, w => by
      simp only [List.cons_append, tauWord, sigmaWord]
      rw [sigmaWord_cons_input A w i (u ++ v)]
      rw [sigmaWord_input_append A u v (tauLetter A i w)]
      rw [sigmaWord_cons_input A w i u, List.append_assoc]
      rfl

/-- `sigmaWord A w` is prefix-preserving. -/
theorem sigmaWord_prefix {Q Sigma : Type} (A : MealyAuto Q Sigma)
    (w : List Q) (u v : List Sigma) :
    Exists fun z : List Sigma => sigmaWord A w (u ++ v) = sigmaWord A w u ++ z :=
  Exists.intro (sigmaWord A (tauWord A u w) v) (sigmaWord_input_append A u v w)

/-! ## Section 3: Automaton Semigroup `<A>^+`, Monoid `<A>_+^1`, and Residual Finiteness -/

/-- Extensional equality of induced actions on `List Sigma`. -/
def ActionEq {Q Sigma : Type} (A : MealyAuto Q Sigma) (u v : List Q) : Prop :=
  forall s : List Sigma, sigmaWord A u s = sigmaWord A v s

/-- Setoid of `List Q` modulo induced action equivalence `ActionEq A`. -/
def actionSetoid {Q Sigma : Type} (A : MealyAuto Q Sigma) : Setoid (List Q) where
  r := ActionEq A
  iseqv :=
    { refl := fun _ _ => rfl
      symm := fun h s => (h s).symm
      trans := fun h1 h2 s => (h1 s).trans (h2 s) }

/-- The automaton monoid `<A>_+^1` generated by a Mealy automaton `A`. -/
abbrev AutomatonMonoid {Q Sigma : Type} (A : MealyAuto Q Sigma) : Type :=
  Quotient (actionSetoid A)

/-- Multiplication in `AutomatonMonoid A` lifts list concatenation. -/
def automatonMonoidMul {Q Sigma : Type} (A : MealyAuto Q Sigma) :
    AutomatonMonoid A -> AutomatonMonoid A -> AutomatonMonoid A :=
  quotLift2 (fun u v => Quotient.mk (actionSetoid A) (u ++ v))
    (fun u1 u2 v1 v2 hu hv => Quotient.sound (fun s => by
      simp only [sigmaWord_append]
      rw [hu s, hv (sigmaWord A v1 s)]))

/-- `MonoidStr` instance on `AutomatonMonoid A`. -/
instance instMonoidAutomatonMonoid {Q Sigma : Type} (A : MealyAuto Q Sigma) :
    Baudru21.MonoidStr (AutomatonMonoid A) where
  one := Quotient.mk (actionSetoid A) []
  mul := automatonMonoidMul A
  mul_assoc x y z := by
    induction x using Quotient.ind with
    | _ u =>
      induction y using Quotient.ind with
      | _ v =>
        induction z using Quotient.ind with
        | _ w =>
          change Quotient.mk (actionSetoid A) ((u ++ v) ++ w) =
            Quotient.mk (actionSetoid A) (u ++ (v ++ w))
          rw [List.append_assoc]
  one_mul x := Quotient.inductionOn x (fun _ => rfl)
  mul_one x := Quotient.inductionOn x (fun u => by
    change Quotient.mk (actionSetoid A) (u ++ []) = Quotient.mk (actionSetoid A) u
    rw [List.append_nil])

/-- Nonempty words over `Q` (`Q^+`). -/
abbrev PosWord (Q : Type) : Type := { w : List Q // Not (w = []) }

/-- Setoid on `Q^+` modulo induced action equivalence `ActionEq A`. -/
def posActionSetoid {Q Sigma : Type} (A : MealyAuto Q Sigma) : Setoid (PosWord Q) where
  r u v := ActionEq A u.1 v.1
  iseqv :=
    { refl := fun _ _ => rfl
      symm := fun h s => (h s).symm
      trans := fun h1 h2 s => (h1 s).trans (h2 s) }

/-- The automaton semigroup `<A>^+` generated by a Mealy automaton `A` (`Definition 2`). -/
abbrev AutomatonSemigroup {Q Sigma : Type} (A : MealyAuto Q Sigma) : Type :=
  Quotient (posActionSetoid A)

/-- Multiplication in `AutomatonSemigroup A`. -/
def automatonSemigroupMul {Q Sigma : Type} (A : MealyAuto Q Sigma) :
    AutomatonSemigroup A -> AutomatonSemigroup A -> AutomatonSemigroup A :=
  quotLift2
    (fun u v => Quotient.mk (posActionSetoid A)
      (Subtype.mk (u.1 ++ v.1) (fun h => u.2 (List.append_eq_nil_iff.mp h).1)))
    (fun u1 u2 v1 v2 hu hv => Quotient.sound (fun s => by
      simp only [sigmaWord_append]
      rw [hu s, hv (sigmaWord A v1.1 s)]))

/-- Associativity of `automatonSemigroupMul`. -/
theorem automatonSemigroupMul_assoc {Q Sigma : Type} (A : MealyAuto Q Sigma)
    (x y z : AutomatonSemigroup A) :
    automatonSemigroupMul A (automatonSemigroupMul A x y) z =
      automatonSemigroupMul A x (automatonSemigroupMul A y z) := by
  induction x using Quotient.ind with
  | _ u =>
    induction y using Quotient.ind with
    | _ v =>
      induction z using Quotient.ind with
      | _ w =>
        exact Quotient.sound (fun s => by
          change sigmaWord A ((u.1 ++ v.1) ++ w.1) s = sigmaWord A (u.1 ++ (v.1 ++ w.1)) s
          rw [List.append_assoc])

/-- Residual finiteness of a semigroup `(M, mul)` via finite `LhoteMS19.FinSemigroup` quotients. -/
def ResiduallyFiniteSemigroup (M : Type) (mul : M -> M -> M) : Prop :=
  forall x y : M, Not (x = y) ->
    Exists fun S : LhoteMS19.FinSemigroup => Exists fun phi : M -> S.carrier =>
      (forall a b : M, phi (mul a b) = S.mul (phi a) (phi b)) /\ Not (phi x = phi y)

/-- Residual finiteness of a monoid `M` via finite `LhoteMS19.FinSemigroup` quotients. -/
def ResiduallyFiniteMonoid (M : Type) [Baudru21.MonoidStr M] : Prop :=
  forall x y : M, Not (x = y) ->
    Exists fun S : LhoteMS19.FinSemigroup => Exists fun phi : M -> S.carrier =>
      (forall a b : M, phi (Baudru21.MonoidStr.mul a b) = S.mul (phi a) (phi b)) /\
        Not (phi x = phi y)

private def endLenFun {Q Sigma : Type} [DecidableEq Sigma] [F : LhoteMS19.FinType Sigma]
    (A : MealyAuto Q Sigma) (L : Nat) (w : List Q) : FinMap (wordsLe F.elems L).length :=
  let W := wordsLe F.elems L
  FinMap.ofFn (fun i =>
    let wi := W[i.val]
    have hle : (sigmaWord A w wi).length <= L := by
      rw [sigmaWord_length]
      exact (mem_wordsLe_iff F.complete L wi).mp (List.getElem_mem i.isLt)
    findWordIdx W (sigmaWord A w wi) ((mem_wordsLe_iff F.complete L _).mpr hle))

private theorem endLenFun_lenPres {Q Sigma : Type} [DecidableEq Sigma] [F : LhoteMS19.FinType Sigma]
    (A : MealyAuto Q Sigma) (L : Nat) (w : List Q) :
    IsLenPreserving (wordsLe F.elems L) (endLenFun A L w) := by
  rw [isLenPreserving_iff]
  intro i
  simp only [endLenFun, FinMap.ofFn_apply, getElem_findWordIdx, sigmaWord_length]

private theorem endLenFun_apply {Q Sigma : Type} [DecidableEq Sigma] [F : LhoteMS19.FinType Sigma]
    (A : MealyAuto Q Sigma) (L : Nat) (w : List Q) (i : Fin (wordsLe F.elems L).length)
    (hw : Membership.mem (wordsLe F.elems L) (sigmaWord A w (wordsLe F.elems L)[i.val])) :
    (endLenFun A L w).apply i =
      findWordIdx (wordsLe F.elems L) (sigmaWord A w (wordsLe F.elems L)[i.val]) hw := by
  dsimp only [endLenFun]
  rw [FinMap.ofFn_apply]

private theorem findWordIdx_eq_of_eq {alpha : Type} [DecidableEq alpha]
    {W : List alpha} {x y : alpha}
    (hx : Membership.mem W x) (hy : Membership.mem W y) (hxy : x = y) :
    findWordIdx W x hx = findWordIdx W y hy := by
  subst hxy
  rfl

private def toEndLen {Sigma : Type} [F : LhoteMS19.FinType Sigma] {L : Nat}
    (x : { f : FinMap (wordsLe F.elems L).length // IsLenPreserving (wordsLe F.elems L) f }) :
    (EndLen Sigma L).carrier := x

private def fromEndLen {Sigma : Type} [F : LhoteMS19.FinType Sigma] {L : Nat}
    (x : (EndLen Sigma L).carrier) :
    { f : FinMap (wordsLe F.elems L).length // IsLenPreserving (wordsLe F.elems L) f } := x

private theorem endLen_ext {Sigma : Type} [F : LhoteMS19.FinType Sigma] {L : Nat}
    {x y : (EndLen Sigma L).carrier}
    (h : forall i : Fin (wordsLe F.elems L).length,
      (fromEndLen x).val.apply i = (fromEndLen y).val.apply i) :
    x = y :=
  Subtype.ext (FinMap.ext h)

/-- Action of word `w : List Q` inside the finite endomorphism semigroup `EndLen Sigma L`. -/
def endLenAction {Q Sigma : Type} [DecidableEq Sigma] [F : LhoteMS19.FinType Sigma]
    (A : MealyAuto Q Sigma) (L : Nat) (w : List Q) : (EndLen Sigma L).carrier :=
  toEndLen (Subtype.mk (endLenFun A L w) (endLenFun_lenPres A L w))

/-- `endLenAction` is invariant under `ActionEq A`. -/
theorem endLenAction_of_actionEq {Q Sigma : Type} [DecidableEq Sigma] [F : LhoteMS19.FinType Sigma]
    (A : MealyAuto Q Sigma) (L : Nat) {u v : List Q} (h : ActionEq A u v) :
    endLenAction A L u = endLenAction A L v := by
  apply endLen_ext
  intro i
  have hmem_u : Membership.mem (wordsLe F.elems L) (sigmaWord A u (wordsLe F.elems L)[i.val]) :=
    (mem_wordsLe_iff F.complete L _).mpr (by
      rw [sigmaWord_length]
      exact (mem_wordsLe_iff F.complete L _).mp (List.getElem_mem i.isLt))
  have hmem_v : Membership.mem (wordsLe F.elems L) (sigmaWord A v (wordsLe F.elems L)[i.val]) :=
    (mem_wordsLe_iff F.complete L _).mpr (by
      rw [sigmaWord_length]
      exact (mem_wordsLe_iff F.complete L _).mp (List.getElem_mem i.isLt))
  change (endLenFun A L u).apply i = (endLenFun A L v).apply i
  rw [endLenFun_apply A L u i hmem_u, endLenFun_apply A L v i hmem_v]
  exact findWordIdx_eq_of_eq hmem_u hmem_v (h _)

/-- `endLenAction` respects concatenation in `EndLen Sigma L`. -/
theorem endLenAction_append {Q Sigma : Type} [DecidableEq Sigma] [F : LhoteMS19.FinType Sigma]
    (A : MealyAuto Q Sigma) (L : Nat) (u v : List Q) :
    endLenAction A L (u ++ v) = (EndLen Sigma L).mul (endLenAction A L u) (endLenAction A L v) := by
  apply endLen_ext
  intro i
  have hmem_u : Membership.mem (wordsLe F.elems L) (sigmaWord A u (wordsLe F.elems L)[i.val]) :=
    (mem_wordsLe_iff F.complete L _).mpr (by
      rw [sigmaWord_length]
      exact (mem_wordsLe_iff F.complete L _).mp (List.getElem_mem i.isLt))
  have hmem_uv : Membership.mem (wordsLe F.elems L) (sigmaWord A (u ++ v) (wordsLe F.elems L)[i.val]) :=
    (mem_wordsLe_iff F.complete L _).mpr (by
      rw [sigmaWord_length]
      exact (mem_wordsLe_iff F.complete L _).mp (List.getElem_mem i.isLt))
  change (endLenFun A L (u ++ v)).apply i = (FinMap.comp (endLenFun A L u) (endLenFun A L v)).apply i
  rw [FinMap.comp, FinMap.ofFn_apply]
  have hmem_v : Membership.mem (wordsLe F.elems L)
      (sigmaWord A v (wordsLe F.elems L)[((endLenFun A L u).apply i).val]) :=
    (mem_wordsLe_iff F.complete L _).mpr (by
      rw [sigmaWord_length]
      exact (mem_wordsLe_iff F.complete L _).mp (List.getElem_mem ((endLenFun A L u).apply i).isLt))
  rw [endLenFun_apply A L (u ++ v) i hmem_uv, endLenFun_apply A L v ((endLenFun A L u).apply i) hmem_v]
  have h1 : (wordsLe F.elems L)[((endLenFun A L u).apply i).val] =
      sigmaWord A u (wordsLe F.elems L)[i.val] := by
    have hg : (wordsLe F.elems L)[((endLenFun A L u).apply i).val] =
        (wordsLe F.elems L)[(findWordIdx (wordsLe F.elems L)
          (sigmaWord A u (wordsLe F.elems L)[i.val]) hmem_u).val] :=
      congrArg (fun j : Fin (wordsLe F.elems L).length => (wordsLe F.elems L)[j.val])
        (endLenFun_apply A L u i hmem_u)
    exact hg.trans (getElem_findWordIdx _ _ hmem_u)
  exact findWordIdx_eq_of_eq hmem_uv hmem_v (by rw [sigmaWord_append, h1])

/-- Separating witness in `EndLen Sigma s.length` whenever `sigma_u(s) != sigma_v(s)`. -/
theorem endLenAction_ne_of_action_ne {Q Sigma : Type} [DecidableEq Sigma]
    [F : LhoteMS19.FinType Sigma] (A : MealyAuto Q Sigma) {u v : List Q}
    {s : List Sigma} (hne : Not (sigmaWord A u s = sigmaWord A v s)) :
    Not (endLenAction A s.length u = endLenAction A s.length v) := by
  intro heq
  let W := wordsLe F.elems s.length
  let hs_mem : Membership.mem W s := (mem_wordsLe_iff F.complete s.length s).mpr (Nat.le_refl _)
  let i := findWordIdx W s hs_mem
  have happ : (fromEndLen (endLenAction A s.length u)).val.apply i =
      (fromEndLen (endLenAction A s.length v)).val.apply i :=
    congrArg (fun x => (fromEndLen x).val.apply i) heq
  change (endLenFun A s.length u).apply i = (endLenFun A s.length v).apply i at happ
  have hmem_u : Membership.mem W (sigmaWord A u W[i.val]) :=
    (mem_wordsLe_iff F.complete s.length _).mpr (by
      rw [sigmaWord_length]
      exact (mem_wordsLe_iff F.complete s.length _).mp (List.getElem_mem i.isLt))
  have hmem_v : Membership.mem W (sigmaWord A v W[i.val]) :=
    (mem_wordsLe_iff F.complete s.length _).mpr (by
      rw [sigmaWord_length]
      exact (mem_wordsLe_iff F.complete s.length _).mp (List.getElem_mem i.isLt))
  rw [endLenFun_apply A s.length u i hmem_u, endLenFun_apply A s.length v i hmem_v] at happ
  have hget := congrArg (fun j : Fin W.length => W[j.val]) happ
  rw [getElem_findWordIdx W _ hmem_u, getElem_findWordIdx W _ hmem_v,
    getElem_findWordIdx W s hs_mem] at hget
  exact hne hget

/-- Every automaton semigroup `<A>^+` is residually finite via `End_{len}(Sigma^{<= L})`. -/
theorem automatonSemigroup_residuallyFinite {Q Sigma : Type} [DecidableEq Sigma]
    [LhoteMS19.FinType Sigma] (A : MealyAuto Q Sigma) :
    ResiduallyFiniteSemigroup (AutomatonSemigroup A) (automatonSemigroupMul A) := by
  intro x y hne
  induction x using Quotient.ind with
  | _ u =>
    induction y using Quotient.ind with
    | _ v =>
      have hnot_eq : Not (ActionEq A u.1 v.1) := fun h => hne (Quotient.sound h)
      have hex : Exists fun s : List Sigma => Not (sigmaWord A u.1 s = sigmaWord A v.1 s) :=
        match Classical.em (Exists fun s : List Sigma => Not (sigmaWord A u.1 s = sigmaWord A v.1 s)) with
        | Or.inl hex => hex
        | Or.inr hno => False.elim (hnot_eq (fun s =>
            match Classical.em (sigmaWord A u.1 s = sigmaWord A v.1 s) with
            | Or.inl heq => heq
            | Or.inr hs => False.elim (hno (Exists.intro s hs))))
      match hex with
      | Exists.intro s hs =>
        let phi : AutomatonSemigroup A -> (EndLen Sigma s.length).carrier :=
          Quotient.lift (fun w => endLenAction A s.length w.1)
            (fun _ _ h => endLenAction_of_actionEq A s.length h)
        refine Exists.intro (EndLen Sigma s.length) (Exists.intro phi (And.intro ?_ ?_))
        . intro a b
          induction a using Quotient.ind with
          | _ w1 =>
            induction b using Quotient.ind with
            | _ w2 => exact endLenAction_append A s.length w1.1 w2.1
        . exact endLenAction_ne_of_action_ne A hs

/-- Every automaton monoid `<A>_+^1` is residually finite via `End_{len}(Sigma^{<= L})`. -/
theorem automatonMonoid_residuallyFinite {Q Sigma : Type} [DecidableEq Sigma]
    [LhoteMS19.FinType Sigma] (A : MealyAuto Q Sigma) :
    ResiduallyFiniteMonoid (AutomatonMonoid A) := by
  intro x y hne
  induction x using Quotient.ind with
  | _ u =>
    induction y using Quotient.ind with
    | _ v =>
      have hnot_eq : Not (ActionEq A u v) := fun h => hne (Quotient.sound h)
      have hex : Exists fun s : List Sigma => Not (sigmaWord A u s = sigmaWord A v s) :=
        match Classical.em (Exists fun s : List Sigma => Not (sigmaWord A u s = sigmaWord A v s)) with
        | Or.inl hex => hex
        | Or.inr hno => False.elim (hnot_eq (fun s =>
            match Classical.em (sigmaWord A u s = sigmaWord A v s) with
            | Or.inl heq => heq
            | Or.inr hs => False.elim (hno (Exists.intro s hs))))
      match hex with
      | Exists.intro s hs =>
        let phi : AutomatonMonoid A -> (EndLen Sigma s.length).carrier :=
          Quotient.lift (fun w => endLenAction A s.length w)
            (fun _ _ h => endLenAction_of_actionEq A s.length h)
        refine Exists.intro (EndLen Sigma s.length) (Exists.intro phi (And.intro ?_ ?_))
        . intro a b
          induction a using Quotient.ind with
          | _ w1 =>
            induction b using Quotient.ind with
            | _ w2 => exact endLenAction_append A s.length w1 w2
        . exact endLenAction_ne_of_action_ne A hs

/-! ## Section 4: Normalisations, Quadratic Normalisations, and Breadth (`Defs 4-6` / `5-7`) -/

/-- A normalisation `(Q, n)` (`Definition 4 / 5`) extended trivially to `n [] = []`. -/
structure Normalisation (Q : Type) where
  n : List Q -> List Q
  len : forall w : List Q, (n w).length = w.length
  singleton : forall q : Q, n [q] = [q]
  ctx : forall u w v : List Q, n (u ++ n w ++ v) = n (u ++ w ++ v)

/-- Normalisation preserves the empty word. -/
theorem Normalisation.nil {Q : Type} (N : Normalisation Q) : N.n [] = [] :=
  List.eq_nil_of_length_eq_zero (N.len [])

/-- Every normalisation is idempotent (`n(n(w)) = n(w)`). -/
theorem Normalisation.idem {Q : Type} (N : Normalisation Q) (w : List Q) :
    N.n (N.n w) = N.n w := by
  have h := N.ctx [] w []
  simpa using h

/-- Restrict `N.n` to length-two words `(a, b) -> (c, d)`. -/
def n2Pair {Q : Type} (N : Normalisation Q) (a b : Q) : Prod Q Q :=
  match N.n [a, b] with
  | [c, d] => (c, d)
  | _ => (a, b)

/-- `N.n [a, b]` decomposes into `[(n2Pair N a b).1, (n2Pair N a b).2]`. -/
theorem n_pair_eq {Q : Type} (N : Normalisation Q) (a b : Q) :
    N.n [a, b] = [(n2Pair N a b).1, (n2Pair N a b).2] := by
  have hlen : (N.n [a, b]).length = 2 := N.len [a, b]
  dsimp only [n2Pair]
  cases h : N.n [a, b] with
  | nil => rw [h] at hlen; cases hlen
  | cons c rest =>
      cases rest with
      | nil => rw [h] at hlen; cases hlen
      | cons d rest2 =>
          cases rest2 with
          | nil => rfl
          | cons _ _ => rw [h] at hlen; cases hlen

/-- `n2Pair N` is idempotent on `Q x Q`. -/
theorem n2Pair_idem {Q : Type} (N : Normalisation Q) (a b : Q) :
    n2Pair N (n2Pair N a b).1 (n2Pair N a b).2 = n2Pair N a b := by
  have h := N.idem [a, b]
  rw [n_pair_eq N a b, n_pair_eq N] at h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj (List.cons.inj h).2).1

/-- Every adjacent length-two factor of `w` is fixed by `n2`. -/
def AdjNormal {Q : Type} (n2 : Q -> Q -> Prod Q Q) : List Q -> Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => n2 a b = (a, b) /\ AdjNormal n2 (b :: rest)

/-- Apply `n2` at 0-based position `i` in a word `w`. -/
def applyPos0 {Q : Type} (n2 : Q -> Q -> Prod Q Q) : Nat -> List Q -> List Q
  | 0, a :: b :: rest =>
      let p := n2 a b
      p.1 :: p.2 :: rest
  | i + 1, a :: rest => a :: applyPos0 n2 i rest
  | _, w => w

/-- Apply `n2` at 1-based position `i >= 1` (identity at `i = 0`). -/
def applyPos {Q : Type} (n2 : Q -> Q -> Prod Q Q) : Nat -> List Q -> List Q
  | 0, w => w
  | i + 1, w => applyPos0 n2 i w

/-- Apply a list of 1-based positions left-to-right (`n_{i_n} o ... o n_{i_1}`). -/
def applySeq {Q : Type} (n2 : Q -> Q -> Prod Q Q) (pos : List Nat) (w : List Q) : List Q :=
  pos.foldl (fun cur i => applyPos n2 i cur) w

/-- `applySeq` splits over list concatenation. -/
theorem applySeq_append {Q : Type} (n2 : Q -> Q -> Prod Q Q) (p1 p2 : List Nat) (w : List Q) :
    applySeq n2 (p1 ++ p2) w = applySeq n2 p2 (applySeq n2 p1 w) :=
  List.foldl_append

/-- `applyPos0` preserves word length. -/
theorem applyPos0_length {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (i : Nat) (w : List Q), (applyPos0 n2 i w).length = w.length
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | i + 1, _ :: w => congrArg Nat.succ (applyPos0_length n2 i w)

/-- `applyPos` preserves word length. -/
theorem applyPos_length {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (i : Nat) (w : List Q), (applyPos n2 i w).length = w.length
  | 0, _ => rfl
  | i + 1, w => applyPos0_length n2 i w

/-- A quadratic normalisation (`Definition 5 / 6`) extending `Normalisation Q`. -/
structure QuadNorm (Q : Type) extends Normalisation Q where
  normal_iff_factors : forall w : List Q, n w = w <-> AdjNormal (n2Pair toNormalisation) w
  reach_normal : forall w : List Q,
    Exists fun pos : List Nat =>
      (forall i : Nat, Membership.mem pos i -> 1 <= i) /\
        applySeq (n2Pair toNormalisation) pos w = n w

/-- `applyPos0` at any position preserves `N.n`. -/
theorem Normalisation.n_applyPos0 {Q : Type} (N : Normalisation Q) :
    forall (i : Nat) (w : List Q), N.n (applyPos0 (n2Pair N) i w) = N.n w
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, a :: b :: rest => by
      simp only [applyPos0]
      have h1 : N.n ([] ++ N.n [a, b] ++ rest) = N.n ([] ++ [a, b] ++ rest) := N.ctx [] [a, b] rest
      simpa [n_pair_eq N a b] using h1
  | _ + 1, [] => rfl
  | i + 1, a :: w => by
      simp only [applyPos0]
      have h1 : N.n ([a] ++ N.n (applyPos0 (n2Pair N) i w) ++ []) =
          N.n ([a] ++ applyPos0 (n2Pair N) i w ++ []) := N.ctx [a] (applyPos0 (n2Pair N) i w) []
      have h2 : N.n ([a] ++ N.n w ++ []) = N.n ([a] ++ w ++ []) := N.ctx [a] w []
      rw [Normalisation.n_applyPos0 N i w] at h1
      simpa using h1.symm.trans h2

/-- `applySeq` preserves `N.n`. -/
theorem Normalisation.n_applySeq {Q : Type} (N : Normalisation Q) :
    forall (pos : List Nat) (w : List Q), N.n (applySeq (n2Pair N) pos w) = N.n w
  | [], _ => rfl
  | i :: pos, w => by
      simp only [applySeq, List.foldl_cons]
      change N.n (applySeq (n2Pair N) pos (applyPos (n2Pair N) i w)) = N.n w
      rw [Normalisation.n_applySeq N pos]
      cases i with
      | zero => rfl
      | succ k => exact N.n_applyPos0 k w

/-- Unit Condition `(1)` for a length-two map `n2` with unit `u1`. -/
def CondOne {Q : Type} (n2 : Q -> Q -> Prod Q Q) (u1 : Q) : Prop :=
  forall q : Q, n2 u1 q = (u1, q) /\ n2 q u1 = (u1, q)

/-- Unit Condition `(1)` for a `Normalisation Q` with unit `u1`. -/
def CondOneN {Q : Type} (N : Normalisation Q) (u1 : Q) : Prop :=
  CondOne (n2Pair N) u1

/-- Step `n_1` on `Q^3`. -/
def step1 {Q : Type} (n2 : Q -> Q -> Prod Q Q) (a b c : Q) : Prod Q (Prod Q Q) :=
  let p := n2 a b
  (p.1, (p.2, c))

/-- Step `n_2` on `Q^3`. -/
def step2 {Q : Type} (n2 : Q -> Q -> Prod Q Q) (a b c : Q) : Prod Q (Prod Q Q) :=
  let p := n2 b c
  (a, (p.1, p.2))

/-- Composition `n_{121}` on `Q^3`. -/
def n121 {Q : Type} (n2 : Q -> Q -> Prod Q Q) (a b c : Q) : Prod Q (Prod Q Q) :=
  let t1 := step1 n2 a b c
  let t2 := step2 n2 t1.1 t1.2.1 t1.2.2
  step1 n2 t2.1 t2.2.1 t2.2.2

/-- Composition `n_{212}` on `Q^3`. -/
def n212 {Q : Type} (n2 : Q -> Q -> Prod Q Q) (a b c : Q) : Prod Q (Prod Q Q) :=
  let t1 := step2 n2 a b c
  let t2 := step1 n2 t1.1 t1.2.1 t1.2.2
  step2 n2 t2.1 t2.2.1 t2.2.2

/-- Composition `n_{1212}` on `Q^3`. -/
def n1212 {Q : Type} (n2 : Q -> Q -> Prod Q Q) (a b c : Q) : Prod Q (Prod Q Q) :=
  let t := n121 n2 a b c
  step2 n2 t.1 t.2.1 t.2.2

/-- Composition `n_{2121}` on `Q^3`. -/
def n2121 {Q : Type} (n2 : Q -> Q -> Prod Q Q) (a b c : Q) : Prod Q (Prod Q Q) :=
  let t := n212 n2 a b c
  step1 n2 t.1 t.2.1 t.2.2

/-- Condition `(diamond)`: idempotence on `Q^2` plus `n_{121} = n_{2121} = n_{1212}` on `Q^3`. -/
structure CondDiamond {Q : Type} (n2 : Q -> Q -> Prod Q Q) : Prop where
  idem : forall a b : Q, n2 (n2 a b).1 (n2 a b).2 = n2 a b
  eq_2121 : forall a b c : Q, n121 n2 a b c = n2121 n2 a b c
  eq_1212 : forall a b c : Q, n121 n2 a b c = n1212 n2 a b c

/-- Alternating `2, 1, 2, ...` position list of length `l`. -/
def alt212Pos : Nat -> List Nat
  | 0 => []
  | l + 1 => alt212Pos l ++ [if l % 2 = 0 then 2 else 1]

/-- Alternating `1, 2, 1, ...` position list of length `l`. -/
def alt121Pos : Nat -> List Nat
  | 0 => []
  | l + 1 => alt121Pos l ++ [if l % 2 = 0 then 1 else 2]

/-- Breadth bound `(d, p)` for a quadratic normalisation (`Definition 6 / 7`). -/
def HasBreadth {Q : Type} (N : QuadNorm Q) (d p : Nat) : Prop :=
  forall a b c : Q,
    (Exists fun l : Nat => l <= d /\ applySeq (n2Pair N.toNormalisation) (alt212Pos l) [a, b, c] = N.n [a, b, c]) /\
      (Exists fun l : Nat => l <= p /\ applySeq (n2Pair N.toNormalisation) (alt121Pos l) [a, b, c] = N.n [a, b, c])

/-- Convert a triple `(a, (b, c))` to `[a, b, c]`. -/
private def tripleToList {Q : Type} (t : Prod Q (Prod Q Q)) : List Q :=
  [t.1, t.2.1, t.2.2]

private theorem step1_list {Q : Type} (n2 : Q -> Q -> Prod Q Q) (a b c : Q) :
    applyPos n2 1 [a, b, c] = tripleToList (step1 n2 a b c) := rfl

private theorem step2_list {Q : Type} (n2 : Q -> Q -> Prod Q Q) (a b c : Q) :
    applyPos n2 2 [a, b, c] = tripleToList (step2 n2 a b c) := rfl

private theorem applyPos0_nil {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall i : Nat, applyPos0 n2 i [] = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem applyPos0_singleton {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (i : Nat) (x : Q), applyPos0 n2 i [x] = [x]
  | 0, _ => rfl
  | i + 1, x => congrArg (fun t => x :: t) (applyPos0_nil n2 i)

private theorem applyPos_ge3_triple {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (i : Nat) (a b c : Q), 3 <= i -> applyPos n2 i [a, b, c] = [a, b, c]
  | 0, _, _, _, hi => False.elim (Nat.not_le_of_gt (by decide : 0 < 3) hi)
  | 1, _, _, _, hi => False.elim (Nat.not_le_of_gt (by decide : 1 < 3) hi)
  | 2, _, _, _, hi => False.elim (Nat.not_le_of_gt (by decide : 2 < 3) hi)
  | i + 3, a, b, c, _ => by
      simp only [applyPos, applyPos0]
      exact congrArg (fun t => a :: b :: t) (applyPos0_singleton n2 i c)

/-- **Two-Cycle Lemma:** In any `QuadNorm Q`, `n_{121} = n_{2121}` implies `N` equals `n_{121}`
    on `Q^3` (hence `p <= 3`, `d <= 4`, and `CondDiamond (n2Pair N)`). -/
theorem two_cycle_normal_of_n121_eq_n2121 {Q : Type} (N : QuadNorm Q)
    (heq : forall a b c : Q, n121 (n2Pair N.toNormalisation) a b c =
      n2121 (n2Pair N.toNormalisation) a b c) :
    (forall a b c : Q, N.n [a, b, c] = tripleToList (n121 (n2Pair N.toNormalisation) a b c)) /\
      CondDiamond (n2Pair N.toNormalisation) /\ HasBreadth N 4 3 := by
  let n2 := n2Pair N.toNormalisation
  have hidem : forall x y : Q, n2 (n2 x y).1 (n2 x y).2 = n2 x y :=
    fun x y => n2Pair_idem N.toNormalisation x y
  have hstep1_idem : forall x y z : Q,
      step1 n2 (step1 n2 x y z).1 (step1 n2 x y z).2.1 (step1 n2 x y z).2.2 = step1 n2 x y z := by
    intro x y z
    change (let p := n2 (n2 x y).1 (n2 x y).2; (p.1, (p.2, z))) =
      (let p := n2 x y; (p.1, (p.2, z)))
    rw [hidem x y]
  have hstep2_idem : forall x y z : Q,
      step2 n2 (step2 n2 x y z).1 (step2 n2 x y z).2.1 (step2 n2 x y z).2.2 = step2 n2 x y z := by
    intro x y z
    change (let p := n2 (n2 y z).1 (n2 y z).2; (x, (p.1, p.2))) =
      (let p := n2 y z; (x, (p.1, p.2)))
    rw [hidem y z]
  have hmain : forall a b c : Q,
      step2 n2 (n121 n2 a b c).1 (n121 n2 a b c).2.1 (n121 n2 a b c).2.2 = n121 n2 a b c := by
    intro a b c
    let w := n121 n2 a b c
    let w' := step2 n2 w.1 w.2.1 w.2.2
    have hw1 : step1 n2 w.1 w.2.1 w.2.2 = w := by
      dsimp only [w, n121]
      exact hstep1_idem _ _ _
    have hw'2 : step2 n2 w'.1 w'.2.1 w'.2.2 = w' := hstep2_idem w.1 w.2.1 w.2.2
    have hw'1 : step1 n2 w'.1 w'.2.1 w'.2.2 = w := by
      let y := step1 n2 a b c
      have hy1 : step1 n2 y.1 y.2.1 y.2.2 = y := hstep1_idem a b c
      have h121_y : n121 n2 y.1 y.2.1 y.2.2 = w := by
        dsimp only [w, n121]
        rw [hy1]
      have h2121_y : n2121 n2 y.1 y.2.1 y.2.2 = step1 n2 w'.1 w'.2.1 w'.2.2 := by
        dsimp only [y, w', w, n2121, n212, n121]
      exact h2121_y.symm.trans ((heq y.1 y.2.1 y.2.2).symm.trans h121_y)
    have hclosed : forall (pos : List Nat) (t : Prod Q (Prod Q Q)),
        (t = w \/ t = w') ->
        applySeq n2 pos (tripleToList t) = tripleToList w \/
          applySeq n2 pos (tripleToList t) = tripleToList w' := by
      intro pos
      induction pos with
      | nil =>
          intro t ht
          cases ht with
          | inl h => rw [h]; exact Or.inl rfl
          | inr h => rw [h]; exact Or.inr rfl
      | cons i pos ih =>
          intro t ht
          simp only [applySeq, List.foldl_cons]
          change applySeq n2 pos (applyPos n2 i (tripleToList t)) = tripleToList w \/
            applySeq n2 pos (applyPos n2 i (tripleToList t)) = tripleToList w'
          have hstep : applyPos n2 i (tripleToList t) = tripleToList w \/
              applyPos n2 i (tripleToList t) = tripleToList w' := by
            cases i with
            | zero =>
                cases ht with
                | inl h => rw [h]; exact Or.inl rfl
                | inr h => rw [h]; exact Or.inr rfl
            | succ k =>
                cases k with
                | zero =>
                    change applyPos n2 1 (tripleToList t) = tripleToList w \/
                      applyPos n2 1 (tripleToList t) = tripleToList w'
                    cases ht with
                    | inl htw =>
                        rw [htw]; dsimp only [tripleToList]; rw [step1_list, hw1]; exact Or.inl rfl
                    | inr htw' =>
                        rw [htw']; dsimp only [tripleToList]; rw [step1_list, hw'1]; exact Or.inl rfl
                | succ k2 =>
                    cases k2 with
                    | zero =>
                        change applyPos n2 2 (tripleToList t) = tripleToList w \/
                          applyPos n2 2 (tripleToList t) = tripleToList w'
                        cases ht with
                        | inl htw =>
                            rw [htw]; dsimp only [tripleToList]; rw [step2_list]; exact Or.inr rfl
                        | inr htw' =>
                            rw [htw']; dsimp only [tripleToList]; rw [step2_list, hw'2]; exact Or.inr rfl
                    | succ k3 =>
                        change applyPos n2 (k3 + 3) (tripleToList t) = tripleToList w \/
                          applyPos n2 (k3 + 3) (tripleToList t) = tripleToList w'
                        dsimp only [tripleToList]
                        rw [applyPos_ge3_triple n2 (k3 + 3) t.1 t.2.1 t.2.2 (Nat.le_add_left 3 k3)]
                        cases ht with
                        | inl h => rw [h]; exact Or.inl rfl
                        | inr h => rw [h]; exact Or.inr rfl
          cases hstep with
          | inl hw0 => rw [hw0]; exact ih w (Or.inl rfl)
          | inr hw0' => rw [hw0']; exact ih w' (Or.inr rfl)
    have hreach := N.reach_normal (tripleToList w)
    match hreach with
    | Exists.intro pos (And.intro _ hpos) =>
      have hnorm : AdjNormal n2 (N.n (tripleToList w)) :=
        (N.normal_iff_factors (N.n (tripleToList w))).mp (N.idem (tripleToList w))
      rw [<- hpos] at hnorm
      cases hclosed pos w (Or.inl rfl) with
      | inl hnw =>
          rw [hnw] at hnorm
          dsimp only [tripleToList, AdjNormal] at hnorm
          dsimp only [w', step2]
          exact Prod.ext rfl (Prod.ext (congrArg (@Prod.fst Q Q) hnorm.2.1)
            (congrArg (@Prod.snd Q Q) hnorm.2.1))
      | inr hnw' =>
          rw [hnw'] at hnorm
          dsimp only [tripleToList, AdjNormal] at hnorm
          have hw_eq : w' = w := by
            have hs1 : step1 n2 w'.1 w'.2.1 w'.2.2 = w' := by
              dsimp only [step1]
              rw [hnorm.1]
            exact hs1.symm.trans hw'1
          exact hw_eq
  have hn_eq : forall a b c : Q, N.n [a, b, c] = tripleToList (n121 n2 a b c) := by
    intro a b c
    have hadj : AdjNormal n2 (tripleToList (n121 n2 a b c)) := by
      have hs1 : step1 n2 (n121 n2 a b c).1 (n121 n2 a b c).2.1 (n121 n2 a b c).2.2 =
          n121 n2 a b c := hstep1_idem _ _ _
      have hs2 := hmain a b c
      dsimp only [tripleToList, AdjNormal]
      refine And.intro ?_ (And.intro ?_ trivial)
      . dsimp only [step1] at hs1
        exact Prod.ext (congrArg (@Prod.fst Q (Prod Q Q)) hs1)
          (congrArg (fun t : Prod Q (Prod Q Q) => t.2.1) hs1)
      . dsimp only [step2] at hs2
        exact Prod.ext (congrArg (fun t : Prod Q (Prod Q Q) => t.2.1) hs2)
          (congrArg (fun t : Prod Q (Prod Q Q) => t.2.2) hs2)
    have hnf : N.n (tripleToList (n121 n2 a b c)) = tripleToList (n121 n2 a b c) :=
      (N.normal_iff_factors _).mpr hadj
    have hseq : applySeq n2 [1, 2, 1] [a, b, c] = tripleToList (n121 n2 a b c) := rfl
    have hreach := N.toNormalisation.n_applySeq [1, 2, 1] [a, b, c]
    rw [hseq, hnf] at hreach
    exact hreach.symm
  have h1212 : forall a b c : Q, n121 n2 a b c = n1212 n2 a b c :=
    fun a b c => (hmain a b c).symm
  refine And.intro hn_eq (And.intro (CondDiamond.mk hidem heq h1212) ?_)
  intro a b c
  constructor
  . refine Exists.intro 4 (And.intro (Nat.le_refl 4) ?_)
    have h4 : applySeq n2 (alt212Pos 4) [a, b, c] = tripleToList (n2121 n2 a b c) := rfl
    rw [h4, <- heq a b c, <- hn_eq a b c]
  . refine Exists.intro 3 (And.intro (Nat.le_refl 3) ?_)
    have h3 : applySeq n2 (alt121Pos 3) [a, b, c] = tripleToList (n121 n2 a b c) := rfl
    rw [h3, <- hn_eq a b c]

/-! ### Constructive Extension from `CondDiamond` (`rtlSweep` / `rtlInsert`) -/

/-- Right-to-left single-element sweep applying `n2` at adjacent pairs. -/
def rtlSweep {Q : Type} (n2 : Q -> Q -> Prod Q Q) : List Q -> Q -> Prod Q (List Q)
  | [], q => (q, [])
  | a :: u, q =>
      let res := rtlSweep n2 u q
      let p := n2 a res.1
      (p.1, p.2 :: res.2)

/-- Right-to-left insertion `u ++ [q] -> rtlInsert n2 u q`. -/
def rtlInsert {Q : Type} (n2 : Q -> Q -> Prod Q Q) (u : List Q) (q : Q) : List Q :=
  let res := rtlSweep n2 u q
  res.1 :: res.2

/-- Repeated right-to-left insertion normalizing any word `w : List Q`. -/
def normRTL {Q : Type} (n2 : Q -> Q -> Prod Q Q) (w : List Q) : List Q :=
  w.foldl (rtlInsert n2) []

private theorem rtlSweep_length {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (u : List Q) (q : Q), (rtlSweep n2 u q).2.length = u.length
  | [], _ => rfl
  | _ :: u, q => congrArg Nat.succ (rtlSweep_length n2 u q)

private theorem rtlInsert_length {Q : Type} (n2 : Q -> Q -> Prod Q Q) (u : List Q) (q : Q) :
    (rtlInsert n2 u q).length = u.length + 1 := by
  simp only [rtlInsert, List.length_cons, rtlSweep_length]

private theorem foldl_rtlInsert_length {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (w acc : List Q), (w.foldl (rtlInsert n2) acc).length = acc.length + w.length
  | [], acc => rfl
  | q :: w, acc => by
      simp only [List.foldl_cons, List.length_cons]
      rw [foldl_rtlInsert_length n2 w (rtlInsert n2 acc q), rtlInsert_length]
      rw [Nat.add_assoc, Nat.add_comm 1 w.length]

/-- `normRTL` preserves word length. -/
theorem normRTL_length {Q : Type} (n2 : Q -> Q -> Prod Q Q) (w : List Q) :
    (normRTL n2 w).length = w.length := by
  simpa [normRTL] using foldl_rtlInsert_length n2 w []

private theorem rtlSweep_append {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (u v : List Q) (q : Q),
      rtlSweep n2 (u ++ v) q =
        let r1 := rtlSweep n2 v q
        let r2 := rtlSweep n2 u r1.1
        (r2.1, r2.2 ++ r1.2)
  | [], v, q => rfl
  | a :: u, v, q => by
      simp only [List.cons_append, rtlSweep]
      rw [rtlSweep_append n2 u v q]

private theorem rtlInsert_append_singleton {Q : Type} (n2 : Q -> Q -> Prod Q Q)
    (u : List Q) (x q : Q) :
    rtlInsert n2 (u ++ [x]) q = rtlInsert n2 u (n2 x q).1 ++ [(n2 x q).2] := by
  simp only [rtlInsert, rtlSweep_append, rtlSweep]
  rfl

private theorem adjNormal_append_left {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall {u v : List Q}, AdjNormal n2 (u ++ v) -> AdjNormal n2 u
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, _, h => And.intro h.1 (adjNormal_append_left n2 h.2)

private theorem adjNormal_append_right {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall {u v : List Q}, AdjNormal n2 (u ++ v) -> AdjNormal n2 v
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, h => h.2
  | _ :: b :: u, _, h => adjNormal_append_right n2 (u := b :: u) h.2

private theorem adjNormal_snoc_pair {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall {u : List Q} {a b : Q}, AdjNormal n2 (u ++ [a, b]) -> n2 a b = (a, b)
  | [], _, _, h => h.1
  | [_], _, _, h => h.2.1
  | _ :: c :: u, _, _, h => adjNormal_snoc_pair n2 (u := c :: u) h.2

private theorem adjNormal_concat_last {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (u : List Q) (a b : Q),
      AdjNormal n2 (u ++ [a]) -> n2 a b = (a, b) -> AdjNormal n2 (u ++ [a, b])
  | [], _, _, _, hab => And.intro hab trivial
  | [_], _, _, h, hab => And.intro h.1 (And.intro hab trivial)
  | _ :: y :: u, a, b, h, hab => And.intro h.1 (adjNormal_concat_last n2 (y :: u) a b h.2 hab)

private theorem rtlInsert_adjNormal_of_len {Q : Type} (n2 : Q -> Q -> Prod Q Q)
    (hd : CondDiamond n2) :
    forall (k : Nat) (u : List Q) (q : Q),
      u.length = k -> AdjNormal n2 u -> AdjNormal n2 (rtlInsert n2 u q)
  | 0, [], _, _, _ => trivial
  | 0, _ :: _, _, hlen, _ => by cases hlen
  | 1, [x], q, _, _ => by
      simp only [rtlInsert, rtlSweep, AdjNormal]
      exact And.intro (hd.idem x q) trivial
  | 1, [], _, hlen, _ => by cases hlen
  | 1, _ :: _ :: _, _, hlen, _ => by cases hlen
  | k + 2, u, q, hlen, hadj => by
      have hu2 : 2 <= u.length := by rw [hlen]; exact Nat.le_add_left 2 k
      match List.eq_nil_or_concat u with
      | Or.inl hnil => rw [hnil] at hu2; cases hu2
      | Or.inr (Exists.intro u' (Exists.intro y hu')) =>
        dsimp only at hu'
        rw [List.concat_eq_append] at hu'
        have hy_len : u'.length = k + 1 := by
          have := congrArg List.length hu'
          rw [List.length_append, List.length_singleton, hlen] at this
          exact (Nat.succ.inj this).symm
        match List.eq_nil_or_concat u' with
        | Or.inl hu'nil => rw [hu'nil] at hy_len; cases hy_len
        | Or.inr (Exists.intro u'' (Exists.intro x hu'')) =>
          dsimp only at hu''
          rw [List.concat_eq_append] at hu''
          rw [hu']
          rw [rtlInsert_append_singleton]
          have hadj_u' : AdjNormal n2 u' := by
            rw [hu'] at hadj
            exact adjNormal_append_left n2 hadj
          have hxy : n2 x y = (x, y) := by
            rw [hu', hu'', List.append_assoc] at hadj
            exact adjNormal_snoc_pair n2 hadj
          have ih := rtlInsert_adjNormal_of_len n2 hd (k + 1) u' (n2 y q).1 hy_len hadj_u'
          have hrec : rtlInsert n2 u' (n2 y q).1 =
              rtlInsert n2 u'' (n2 x (n2 y q).1).1 ++ [(n2 x (n2 y q).1).2] := by
            rw [hu'']
            exact rtlInsert_append_singleton n2 u'' x (n2 y q).1
          rw [hrec] at ih
          rw [hrec]
          rw [List.append_assoc]
          dsimp only [List.singleton_append]
          apply adjNormal_concat_last n2 _ _ _ ih
          have h1212 := hd.eq_1212 x y q
          have h121_eq : n121 n2 x y q =
              ((n2 x (n2 y q).1).1, ((n2 x (n2 y q).1).2, (n2 y q).2)) := by
            simp only [n121, step1, step2, hxy]
          dsimp only [n1212, step2] at h1212
          rw [h121_eq] at h1212
          exact Prod.ext (congrArg (fun t : Prod Q (Prod Q Q) => t.2.1) h1212.symm)
            (congrArg (fun t : Prod Q (Prod Q Q) => t.2.2) h1212.symm)

/-- Under `CondDiamond`, `rtlInsert` preserves `AdjNormal`. -/
theorem rtlInsert_adjNormal {Q : Type} (n2 : Q -> Q -> Prod Q Q) (hd : CondDiamond n2)
    (u : List Q) (q : Q) (hu : AdjNormal n2 u) : AdjNormal n2 (rtlInsert n2 u q) :=
  rtlInsert_adjNormal_of_len n2 hd u.length u q rfl hu

/-- Under `CondDiamond`, `normRTL n2 w` is always `AdjNormal`. -/
theorem normRTL_adjNormal {Q : Type} (n2 : Q -> Q -> Prod Q Q) (hd : CondDiamond n2)
    (w : List Q) : AdjNormal n2 (normRTL n2 w) := by
  suffices h : forall (xs acc : List Q), AdjNormal n2 acc -> AdjNormal n2 (xs.foldl (rtlInsert n2) acc) from
    h w [] trivial
  intro xs
  induction xs with
  | nil => intro acc hacc; exact hacc
  | cons a xs ih =>
      intro acc hacc
      exact ih (rtlInsert n2 acc a) (rtlInsert_adjNormal n2 hd acc a hacc)

/-- `rtlInsert` fixes `u ++ [q]` when `AdjNormal n2 (u ++ [q])`. -/
theorem rtlInsert_of_adjNormal {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (u : List Q) (q : Q), AdjNormal n2 (u ++ [q]) -> rtlInsert n2 u q = u ++ [q]
  | [], q, _ => rfl
  | [x], q, h => by
      simp only [rtlInsert, rtlSweep, List.singleton_append]
      rw [h.1]
  | x :: y :: u, q, h => by
      have ih := rtlInsert_of_adjNormal n2 (y :: u) q h.2
      simp only [rtlInsert] at ih
      simp only [rtlInsert, rtlSweep]
      let res := rtlSweep n2 (y :: u) q
      have hres1 : res.1 = y := by
        have := congrArg List.head? ih
        simpa [res] using this
      have hres2 : res.2 = u ++ [q] := by
        have := congrArg List.tail ih
        simpa [res] using this
      change (n2 x res.1).1 :: (n2 x res.1).2 :: res.2 = x :: y :: (u ++ [q])
      rw [hres1, hres2, h.1]

/-- `normRTL` is the identity on `AdjNormal` words. -/
theorem normRTL_of_adjNormal {Q : Type} (n2 : Q -> Q -> Prod Q Q) (w : List Q) :
    AdjNormal n2 w -> normRTL n2 w = w := by
  intro hw
  match List.eq_nil_or_concat w with
  | Or.inl hnil => subst hnil; rfl
  | Or.inr (Exists.intro u (Exists.intro q huq)) =>
    dsimp only at huq
    rw [List.concat_eq_append] at huq
    subst huq
    have hu_len : u.length < (u ++ [q]).length := by
      rw [List.length_append, List.length_singleton]
      exact Nat.lt_succ_self u.length
    have hadj_u : AdjNormal n2 u := adjNormal_append_left n2 hw
    have ih := normRTL_of_adjNormal n2 u hadj_u
    simp only [normRTL, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change rtlInsert n2 (normRTL n2 u) q = u ++ [q]
    rw [ih]
    exact rtlInsert_of_adjNormal n2 u q hw
termination_by w.length

private theorem rtlInsert_pair_invariant_of_len {Q : Type} (n2 : Q -> Q -> Prod Q Q)
    (hd : CondDiamond n2) :
    forall (k : Nat) (u : List Q) (a b : Q),
      u.length = k -> AdjNormal n2 u ->
      rtlInsert n2 (rtlInsert n2 u a) b = rtlInsert n2 (rtlInsert n2 u (n2 a b).1) (n2 a b).2
  | 0, [], a, b, _, _ => by
      simp only [rtlInsert, rtlSweep]
      exact congrArg (fun p => [p.1, p.2]) (hd.idem a b).symm
  | 0, _ :: _, _, _, hlen, _ => by cases hlen
  | k + 1, u, a, b, hlen, hadj => by
      match List.eq_nil_or_concat u with
      | Or.inl hnil => rw [hnil] at hlen; cases hlen
      | Or.inr (Exists.intro u' (Exists.intro x hux)) =>
        dsimp only at hux
        rw [List.concat_eq_append] at hux
        have hlen' : u'.length = k := by
          have := congrArg List.length hux
          rw [List.length_append, List.length_singleton, hlen] at this
          exact (Nat.succ.inj this).symm
        have hadj' : AdjNormal n2 u' := by rw [hux] at hadj; exact adjNormal_append_left n2 hadj
        rw [hux, rtlInsert_append_singleton, rtlInsert_append_singleton,
          rtlInsert_append_singleton, rtlInsert_append_singleton]
        let p1 := n2 x a
        let p2 := n2 p1.2 b
        let q1 := n2 x (n2 a b).1
        let q2 := n2 q1.2 (n2 a b).2
        have heq_triple : n2121 n2 x a b = n121 n2 x a b := (hd.eq_2121 x a b).symm
        have h121_val : n121 n2 x a b =
            ((n2 p1.1 p2.1).1, ((n2 p1.1 p2.1).2, p2.2)) := rfl
        have h2121_val : n2121 n2 x a b =
            ((n2 q1.1 q2.1).1, ((n2 q1.1 q2.1).2, q2.2)) := rfl
        rw [h121_val, h2121_val] at heq_triple
        have hlast : p2.2 = q2.2 := congrArg (fun t : Prod Q (Prod Q Q) => t.2.2) heq_triple.symm
        have hpair : n2 p1.1 p2.1 = n2 q1.1 q2.1 :=
          Prod.ext (congrArg (@Prod.fst Q (Prod Q Q)) heq_triple.symm)
            (congrArg (fun t : Prod Q (Prod Q Q) => t.2.1) heq_triple.symm)
        have ih1 := rtlInsert_pair_invariant_of_len n2 hd k u' p1.1 p2.1 hlen' hadj'
        have ih2 := rtlInsert_pair_invariant_of_len n2 hd k u' q1.1 q2.1 hlen' hadj'
        change rtlInsert n2 (rtlInsert n2 u' p1.1) p2.1 ++ [p2.2] =
          rtlInsert n2 (rtlInsert n2 u' q1.1) q2.1 ++ [q2.2]
        rw [ih1, ih2, hpair, hlast]

/-- `normRTL` is invariant under replacing any adjacent pair `(a, b)` by `n2 a b`. -/
theorem normRTL_applyPos0 {Q : Type} (n2 : Q -> Q -> Prod Q Q) (hd : CondDiamond n2) :
    forall (i : Nat) (w : List Q), normRTL n2 (applyPos0 n2 i w) = normRTL n2 w
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, a :: b :: v => by
      simp only [applyPos0, normRTL, List.foldl_cons]
      have h := rtlInsert_pair_invariant_of_len n2 hd 0 [] a b rfl trivial
      change v.foldl (rtlInsert n2) (rtlInsert n2 (rtlInsert n2 [] (n2 a b).1) (n2 a b).2) =
        v.foldl (rtlInsert n2) (rtlInsert n2 (rtlInsert n2 [] a) b)
      rw [<- h]
  | _ + 1, [] => rfl
  | i + 1, x :: w => by
      change normRTL n2 (x :: applyPos0 n2 i w) = normRTL n2 (x :: w)
      suffices h_split : forall (u : List Q) (j : Nat) (t : List Q),
          normRTL n2 (u ++ applyPos0 n2 j t) = normRTL n2 (u ++ t) by
        exact h_split [x] i w
      intro u j
      induction j generalizing u with
      | zero =>
          intro t
          cases t with
          | nil => rfl
          | cons a rest =>
              cases rest with
              | nil => rfl
              | cons b tail =>
                  change normRTL n2 (u ++ ((n2 a b).1 :: (n2 a b).2 :: tail)) =
                    normRTL n2 (u ++ (a :: b :: tail))
                  simp only [normRTL, List.foldl_append, List.foldl_cons]
                  have hinv := rtlInsert_pair_invariant_of_len n2 hd (normRTL n2 u).length
                    (normRTL n2 u) a b rfl (normRTL_adjNormal n2 hd u)
                  change tail.foldl (rtlInsert n2)
                      (rtlInsert n2 (rtlInsert n2 (normRTL n2 u) (n2 a b).1) (n2 a b).2) =
                    tail.foldl (rtlInsert n2) (rtlInsert n2 (rtlInsert n2 (normRTL n2 u) a) b)
                  rw [<- hinv]
      | succ j' ih =>
          intro t
          cases t with
          | nil => rfl
          | cons y tail =>
              change normRTL n2 (u ++ (y :: applyPos0 n2 j' tail)) = normRTL n2 (u ++ (y :: tail))
              have happ : u ++ (y :: applyPos0 n2 j' tail) = (u ++ [y]) ++ applyPos0 n2 j' tail := by
                simp [List.append_assoc]
              have happ2 : u ++ (y :: tail) = (u ++ [y]) ++ tail := by
                simp [List.append_assoc]
              rw [happ, happ2]
              exact ih (u ++ [y]) tail


private theorem applyPos0_append_left {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (k : Nat) (x y : List Q), k + 1 < x.length ->
      applyPos0 n2 k (x ++ y) = applyPos0 n2 k x ++ y
  | 0, [], _, hx => by cases hx
  | 0, [_], _, hx => by cases Nat.lt_of_succ_lt_succ hx
  | 0, _ :: _ :: _, _, _ => rfl
  | k + 1, [], _, hx => by cases hx
  | k + 1, a :: rest, y, hx => by
      simp only [applyPos0, List.cons_append]
      exact congrArg (fun t => a :: t) (applyPos0_append_left n2 k rest y (Nat.lt_of_succ_lt_succ hx))

private theorem applyPos_append_left {Q : Type} (n2 : Q -> Q -> Prod Q Q)
    (i : Nat) (x y : List Q) (hi : 1 <= i) (hx : i < x.length) :
    applyPos n2 i (x ++ y) = applyPos n2 i x ++ y := by
  cases i with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hi)
  | succ k => exact applyPos0_append_left n2 k x y hx

private theorem applySeq_append_left {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (pos : List Nat) (x y : List Q),
      (forall i : Nat, Membership.mem pos i -> 1 <= i /\ i < x.length) ->
      applySeq n2 pos (x ++ y) = applySeq n2 pos x ++ y
  | [], _, _, _ => rfl
  | i :: pos, x, y, hpos => by
      simp only [applySeq, List.foldl_cons]
      have hi := hpos i List.mem_cons_self
      rw [applyPos_append_left n2 i x y hi.1 hi.2]
      apply applySeq_append_left n2 pos (applyPos n2 i x) y
      intro j hj
      have hj0 := hpos j (List.mem_cons_of_mem i hj)
      rw [applyPos_length]
      exact hj0

private theorem applyPos_shift_append {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (u : List Q) (i : Nat) (w : List Q), 1 <= i ->
      applyPos n2 (u.length + i) (u ++ w) = u ++ applyPos n2 i w
  | [], _, _, _ => by rw [List.length_nil, Nat.zero_add, List.nil_append, List.nil_append]
  | _ :: _, 0, _, hi => False.elim (Nat.not_succ_le_zero 0 hi)
  | a :: u, k + 1, w, _ => by
      have hsum : (a :: u).length + (k + 1) = (u.length + k) + 2 := by
        rw [List.length_cons, Nat.add_right_comm u.length 1 (k + 1), <- Nat.add_assoc u.length k 1,
          Nat.add_assoc]
      have hsum' : u.length + (k + 1) = (u.length + k) + 1 := (Nat.add_assoc _ _ _).symm
      rw [hsum, List.cons_append]
      change a :: applyPos0 n2 (u.length + k) (u ++ w) = a :: (u ++ applyPos n2 (k + 1) w)
      have hrec := applyPos_shift_append n2 u (k + 1) w (Nat.succ_le_succ (Nat.zero_le k))
      rw [hsum'] at hrec
      exact congrArg (fun t => a :: t) hrec

private theorem applySeq_shift_append {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (pos : List Nat) (u w : List Q),
      (forall i : Nat, Membership.mem pos i -> 1 <= i) ->
      applySeq n2 (pos.map (fun i => u.length + i)) (u ++ w) = u ++ applySeq n2 pos w
  | [], _, _, _ => rfl
  | i :: pos, u, w, hpos => by
      simp only [List.map_cons, applySeq, List.foldl_cons]
      have hi := hpos i List.mem_cons_self
      change applySeq n2 (pos.map (fun j => u.length + j))
          (applyPos n2 (u.length + i) (u ++ w)) =
        u ++ applySeq n2 pos (applyPos n2 i w)
      rw [applyPos_shift_append n2 u i w hi]
      exact applySeq_shift_append n2 pos u (applyPos n2 i w)
        (fun j hj => hpos j (List.mem_cons_of_mem i hj))

private theorem rtlInsert_applySeq {Q : Type} (n2 : Q -> Q -> Prod Q Q) :
    forall (u : List Q) (q : Q),
      Exists fun pos : List Nat =>
        (forall i : Nat, Membership.mem pos i -> 1 <= i /\ i < (u ++ [q]).length) /\
          applySeq n2 pos (u ++ [q]) = rtlInsert n2 u q
  | [], q => Exists.intro [] (And.intro (fun _ h => absurd h List.not_mem_nil) rfl)
  | x :: u, q => by
      match rtlInsert_applySeq n2 u q with
      | Exists.intro pos (And.intro hpos hreach) =>
        have hpos1 : forall i, Membership.mem pos i -> 1 <= i := fun i hi => (hpos i hi).1
        have hlift : applySeq n2 (pos.map (fun i => i + 1)) (x :: (u ++ [q])) =
            x :: applySeq n2 pos (u ++ [q]) := by
          have hs := applySeq_shift_append n2 pos [x] (u ++ [q]) hpos1
          have hlen1 : [x].length = 1 := rfl
          have hmap : pos.map (fun i => [x].length + i) = pos.map (fun i => i + 1) := by
            apply List.map_congr_left
            intro i _
            rw [hlen1]
            exact Nat.add_comm 1 i
          rw [hmap] at hs
          exact hs
        refine Exists.intro (pos.map (fun i => i + 1) ++ [1]) (And.intro ?_ ?_)
        . intro i hi
          simp only [List.mem_append, List.mem_map, List.mem_singleton] at hi
          cases hi with
          | inl hm =>
              match hm with
              | Exists.intro j (And.intro hjmem hj) =>
                rw [<- hj]
                have hjbd := hpos j hjmem
                refine And.intro (Nat.le_add_left 1 j) ?_
                simp only [List.cons_append, List.length_cons]
                exact Nat.succ_lt_succ hjbd.2
          | inr h1 =>
              rw [h1]
              refine And.intro (Nat.le_refl 1) ?_
              rw [List.length_append, List.length_cons, List.length_singleton, Nat.add_assoc]
              exact Nat.succ_lt_succ (Nat.zero_lt_succ u.length)
        . rw [applySeq_append]
          change applySeq n2 [1] (applySeq n2 (pos.map (fun i => i + 1)) (x :: (u ++ [q]))) = _
          rw [hlift, hreach]
          simp only [applySeq, List.foldl_cons, List.foldl_nil, applyPos, applyPos0, rtlInsert]
          rfl

private theorem normRTL_applySeq {Q : Type} (n2 : Q -> Q -> Prod Q Q) (w : List Q) :
    Exists fun pos : List Nat =>
      (forall i : Nat, Membership.mem pos i -> 1 <= i /\ i < w.length) /\
        applySeq n2 pos w = normRTL n2 w := by
  match List.eq_nil_or_concat w with
  | Or.inl hnil =>
      subst hnil
      exact Exists.intro [] (And.intro (fun _ h => absurd h List.not_mem_nil) rfl)
  | Or.inr (Exists.intro u (Exists.intro q huq)) =>
    dsimp only at huq
    rw [List.concat_eq_append] at huq
    subst huq
    have hu_len : u.length < (u ++ [q]).length := by
      rw [List.length_append, List.length_singleton]
      exact Nat.lt_succ_self u.length
    match normRTL_applySeq n2 u with
    | Exists.intro p1 (And.intro hp1 hr1) =>
      match rtlInsert_applySeq n2 (normRTL n2 u) q with
      | Exists.intro p2 (And.intro hp2 hr2) =>
        refine Exists.intro (p1 ++ p2) (And.intro ?_ ?_)
        . intro i hi
          cases List.mem_append.mp hi with
          | inl hi1 =>
              have h1 := hp1 i hi1
              refine And.intro h1.1 ?_
              rw [List.length_append, List.length_singleton]
              exact Nat.lt_trans h1.2 (Nat.lt_succ_self u.length)
          | inr hi2 =>
              have h2 := hp2 i hi2
              rw [List.length_append, normRTL_length] at h2
              rw [List.length_append]
              exact h2
        . rw [applySeq_append, applySeq_append_left n2 p1 u [q] hp1, hr1]
          rw [hr2]
          simp [normRTL]
termination_by w.length

/-- `normRTL` is invariant under `applySeq`. -/
theorem normRTL_applySeq_eq {Q : Type} (n2 : Q -> Q -> Prod Q Q) (hd : CondDiamond n2) :
    forall (pos : List Nat) (w : List Q), normRTL n2 (applySeq n2 pos w) = normRTL n2 w
  | [], _ => rfl
  | i :: pos, w => by
      simp only [applySeq, List.foldl_cons]
      change normRTL n2 (applySeq n2 pos (applyPos n2 i w)) = normRTL n2 w
      rw [normRTL_applySeq_eq n2 hd pos]
      cases i with
      | zero => rfl
      | succ k => exact normRTL_applyPos0 n2 hd k w

private theorem normRTL_ctx_raw {Q : Type} (n2 : Q -> Q -> Prod Q Q) (hd : CondDiamond n2) :
    forall u w v : List Q, normRTL n2 (u ++ normRTL n2 w ++ v) = normRTL n2 (u ++ w ++ v) := by
  intro u w v
  match normRTL_applySeq n2 w with
  | Exists.intro pos (And.intro hpos hreach) =>
    have hpos1 : forall i, Membership.mem pos i -> 1 <= i := fun i hi => (hpos i hi).1
    have h1 : applySeq n2 (pos.map (fun i => u.length + i)) (u ++ w ++ v) =
        u ++ normRTL n2 w ++ v := by
      have hleft := applySeq_append_left n2 pos w v hpos
      rw [hreach] at hleft
      have hsh := applySeq_shift_append n2 pos u (w ++ v) hpos1
      rw [hleft] at hsh
      simpa [List.append_assoc] using hsh
    rw [<- h1]
    exact normRTL_applySeq_eq n2 hd (pos.map (fun i => u.length + i)) (u ++ w ++ v)

/-- Constructive extension theorem: any idempotent `n2` satisfying `CondDiamond` extends
    canonically to a full quadratic normalisation `QuadNorm Q`. -/
def QuadNorm.ofCondDiamond {Q : Type} (n2 : Q -> Q -> Prod Q Q) (hd : CondDiamond n2) :
    QuadNorm Q :=
  let N0 : Normalisation Q :=
    { n := normRTL n2
      len := normRTL_length n2
      singleton := fun _ => rfl
      ctx := normRTL_ctx_raw n2 hd }
  have hn2_eq : n2Pair N0 = n2 := funext (fun _ => funext (fun _ => rfl))
  { toNormalisation := N0
    normal_iff_factors := fun w => by
      change normRTL n2 w = w <-> AdjNormal (n2Pair N0) w
      rw [hn2_eq]
      constructor
      . intro heq
        rw [<- heq]
        exact normRTL_adjNormal n2 hd w
      . intro hadj
        exact normRTL_of_adjNormal n2 w hadj
    reach_normal := fun w => by
      match normRTL_applySeq n2 w with
      | Exists.intro pos (And.intro hpos hreach) =>
        change Exists fun p : List Nat =>
          (forall i : Nat, Membership.mem p i -> 1 <= i) /\ applySeq (n2Pair N0) p w = normRTL n2 w
        rw [hn2_eq]
        exact Exists.intro pos (And.intro (fun i hi => (hpos i hi).1) hreach) }

/-! ## Section 5: Presentation Congruences `EqN` and `EqN1` (Unit Presentation Quotients) -/

/-- Length-preserving congruence `u equiv_N v` in the semigroup `Q^+ / equiv_N`. -/
def EqN {Q : Type} (N : Normalisation Q) (u v : List Q) : Prop :=
  N.n u = N.n v

/-- `EqN` implies equal lengths. -/
theorem EqN.length_eq {Q : Type} {N : Normalisation Q} {u v : List Q}
    (h : EqN N u v) : u.length = v.length := by
  rw [<- N.len u, <- N.len v, h]

/-- Under `CondOne` and quadraticity, prepending unit `u1` commutes with `N.n`. -/
theorem QuadNorm.n_cons_one {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) (w : List Q) :
    N.n (u1 :: w) = u1 :: N.n w := by
  have hctx : N.n ([u1] ++ N.n w ++ []) = N.n ([u1] ++ w ++ []) := N.ctx [u1] w []
  have hadj : AdjNormal (n2Pair N.toNormalisation) (u1 :: N.n w) := by
    have hnw : AdjNormal (n2Pair N.toNormalisation) (N.n w) :=
      (N.normal_iff_factors (N.n w)).mp (N.idem w)
    cases hw : N.n w with
    | nil => trivial
    | cons a rest =>
        rw [hw] at hnw
        exact And.intro (h1 a).1 hnw
  have hfix : N.n (u1 :: N.n w) = u1 :: N.n w := (N.normal_iff_factors (u1 :: N.n w)).mpr hadj
  simpa [hfix] using hctx.symm

/-- Under `CondOne` and quadraticity, prepending `u1^r` commutes with `N.n`. -/
theorem QuadNorm.n_replicate_one_append {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) :
    forall (r : Nat) (w : List Q), N.n (List.replicate r u1 ++ w) = List.replicate r u1 ++ N.n w
  | 0, _ => rfl
  | r + 1, w => by
      simp only [List.replicate_succ, List.cons_append]
      rw [N.n_cons_one u1 h1, N.n_replicate_one_append u1 h1 r w]

/-- Under `CondOne` and quadraticity, appending `u1` on the right normalizes to `u1 :: N.n w`. -/
theorem QuadNorm.n_append_one {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) (w : List Q) :
    N.n (w ++ [u1]) = u1 :: N.n w := by
  have hadj_snoc : forall u : List Q,
      AdjNormal (n2Pair N.toNormalisation) u -> N.n (u ++ [u1]) = u1 :: u := by
    intro u
    induction hlen : u.length using Nat.strongRecOn generalizing u with
    | ind k ih =>
      intro hadj
      match List.eq_nil_or_concat u with
      | Or.inl hnil =>
          subst hnil
          simpa using N.singleton u1
      | Or.inr (Exists.intro u0 (Exists.intro q hu0)) =>
          dsimp only at hu0
          rw [List.concat_eq_append] at hu0
          subst hu0
          have hk0 : u0.length < (u0 ++ [q]).length := by
            rw [List.length_append, List.length_singleton]
            exact Nat.lt_succ_self u0.length
          have hadj0 : AdjNormal (n2Pair N.toNormalisation) u0 := adjNormal_append_left _ hadj
          have ih0 := ih u0.length (by rw [<- hlen]; exact hk0) u0 rfl hadj0
          have hc1 : N.n (u0 ++ N.n [q, u1] ++ []) = N.n (u0 ++ [q, u1] ++ []) :=
            N.ctx u0 [q, u1] []
          have hc2 : N.n (u0 ++ [u1, q]) = N.n (u0 ++ [q, u1]) := by
            have hq1 : N.n [q, u1] = [u1, q] := by
              rw [n_pair_eq, (h1 q).2]
            simpa [hq1] using hc1
          have hc3 : N.n ([] ++ N.n (u0 ++ [u1]) ++ [q]) = N.n ([] ++ (u0 ++ [u1]) ++ [q]) :=
            N.ctx [] (u0 ++ [u1]) [q]
          have hc4 : N.n ((u1 :: u0) ++ [q]) = N.n (u0 ++ [u1, q]) := by
            simpa [ih0, List.append_assoc] using hc3
          have hnorm_res : N.n (u1 :: (u0 ++ [q])) = u1 :: (u0 ++ [q]) := by
            rw [N.n_cons_one u1 h1, (N.normal_iff_factors (u0 ++ [q])).mpr hadj]
          simpa [List.append_assoc, hnorm_res] using (hc4.trans hc2).symm
  have hc : N.n ([] ++ N.n w ++ [u1]) = N.n ([] ++ w ++ [u1]) := N.ctx [] w [u1]
  have hadj : AdjNormal (n2Pair N.toNormalisation) (N.n w) :=
    (N.normal_iff_factors (N.n w)).mp (N.idem w)
  have hs := hadj_snoc (N.n w) hadj
  simpa [hs] using hc.symm

/-- Monoid presentation congruence `u equiv_{N,1} v` in `Q^* / (equiv_N cup {1 = eps})`. -/
def EqN1 {Q : Type} (N : Normalisation Q) (u1 : Q) (u v : List Q) : Prop :=
  Exists fun a : Nat => Exists fun b : Nat =>
    N.n (List.replicate a u1 ++ u) = N.n (List.replicate b u1 ++ v)

/-- `EqN1` is reflexive. -/
theorem eqN1_refl {Q : Type} (N : Normalisation Q) (u1 : Q) (u : List Q) :
    EqN1 N u1 u u :=
  Exists.intro 0 (Exists.intro 0 rfl)

/-- `EqN1` is symmetric. -/
theorem eqN1_symm {Q : Type} (N : Normalisation Q) (u1 : Q) {u v : List Q}
    (h : EqN1 N u1 u v) : EqN1 N u1 v u :=
  match h with
  | Exists.intro a (Exists.intro b hab) => Exists.intro b (Exists.intro a hab.symm)

/-- `EqN1` is transitive under `CondOne`. -/
private theorem replicate_add_eq {alpha : Type} (a : alpha) :
    forall m n : Nat, List.replicate (m + n) a = List.replicate m a ++ List.replicate n a
  | 0, _ => by rw [Nat.zero_add, List.replicate_zero, List.nil_append]
  | m + 1, n => by
      rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append]
      exact congrArg (fun t => a :: t) (replicate_add_eq a m n)

/-- `EqN1` is transitive under `CondOne`. -/
theorem eqN1_trans {Q : Type} (N : QuadNorm Q) (u1 : Q) (h1 : CondOneN N.toNormalisation u1)
    {u v w : List Q} (huv : EqN1 N.toNormalisation u1 u v)
    (hvw : EqN1 N.toNormalisation u1 v w) : EqN1 N.toNormalisation u1 u w := by
  match huv, hvw with
  | Exists.intro a (Exists.intro b hab), Exists.intro c (Exists.intro d hcd) =>
    refine Exists.intro (c + a) (Exists.intro (b + d) ?_)
    rw [replicate_add_eq u1 c a, List.append_assoc, N.n_replicate_one_append u1 h1 c]
    rw [hab, <- N.n_replicate_one_append u1 h1 c]
    rw [<- List.append_assoc, <- replicate_add_eq u1 c b, Nat.add_comm c b, replicate_add_eq u1 b c]
    rw [List.append_assoc, N.n_replicate_one_append u1 h1 b, hcd]
    rw [<- N.n_replicate_one_append u1 h1 b, <- List.append_assoc, <- replicate_add_eq u1 b d]

/-- Commutation of `u1^r` past a word `x` under `N.n`. -/
theorem QuadNorm.n_replicate_one_comm {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) :
    forall (r : Nat) (x : List Q), N.n (List.replicate r u1 ++ x) = N.n (x ++ List.replicate r u1)
  | 0, x => by simp
  | r + 1, x => by
      have hrep : List.replicate (r + 1) u1 = [u1] ++ List.replicate r u1 := rfl
      rw [hrep, List.append_assoc]
      change N.n (u1 :: (List.replicate r u1 ++ x)) = N.n (x ++ ([u1] ++ List.replicate r u1))
      rw [N.n_cons_one u1 h1, N.n_replicate_one_comm u1 h1 r x]
      have hrep2 : x ++ ([u1] ++ List.replicate r u1) = (x ++ [u1]) ++ List.replicate r u1 := by
        simp [List.append_assoc]
      rw [hrep2]
      have hc : N.n ([] ++ N.n (x ++ [u1]) ++ List.replicate r u1) =
          N.n ([] ++ (x ++ [u1]) ++ List.replicate r u1) :=
        N.ctx [] (x ++ [u1]) (List.replicate r u1)
      rw [N.n_append_one u1 h1 x] at hc
      simp only [List.nil_append] at hc
      change N.n (u1 :: (N.n x ++ List.replicate r u1)) = N.n ((x ++ [u1]) ++ List.replicate r u1) at hc
      rw [N.n_cons_one u1 h1] at hc
      have hc2 : N.n ([] ++ N.n x ++ List.replicate r u1) = N.n ([] ++ x ++ List.replicate r u1) :=
        N.ctx [] x (List.replicate r u1)
      simp only [List.nil_append] at hc2
      rw [hc2] at hc
      exact hc

/-- `EqN1` is left-congruent with respect to concatenation. -/
theorem eqN1_append_left {Q : Type} (N : QuadNorm Q) (u1 : Q) (h1 : CondOneN N.toNormalisation u1)
    (x : List Q) {u v : List Q} (h : EqN1 N.toNormalisation u1 u v) :
    EqN1 N.toNormalisation u1 (x ++ u) (x ++ v) := by
  match h with
  | Exists.intro a (Exists.intro b hab) =>
    refine Exists.intro a (Exists.intro b ?_)
    have hL : N.n (List.replicate a u1 ++ (x ++ u)) = N.n (x ++ N.n (List.replicate a u1 ++ u)) := by
      have h1_eq : N.n (List.replicate a u1 ++ (x ++ u)) =
          N.n (N.n (List.replicate a u1 ++ x) ++ u) := by
        simpa [List.append_assoc] using (N.ctx [] (List.replicate a u1 ++ x) u).symm
      have h2_eq : N.n (x ++ List.replicate a u1 ++ u) =
          N.n (N.n (x ++ List.replicate a u1) ++ u) := by
        simpa [List.append_assoc] using (N.ctx [] (x ++ List.replicate a u1) u).symm
      have h3_eq : N.n (x ++ (List.replicate a u1 ++ u)) =
          N.n (x ++ N.n (List.replicate a u1 ++ u)) := by
        simpa [List.append_nil] using (N.ctx x (List.replicate a u1 ++ u) []).symm
      exact h1_eq.trans (by rw [N.n_replicate_one_comm u1 h1 a x, <- h2_eq, List.append_assoc, h3_eq])
    have hR : N.n (List.replicate b u1 ++ (x ++ v)) = N.n (x ++ N.n (List.replicate b u1 ++ v)) := by
      have h1_eq : N.n (List.replicate b u1 ++ (x ++ v)) =
          N.n (N.n (List.replicate b u1 ++ x) ++ v) := by
        simpa [List.append_assoc] using (N.ctx [] (List.replicate b u1 ++ x) v).symm
      have h2_eq : N.n (x ++ List.replicate b u1 ++ v) =
          N.n (N.n (x ++ List.replicate b u1) ++ v) := by
        simpa [List.append_assoc] using (N.ctx [] (x ++ List.replicate b u1) v).symm
      have h3_eq : N.n (x ++ (List.replicate b u1 ++ v)) =
          N.n (x ++ N.n (List.replicate b u1 ++ v)) := by
        simpa [List.append_nil] using (N.ctx x (List.replicate b u1 ++ v) []).symm
      exact h1_eq.trans (by rw [N.n_replicate_one_comm u1 h1 b x, <- h2_eq, List.append_assoc, h3_eq])
    exact hL.trans ((congrArg (fun t => N.n (x ++ t)) hab).trans hR.symm)

/-- `EqN1` is right-congruent with respect to concatenation. -/
theorem eqN1_append_right {Q : Type} (N : QuadNorm Q) (u1 : Q)
    {u v : List Q} (y : List Q) (h : EqN1 N.toNormalisation u1 u v) :
    EqN1 N.toNormalisation u1 (u ++ y) (v ++ y) := by
  match h with
  | Exists.intro a (Exists.intro b hab) =>
    refine Exists.intro a (Exists.intro b ?_)
    have hL := N.ctx [] (List.replicate a u1 ++ u) y
    have hR := N.ctx [] (List.replicate b u1 ++ v) y
    simp only [List.nil_append, List.append_assoc] at hL hR
    rw [<- hL, hab, hR]

/-- Unit law `[u1] equiv_{N,1} []`. -/
theorem eqN1_one {Q : Type} (N : Normalisation Q) (u1 : Q) : EqN1 N u1 [u1] [] :=
  Exists.intro 0 (Exists.intro 1 rfl)

/-- Normalisation law `N.n w equiv_{N,1} w`. -/
theorem eqN1_n {Q : Type} (N : Normalisation Q) (u1 : Q) (w : List Q) :
    EqN1 N u1 (N.n w) w :=
  Exists.intro 0 (Exists.intro 0 (by simpa using N.idem w))

/-- Equal-length words equivalent under `EqN1` have identical normalisations (`EqN`). -/
theorem eqN_of_eqN1_eq_len {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) {u v : List Q}
    (h : EqN1 N.toNormalisation u1 u v) (hlen : u.length = v.length) :
    EqN N.toNormalisation u v := by
  match h with
  | Exists.intro a (Exists.intro b hab) =>
    have hl := congrArg List.length hab
    rw [N.len, N.len, List.length_append, List.length_append,
      List.length_replicate, List.length_replicate, hlen] at hl
    have hab_eq : a = b := Nat.add_right_cancel hl
    subst hab_eq
    rw [N.n_replicate_one_append u1 h1, N.n_replicate_one_append u1 h1] at hab
    exact List.append_cancel_left hab

/-- Setoid of `List Q` modulo `EqN1`. -/
def eqN1Setoid {Q : Type} (N : QuadNorm Q) (u1 : Q) (h1 : CondOneN N.toNormalisation u1) :
    Setoid (List Q) where
  r := EqN1 N.toNormalisation u1
  iseqv :=
    { refl := eqN1_refl N.toNormalisation u1
      symm := eqN1_symm N.toNormalisation u1
      trans := eqN1_trans N u1 h1 }

/-- Quotient monoid `S = Q^* / equiv_{N,1}` defined by `(Q, N)` and unit `u1`. -/
abbrev QuotMonoid {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) : Type :=
  Quotient (eqN1Setoid N u1 h1)

/-- Multiplication in `QuotMonoid N u1 h1`. -/
def quotMonoidMul {Q : Type} (N : QuadNorm Q) (u1 : Q) (h1 : CondOneN N.toNormalisation u1) :
    QuotMonoid N u1 h1 -> QuotMonoid N u1 h1 -> QuotMonoid N u1 h1 :=
  quotLift2 (fun u v => Quotient.mk (eqN1Setoid N u1 h1) (u ++ v))
    (fun _u1' u2' v1' _v2' hu hv => Quotient.sound (eqN1_trans N u1 h1
      (eqN1_append_right N u1 u2' hu) (eqN1_append_left N u1 h1 v1' hv)))

/-- `MonoidStr` instance on `QuotMonoid N u1 h1`. -/
instance instMonoidQuotMonoid {Q : Type} (N : QuadNorm Q) (u1 : Q)
    (h1 : CondOneN N.toNormalisation u1) :
    Baudru21.MonoidStr (QuotMonoid N u1 h1) where
  one := Quotient.mk (eqN1Setoid N u1 h1) []
  mul := quotMonoidMul N u1 h1
  mul_assoc x y z := by
    induction x using Quotient.ind with
    | _ u =>
      induction y using Quotient.ind with
      | _ v =>
        induction z using Quotient.ind with
        | _ w =>
          change Quotient.mk (eqN1Setoid N u1 h1) ((u ++ v) ++ w) =
            Quotient.mk (eqN1Setoid N u1 h1) (u ++ (v ++ w))
          rw [List.append_assoc]
  one_mul x := Quotient.inductionOn x (fun _ => rfl)
  mul_one x := Quotient.inductionOn x (fun u => by
    change Quotient.mk (eqN1Setoid N u1 h1) (u ++ []) = Quotient.mk (eqN1Setoid N u1 h1) u
    rw [List.append_nil])

/-- Explicit monoid isomorphism between `M1` and `M2`. -/
structure MonoidIso (M1 M2 : Type) [Baudru21.MonoidStr M1] [Baudru21.MonoidStr M2] where
  toFun : M1 -> M2
  invFun : M2 -> M1
  left_inv : forall x : M1, invFun (toFun x) = x
  right_inv : forall y : M2, toFun (invFun y) = y
  map_one : toFun Baudru21.MonoidStr.one = Baudru21.MonoidStr.one
  map_mul : forall a b : M1,
    toFun (Baudru21.MonoidStr.mul a b) = Baudru21.MonoidStr.mul (toFun a) (toFun b)

end PNP.Picantin19

