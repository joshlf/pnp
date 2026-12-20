/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25TotalDomSubCore

/-!
# Semigroup Cardinality Bounds, Short Generator Chains, and `Omega` Matrix `MProg`s

This module builds on `PNP.DaviaudPT25TotalDomSubCore` to supply the combinatorial bounds and
linear-space `Omega`-matrix subroutines required for the `PSPACE` decision procedure of the
max-plus automaton Big-O problem:
1. **Semigroup Cardinality and Short Generator Chains (`Section 1`):**
   - `mBarABCard_le`: proves `mBarABCard A B <= 1 + 3 * qASize ^ 2 * 3 ^ (qBSize ^ 2)`.
   - `mBarABCard_poly_bound`: derives `3 * mBarABCard A B < 2 ^ (polyBound 4 2 |(A, B)|)`,
     fitting both generator-chain and tractable-witness loop counters in quadratic space.
   - `IsGenBar`, `prodBar`, and `inMBarAB_short_gen_chain`: every element of `barM_{A,B}` admits
     a generator factorization of length `m` with `1 <= m <= mBarABCard A B`, along with left-
     and right-multiplication fold identities over `Omega`.
2. **`Omega`-Matrix Tape Representation and `MProg` Subroutines (`Section 2`):**
   - `IsOmegaMatTape` and `tapesDistinct` for row-major `q x q` `Omega` matrices over `alpha >= 5`.
   - Deterministic space-bounded matrix programs and exact big-step specifications:
     `copyMatProg`, `matBarProg`, `matEqProg`, `matMulOmegaProg`, `matIsPathIdemProg`,
     `matDiagStabProg`, `matStabProg`, `matBracketDiagProg`, `matFlatProg`, and
     `extractBTransProg`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

/-! ## Section 1: Semigroup Cardinality Bounds and Short Generator Chains -/

private theorem length_flatMap_const {alpha beta : Type} (xs : List alpha) (f : alpha -> List beta) (m : Nat)
    (hm : forall x, (f x).length = m) : (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hm x, ih]
    rw [Nat.succ_mul, Nat.add_comm]

private theorem length_allFinFuns {alpha : Type} (vals : List alpha) :
    forall k : Nat, (allFinFuns vals k).length = vals.length ^ k
  | 0 => rfl
  | k + 1 => by
    dsimp only [allFinFuns]
    rw [length_flatMap_const _ _ vals.length (fun _ => by simp only [List.length_map]),
        length_allFinFuns vals k, Nat.pow_succ]

private theorem length_allSemigroupElemBar (qSize d : Nat) :
    (SemigroupElem.allSemigroupElemBar qSize d).length = 1 + 3 * qSize ^ 2 * 3 ^ (d ^ 2) := by
  dsimp only [SemigroupElem.allSemigroupElemBar]
  rw [List.length_cons]
  have hMats : (allFinFuns (allFinFuns SemigroupElem.allOmegaBar d) d).length = 3 ^ (d * d) := by
    rw [length_allFinFuns, length_allFinFuns]
    change (3 ^ d) ^ d = 3 ^ (d * d)
    rw [<- Nat.pow_mul]
  rw [length_flatMap_const _ _ (3 * (qSize * 3 ^ (d * d))) (fun _ => by
        rw [length_flatMap_const _ _ (qSize * 3 ^ (d * d)) (fun _ => by
          rw [length_flatMap_const _ _ (3 ^ (d * d)) (fun _ => by simp only [List.length_map, hMats]),
              length_allFin])]
        rfl),
      length_allFin]
  have hq2 : qSize ^ 2 = qSize * qSize := by rw [Nat.pow_succ, Nat.pow_one]
  have hd2 : d ^ 2 = d * d := by rw [Nat.pow_succ, Nat.pow_one]
  rw [hq2, hd2]
  have hmul : qSize * (3 * (qSize * 3 ^ (d * d))) = 3 * (qSize * qSize) * 3 ^ (d * d) := by
    calc qSize * (3 * (qSize * 3 ^ (d * d)))
        = (qSize * 3) * (qSize * 3 ^ (d * d)) := (Nat.mul_assoc _ _ _).symm
      _ = (3 * qSize) * (qSize * 3 ^ (d * d)) := by rw [Nat.mul_comm qSize 3]
      _ = ((3 * qSize) * qSize) * 3 ^ (d * d) := (Nat.mul_assoc _ _ _).symm
      _ = (3 * (qSize * qSize)) * 3 ^ (d * d) := by rw [Nat.mul_assoc 3 qSize qSize]
  rw [hmul, Nat.add_comm]

/-- Cardinality upper bound `|barM_{A,B}| <= 1 + 3 * qASize ^ 2 * 3 ^ (qBSize ^ 2)`. -/
theorem mBarABCard_le {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    mBarABCard A B <= 1 + 3 * qASize ^ 2 * 3 ^ (qBSize ^ 2) := by
  have hle := noDup_length_le (mBarABList A B) (SemigroupElem.allSemigroupElemBar qASize qBSize)
    (noDup_mBarABList A B) (fun e _ => SemigroupElem.mem_allSemigroupElemBar qASize qBSize e)
  rw [length_allSemigroupElemBar] at hle
  exact hle

private theorem nat_lt_two_pow : forall n : Nat, n < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    have ih := nat_lt_two_pow n
    rw [Nat.pow_succ]
    cases n with
    | zero => omega
    | succ m => omega

private theorem nat_pow_le_pow_left {a b : Nat} (h : a <= b) : forall k : Nat, a ^ k <= b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (nat_pow_le_pow_left h k) h

private theorem nat_pow_le_pow_right_local {b : Nat} (hb : 1 <= b) :
    forall {m n : Nat}, m <= n -> b ^ m <= b ^ n := by
  intro m n hmn
  induction hmn with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    rw [Nat.pow_succ]
    have h1 : b ^ k * 1 <= b ^ k * b := Nat.mul_le_mul_left (b ^ k) hb
    rw [Nat.mul_one] at h1
    exact Nat.le_trans ih h1

/-- Quadratic bit-width bound: `3 * |barM_{A,B}| < 2 ^ (polyBound 4 2 |(A, B)|)`. -/
theorem mBarABCard_poly_bound {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    3 * mBarABCard A B < 2 ^ (polyBound 4 2 (encodeMaxPlusPair A B).length) := by
  let n := (encodeMaxPlusPair A B).length
  have hLen := encodeMaxPlusPair_length_bounds A B
  have hqA : qASize <= n := by dsimp only [n]; omega
  have hqB : qBSize <= n := by dsimp only [n]; omega
  have hCard := mBarABCard_le A B
  have hA1 : qASize <= 2 ^ n := Nat.le_of_lt (Nat.lt_of_le_of_lt hqA (nat_lt_two_pow n))
  have hA2 : qASize ^ 2 <= 2 ^ (2 * n) := by
    rw [Nat.pow_succ, Nat.pow_one]
    have h1 : qASize * qASize <= 2 ^ n * 2 ^ n := Nat.mul_le_mul hA1 hA1
    rw [<- Nat.pow_add, show n + n = 2 * n by omega] at h1
    exact h1
  have hB2le : qBSize ^ 2 <= n * n := by
    rw [Nat.pow_succ, Nat.pow_one]
    exact Nat.mul_le_mul hqB hqB
  have hB3 : 3 ^ (qBSize ^ 2) <= 2 ^ (2 * (n * n)) := by
    have h1 : 3 ^ (qBSize ^ 2) <= (2 ^ 2) ^ (qBSize ^ 2) := nat_pow_le_pow_left (by omega) _
    rw [<- Nat.pow_mul] at h1
    exact Nat.le_trans h1 (nat_pow_le_pow_right_local (by omega) (Nat.mul_le_mul_left 2 hB2le))
  have hTerm : 9 * qASize ^ 2 * 3 ^ (qBSize ^ 2) <= 2 ^ (4 + 2 * n + 2 * (n * n)) := by
    have h9 : 9 <= 2 ^ 4 := by decide
    have h1 : 9 * qASize ^ 2 <= 2 ^ 4 * 2 ^ (2 * n) := Nat.mul_le_mul h9 hA2
    have h2 : 9 * qASize ^ 2 * 3 ^ (qBSize ^ 2) <= 2 ^ 4 * 2 ^ (2 * n) * 2 ^ (2 * (n * n)) :=
      Nat.mul_le_mul h1 hB3
    rw [<- Nat.pow_add, <- Nat.pow_add] at h2
    exact h2
  have h3lt : 3 < 2 ^ (4 + 2 * n + 2 * (n * n)) := by
    have h16 : 3 < 2 ^ 4 := by decide
    exact Nat.lt_of_lt_of_le h16 (nat_pow_le_pow_right_local (by omega) (by omega))
  have hMulCard : 3 * mBarABCard A B <= 3 + 9 * qASize ^ 2 * 3 ^ (qBSize ^ 2) := by
    have h1 : 3 * mBarABCard A B <= 3 * (1 + 3 * qASize ^ 2 * 3 ^ (qBSize ^ 2)) :=
      Nat.mul_le_mul_left 3 hCard
    rw [Nat.mul_add, Nat.mul_one, <- Nat.mul_assoc, <- Nat.mul_assoc] at h1
    exact h1
  have hLtPow : 3 * mBarABCard A B < 2 ^ (5 + 2 * n + 2 * (n * n)) := by
    have hPowStep : 2 ^ (5 + 2 * n + 2 * (n * n)) =
        2 ^ (4 + 2 * n + 2 * (n * n)) + 2 ^ (4 + 2 * n + 2 * (n * n)) := by
      have hexp : 5 + 2 * n + 2 * (n * n) = (4 + 2 * n + 2 * (n * n)) + 1 := by omega
      rw [hexp, Nat.pow_succ, Nat.mul_two]
    rw [hPowStep]; omega
  have hExpLe : 5 + 2 * n + 2 * (n * n) <= polyBound 4 2 n := by
    dsimp only [polyBound]
    rw [Nat.pow_succ, Nat.pow_one]
    have hsq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    rw [hsq]; omega
  exact Nat.lt_of_lt_of_le hLtPow (nat_pow_le_pow_right_local (by omega) hExpLe)

/-- Predicate identifying single-letter generators `genStepBar A B a p q` of `barM_{A,B}`. -/
def IsGenBar {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    (g : SemigroupElem qASize qBSize OmegaBar) : Prop :=
  exists (a : Fin sigmaSize) (p q : Fin qASize), g = genStepBar A B a p q

/-- Left-associated product of a nonempty chain `g0 :: gs` in `SemigroupElem qASize qBSize OmegaBar`. -/
def prodBar {qASize qBSize : Nat} (g0 : SemigroupElem qASize qBSize OmegaBar) :
    List (SemigroupElem qASize qBSize OmegaBar) -> SemigroupElem qASize qBSize OmegaBar
  | [] => g0
  | g :: gs => prodBar (g0.mul srOmegaBar g) gs

private theorem prodBar_append {qASize qBSize : Nat}
    (g0 : SemigroupElem qASize qBSize OmegaBar)
    (xs ys : List (SemigroupElem qASize qBSize OmegaBar)) :
    prodBar g0 (xs ++ ys) = prodBar (prodBar g0 xs) ys := by
  induction xs generalizing g0 with
  | nil => rfl
  | cons x xs ih => exact ih (g0.mul srOmegaBar x)

private theorem prodBar_mul_left {qASize qBSize : Nat}
    (x g0 : SemigroupElem qASize qBSize OmegaBar)
    (gs : List (SemigroupElem qASize qBSize OmegaBar)) :
    prodBar (x.mul srOmegaBar g0) gs = x.mul srOmegaBar (prodBar g0 gs) := by
  induction gs generalizing g0 with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [prodBar]
    rw [SemigroupElem.mul_assoc]
    exact ih (g0.mul srOmegaBar g)

/-- Any nonempty chain of generators evaluates to an element of `barM_{A,B}`. -/
theorem prodBar_inMBarAB {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    {g0 : SemigroupElem qASize qBSize OmegaBar}
    {gs : List (SemigroupElem qASize qBSize OmegaBar)}
    (hg0 : InMBarAB A B g0) (hgs : forall g, MemL g gs -> IsGenBar A B g) :
    InMBarAB A B (prodBar g0 gs) := by
  induction gs generalizing g0 with
  | nil => exact hg0
  | cons g gs ih =>
    cases hgs g List.mem_cons_self with | intro a ha =>
    cases ha with | intro p hp => cases hp with | intro q hq =>
    have hg : InMBarAB A B g := by rw [hq]; exact InMBarAB.gen a p q
    exact ih (InMBarAB.mul hg0 hg) (fun x hx => hgs x (List.mem_cons_of_mem g hx))

private theorem inMBarAB_exists_gen_chain {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    {e : SemigroupElem qASize qBSize OmegaBar} (he : InMBarAB A B e) :
    exists (g0 : SemigroupElem qASize qBSize OmegaBar)
           (gs : List (SemigroupElem qASize qBSize OmegaBar)),
      IsGenBar A B g0 /\ (forall g, MemL g gs -> IsGenBar A B g) /\ prodBar g0 gs = e := by
  induction he with
  | gen a p q =>
    exact Exists.intro (genStepBar A B a p q) (Exists.intro []
      (And.intro (Exists.intro a (Exists.intro p (Exists.intro q rfl)))
        (And.intro (fun _ h => by cases h) rfl)))
  | mul _ _ ihx ihy =>
    cases ihx with | intro g1 h1 => cases h1 with | intro gs1 h1 =>
    cases ihy with | intro g2 h2 => cases h2 with | intro gs2 h2 =>
    refine Exists.intro g1 (Exists.intro (gs1 ++ g2 :: gs2)
      (And.intro h1.1 (And.intro ?_ ?_)))
    . intro g hg
      cases List.mem_append.mp hg with
      | inl hm => exact h1.2.1 g hm
      | inr hm =>
        cases List.mem_cons.mp hm with
        | inl heq => rw [heq]; exact h2.1
        | inr hm' => exact h2.2.1 g hm'
    . rw [prodBar_append, h1.2.2]
      dsimp only [prodBar]
      rw [prodBar_mul_left, h2.2.2]

private def prodPrefs {qASize qBSize : Nat} (cur : SemigroupElem qASize qBSize OmegaBar) :
    List (SemigroupElem qASize qBSize OmegaBar) -> List (SemigroupElem qASize qBSize OmegaBar)
  | [] => [cur]
  | g :: gs => cur :: prodPrefs (cur.mul srOmegaBar g) gs

private theorem length_prodPrefs {qASize qBSize : Nat} (cur : SemigroupElem qASize qBSize OmegaBar)
    (gs : List (SemigroupElem qASize qBSize OmegaBar)) :
    (prodPrefs cur gs).length = gs.length + 1 := by
  induction gs generalizing cur with
  | nil => rfl
  | cons g gs ih =>
    simp only [prodPrefs, List.length_cons, ih]

private theorem mem_prodPrefs_split {qASize qBSize : Nat}
    {cur x : SemigroupElem qASize qBSize OmegaBar}
    {gs : List (SemigroupElem qASize qBSize OmegaBar)}
    (hx : MemL x (prodPrefs cur gs)) :
    exists ys zs, gs = ys ++ zs /\ prodBar cur ys = x := by
  induction gs generalizing cur with
  | nil =>
    dsimp only [prodPrefs] at hx
    cases List.mem_cons.mp hx with
    | inl h => exact Exists.intro [] (Exists.intro [] (And.intro rfl h.symm))
    | inr h => cases h
  | cons g gs ih =>
    dsimp only [prodPrefs] at hx
    cases List.mem_cons.mp hx with
    | inl h => exact Exists.intro [] (Exists.intro (g :: gs) (And.intro rfl h.symm))
    | inr h =>
      cases ih h with | intro ys hys => cases hys with | intro zs hzs =>
      exact Exists.intro (g :: ys) (Exists.intro zs (And.intro (by rw [hzs.1]; rfl) hzs.2))

private theorem shortenGenChain {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    forall (n : Nat) (cur : SemigroupElem qASize qBSize OmegaBar)
      (gs : List (SemigroupElem qASize qBSize OmegaBar)),
      gs.length <= n -> (forall g, MemL g gs -> IsGenBar A B g) ->
      exists gs' : List (SemigroupElem qASize qBSize OmegaBar),
        gs'.length <= gs.length /\ (forall g, MemL g gs' -> IsGenBar A B g) /\
        prodBar cur gs' = prodBar cur gs /\ NoDup (prodPrefs cur gs') := by
  intro n
  induction n with
  | zero =>
    intro cur gs hlen _
    cases gs with
    | nil =>
      exact Exists.intro [] (And.intro (Nat.le_refl 0)
        (And.intro (fun _ h => by cases h)
          (And.intro rfl (NoDup.cons (fun h => by cases h) NoDup.nil))))
    | cons _ _ => simp only [List.length_cons] at hlen; omega
  | succ n ih =>
    intro cur gs hlen hgs
    cases gs with
    | nil =>
      exact Exists.intro [] (And.intro (Nat.le_refl 0)
        (And.intro (fun _ h => by cases h)
          (And.intro rfl (NoDup.cons (fun h => by cases h) NoDup.nil))))
    | cons g rest =>
      simp only [List.length_cons] at hlen
      have hrestGen : forall x, MemL x rest -> IsGenBar A B x := fun x hx => hgs x (List.mem_cons_of_mem g hx)
      cases ih (cur.mul srOmegaBar g) rest (by omega) hrestGen with | intro rest' hrest' =>
      by_cases hmem : MemL cur (prodPrefs (cur.mul srOmegaBar g) rest')
      . cases mem_prodPrefs_split hmem with | intro ys hys => cases hys with | intro zs hzs =>
        have hzsLe : zs.length <= rest.length := by
          have h1 : rest'.length = ys.length + zs.length := by rw [hzs.1, List.length_append]
          omega
        have hzsLen : zs.length <= n := by omega
        have hzsGen : forall x, MemL x zs -> IsGenBar A B x := fun x hx =>
          hrest'.2.1 x (by rw [hzs.1]; exact List.mem_append.mpr (Or.inr hx))
        cases ih cur zs hzsLen hzsGen with | intro zs' hzs' =>
        have hprodEq : prodBar cur zs = prodBar cur (g :: rest) := by
          dsimp only [prodBar]
          rw [<- hrest'.2.2.1, hzs.1, prodBar_append, hzs.2]
        refine Exists.intro zs' (And.intro ?_ (And.intro hzs'.2.1 (And.intro (hzs'.2.2.1.trans hprodEq) hzs'.2.2.2)))
        simp only [List.length_cons]; omega
      . refine Exists.intro (g :: rest') (And.intro ?_ (And.intro ?_ (And.intro ?_ (NoDup.cons hmem hrest'.2.2.2))))
        . simp only [List.length_cons]; omega
        . intro x hx
          cases List.mem_cons.mp hx with
          | inl heq => rw [heq]; exact hgs g List.mem_cons_self
          | inr hm => exact hrest'.2.1 x hm
        . exact hrest'.2.2.1

/-- Every element of `barM_{A,B}` factors as a nonempty generator chain of length `m = gs.length + 1`
    satisfying `1 <= m <= mBarABCard A B`. -/
theorem inMBarAB_short_gen_chain {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize)
    {e : SemigroupElem qASize qBSize OmegaBar} (he : InMBarAB A B e) :
    exists (g0 : SemigroupElem qASize qBSize OmegaBar)
           (gs : List (SemigroupElem qASize qBSize OmegaBar)),
      IsGenBar A B g0 /\
      (forall g, MemL g gs -> IsGenBar A B g) /\
      gs.length + 1 <= mBarABCard A B /\
      prodBar g0 gs = e := by
  cases inMBarAB_exists_gen_chain A B he with | intro g0 h1 => cases h1 with | intro gs h2 =>
  cases shortenGenChain A B gs.length g0 gs (Nat.le_refl _) h2.2.1 with | intro gs' h3 =>
  have hg0In : InMBarAB A B g0 := by
    cases h2.1 with | intro a ha => cases ha with | intro p hp => cases hp with | intro q hq =>
    rw [hq]; exact InMBarAB.gen a p q
  have hsub : forall x, MemL x (prodPrefs g0 gs') -> MemL x (mBarABList A B) := by
    intro x hx
    cases mem_prodPrefs_split hx with | intro ys hys => cases hys with | intro zs hzs =>
    rw [<- hzs.2]
    exact (mem_mBarABList_iff A B _).mpr (prodBar_inMBarAB A B hg0In (fun g hg =>
      h3.2.1 g (by rw [hzs.1]; exact List.mem_append.mpr (Or.inl hg))))
  have hlen := noDup_length_le (prodPrefs g0 gs') (mBarABList A B) h3.2.2.2 hsub
  rw [length_prodPrefs] at hlen
  exact Exists.intro g0 (Exists.intro gs'
    (And.intro h2.1 (And.intro h3.2.1 (And.intro hlen (h3.2.2.1.trans h2.2.2)))))

/-- Right-multiplication of an `Omega` semigroup element by `(prodBar g0 gs).ofBar` expands to a
    left fold of single-generator right multiplications. -/
theorem mul_ofBar_prodBar_eq_foldl {qASize qBSize : Nat}
    (x : SemigroupElem qASize qBSize Omega)
    (g0 : SemigroupElem qASize qBSize OmegaBar)
    (gs : List (SemigroupElem qASize qBSize OmegaBar)) :
    x.mul srOmega (prodBar g0 gs).ofBar =
      List.foldl (fun acc g => acc.mul srOmega g.ofBar) (x.mul srOmega g0.ofBar) gs := by
  induction gs generalizing x g0 with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [prodBar, List.foldl]
    have h1 := ih x (g0.mul srOmegaBar g)
    rw [SemigroupElem.ofBar_mul, <- SemigroupElem.mul_assoc] at h1
    exact h1

/-- Left-multiplication of an `Omega` semigroup element by `(prodBar g0 gs).ofBar` expands to a
    left fold of single-generator left multiplications in reverse generator order. -/
theorem ofBar_prodBar_mul_eq_foldl_reverse {qASize qBSize : Nat}
    (g0 : SemigroupElem qASize qBSize OmegaBar)
    (gs : List (SemigroupElem qASize qBSize OmegaBar))
    (x : SemigroupElem qASize qBSize Omega) :
    (prodBar g0 gs).ofBar.mul srOmega x =
      List.foldl (fun acc g => g.ofBar.mul srOmega acc) x (g0 :: gs).reverse := by
  induction gs generalizing g0 x with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [prodBar]
    rw [ih (g0.mul srOmegaBar g) x]
    have hrev : (g0 :: g :: gs).reverse = (g :: gs).reverse ++ [g0] := by
      simp only [List.reverse_cons]
    have hrev2 : ((g0.mul srOmegaBar g) :: gs).reverse = gs.reverse ++ [g0.mul srOmegaBar g] := by
      simp only [List.reverse_cons]
    have hrev3 : (g :: gs).reverse = gs.reverse ++ [g] := by
      simp only [List.reverse_cons]
    rw [hrev, hrev2, hrev3, List.foldl_append, List.foldl_append, List.foldl_append]
    dsimp only [List.foldl]
    rw [SemigroupElem.ofBar_mul, SemigroupElem.mul_assoc]

/-! ## Section 2: `Omega`-Matrix Tape Encoding and Deterministic `MProg` Subroutines -/

/-- Predicate stating that cells `0 .. q * q - 1` of `f` store `omegaSym hA (M i j)` in row-major order. -/
def IsOmegaMatTape {alpha q : Nat} (hA : 5 <= alpha) (f : Nat -> Fin alpha) (M : Mat Omega q q) : Prop :=
  forall i j : Fin q, f (i.val * q + j.val) = omegaSym hA (M i j)

private def memTape {k : Nat} (x : Fin k) : List (Fin k) -> Bool
  | [] => false
  | y :: ys => decide (x = y) || memTape x ys

/-- Computable pairwise-distinctness test on a list of tape indices. -/
def tapesDistinct {k : Nat} : List (Fin k) -> Bool
  | [] => true
  | x :: xs => !(memTape x xs) && tapesDistinct xs

private theorem memTape_eq_false_iff {k : Nat} (x : Fin k) (xs : List (Fin k)) :
    memTape x xs = false <-> Not (MemL x xs) := by
  induction xs with
  | nil =>
    constructor
    . intro _ hm; cases hm
    . intro _; rfl
  | cons y ys ih =>
    dsimp only [memTape]
    constructor
    . intro h hm
      cases Bool.or_eq_false_iff.mp h with | intro hxy hys =>
      cases List.mem_cons.mp hm with
      | inl heq => exact of_decide_eq_false hxy heq
      | inr hm' => exact ih.mp hys hm'
    . intro h
      refine Bool.or_eq_false_iff.mpr (And.intro ?_ (ih.mpr (fun hm => h (List.mem_cons_of_mem y hm))))
      exact decide_eq_false (fun heq => h (by rw [heq]; exact List.mem_cons_self))

/-- `tapesDistinct xs = true` is equivalent to `NoDup xs`. -/
theorem tapesDistinct_iff_noDup {k : Nat} (xs : List (Fin k)) :
    tapesDistinct xs = true <-> NoDup xs := by
  induction xs with
  | nil => exact Iff.intro (fun _ => NoDup.nil) (fun _ => rfl)
  | cons x xs ih =>
    dsimp only [tapesDistinct]
    constructor
    . intro h
      cases Bool.and_eq_true_iff.mp h with | intro h1 h2 =>
      have hf : memTape x xs = false := by cases hm : memTape x xs <;> simp_all
      exact NoDup.cons ((memTape_eq_false_iff x xs).mp hf) (ih.mp h2)
    . intro h
      cases h with | cons hnm hnd =>
      have hf : memTape x xs = false := (memTape_eq_false_iff x xs).mpr hnm
      rw [hf, ih.mpr hnd]; rfl

private theorem ne_symm_local {alpha : Type} {a b : alpha} (h : Not (a = b)) : Not (b = a) :=
  fun e => h e.symm

private theorem noDup_head_ne {alpha : Type} {x y : alpha} {xs : List alpha}
    (h : NoDup (x :: xs)) (hy : MemL y xs) : Not (x = y) := by
  cases h with | cons hnm _ =>
  intro heq; rw [heq] at hnm; exact hnm hy

private theorem noDup_tail {alpha : Type} {x : alpha} {xs : List alpha}
    (h : NoDup (x :: xs)) : NoDup xs := by
  cases h with | cons _ hnd => exact hnd

private theorem rowMajor_lt {q : Nat} (i j : Fin q) : i.val * q + j.val < q * q := by
  have h1 : (i.val + 1) * q <= q * q := Nat.mul_le_mul_right q i.isLt
  rw [Nat.succ_mul] at h1
  omega

private theorem rowMajor_pos {q idx : Nat} (h : idx < q * q) : 0 < q := by
  cases q with
  | zero => simp only [Nat.zero_mul] at h; omega
  | succ _ => exact Nat.succ_pos _

private theorem rowMajor_div_lt {q idx : Nat} (h : idx < q * q) : idx / q < q :=
  Nat.div_lt_of_lt_mul h

private theorem rowMajor_mod_lt {q idx : Nat} (h : idx < q * q) : idx % q < q :=
  Nat.mod_lt idx (rowMajor_pos h)

private theorem rowMajor_decomp {q idx : Nat} : (idx / q) * q + idx % q = idx := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod idx q

private theorem rowMajor_diag_mod_iff {q : Nat} (i j : Fin q) :
    (i.val * q + j.val) % (q + 1) = 0 <-> i = j := by
  constructor
  . intro hmod
    let idx := i.val * q + j.val
    let k := idx / (q + 1)
    have hidxEq : k * (q + 1) = idx := by
      have h1 := Nat.div_add_mod idx (q + 1)
      rw [hmod, Nat.add_zero, Nat.mul_comm] at h1
      exact h1
    have hidxLt : idx < q * q := rowMajor_lt i j
    have hkLt : k < q := by
      by_cases hk : k < q
      . exact hk
      . have hge : q * (q + 1) <= k * (q + 1) := Nat.mul_le_mul_right (q + 1) (by omega)
        rw [Nat.mul_succ] at hge
        omega
    have hEq : i.val * q + j.val = k * q + k := by
      have h1 : k * (q + 1) = k * q + k := Nat.mul_succ k q
      rw [<- h1]; exact hidxEq.symm
    have hiEq : i.val = k := by
      by_cases hlt : i.val < k
      . have h1 : (i.val + 1) * q <= k * q := Nat.mul_le_mul_right q hlt
        rw [Nat.succ_mul] at h1; omega
      . by_cases hgt : k < i.val
        . have h1 : (k + 1) * q <= i.val * q := Nat.mul_le_mul_right q hgt
          rw [Nat.succ_mul] at h1; omega
        . omega
    have hjEq : j.val = k := by rw [hiEq] at hEq; omega
    exact Fin.ext (by omega)
  . intro heq
    subst heq
    have h1 : i.val * q + i.val = i.val * (q + 1) := (Nat.mul_succ i.val q).symm
    rw [h1]
    exact Nat.mul_mod_left i.val (q + 1)

private def copyMapCell {k alpha : Nat} (src dst : Fin k) (f : Fin alpha -> Fin alpha) : MProg k alpha :=
  .branchSym src (fun a => .write dst (f a))

private theorem copyMapCell_isDet {k alpha : Nat} (src dst : Fin k) (f : Fin alpha -> Fin alpha) :
    (copyMapCell src dst f).isDet = true := by
  dsimp only [copyMapCell, MProg.isDet]
  rw [List.all_eq_true]; intro _ _; rfl

private theorem copyMapCell_eval {k alpha S : Nat} {src dst : Fin k} {f : Fin alpha -> Fin alpha}
    {st : MState k alpha} (hsp : st.InSpace S) :
    EvalMProg S (copyMapCell src dst f) st (st.write dst (f (st.read src))) :=
  EvalMProg.branchSym hsp (EvalMProg.write hsp)

private def mapMatFromProg {k alpha : Nat} (tQ1 tQ2 src dst : Fin k)
    (f : Fin alpha -> Fin alpha) : MProg k alpha :=
  .seq (forUnary tQ1
          (forUnary tQ2
            (.seq (copyMapCell src dst f)
              (.seq (.move src .right) (.move dst .right)))))
       (.seq (rewind src) (rewind dst))

private theorem mapMatFromProg_isDet {k alpha : Nat} (tQ1 tQ2 src dst : Fin k)
    (f : Fin alpha -> Fin alpha) : (mapMatFromProg tQ1 tQ2 src dst f).isDet = true := by
  dsimp only [mapMatFromProg, MProg.isDet]
  rw [forUnary_isDet (forUnary_isDet (by
        dsimp only [MProg.isDet, MProg.move]; rw [copyMapCell_isDet]; rfl)),
      rewind_isDet, rewind_isDet]; rfl

private theorem mapMatFromProg_eval {k alpha S q base : Nat}
    {tQ1 tQ2 src dst : Fin k} {f : Fin alpha -> Fin alpha} {st : MState k alpha}
    (h12 : Not (tQ1 = tQ2)) (h1S : Not (tQ1 = src)) (h1D : Not (tQ1 = dst))
    (h2S : Not (tQ2 = src)) (h2D : Not (tQ2 = dst)) (hSD : Not (src = dst))
    (hsp : st.InSpace S)
    (hh1 : st.heads tQ1 = 0) (hh2 : st.heads tQ2 = 0)
    (hhS : st.heads src = base) (hhD : st.heads dst = 0)
    (hq : q < S) (hBnd : base + q * q < S)
    (hu1 : IsUnaryLen (st.tapes tQ1) q) (hu2 : IsUnaryLen (st.tapes tQ2) q) :
    EvalMProg S (mapMatFromProg tQ1 tQ2 src dst f) st
      ((st.setHead src 0).setTape dst
        (fun idx => if idx < q * q then f (st.tapes src (base + idx)) else st.tapes dst idx)) := by
  let cellFn (lim : Nat) : Nat -> Fin alpha :=
    fun idx => if idx < lim then f (st.tapes src (base + idx)) else st.tapes dst idx
  let invI (i : Nat) : MState k alpha :=
    (((st.setHead tQ1 i).setHead src (base + i * q)).setHead dst (i * q)).setTape dst (cellFn (i * q))
  have hinvI0 : invI 0 = st := by
    dsimp only [invI, cellFn]
    have hf0 : (fun idx : Nat => if idx < 0 * q then f (st.tapes src (base + idx)) else st.tapes dst idx) =
        st.tapes dst := funext (fun idx => by rw [Nat.zero_mul]; exact ite_eq_right (Nat.not_lt_zero idx))
    rw [hf0, Nat.zero_mul, Nat.add_zero]
    have h1 : st.setHead tQ1 0 = st := by rw [<- hh1, st.setHead_same tQ1]
    have h2 : st.setHead src base = st := by rw [<- hhS, st.setHead_same src]
    rw [h1, h2, <- hhD, st.setHead_same dst, st.setTape_same dst]
  have hforI : EvalMProg S
      (forUnary tQ1 (forUnary tQ2 (.seq (copyMapCell src dst f) (.seq (.move src .right) (.move dst .right)))))
      (invI 0) ((invI q).setHead tQ1 0) := by
    refine forUnary_eval (inv := invI) (by rw [hinvI0]; exact hsp) (by rw [hinvI0]; exact hh1)
      hq (by rw [hinvI0]; exact hu1) ?_
    intro i hi hspi hhdi htpi
    let invJ (j : Nat) : MState k alpha :=
      ((((st.setHead tQ1 i).setHead tQ2 j).setHead src (base + (i * q + j))).setHead dst
        (i * q + j)).setTape dst (cellFn (i * q + j))
    have hinvJ0 : invJ 0 = invI i := by
      dsimp only [invJ, invI]
      rw [Nat.add_zero]
      have ht2 : (st.setHead tQ1 i).setHead tQ2 0 = st.setHead tQ1 i := by
        have hh2' : (st.setHead tQ1 i).heads tQ2 = 0 := by
          dsimp only [MState.setHead]; rw [ite_eq_right (ne_symm_local h12)]; exact hh2
        rw [<- hh2', MState.setHead_same]
      rw [ht2]
    have hforJ : EvalMProg S
        (forUnary tQ2 (.seq (copyMapCell src dst f) (.seq (.move src .right) (.move dst .right))))
        (invJ 0) ((invJ q).setHead tQ2 0) := by
      refine forUnary_eval (inv := invJ) (by rw [hinvJ0]; exact hspi)
        (by rw [hinvJ0]; dsimp only [invI, MState.setTape, MState.setHead]
            rw [ite_eq_right h2D, ite_eq_right h2S, ite_eq_right (ne_symm_local h12)]; exact hh2)
        hq (by rw [hinvJ0]; dsimp only [invI, MState.setTape]; rw [ite_eq_right h2D]; exact hu2) ?_
      intro j hj hspj hhdj htpj
      have hidxBnd : base + (i * q + j) + 1 < S := by
        have h1 : (i + 1) * q <= q * q := Nat.mul_le_mul_right q hi
        rw [Nat.succ_mul] at h1; omega
      have hcp := copyMapCell_eval (src := src) (dst := dst) (f := f) hspj
      have hmS := EvalMProg.move (t := src) (mv := .right) (evalMProg_inSpace hcp).2 (by
        dsimp only [MState.write, invJ, MState.setTape, MState.setHead, applyMove]
        rw [ite_eq_right hSD, ite_eq_left rfl]; omega)
      have hmD := EvalMProg.move (t := dst) (mv := .right) (evalMProg_inSpace hmS).2 (by
        dsimp only [MState.move, MState.write, invJ, MState.setTape, MState.setHead, applyMove]
        rw [ite_eq_right (ne_symm_local hSD), ite_eq_left rfl]; omega)
      have hrdS : (invJ j).read src = st.tapes src (base + (i * q + j)) := by
        dsimp only [MState.read, invJ, MState.setTape, MState.setHead]
        rw [ite_eq_right hSD, ite_eq_right hSD, ite_eq_left rfl]
      refine Exists.intro _ (And.intro (EvalMProg.seq hcp (EvalMProg.seq hmS hmD)) (And.intro ?_ (And.intro ?_ ?_)))
      . dsimp only [MState.move, MState.write]; rw [ite_eq_right h2D, ite_eq_right h2S]; exact hhdj
      . dsimp only [MState.move, MState.write]; rw [ite_eq_right h2D]; exact htpj
      . rw [hrdS]; dsimp only [invJ, MState.move, MState.write, MState.setHead, MState.setTape, applyMove]
        congr 1
        . funext t'; by_cases ht2 : t' = tQ2
          . subst ht2; simp only [ite_true, ite_eq_right h2D, ite_eq_right h2S]
          . by_cases htD : t' = dst
            . subst htD; simp only [ite_true, ite_eq_right ht2, ite_eq_right (ne_symm_local hSD)]; omega
            . by_cases htS : t' = src
              . subst htS; simp only [ite_true, ite_eq_right ht2, ite_eq_right htD]; omega
              . by_cases ht1 : t' = tQ1
                . subst ht1; simp only [ite_true, ite_eq_right ht2, ite_eq_right htD, ite_eq_right htS]
                . simp only [ite_eq_right ht2, ite_eq_right htD, ite_eq_right htS, ite_eq_right ht1]
        . funext t'; by_cases htD : t' = dst
          . subst htD; simp only [ite_true]; funext idx; dsimp only [cellFn]
            by_cases hEq : idx = i * q + j
            . subst hEq; rw [writeTape_self, ite_eq_left (by omega)]
            . rw [writeTape_ne _ _ hEq]
              by_cases hlt : idx < i * q + j
              . rw [ite_eq_left hlt, ite_eq_left (by omega)]
              . rw [ite_eq_right hlt, ite_eq_right (by omega)]
          . simp only [ite_eq_right htD]
    rw [hinvJ0] at hforJ
    refine Exists.intro _ (And.intro hforJ (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [invJ, MState.setHead, MState.setTape]
      rw [ite_eq_right h12, ite_eq_right h1D, ite_eq_right h1S, ite_eq_right h12, ite_eq_left rfl]
    . dsimp only [invJ, MState.setHead, MState.setTape]; rw [ite_eq_right h1D, hinvI0]
    . dsimp only [invJ, invI, MState.move, MState.setHead, MState.setTape, applyMove]; congr 1
      . funext t'; by_cases ht1 : t' = tQ1
        . subst ht1; simp only [ite_true, ite_eq_right h12, ite_eq_right h1D, ite_eq_right h1S]
        . by_cases htD : t' = dst
          . subst htD; simp only [ite_true, ite_eq_right ht1, ite_eq_right (ne_symm_local h2D)]
            rw [Nat.succ_mul]
          . by_cases htS : t' = src
            . subst htS; simp only [ite_true, ite_eq_right ht1, ite_eq_right htD, ite_eq_right (ne_symm_local h2S)]
              rw [Nat.succ_mul]
            . by_cases ht2 : t' = tQ2
              . subst ht2; simp only [ite_true, ite_eq_right ht1, ite_eq_right htD, ite_eq_right htS]; exact hh2.symm
              . simp only [ite_eq_right ht1, ite_eq_right htD, ite_eq_right htS, ite_eq_right ht2]
      . funext t'; by_cases htD : t' = dst
        . subst htD; simp only [ite_true, Nat.succ_mul]
        . simp only [ite_eq_right htD]
  rw [hinvI0] at hforI
  have hrS := rewind_eval (t := src) (evalMProg_inSpace hforI).2
  have hrD := rewind_eval (t := dst) (evalMProg_inSpace hrS).2
  have hend : (((invI q).setHead tQ1 0).setHead src 0).setHead dst 0 =
      (st.setHead src 0).setTape dst (cellFn (q * q)) := by
    dsimp only [invI, MState.setHead, MState.setTape]; congr 1
    . funext t'; by_cases htD : t' = dst
      . subst htD; rw [ite_eq_left rfl, ite_eq_right (ne_symm_local hSD), hhD]
      . by_cases htS : t' = src
        . subst htS; rw [ite_eq_right htD, ite_eq_left rfl, ite_eq_left rfl]
        . by_cases ht1 : t' = tQ1
          . subst ht1; rw [ite_eq_right htD, ite_eq_right htS, ite_eq_left rfl, ite_eq_right h1S, hh1]
          . simp only [ite_eq_right htD, ite_eq_right htS, ite_eq_right ht1]
  rw [hend] at hrD
  exact EvalMProg.seq hforI (EvalMProg.seq hrS hrD)

/-- Deterministic `MProg` copying a `q x q` row-major matrix from `src` to `dst` guided by
    duplicate unary size tapes `tQ1` and `tQ2`, rewinding `src` and `dst` to `0`. -/
def copyMatProg {k alpha : Nat} (tQ1 tQ2 src dst : Fin k) : MProg k alpha :=
  mapMatFromProg tQ1 tQ2 src dst id

/-- `copyMatProg` is deterministic. -/
theorem copyMatProg_isDet {k alpha : Nat} (tQ1 tQ2 src dst : Fin k) :
    (copyMatProg (alpha := alpha) tQ1 tQ2 src dst).isDet = true :=
  mapMatFromProg_isDet tQ1 tQ2 src dst id

/-- Exact big-step specification of `copyMatProg` at cell level. -/
theorem copyMatProg_eval {k alpha S q : Nat} {tQ1 tQ2 src dst : Fin k} {st : MState k alpha}
    (h12 : Not (tQ1 = tQ2)) (h1S : Not (tQ1 = src)) (h1D : Not (tQ1 = dst))
    (h2S : Not (tQ2 = src)) (h2D : Not (tQ2 = dst)) (hSD : Not (src = dst))
    (hsp : st.InSpace S)
    (hh1 : st.heads tQ1 = 0) (hh2 : st.heads tQ2 = 0) (hhS : st.heads src = 0) (hhD : st.heads dst = 0)
    (hq : q < S) (hq2 : q * q < S)
    (hu1 : IsUnaryLen (st.tapes tQ1) q) (hu2 : IsUnaryLen (st.tapes tQ2) q) :
    EvalMProg S (copyMatProg tQ1 tQ2 src dst) st
      (st.setTape dst (fun idx => if idx < q * q then st.tapes src idx else st.tapes dst idx)) := by
  have h := mapMatFromProg_eval (base := 0) (f := id) h12 h1S h1D h2S h2D hSD hsp hh1 hh2 hhS hhD hq
    (by rw [Nat.zero_add]; exact hq2) hu1 hu2
  have hs0 : st.setHead src 0 = st := by rw [<- hhS, st.setHead_same src]
  rw [hs0] at h
  have hf : (fun idx : Nat => if idx < q * q then id (st.tapes src (0 + idx)) else st.tapes dst idx) =
      (fun idx : Nat => if idx < q * q then st.tapes src idx else st.tapes dst idx) :=
    funext (fun idx => by rw [Nat.zero_add]; rfl)
  rw [hf] at h
  exact h

/-- Matrix-level big-step specification of `copyMatProg`. -/
theorem copyMatProg_eval_mat {k alpha S q : Nat} (hA : 5 <= alpha)
    {tQ1 tQ2 src dst : Fin k} {M : Mat Omega q q} {st : MState k alpha}
    (h12 : Not (tQ1 = tQ2)) (h1S : Not (tQ1 = src)) (h1D : Not (tQ1 = dst))
    (h2S : Not (tQ2 = src)) (h2D : Not (tQ2 = dst)) (hSD : Not (src = dst))
    (hsp : st.InSpace S)
    (hh1 : st.heads tQ1 = 0) (hh2 : st.heads tQ2 = 0) (hhS : st.heads src = 0) (hhD : st.heads dst = 0)
    (hq : q < S) (hq2 : q * q < S)
    (hu1 : IsUnaryLen (st.tapes tQ1) q) (hu2 : IsUnaryLen (st.tapes tQ2) q)
    (hM : IsOmegaMatTape hA (st.tapes src) M) :
    exists fD : Nat -> Fin alpha,
      EvalMProg S (copyMatProg tQ1 tQ2 src dst) st (st.setTape dst fD) /\
      IsOmegaMatTape hA fD M := by
  refine Exists.intro _ (And.intro
    (copyMatProg_eval h12 h1S h1D h2S h2D hSD hsp hh1 hh2 hhS hhD hq hq2 hu1 hu2) ?_)
  intro i j
  dsimp only []
  rw [ite_eq_left (rowMajor_lt i j)]
  exact hM i j

/-- Deterministic `MProg` computing `Mat.ofBar (Mat.bar M)` cell-wise from `src` into `dst`. -/
def matBarProg {k alpha : Nat} (hA : 5 <= alpha) (tQ1 tQ2 src dst : Fin k) : MProg k alpha :=
  mapMatFromProg tQ1 tQ2 src dst (omegaBarMapSym hA)

/-- `matBarProg` is deterministic. -/
theorem matBarProg_isDet {k alpha : Nat} (hA : 5 <= alpha) (tQ1 tQ2 src dst : Fin k) :
    (matBarProg hA tQ1 tQ2 src dst).isDet = true :=
  mapMatFromProg_isDet tQ1 tQ2 src dst (omegaBarMapSym hA)

/-- Big-step specification of `matBarProg`. -/
theorem matBarProg_eval {k alpha S q : Nat} (hA : 5 <= alpha)
    {tQ1 tQ2 src dst : Fin k} {M : Mat Omega q q} {st : MState k alpha}
    (h12 : Not (tQ1 = tQ2)) (h1S : Not (tQ1 = src)) (h1D : Not (tQ1 = dst))
    (h2S : Not (tQ2 = src)) (h2D : Not (tQ2 = dst)) (hSD : Not (src = dst))
    (hsp : st.InSpace S)
    (hh1 : st.heads tQ1 = 0) (hh2 : st.heads tQ2 = 0) (hhS : st.heads src = 0) (hhD : st.heads dst = 0)
    (hq : q < S) (hq2 : q * q < S)
    (hu1 : IsUnaryLen (st.tapes tQ1) q) (hu2 : IsUnaryLen (st.tapes tQ2) q)
    (hM : IsOmegaMatTape hA (st.tapes src) M) :
    exists fD : Nat -> Fin alpha,
      EvalMProg S (matBarProg hA tQ1 tQ2 src dst) st (st.setTape dst fD) /\
      IsOmegaMatTape hA fD (Mat.ofBar (Mat.bar M)) := by
  have h := mapMatFromProg_eval (base := 0) (f := omegaBarMapSym hA) h12 h1S h1D h2S h2D hSD
    hsp hh1 hh2 hhS hhD hq (by rw [Nat.zero_add]; exact hq2) hu1 hu2
  have hs0 : st.setHead src 0 = st := by rw [<- hhS, st.setHead_same src]
  rw [hs0] at h
  refine Exists.intro _ (And.intro h ?_)
  intro i j
  dsimp only []
  rw [ite_eq_left (rowMajor_lt i j), Nat.zero_add, hM i j, omegaBarMapSym_spec]
  rfl

/-- Deterministic `MProg` comparing cells `0 .. q * q - 1` of `t1` and `t2` guided by unary `tQ1` and `tQ2`,
    writing `boolSym hA equal` to `tRes` and rewinding `t1`, `t2`. -/
def matEqProg {k alpha : Nat} (hA : 3 <= alpha) (tQ1 tQ2 t1 t2 tRes : Fin k) : MProg k alpha :=
  .seq (.write tRes (boolSym hA true))
    (.seq (forUnary tQ1
            (forUnary tQ2
              (.seq (.branchSym t1 (fun a =>
                      .cond t2 (fun b => decide (a = b)) .skip (.write tRes (boolSym hA false))))
                    (.seq (.move t1 .right) (.move t2 .right)))))
          (.seq (rewind t1) (rewind t2)))

/-- `matEqProg` is deterministic. -/
theorem matEqProg_isDet {k alpha : Nat} (hA : 3 <= alpha) (tQ1 tQ2 t1 t2 tRes : Fin k) :
    (matEqProg hA tQ1 tQ2 t1 t2 tRes).isDet = true := by
  dsimp only [matEqProg, MProg.isDet]
  have hb : (List.finRange alpha).all (fun a =>
      (MProg.cond t2 (fun b => decide (a = b)) .skip (.write tRes (boolSym hA false))).isDet) = true := by
    rw [List.all_eq_true]; intro _ _; exact MProg.cond_isDet rfl rfl
  rw [forUnary_isDet (forUnary_isDet (by dsimp only [MProg.isDet, MProg.move]; rw [hb]; rfl)),
      rewind_isDet, rewind_isDet]; rfl

private theorem setHead_write_ne_local2 {k alpha : Nat} (st : MState k alpha) {t1 t2 : Fin k}
    (hne : Not (t1 = t2)) (p : Nat) (v : Fin alpha) :
    (st.setHead t1 p).write t2 v = (st.write t2 v).setHead t1 p := by
  dsimp only [MState.setHead, MState.write]; congr 1; funext t'; by_cases h : t' = t2
  . subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (ne_symm_local hne)]
  . rw [ite_eq_right h, ite_eq_right h]

private theorem write_write_self_local2 {k alpha : Nat} (st : MState k alpha) (t : Fin k) (v1 v2 : Fin alpha) :
    (st.write t v1).write t v2 = st.write t v2 := by
  dsimp only [MState.write]; congr 1; funext t'; by_cases h : t' = t
  . subst h; simp only [ite_true]; funext i; by_cases hi : i = st.heads t'
    . rw [hi, writeTape_self, writeTape_self]
    . rw [writeTape_ne _ _ hi, writeTape_ne _ _ hi, writeTape_ne _ _ hi]
  . simp only [ite_eq_right h]

/-- Cell-level big-step specification of `matEqProg`. -/
theorem matEqProg_eval {k alpha S q : Nat} (hA : 3 <= alpha)
    {tQ1 tQ2 t1 t2 tRes : Fin k} {st : MState k alpha}
    (hDist : tapesDistinct [tQ1, tQ2, t1, t2, tRes] = true)
    (hsp : st.InSpace S)
    (hhQ1 : st.heads tQ1 = 0) (hhQ2 : st.heads tQ2 = 0) (hh1 : st.heads t1 = 0) (hh2 : st.heads t2 = 0)
    (hq : q < S) (hq2 : q * q < S)
    (huQ1 : IsUnaryLen (st.tapes tQ1) q) (huQ2 : IsUnaryLen (st.tapes tQ2) q) :
    EvalMProg S (matEqProg hA tQ1 tQ2 t1 t2 tRes) st
      (st.write tRes (boolSym hA (decide (forall idx, idx < q * q -> st.tapes t1 idx = st.tapes t2 idx)))) := by
  have hnd0 := (tapesDistinct_iff_noDup _).mp hDist
  have hnd1 := noDup_tail hnd0
  have hnd2 := noDup_tail hnd1
  have hnd3 := noDup_tail hnd2
  have hQ1Q2 : Not (tQ1 = tQ2) := noDup_head_ne hnd0 List.mem_cons_self
  have hQ11 : Not (tQ1 = t1) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hQ12 : Not (tQ1 = t2) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hQ1R : Not (tQ1 = tRes) :=
    noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hQ21 : Not (tQ2 = t1) := noDup_head_ne hnd1 List.mem_cons_self
  have hQ22 : Not (tQ2 = t2) := noDup_head_ne hnd1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hQ2R : Not (tQ2 = tRes) :=
    noDup_head_ne hnd1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h12 : Not (t1 = t2) := noDup_head_ne hnd2 List.mem_cons_self
  have h1R : Not (t1 = tRes) := noDup_head_ne hnd2 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h2R : Not (t2 = tRes) := noDup_head_ne hnd3 List.mem_cons_self
  let flagAt (lim : Nat) : Bool := decide (forall idx, idx < lim -> st.tapes t1 idx = st.tapes t2 idx)
  have hflStep : forall m, (flagAt m && decide (st.tapes t1 m = st.tapes t2 m)) = flagAt (m + 1) := by
    intro m; dsimp only [flagAt]
    by_cases hp : forall idx, idx < m -> st.tapes t1 idx = st.tapes t2 idx
    . by_cases hm : st.tapes t1 m = st.tapes t2 m
      . rw [decide_eq_true hp, decide_eq_true hm, decide_eq_true (fun idx hidx => by
          by_cases he : idx = m
          . rw [he]; exact hm
          . exact hp idx (by omega))]; rfl
      . rw [decide_eq_true hp, decide_eq_false hm, decide_eq_false (fun h => hm (h m (Nat.lt_succ_self m)))]; rfl
    . rw [decide_eq_false hp, Bool.false_and,
          decide_eq_false (fun h => hp (fun idx hidx => h idx (Nat.lt_succ_of_lt hidx)))]
  let invI (i : Nat) : MState k alpha :=
    (((st.write tRes (boolSym hA (flagAt (i * q)))).setHead tQ1 i).setHead t1 (i * q)).setHead t2 (i * q)
  have hInit : EvalMProg S (.write tRes (boolSym hA true)) st (invI 0) := by
    have hf0 : flagAt (0 * q) = true := decide_eq_true (fun idx hidx => by rw [Nat.zero_mul] at hidx; omega)
    have hinv0 : invI 0 = st.write tRes (boolSym hA true) := by
      dsimp only [invI]; rw [hf0, Nat.zero_mul]
      rw [<- setHead_write_ne_local2 st hQ1R 0 _, <- setHead_write_ne_local2 _ h1R 0 _,
          <- setHead_write_ne_local2 _ h2R 0 _]
      have h1 : st.setHead tQ1 0 = st := by rw [<- hhQ1, st.setHead_same tQ1]
      have h2 : st.setHead t1 0 = st := by rw [<- hh1, st.setHead_same t1]
      rw [h1, h2, <- hh2, st.setHead_same t2]
    rw [hinv0]; exact EvalMProg.write hsp
  have hforI : EvalMProg S
      (forUnary tQ1 (forUnary tQ2
        (.seq (.branchSym t1 (fun a => .cond t2 (fun b => decide (a = b)) .skip (.write tRes (boolSym hA false))))
              (.seq (.move t1 .right) (.move t2 .right)))))
      (invI 0) ((invI q).setHead tQ1 0) := by
    refine forUnary_eval (inv := invI) (evalMProg_inSpace hInit).2
      (by dsimp only [invI, MState.setHead]; rw [ite_eq_right hQ12, ite_eq_right hQ11, ite_eq_left rfl])
      hq (by dsimp only [invI, MState.setHead, MState.write]; rw [ite_eq_right hQ1R]; exact huQ1) ?_
    intro i hi hspi hhdi htpi
    let invJ (j : Nat) : MState k alpha :=
      ((((st.write tRes (boolSym hA (flagAt (i * q + j)))).setHead tQ1 i).setHead tQ2 j).setHead t1
        (i * q + j)).setHead t2 (i * q + j)
    have hinvJ0 : invJ 0 = invI i := by
      dsimp only [invJ, invI]; rw [Nat.add_zero]
      have ht2 : ((st.write tRes (boolSym hA (flagAt (i * q)))).setHead tQ1 i).setHead tQ2 0 =
          (st.write tRes (boolSym hA (flagAt (i * q)))).setHead tQ1 i := by
        have hhd : ((st.write tRes (boolSym hA (flagAt (i * q)))).setHead tQ1 i).heads tQ2 = 0 := by
          dsimp only [MState.setHead, MState.write]; rw [ite_eq_right (ne_symm_local hQ1Q2)]; exact hhQ2
        rw [<- hhd, MState.setHead_same]
      rw [ht2]
    have hforJ : EvalMProg S
        (forUnary tQ2
          (.seq (.branchSym t1 (fun a => .cond t2 (fun b => decide (a = b)) .skip (.write tRes (boolSym hA false))))
                (.seq (.move t1 .right) (.move t2 .right))))
        (invJ 0) ((invJ q).setHead tQ2 0) := by
      refine forUnary_eval (inv := invJ) (by rw [hinvJ0]; exact hspi)
        (by rw [hinvJ0]; dsimp only [invI, MState.setHead, MState.write]
            rw [ite_eq_right hQ22, ite_eq_right hQ21, ite_eq_right (ne_symm_local hQ1Q2)]; exact hhQ2)
        hq (by rw [hinvJ0]; dsimp only [invI, MState.setHead, MState.write]; rw [ite_eq_right hQ2R]; exact huQ2) ?_
      intro j hj hspj hhdj htpj
      have hidxBnd : i * q + j + 1 < S := by
        have h1 : (i + 1) * q <= q * q := Nat.mul_le_mul_right q hi
        rw [Nat.succ_mul] at h1; omega
      have hr1 : (invJ j).read t1 = st.tapes t1 (i * q + j) := by
        dsimp only [MState.read, invJ, MState.setHead, MState.write]
        rw [ite_eq_right h12, ite_eq_left rfl, ite_eq_right h1R]
      have hr2 : (invJ j).read t2 = st.tapes t2 (i * q + j) := by
        dsimp only [MState.read, invJ, MState.setHead, MState.write]
        rw [ite_eq_left rfl, ite_eq_right h2R]
      let sPost := (invJ j).write tRes (boolSym hA (flagAt (i * q + j + 1)))
      have hPostEq : sPost = ((((st.write tRes (boolSym hA (flagAt (i * q + j + 1)))).setHead tQ1 i).setHead tQ2
          j).setHead t1 (i * q + j)).setHead t2 (i * q + j) := by
        dsimp only [sPost, invJ]
        rw [setHead_write_ne_local2 _ h2R, setHead_write_ne_local2 _ h1R,
            setHead_write_ne_local2 _ hQ2R, setHead_write_ne_local2 _ hQ1R, write_write_self_local2]
      have hcmp : EvalMProg S
          (.branchSym t1 (fun a => .cond t2 (fun b => decide (a = b)) .skip (.write tRes (boolSym hA false))))
          (invJ j) sPost := by
        refine EvalMProg.branchSym hspj ?_
        rw [hr1]
        by_cases heq : st.tapes t1 (i * q + j) = st.tapes t2 (i * q + j)
        . have hfl : flagAt (i * q + j + 1) = flagAt (i * q + j) := by
            rw [<- hflStep, decide_eq_true heq, Bool.and_true]
          have hSame : sPost = invJ j := by rw [hPostEq, hfl]
          rw [hSame]
          exact EvalMProg.condTrue hspj (by rw [hr2]; exact decide_eq_true heq) (EvalMProg.skip hspj)
        . have hfl : flagAt (i * q + j + 1) = false := by
            rw [<- hflStep, decide_eq_false heq, Bool.and_false]
          have hWrEq : (invJ j).write tRes (boolSym hA false) = sPost := by dsimp only [sPost]; rw [hfl]
          rw [<- hWrEq]
          exact EvalMProg.condFalse hspj (by rw [hr2]; exact decide_eq_false heq) (EvalMProg.write hspj)
      have hm1 := EvalMProg.move (t := t1) (mv := .right) (evalMProg_inSpace hcmp).2 (by
        rw [hPostEq]; dsimp only [MState.setHead, applyMove]; rw [ite_eq_right h12, ite_eq_left rfl]; omega)
      have hm2 := EvalMProg.move (t := t2) (mv := .right) (evalMProg_inSpace hm1).2 (by
        rw [hPostEq]; dsimp only [MState.move, MState.setHead, applyMove]
        rw [ite_eq_right (ne_symm_local h12), ite_eq_left rfl]; omega)
      refine Exists.intro _ (And.intro (EvalMProg.seq hcmp (EvalMProg.seq hm1 hm2)) (And.intro ?_ (And.intro ?_ ?_)))
      . rw [hPostEq]; dsimp only [MState.move, MState.setHead]
        rw [ite_eq_right hQ22, ite_eq_right hQ21, ite_eq_right hQ22, ite_eq_right hQ21, ite_eq_left rfl]
      . rw [hPostEq]; dsimp only [MState.move, MState.setHead, MState.write]
        rw [ite_eq_right hQ2R, hinvJ0]; dsimp only [invI, MState.setHead, MState.write]; rw [ite_eq_right hQ2R]
      . rw [hPostEq]; dsimp only [invJ, MState.move, MState.setHead, applyMove]; congr 1
        funext t'; by_cases htQ2 : t' = tQ2
        . subst htQ2; simp only [ite_true, ite_eq_right hQ22, ite_eq_right hQ21]
        . by_cases ht2 : t' = t2
          . subst ht2; simp only [ite_true, ite_eq_right htQ2, ite_eq_right (ne_symm_local h12)]; omega
          . by_cases ht1 : t' = t1
            . subst ht1; simp only [ite_true, ite_eq_right htQ2, ite_eq_right ht2]; omega
            . by_cases htQ1 : t' = tQ1
              . subst htQ1; simp only [ite_true, ite_eq_right htQ2, ite_eq_right ht2, ite_eq_right ht1]
              . simp only [ite_eq_right htQ2, ite_eq_right ht2, ite_eq_right ht1, ite_eq_right htQ1]
                dsimp only [MState.write]
    rw [hinvJ0] at hforJ
    refine Exists.intro _ (And.intro hforJ (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [invJ, MState.setHead]
      rw [ite_eq_right hQ1Q2, ite_eq_right hQ12, ite_eq_right hQ11, ite_eq_right hQ1Q2, ite_eq_left rfl]
    . dsimp only [invJ, invI, MState.setHead, MState.write]; rw [ite_eq_right hQ1R, ite_eq_right hQ1R]
    . dsimp only [invJ, invI, MState.move, MState.setHead, applyMove]; congr 1
      . funext t'; by_cases htQ1 : t' = tQ1
        . subst htQ1; simp only [ite_true, ite_eq_right hQ1Q2, ite_eq_right hQ12, ite_eq_right hQ11]
        . by_cases ht2 : t' = t2
          . subst ht2; simp only [ite_true, ite_eq_right htQ1, ite_eq_right (ne_symm_local hQ22)]; rw [Nat.succ_mul]
          . by_cases ht1 : t' = t1
            . subst ht1; simp only [ite_true, ite_eq_right htQ1, ite_eq_right ht2, ite_eq_right (ne_symm_local hQ21)]
              rw [Nat.succ_mul]
            . by_cases htQ2 : t' = tQ2
              . subst htQ2; simp only [ite_true, ite_eq_right htQ1, ite_eq_right ht2, ite_eq_right ht1]
                dsimp only [MState.write]; exact hhQ2.symm
              . simp only [ite_eq_right htQ1, ite_eq_right ht2, ite_eq_right ht1, ite_eq_right htQ2]
                dsimp only [MState.write]
      . dsimp only [MState.write]; rw [Nat.succ_mul]
  have hr1 := rewind_eval (t := t1) (evalMProg_inSpace hforI).2
  have hr2 := rewind_eval (t := t2) (evalMProg_inSpace hr1).2
  have hend : (((invI q).setHead tQ1 0).setHead t1 0).setHead t2 0 =
      st.write tRes (boolSym hA (flagAt (q * q))) := by
    dsimp only [invI, MState.setHead, MState.write]; congr 1
    funext t'; by_cases ht2 : t' = t2
    . subst ht2; rw [ite_eq_left rfl, hh2]
    . by_cases ht1 : t' = t1
      . subst ht1; rw [ite_eq_right ht2, ite_eq_left rfl, hh1]
      . by_cases htQ1 : t' = tQ1
        . subst htQ1; rw [ite_eq_right ht2, ite_eq_right ht1, ite_eq_left rfl, hhQ1]
        . simp only [ite_eq_right ht2, ite_eq_right ht1, ite_eq_right htQ1]
  rw [hend] at hr2
  exact EvalMProg.seq hInit (EvalMProg.seq hforI (EvalMProg.seq hr1 hr2))

/-- Matrix-level big-step specification of `matEqProg`: decides exact equality `M1 = M2`. -/
theorem matEqProg_eval_mat {k alpha S q : Nat} (hA : 5 <= alpha)
    {tQ1 tQ2 t1 t2 tRes : Fin k} {M1 M2 : Mat Omega q q} {st : MState k alpha}
    (hDist : tapesDistinct [tQ1, tQ2, t1, t2, tRes] = true)
    (hsp : st.InSpace S)
    (hhQ1 : st.heads tQ1 = 0) (hhQ2 : st.heads tQ2 = 0) (hh1 : st.heads t1 = 0) (hh2 : st.heads t2 = 0)
    (hq : q < S) (hq2 : q * q < S)
    (huQ1 : IsUnaryLen (st.tapes tQ1) q) (huQ2 : IsUnaryLen (st.tapes tQ2) q)
    (hM1 : IsOmegaMatTape hA (st.tapes t1) M1) (hM2 : IsOmegaMatTape hA (st.tapes t2) M2) :
    let h3 : 3 <= alpha := by omega
    EvalMProg S (matEqProg h3 tQ1 tQ2 t1 t2 tRes) st
      (st.write tRes (boolSym h3 (decide (M1 = M2)))) := by
  have h3 : 3 <= alpha := by omega
  have h := matEqProg_eval h3 hDist hsp hhQ1 hhQ2 hh1 hh2 hq hq2 huQ1 huQ2
  have hiff : (forall idx, idx < q * q -> st.tapes t1 idx = st.tapes t2 idx) <-> M1 = M2 := by
    constructor
    . intro hall; funext i j
      have hcell := hall (i.val * q + j.val) (rowMajor_lt i j)
      rw [hM1 i j, hM2 i j] at hcell
      exact omegaSym_inj hA hcell
    . intro heq idx hidx
      subst heq
      have h1 := hM1 (Fin.mk (idx / q) (rowMajor_div_lt hidx)) (Fin.mk (idx % q) (rowMajor_mod_lt hidx))
      have h2 := hM2 (Fin.mk (idx / q) (rowMajor_div_lt hidx)) (Fin.mk (idx % q) (rowMajor_mod_lt hidx))
      dsimp only [] at h1 h2
      rw [rowMajor_decomp] at h1 h2
      rw [h1, h2]
  have hdec : decide (forall idx, idx < q * q -> st.tapes t1 idx = st.tapes t2 idx) = decide (M1 = M2) := by
    by_cases hM : M1 = M2
    . rw [decide_eq_true hM, decide_eq_true (hiff.mpr hM)]
    . rw [decide_eq_false hM, decide_eq_false (fun hc => hM (hiff.mp hc))]
  rw [hdec] at h
  exact h

private def mapMatDiagPass {k alpha : Nat} (tQ1 tQ2 src dst : Fin k)
    (fDiag : Fin alpha -> Fin alpha) : MProg k alpha :=
  .seq (forUnary tQ1
          (.seq (copyMapCell src dst fDiag)
            (.seq (seek1D tQ2 src)
              (.seq (.move src .right)
                (.seq (seek1D tQ2 dst) (.move dst .right))))))
       (.seq (rewind src) (rewind dst))

private theorem mapMatDiagPass_isDet {k alpha : Nat} (tQ1 tQ2 src dst : Fin k)
    (fDiag : Fin alpha -> Fin alpha) : (mapMatDiagPass tQ1 tQ2 src dst fDiag).isDet = true := by
  dsimp only [mapMatDiagPass, MProg.isDet]
  rw [forUnary_isDet (by
        dsimp only [MProg.isDet, MProg.move]
        rw [copyMapCell_isDet, seek1D_isDet, seek1D_isDet]; rfl),
      rewind_isDet, rewind_isDet]; rfl

private theorem mapMatDiagPass_eval {k alpha S q : Nat}
    {tQ1 tQ2 src dst : Fin k} {fDiag : Fin alpha -> Fin alpha} {st : MState k alpha}
    (h12 : Not (tQ1 = tQ2)) (h1S : Not (tQ1 = src)) (h1D : Not (tQ1 = dst))
    (h2S : Not (tQ2 = src)) (h2D : Not (tQ2 = dst)) (hSD : Not (src = dst))
    (hsp : st.InSpace S)
    (hh1 : st.heads tQ1 = 0) (hh2 : st.heads tQ2 = 0) (hhS : st.heads src = 0) (hhD : st.heads dst = 0)
    (hq : q < S) (hqDiag : q * (q + 1) < S)
    (hu1 : IsUnaryLen (st.tapes tQ1) q) (hu2 : IsUnaryLen (st.tapes tQ2) q) :
    EvalMProg S (mapMatDiagPass tQ1 tQ2 src dst fDiag) st
      (st.setTape dst (fun idx =>
        if idx < q * (q + 1) /\ idx % (q + 1) = 0 then fDiag (st.tapes src idx) else st.tapes dst idx)) := by
  let diagFn (i : Nat) : Nat -> Fin alpha :=
    fun idx => if idx < i * (q + 1) /\ idx % (q + 1) = 0 then fDiag (st.tapes src idx) else st.tapes dst idx
  let inv (i : Nat) : MState k alpha :=
    (((st.setHead tQ1 i).setHead src (i * (q + 1))).setHead dst (i * (q + 1))).setTape dst (diagFn i)
  have hinv0 : inv 0 = st := by
    dsimp only [inv, diagFn]
    have hf0 : (fun idx : Nat =>
        if idx < 0 * (q + 1) /\ idx % (q + 1) = 0 then fDiag (st.tapes src idx) else st.tapes dst idx) =
        st.tapes dst := funext (fun idx => by rw [Nat.zero_mul]; exact ite_eq_right (fun h => Nat.not_lt_zero idx h.1))
    rw [hf0, Nat.zero_mul]
    have h1 : st.setHead tQ1 0 = st := by rw [<- hh1, st.setHead_same tQ1]
    have h2 : st.setHead src 0 = st := by rw [<- hhS, st.setHead_same src]
    rw [h1, h2, <- hhD, st.setHead_same dst, st.setTape_same dst]
  have hfor : EvalMProg S
      (forUnary tQ1 (.seq (copyMapCell src dst fDiag)
        (.seq (seek1D tQ2 src) (.seq (.move src .right) (.seq (seek1D tQ2 dst) (.move dst .right))))))
      (inv 0) ((inv q).setHead tQ1 0) := by
    refine forUnary_eval (inv := inv) (by rw [hinv0]; exact hsp) (by rw [hinv0]; exact hh1)
      hq (by rw [hinv0]; exact hu1) ?_
    intro i hi hspi hhdi htpi
    have hstepBnd : i * (q + 1) + (q + 1) < S := by
      have h1 : (i + 1) * (q + 1) <= q * (q + 1) := Nat.mul_le_mul_right (q + 1) hi
      rw [Nat.succ_mul] at h1; omega
    have hcp := copyMapCell_eval (src := src) (dst := dst) (f := fDiag) hspi
    have hskS := seek1D_eval (n := q) (tIdx := tQ2) (tDst := src) h2S (evalMProg_inSpace hcp).2
      (by dsimp only [MState.write, inv, MState.setTape, MState.setHead]
          rw [ite_eq_right h2D, ite_eq_right h2S, ite_eq_right (ne_symm_local h12)]; exact hh2)
      hq
      (by dsimp only [MState.write, inv, MState.setTape]; rw [ite_eq_right h2D, ite_eq_right h2D]; exact hu2)
      (by dsimp only [MState.write, inv, MState.setTape, MState.setHead]
          rw [ite_eq_right hSD, ite_eq_left rfl]; omega)
    have hmS := EvalMProg.move (t := src) (mv := .right) (evalMProg_inSpace hskS).2 (by
      dsimp only [MState.setHead, MState.write, inv, MState.setTape, applyMove]
      rw [ite_eq_left rfl, ite_eq_right hSD, ite_eq_left rfl]; omega)
    have hskD := seek1D_eval (n := q) (tIdx := tQ2) (tDst := dst) h2D (evalMProg_inSpace hmS).2
      (by dsimp only [MState.move, MState.setHead, MState.write, inv, MState.setTape]
          rw [ite_eq_right h2S, ite_eq_right h2S, ite_eq_right h2D, ite_eq_right h2S,
              ite_eq_right (ne_symm_local h12)]; exact hh2)
      hq
      (by dsimp only [MState.move, MState.setHead, MState.write, inv, MState.setTape]
          rw [ite_eq_right h2D, ite_eq_right h2D]; exact hu2)
      (by dsimp only [MState.move, MState.setHead, MState.write, inv, MState.setTape]
          rw [ite_eq_right (ne_symm_local hSD), ite_eq_right (ne_symm_local hSD), ite_eq_left rfl]; omega)
    have hmD := EvalMProg.move (t := dst) (mv := .right) (evalMProg_inSpace hskD).2 (by
      dsimp only [MState.setHead, MState.move, MState.write, inv, MState.setTape, applyMove]
      rw [ite_eq_left rfl, ite_eq_right (ne_symm_local hSD), ite_eq_right (ne_symm_local hSD),
          ite_eq_left rfl]; omega)
    have hrdS : (inv i).read src = st.tapes src (i * (q + 1)) := by
      dsimp only [MState.read, inv, MState.setTape, MState.setHead]
      rw [ite_eq_right hSD, ite_eq_right hSD, ite_eq_left rfl]
    refine Exists.intro _ (And.intro
      (EvalMProg.seq hcp (EvalMProg.seq hskS (EvalMProg.seq hmS (EvalMProg.seq hskD hmD))))
      (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.move, MState.setHead, MState.write]
      rw [ite_eq_right h1D, ite_eq_right h1D, ite_eq_right h1S, ite_eq_right h1S]; exact hhdi
    . dsimp only [MState.move, MState.setHead, MState.write]; rw [ite_eq_right h1D]; exact htpi
    . rw [hrdS]; dsimp only [inv, MState.move, MState.setHead, MState.write, MState.setTape, applyMove]
      congr 1
      . funext t'; by_cases ht1 : t' = tQ1
        . subst ht1; simp only [ite_true, ite_eq_right h1D, ite_eq_right h1S]
        . by_cases htD : t' = dst
          . subst htD; simp only [ite_true, ite_eq_right ht1, ite_eq_right (ne_symm_local hSD)]
            rw [Nat.succ_mul]; omega
          . by_cases htS : t' = src
            . subst htS; simp only [ite_true, ite_eq_right ht1, ite_eq_right htD]
              rw [Nat.succ_mul]; omega
            . simp only [ite_eq_right ht1, ite_eq_right htD, ite_eq_right htS]
      . funext t'; by_cases htD : t' = dst
        . subst htD; simp only [ite_true]; funext idx; dsimp only [diagFn]
          by_cases heq : idx = i * (q + 1)
          . subst heq
            rw [writeTape_self, ite_eq_left (And.intro (by rw [Nat.succ_mul]; omega) (Nat.mul_mod_left i (q + 1)))]
          . rw [writeTape_ne _ _ heq]
            by_cases hlt : idx < i * (q + 1)
            . by_cases hmod : idx % (q + 1) = 0
              . rw [ite_eq_left (And.intro hlt hmod),
                    ite_eq_left (And.intro (by rw [Nat.succ_mul]; omega) hmod)]
              . rw [ite_eq_right (fun h => hmod h.2), ite_eq_right (fun h => hmod h.2)]
            . have hNot : Not (idx < (i + 1) * (q + 1) /\ idx % (q + 1) = 0) := by
                intro hc
                rw [Nat.succ_mul] at hc
                have hgt : i * (q + 1) < idx := by omega
                have hrem : idx - i * (q + 1) < q + 1 := by omega
                have hremPos : 0 < idx - i * (q + 1) := by omega
                have hsplit : idx = (idx - i * (q + 1)) + i * (q + 1) := by omega
                have hmodEq : idx % (q + 1) = idx - i * (q + 1) := by
                  conv => lhs; rw [hsplit]
                  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
                omega
              rw [ite_eq_right (fun h => hlt h.1), ite_eq_right hNot]
        . simp only [ite_eq_right htD]
  rw [hinv0] at hfor
  have hrS := rewind_eval (t := src) (evalMProg_inSpace hfor).2
  have hrD := rewind_eval (t := dst) (evalMProg_inSpace hrS).2
  have hend : (((inv q).setHead tQ1 0).setHead src 0).setHead dst 0 = st.setTape dst (diagFn q) := by
    dsimp only [inv, MState.setHead, MState.setTape]; congr 1
    funext t'; by_cases htD : t' = dst
    . subst htD; rw [ite_eq_left rfl, hhD]
    . by_cases htS : t' = src
      . subst htS; rw [ite_eq_right htD, ite_eq_left rfl, hhS]
      . by_cases ht1 : t' = tQ1
        . subst ht1; rw [ite_eq_right htD, ite_eq_right htS, ite_eq_left rfl, hh1]
        . simp only [ite_eq_right htD, ite_eq_right htS, ite_eq_right ht1]
  rw [hend] at hrD
  exact EvalMProg.seq hfor (EvalMProg.seq hrS hrD)

/-- Deterministic `MProg` computing the diagonal-stabilised matrix
    `fun i j => if i = j then Omega.stab (M i i) else M i j` from `src` into `dst`. -/
def matDiagStabProg {k alpha : Nat} (hA : 5 <= alpha) (tQ1 tQ2 src dst : Fin k) : MProg k alpha :=
  .seq (copyMatProg tQ1 tQ2 src dst) (mapMatDiagPass tQ1 tQ2 src dst (omegaStabSym hA))

/-- `matDiagStabProg` is deterministic. -/
theorem matDiagStabProg_isDet {k alpha : Nat} (hA : 5 <= alpha) (tQ1 tQ2 src dst : Fin k) :
    (matDiagStabProg hA tQ1 tQ2 src dst).isDet = true := by
  dsimp only [matDiagStabProg, MProg.isDet]
  rw [copyMatProg_isDet, mapMatDiagPass_isDet]; rfl

/-- Big-step specification of `matDiagStabProg`. -/
theorem matDiagStabProg_eval {k alpha S q : Nat} (hA : 5 <= alpha)
    {tQ1 tQ2 src dst : Fin k} {M : Mat Omega q q} {st : MState k alpha}
    (h12 : Not (tQ1 = tQ2)) (h1S : Not (tQ1 = src)) (h1D : Not (tQ1 = dst))
    (h2S : Not (tQ2 = src)) (h2D : Not (tQ2 = dst)) (hSD : Not (src = dst))
    (hsp : st.InSpace S)
    (hh1 : st.heads tQ1 = 0) (hh2 : st.heads tQ2 = 0) (hhS : st.heads src = 0) (hhD : st.heads dst = 0)
    (hq : q < S) (hqDiag : q * (q + 1) < S)
    (hu1 : IsUnaryLen (st.tapes tQ1) q) (hu2 : IsUnaryLen (st.tapes tQ2) q)
    (hM : IsOmegaMatTape hA (st.tapes src) M) :
    exists fD : Nat -> Fin alpha,
      EvalMProg S (matDiagStabProg hA tQ1 tQ2 src dst) st (st.setTape dst fD) /\
      IsOmegaMatTape hA fD (fun i j => if i = j then Omega.stab (M i i) else M i j) := by
  have hq2 : q * q < S := by rw [Nat.mul_succ] at hqDiag; omega
  have hcp := copyMatProg_eval h12 h1S h1D h2S h2D hSD hsp hh1 hh2 hhS hhD hq hq2 hu1 hu2
  let s1 := st.setTape dst (fun idx => if idx < q * q then st.tapes src idx else st.tapes dst idx)
  have hdg := mapMatDiagPass_eval (fDiag := omegaStabSym hA) h12 h1S h1D h2S h2D hSD
    (evalMProg_inSpace hcp).2 hh1 hh2 hhS hhD hq hqDiag
    (by dsimp only [s1, MState.setTape]; rw [ite_eq_right h1D]; exact hu1)
    (by dsimp only [s1, MState.setTape]; rw [ite_eq_right h2D]; exact hu2)
  rw [MState.setTape_setTape] at hdg
  refine Exists.intro _ (And.intro (EvalMProg.seq hcp hdg) ?_)
  intro i j
  dsimp only []
  have hlt : i.val * q + j.val < q * (q + 1) := by
    have h1 := rowMajor_lt i j; rw [Nat.mul_succ]; omega
  by_cases hij : i = j
  . subst hij
    rw [ite_eq_left rfl, ite_eq_left (And.intro hlt ((rowMajor_diag_mod_iff i i).mpr rfl))]
    have hs1S : s1.tapes src = st.tapes src := by dsimp only [s1, MState.setTape]; exact ite_eq_right hSD
    rw [hs1S, hM i i, omegaStabSym_spec]
  . rw [ite_eq_right hij, ite_eq_right (fun hc => hij ((rowMajor_diag_mod_iff i j).mp hc.2))]
    dsimp only [s1, MState.setTape]
    rw [ite_eq_left rfl, ite_eq_left (rowMajor_lt i j)]
    exact hM i j

/-- Deterministic `MProg` computing `Mat.bracketDiag N` (keeping diagonal entries of `N` and
    applying `ofBar (bar _)` off-diagonal) from `src` into `dst`. -/
def matBracketDiagProg {k alpha : Nat} (hA : 5 <= alpha) (tQ1 tQ2 src dst : Fin k) : MProg k alpha :=
  .seq (matBarProg hA tQ1 tQ2 src dst) (mapMatDiagPass tQ1 tQ2 src dst id)

/-- `matBracketDiagProg` is deterministic. -/
theorem matBracketDiagProg_isDet {k alpha : Nat} (hA : 5 <= alpha) (tQ1 tQ2 src dst : Fin k) :
    (matBracketDiagProg hA tQ1 tQ2 src dst).isDet = true := by
  dsimp only [matBracketDiagProg, MProg.isDet]
  rw [matBarProg_isDet, mapMatDiagPass_isDet]; rfl

/-- Big-step specification of `matBracketDiagProg`. -/
theorem matBracketDiagProg_eval {k alpha S q : Nat} (hA : 5 <= alpha)
    {tQ1 tQ2 src dst : Fin k} {N : Mat Omega q q} {st : MState k alpha}
    (h12 : Not (tQ1 = tQ2)) (h1S : Not (tQ1 = src)) (h1D : Not (tQ1 = dst))
    (h2S : Not (tQ2 = src)) (h2D : Not (tQ2 = dst)) (hSD : Not (src = dst))
    (hsp : st.InSpace S)
    (hh1 : st.heads tQ1 = 0) (hh2 : st.heads tQ2 = 0) (hhS : st.heads src = 0) (hhD : st.heads dst = 0)
    (hq : q < S) (hqDiag : q * (q + 1) < S)
    (hu1 : IsUnaryLen (st.tapes tQ1) q) (hu2 : IsUnaryLen (st.tapes tQ2) q)
    (hN : IsOmegaMatTape hA (st.tapes src) N) :
    exists fD : Nat -> Fin alpha,
      EvalMProg S (matBracketDiagProg hA tQ1 tQ2 src dst) st (st.setTape dst fD) /\
      IsOmegaMatTape hA fD (Mat.bracketDiag N) := by
  have hq2 : q * q < S := by rw [Nat.mul_succ] at hqDiag; omega
  cases matBarProg_eval hA h12 h1S h1D h2S h2D hSD hsp hh1 hh2 hhS hhD hq hq2 hu1 hu2 hN with | intro fBar hfBar =>
  let s1 := st.setTape dst fBar
  have hdg := mapMatDiagPass_eval (fDiag := id) h12 h1S h1D h2S h2D hSD
    (evalMProg_inSpace hfBar.1).2 hh1 hh2 hhS hhD hq hqDiag
    (by dsimp only [s1, MState.setTape]; rw [ite_eq_right h1D]; exact hu1)
    (by dsimp only [s1, MState.setTape]; rw [ite_eq_right h2D]; exact hu2)
  rw [MState.setTape_setTape] at hdg
  refine Exists.intro _ (And.intro (EvalMProg.seq hfBar.1 hdg) ?_)
  intro i j
  dsimp only [Mat.bracketDiag]
  have hlt : i.val * q + j.val < q * (q + 1) := by
    have h1 := rowMajor_lt i j; rw [Nat.mul_succ]; omega
  by_cases hij : i = j
  . subst hij
    rw [ite_eq_left rfl, ite_eq_left (And.intro hlt ((rowMajor_diag_mod_iff i i).mpr rfl))]
    have hs1S : s1.tapes src = st.tapes src := by dsimp only [s1, MState.setTape]; exact ite_eq_right hSD
    dsimp only [id]; rw [hs1S]; exact hN i i
  . rw [ite_eq_right hij, ite_eq_right (fun hc => hij ((rowMajor_diag_mod_iff i j).mp hc.2))]
    dsimp only [s1, MState.setTape]
    rw [ite_eq_left rfl]
    exact hfBar.2 i j

/-- Deterministic `MProg` extracting the `a`-th transition matrix `Mat.ofBar (Mat.barNMax (B.trans a))`
    from the flat parsed transition tape `tTransB` into `tDst`, guided by unary `tLet`, `tQ1`, and `tQ2`. -/
def extractBTransProg {k alpha : Nat} (tLet tQ1 tQ2 tTransB tDst : Fin k) : MProg k alpha :=
  .seq (seekMatOffset tLet tQ1 tQ2 tTransB) (copyMatProg tQ1 tQ2 tTransB tDst)

/-- `extractBTransProg` is deterministic. -/
theorem extractBTransProg_isDet {k alpha : Nat} (tLet tQ1 tQ2 tTransB tDst : Fin k) :
    (extractBTransProg (alpha := alpha) tLet tQ1 tQ2 tTransB tDst).isDet = true := by
  dsimp only [extractBTransProg, MProg.isDet]
  rw [seekMatOffset_isDet, copyMatProg_isDet]; rfl

/-- Big-step specification of `extractBTransProg`. -/
theorem extractBTransProg_eval {k alpha S sigmaSize qSize : Nat} (hA : 5 <= alpha)
    {tLet tQ1 tQ2 tTransB tDst : Fin k}
    {B : MaxPlusAutomaton sigmaSize qSize} {a : Fin sigmaSize} {st : MState k alpha}
    (hDist : tapesDistinct [tLet, tQ1, tQ2, tTransB, tDst] = true)
    (hsp : st.InSpace S)
    (hhL : st.heads tLet = 0) (hh1 : st.heads tQ1 = 0) (hh2 : st.heads tQ2 = 0)
    (hhTr : st.heads tTransB = 0) (hhD : st.heads tDst = 0)
    (haS : a.val < S) (hqS : qSize < S) (hBnd : (a.val + 1) * (qSize * qSize) < S)
    (huL : IsUnaryLen (st.tapes tLet) a.val)
    (hu1 : IsUnaryLen (st.tapes tQ1) qSize) (hu2 : IsUnaryLen (st.tapes tQ2) qSize)
    (hTr : forall (c : Fin sigmaSize) (i j : Fin qSize),
      st.tapes tTransB ((c.val * qSize + i.val) * qSize + j.val) = omegaBarSym hA (NMax.bar (B.trans c i j))) :
    exists fD : Nat -> Fin alpha,
      EvalMProg S (extractBTransProg tLet tQ1 tQ2 tTransB tDst) st (st.setTape tDst fD) /\
      IsOmegaMatTape hA fD (Mat.ofBar (Mat.barNMax (B.trans a))) := by
  have hnd0 := (tapesDistinct_iff_noDup _).mp hDist
  have hnd1 := noDup_tail hnd0
  have hnd2 := noDup_tail hnd1
  have hnd3 := noDup_tail hnd2
  have hLQ1 : Not (tLet = tQ1) := noDup_head_ne hnd0 List.mem_cons_self
  have hLQ2 : Not (tLet = tQ2) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hLTr : Not (tLet = tTransB) :=
    noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h12 : Not (tQ1 = tQ2) := noDup_head_ne hnd1 List.mem_cons_self
  have h1Tr : Not (tQ1 = tTransB) := noDup_head_ne hnd1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h1D : Not (tQ1 = tDst) := noDup_head_ne hnd1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h2Tr : Not (tQ2 = tTransB) := noDup_head_ne hnd2 List.mem_cons_self
  have h2D : Not (tQ2 = tDst) := noDup_head_ne hnd2 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hTrD : Not (tTransB = tDst) := noDup_head_ne hnd3 List.mem_cons_self
  have hSeekBnd : a.val * (qSize * qSize) + qSize * qSize < S := by rw [<- Nat.succ_mul]; exact hBnd
  have hSeek := seekMatOffset_eval hLQ1 hLQ2 hLTr h12 h1Tr h2Tr hsp hhL hh1 hh2 haS hqS huL hu1 hu2
    (by rw [hhTr, Nat.zero_add]; omega)
  have hsMid : st.setHead tTransB (st.heads tTransB + a.val * (qSize * qSize)) =
      st.setHead tTransB (a.val * (qSize * qSize)) := by rw [hhTr, Nat.zero_add]
  rw [hsMid] at hSeek
  have hCp := mapMatFromProg_eval (base := a.val * (qSize * qSize)) (f := id)
    h12 h1Tr h1D h2Tr h2D hTrD (evalMProg_inSpace hSeek).2
    (by rw [MState.setHead_heads_ne _ _ h1Tr]; exact hh1)
    (by rw [MState.setHead_heads_ne _ _ h2Tr]; exact hh2)
    (MState.setHead_heads_self _ _ _)
    (by rw [MState.setHead_heads_ne _ _ (ne_symm_local hTrD)]; exact hhD)
    hqS hSeekBnd hu1 hu2
  have hHeadReset : (st.setHead tTransB (a.val * (qSize * qSize))).setHead tTransB 0 = st := by
    rw [MState.setHead_setHead, <- hhTr, st.setHead_same tTransB]
  rw [hHeadReset] at hCp
  refine Exists.intro _ (And.intro (EvalMProg.seq hSeek hCp) ?_)
  intro i j
  dsimp only []
  rw [ite_eq_left (rowMajor_lt i j)]
  dsimp only [id, MState.setHead]
  have hIdxEq : a.val * (qSize * qSize) + (i.val * qSize + j.val) = (a.val * qSize + i.val) * qSize + j.val := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rw [hIdxEq, hTr a i j]
  rfl

private theorem rowMajor_div_eq {q : Nat} (i j : Fin q) : (i.val * q + j.val) / q = i.val := by
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt j.isLt, Nat.zero_add]

private theorem rowMajor_mod_eq {q : Nat} (i j : Fin q) : (i.val * q + j.val) % q = j.val := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

private theorem dite_left_local {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hp : p) : dite p a b = a hp := by
  cases h with | isTrue _ => rfl | isFalse hn => exact absurd hp hn

private theorem dite_right_local {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hnp : Not p) : dite p a b = b hnp := by
  cases h with | isTrue hp => exact absurd hp hnp | isFalse _ => rfl

private def fillMatProg {k alpha : Nat} (tQ1 tQ2 dst : Fin k) (v : Fin alpha) : MProg k alpha :=
  .seq (forUnary tQ1 (forUnary tQ2 (.seq (.write dst v) (.move dst .right))))
       (rewind dst)

private theorem fillMatProg_isDet {k alpha : Nat} (tQ1 tQ2 dst : Fin k) (v : Fin alpha) :
    (fillMatProg tQ1 tQ2 dst v).isDet = true := by
  dsimp only [fillMatProg, MProg.isDet]
  rw [forUnary_isDet (forUnary_isDet rfl), rewind_isDet]; rfl

private theorem fillMatProg_eval {k alpha S q : Nat} {tQ1 tQ2 dst : Fin k} {v : Fin alpha}
    {st : MState k alpha}
    (h12 : Not (tQ1 = tQ2)) (h1D : Not (tQ1 = dst)) (h2D : Not (tQ2 = dst))
    (hsp : st.InSpace S)
    (hh1 : st.heads tQ1 = 0) (hh2 : st.heads tQ2 = 0) (hhD : st.heads dst = 0)
    (hq : q < S) (hq2 : q * q < S)
    (hu1 : IsUnaryLen (st.tapes tQ1) q) (hu2 : IsUnaryLen (st.tapes tQ2) q) :
    EvalMProg S (fillMatProg tQ1 tQ2 dst v) st
      (st.setTape dst (fun idx => if idx < q * q then v else st.tapes dst idx)) := by
  let fillFn (lim : Nat) : Nat -> Fin alpha := fun idx => if idx < lim then v else st.tapes dst idx
  let invI (i : Nat) : MState k alpha :=
    ((st.setHead tQ1 i).setHead dst (i * q)).setTape dst (fillFn (i * q))
  have hinvI0 : invI 0 = st := by
    dsimp only [invI, fillFn]
    have hf0 : (fun idx : Nat => if idx < 0 * q then v else st.tapes dst idx) = st.tapes dst :=
      funext (fun idx => by rw [Nat.zero_mul]; exact ite_eq_right (Nat.not_lt_zero idx))
    rw [hf0, Nat.zero_mul]
    have h1 : st.setHead tQ1 0 = st := by rw [<- hh1, st.setHead_same tQ1]
    rw [h1, <- hhD, st.setHead_same dst, st.setTape_same dst]
  have hforI : EvalMProg S (forUnary tQ1 (forUnary tQ2 (.seq (.write dst v) (.move dst .right))))
      (invI 0) ((invI q).setHead tQ1 0) := by
    refine forUnary_eval (inv := invI) (by rw [hinvI0]; exact hsp) (by rw [hinvI0]; exact hh1)
      hq (by rw [hinvI0]; exact hu1) ?_
    intro i hi hspi hhdi _
    let invJ (j : Nat) : MState k alpha :=
      (((st.setHead tQ1 i).setHead tQ2 j).setHead dst (i * q + j)).setTape dst (fillFn (i * q + j))
    have hinvJ0 : invJ 0 = invI i := by
      dsimp only [invJ, invI]; rw [Nat.add_zero]
      have ht2 : (st.setHead tQ1 i).setHead tQ2 0 = st.setHead tQ1 i := by
        have hhd : (st.setHead tQ1 i).heads tQ2 = 0 := by
          dsimp only [MState.setHead]; rw [ite_eq_right (ne_symm_local h12)]; exact hh2
        rw [<- hhd, MState.setHead_same]
      rw [ht2]
    have hforJ : EvalMProg S (forUnary tQ2 (.seq (.write dst v) (.move dst .right)))
        (invJ 0) ((invJ q).setHead tQ2 0) := by
      refine forUnary_eval (inv := invJ) (by rw [hinvJ0]; exact hspi)
        (by rw [hinvJ0]; dsimp only [invI, MState.setTape, MState.setHead]
            rw [ite_eq_right h2D, ite_eq_right (ne_symm_local h12)]; exact hh2)
        hq (by rw [hinvJ0]; dsimp only [invI, MState.setTape]; rw [ite_eq_right h2D]; exact hu2) ?_
      intro j hj hspj hhdj htpj
      have hidxBnd : i * q + j + 1 < S := by
        have h1 : (i + 1) * q <= q * q := Nat.mul_le_mul_right q hi
        rw [Nat.succ_mul] at h1; omega
      have hwr := EvalMProg.write (t := dst) (v := v) hspj
      have hmv := EvalMProg.move (t := dst) (mv := .right) (evalMProg_inSpace hwr).2 (by
        dsimp only [MState.write, invJ, MState.setTape, MState.setHead, applyMove]
        rw [ite_eq_left rfl]; omega)
      refine Exists.intro _ (And.intro (EvalMProg.seq hwr hmv) (And.intro ?_ (And.intro ?_ ?_)))
      . dsimp only [MState.move, MState.write]; rw [ite_eq_right h2D]; exact hhdj
      . dsimp only [MState.move, MState.write]; rw [ite_eq_right h2D]; exact htpj
      . dsimp only [invJ, MState.move, MState.write, MState.setHead, MState.setTape, applyMove]; congr 1
        . funext t'; by_cases ht2 : t' = tQ2
          . subst ht2; simp only [ite_true, ite_eq_right h2D]
          . by_cases htD : t' = dst
            . subst htD; simp only [ite_true, ite_eq_right ht2]; omega
            . by_cases ht1 : t' = tQ1
              . subst ht1; simp only [ite_true, ite_eq_right ht2, ite_eq_right htD]
              . simp only [ite_eq_right ht2, ite_eq_right htD, ite_eq_right ht1]
        . funext t'; by_cases htD : t' = dst
          . subst htD; simp only [ite_true]; funext idx; dsimp only [fillFn]
            by_cases hEq : idx = i * q + j
            . subst hEq; rw [writeTape_self, ite_eq_left (by omega)]
            . rw [writeTape_ne _ _ hEq]
              by_cases hlt : idx < i * q + j
              . rw [ite_eq_left hlt, ite_eq_left (by omega)]
              . rw [ite_eq_right hlt, ite_eq_right (by omega)]
          . simp only [ite_eq_right htD]
    rw [hinvJ0] at hforJ
    refine Exists.intro _ (And.intro hforJ (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [invJ, MState.setHead, MState.setTape]
      rw [ite_eq_right h12, ite_eq_right h1D, ite_eq_right h12, ite_eq_left rfl]
    . dsimp only [invJ, MState.setHead, MState.setTape]; rw [ite_eq_right h1D, hinvI0]
    . dsimp only [invJ, invI, MState.move, MState.setHead, MState.setTape, applyMove]; congr 1
      . funext t'; by_cases ht1 : t' = tQ1
        . subst ht1; simp only [ite_true, ite_eq_right h12, ite_eq_right h1D]
        . by_cases htD : t' = dst
          . subst htD; simp only [ite_true, ite_eq_right ht1, ite_eq_right (ne_symm_local h2D)]; rw [Nat.succ_mul]
          . by_cases ht2 : t' = tQ2
            . subst ht2; simp only [ite_true, ite_eq_right ht1, ite_eq_right htD]; exact hh2.symm
            . simp only [ite_eq_right ht1, ite_eq_right htD, ite_eq_right ht2]
      . funext t'; by_cases htD : t' = dst
        . subst htD; simp only [ite_true, Nat.succ_mul]
        . simp only [ite_eq_right htD]
  rw [hinvI0] at hforI
  have hrD := rewind_eval (t := dst) (evalMProg_inSpace hforI).2
  have hend : ((invI q).setHead tQ1 0).setHead dst 0 = st.setTape dst (fillFn (q * q)) := by
    dsimp only [invI, MState.setHead, MState.setTape]; congr 1
    funext t'; by_cases htD : t' = dst
    . subst htD; rw [ite_eq_left rfl, hhD]
    . by_cases ht1 : t' = tQ1
      . subst ht1; rw [ite_eq_right htD, ite_eq_left rfl, hh1]
      . simp only [ite_eq_right htD, ite_eq_right ht1]
  rw [hend] at hrD
  exact EvalMProg.seq hforI hrD

private def mulPartial {q : Nat} (A B : Mat Omega q q) (i : Fin q) (k : Nat) (hk : k <= q) (j : Fin q) : Omega :=
  finFoldAux Omega.negInf (fun r acc => Omega.max acc (Omega.add (A i r) (B r j))) k hk

/-- Deterministic `MProg` multiplying two `q x q` row-major `Omega` matrices `tA` and `tB` into
    `tC` via `(i, k, j)` accumulation guided by duplicate unary size tapes `tQ1`, `tQ2`, `tQ3`. -/
def matMulOmegaProg {k alpha : Nat} (hA : 5 <= alpha)
    (tQ1 tQ2 tQ3 tA tB tC : Fin k) : MProg k alpha :=
  .seq (fillMatProg tQ1 tQ2 tC (omegaSym hA .negInf))
    (.seq (forUnary tQ1
            (.seq (forUnary tQ2
                    (.seq (forUnary tQ3
                            (.seq (.branchSym tA (fun a =>
                                    .branchSym tB (fun b =>
                                      .modify tC (fun c => omegaMaxSym hA c (omegaAddSym hA a b))
                                        (fun _ => .right))))
                                  (.move tB .right)))
                          (.seq (shiftLeftBounded tQ3 tC) (.move tA .right))))
                  (.seq (rewind tB) (seek1D tQ3 tC))))
          (.seq (rewind tA) (rewind tC)))

/-- `matMulOmegaProg` is deterministic. -/
theorem matMulOmegaProg_isDet {k alpha : Nat} (hA : 5 <= alpha)
    (tQ1 tQ2 tQ3 tA tB tC : Fin k) :
    (matMulOmegaProg hA tQ1 tQ2 tQ3 tA tB tC).isDet = true := by
  have hbr : (MProg.branchSym tA (fun a =>
      .branchSym tB (fun b =>
        .modify tC (fun c => omegaMaxSym hA c (omegaAddSym hA a b)) (fun _ => .right)))).isDet = true := by
    change (List.finRange alpha).all (fun a =>
      (List.finRange alpha).all (fun _ => true)) = true
    rw [List.all_eq_true]; intro _ _; rw [List.all_eq_true]; intro _ _; rfl
  have hJ : (forUnary tQ3 (.seq (.branchSym tA (fun a =>
      .branchSym tB (fun b =>
        .modify tC (fun c => omegaMaxSym hA c (omegaAddSym hA a b)) (fun _ => .right))))
      (.move tB .right))).isDet = true := by
    refine forUnary_isDet ?_
    change ((MProg.branchSym tA (fun a => .branchSym tB (fun b =>
      .modify tC (fun c => omegaMaxSym hA c (omegaAddSym hA a b)) (fun _ => .right)))).isDet && true) = true
    rw [hbr]; rfl
  have hK : (forUnary tQ2 (.seq (forUnary tQ3 (.seq (.branchSym tA (fun a =>
      .branchSym tB (fun b =>
        .modify tC (fun c => omegaMaxSym hA c (omegaAddSym hA a b)) (fun _ => .right))))
      (.move tB .right))) (.seq (shiftLeftBounded tQ3 tC) (.move tA .right)))).isDet = true := by
    refine forUnary_isDet ?_
    change ((forUnary tQ3 (.seq (.branchSym tA (fun a => .branchSym tB (fun b =>
      .modify tC (fun c => omegaMaxSym hA c (omegaAddSym hA a b)) (fun _ => .right))))
      (.move tB .right))).isDet && ((shiftLeftBounded tQ3 tC).isDet && true)) = true
    rw [hJ, shiftLeftBounded_isDet]; rfl
  dsimp only [matMulOmegaProg, MProg.isDet]
  rw [fillMatProg_isDet,
      forUnary_isDet (by
        change ((forUnary tQ2 _).isDet && ((rewind tB).isDet && (seek1D tQ3 tC).isDet)) = true
        rw [hK, rewind_isDet, seek1D_isDet]; rfl),
      rewind_isDet, rewind_isDet]; rfl

/-- Exact big-step specification of `matMulOmegaProg`: writes `Mat.mul srOmega A B` into `tC`
    while preserving all heads and all other tapes. -/
theorem matMulOmegaProg_eval {k alpha S q : Nat} (hA : 5 <= alpha)
    {tQ1 tQ2 tQ3 tA tB tC : Fin k} {A B : Mat Omega q q} {st : MState k alpha}
    (hDist : tapesDistinct [tQ1, tQ2, tQ3, tA, tB, tC] = true)
    (hsp : st.InSpace S)
    (hh1 : st.heads tQ1 = 0) (hh2 : st.heads tQ2 = 0) (hh3 : st.heads tQ3 = 0)
    (hhA : st.heads tA = 0) (hhB : st.heads tB = 0) (hhC : st.heads tC = 0)
    (hq : q < S) (hq2 : q * q < S)
    (hu1 : IsUnaryLen (st.tapes tQ1) q) (hu2 : IsUnaryLen (st.tapes tQ2) q) (hu3 : IsUnaryLen (st.tapes tQ3) q)
    (hMA : IsOmegaMatTape hA (st.tapes tA) A) (hMB : IsOmegaMatTape hA (st.tapes tB) B) :
    exists fC : Nat -> Fin alpha,
      EvalMProg S (matMulOmegaProg hA tQ1 tQ2 tQ3 tA tB tC) st (st.setTape tC fC) /\
      IsOmegaMatTape hA fC (Mat.mul srOmega A B) := by
  have hnd0 := (tapesDistinct_iff_noDup _).mp hDist
  have hnd1 := noDup_tail hnd0
  have hnd2 := noDup_tail hnd1
  have hnd3 := noDup_tail hnd2
  have hnd4 := noDup_tail hnd3
  have h12 : Not (tQ1 = tQ2) := noDup_head_ne hnd0 List.mem_cons_self
  have h13 : Not (tQ1 = tQ3) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h1A : Not (tQ1 = tA) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h1B : Not (tQ1 = tB) :=
    noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h1C : Not (tQ1 = tC) := noDup_head_ne hnd0
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have h23 : Not (tQ2 = tQ3) := noDup_head_ne hnd1 List.mem_cons_self
  have h2A : Not (tQ2 = tA) := noDup_head_ne hnd1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h2B : Not (tQ2 = tB) := noDup_head_ne hnd1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h2C : Not (tQ2 = tC) :=
    noDup_head_ne hnd1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h3A : Not (tQ3 = tA) := noDup_head_ne hnd2 List.mem_cons_self
  have h3B : Not (tQ3 = tB) := noDup_head_ne hnd2 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3C : Not (tQ3 = tC) := noDup_head_ne hnd2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hAB : Not (tA = tB) := noDup_head_ne hnd3 List.mem_cons_self
  have hAC : Not (tA = tC) := noDup_head_ne hnd3 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hBC : Not (tB = tC) := noDup_head_ne hnd4 List.mem_cons_self
  have hFill := fillMatProg_eval (v := omegaSym hA .negInf) h12 h1C h2C hsp hh1 hh2 hhC hq hq2 hu1 hu2
  let doneCell (i : Nat) : Nat -> Fin alpha := fun idx =>
    if h : idx < i * q /\ idx < q * q then
      omegaSym hA (Mat.mul srOmega A B
        (Fin.mk (idx / q) (rowMajor_div_lt h.2)) (Fin.mk (idx % q) (rowMajor_mod_lt h.2)))
    else if idx < q * q then omegaSym hA .negInf
    else st.tapes tC idx
  let invI (i : Nat) : MState k alpha :=
    (((st.setHead tQ1 i).setHead tA (i * q)).setHead tC (i * q)).setTape tC (doneCell i)
  have hinvI0 : invI 0 = st.setTape tC (fun idx => if idx < q * q then omegaSym hA .negInf else st.tapes tC idx) := by
    dsimp only [invI, doneCell]
    have h1 : st.setHead tQ1 0 = st := by rw [<- hh1, st.setHead_same tQ1]
    have h2 : st.setHead tA 0 = st := by rw [<- hhA, st.setHead_same tA]
    have h3 : st.setHead tC 0 = st := by rw [<- hhC, st.setHead_same tC]
    rw [Nat.zero_mul, h1, h2, h3]
    congr 1
  have hforI : EvalMProg S
      (forUnary tQ1 (.seq (forUnary tQ2 (.seq (forUnary tQ3 (.seq (.branchSym tA (fun a =>
        .branchSym tB (fun b =>
          .modify tC (fun c => omegaMaxSym hA c (omegaAddSym hA a b)) (fun _ => .right))))
        (.move tB .right))) (.seq (shiftLeftBounded tQ3 tC) (.move tA .right))))
        (.seq (rewind tB) (seek1D tQ3 tC))))
      (invI 0) ((invI q).setHead tQ1 0) := by
    refine forUnary_eval (inv := invI) (by rw [hinvI0]; exact (evalMProg_inSpace hFill).2)
      (by rw [hinvI0]; exact hh1) hq
      (by rw [hinvI0]; dsimp only [MState.setTape]; rw [ite_eq_right h1C]; exact hu1) ?_
    intro i hi hspi hhdi _
    let midCell (r : Nat) (hr : r <= q) : Nat -> Fin alpha := fun idx =>
      if h : i * q <= idx /\ idx < (i + 1) * q then
        omegaSym hA (mulPartial A B (Fin.mk i hi) r hr (Fin.mk (idx - i * q) (by rw [Nat.succ_mul] at h; omega)))
      else doneCell i idx
    let invK (r : Nat) : MState k alpha :=
      if hr : r <= q then
        (((((st.setHead tQ1 i).setHead tQ2 r).setHead tA (i * q + r)).setHead tB (r * q)).setHead tC
          (i * q)).setTape tC (midCell r hr)
      else invI i
    have hinvK0 : invK 0 = invI i := by
      dsimp only [invK]; rw [dite_left_local (Nat.zero_le q), Nat.add_zero, Nat.zero_mul]
      have ht2 : (st.setHead tQ1 i).setHead tQ2 0 = st.setHead tQ1 i := by
        have hhd : (st.setHead tQ1 i).heads tQ2 = 0 := by
          dsimp only [MState.setHead]; rw [ite_eq_right (ne_symm_local h12)]; exact hh2
        rw [<- hhd, MState.setHead_same]
      have htB : ((st.setHead tQ1 i).setHead tA (i * q)).setHead tB 0 = (st.setHead tQ1 i).setHead tA (i * q) := by
        have hhd : ((st.setHead tQ1 i).setHead tA (i * q)).heads tB = 0 := by
          dsimp only [MState.setHead]
          rw [ite_eq_right (ne_symm_local hAB), ite_eq_right (ne_symm_local h1B)]; exact hhB
        rw [<- hhd, MState.setHead_same]
      rw [ht2, htB]; dsimp only [invI]; congr 1
      funext idx; dsimp only [midCell, doneCell]
      by_cases hrow : i * q <= idx /\ idx < (i + 1) * q
      . rw [dite_left_local hrow, dite_right_local (fun h => by omega)]
        have hlt : idx < q * q := by
          have h1 : (i + 1) * q <= q * q := Nat.mul_le_mul_right q hi
          omega
        rw [ite_eq_left hlt]; rfl
      . rw [dite_right_local hrow]
    have hforK : EvalMProg S
        (forUnary tQ2 (.seq (forUnary tQ3 (.seq (.branchSym tA (fun a =>
          .branchSym tB (fun b =>
            .modify tC (fun c => omegaMaxSym hA c (omegaAddSym hA a b)) (fun _ => .right))))
          (.move tB .right))) (.seq (shiftLeftBounded tQ3 tC) (.move tA .right))))
        (invK 0) ((invK q).setHead tQ2 0) := by
      refine forUnary_eval (inv := invK) (by rw [hinvK0]; exact hspi)
        (by rw [hinvK0]; dsimp only [invI, MState.setTape, MState.setHead]
            rw [ite_eq_right h2C, ite_eq_right h2A, ite_eq_right (ne_symm_local h12)]; exact hh2)
        hq (by rw [hinvK0]; dsimp only [invI, MState.setTape]; rw [ite_eq_right h2C]; exact hu2) ?_
      intro r hr hspk hhdk _
      have hrLe : r <= q := Nat.le_of_lt hr
      have hr1Le : r + 1 <= q := hr
      have hinvK_eq : invK r = (((((st.setHead tQ1 i).setHead tQ2 r).setHead tA (i * q + r)).setHead tB
          (r * q)).setHead tC (i * q)).setTape tC (midCell r hrLe) := by
        dsimp only [invK]; exact dite_left_local hrLe
      let innerCell (j : Nat) : Nat -> Fin alpha := fun idx =>
        if h : i * q <= idx /\ idx < i * q + j /\ idx < (i + 1) * q then
          omegaSym hA (mulPartial A B (Fin.mk i hi) (r + 1) hr1Le
            (Fin.mk (idx - i * q) (by rw [Nat.succ_mul] at h; omega)))
        else midCell r hrLe idx
      let invJ (j : Nat) : MState k alpha :=
        ((((((st.setHead tQ1 i).setHead tQ2 r).setHead tQ3 j).setHead tA (i * q + r)).setHead tB
          (r * q + j)).setHead tC (i * q + j)).setTape tC (innerCell j)
      have hinvJ0 : invJ 0 = invK r := by
        rw [hinvK_eq]; dsimp only [invJ]; rw [Nat.add_zero, Nat.add_zero]
        have ht3 : ((st.setHead tQ1 i).setHead tQ2 r).setHead tQ3 0 = (st.setHead tQ1 i).setHead tQ2 r := by
          have hhd : ((st.setHead tQ1 i).setHead tQ2 r).heads tQ3 = 0 := by
            dsimp only [MState.setHead]; rw [ite_eq_right (ne_symm_local h23), ite_eq_right (ne_symm_local h13)]
            exact hh3
          rw [<- hhd, MState.setHead_same]
        rw [ht3]; congr 1
        funext idx; dsimp only [innerCell]; exact dite_right_local (fun h => by omega)
      have hforJ : EvalMProg S
          (forUnary tQ3 (.seq (.branchSym tA (fun a =>
            .branchSym tB (fun b =>
              .modify tC (fun c => omegaMaxSym hA c (omegaAddSym hA a b)) (fun _ => .right))))
            (.move tB .right)))
          (invJ 0) ((invJ q).setHead tQ3 0) := by
        refine forUnary_eval (inv := invJ) (by rw [hinvJ0]; exact hspk)
          (by rw [hinvJ0, hinvK_eq]; dsimp only [MState.setTape, MState.setHead]
              rw [ite_eq_right h3C, ite_eq_right h3B, ite_eq_right h3A,
                  ite_eq_right (ne_symm_local h23), ite_eq_right (ne_symm_local h13)]; exact hh3)
          hq (by rw [hinvJ0, hinvK_eq]; dsimp only [MState.setTape]; rw [ite_eq_right h3C]; exact hu3) ?_
        intro j hj hspj hhdj _
        have hiBnd : i * q + j + 1 < S := by
          have h1 : (i + 1) * q <= q * q := Nat.mul_le_mul_right q hi
          rw [Nat.succ_mul] at h1; omega
        have hrBnd : r * q + j + 1 < S := by
          have h1 : (r + 1) * q <= q * q := Nat.mul_le_mul_right q hr
          rw [Nat.succ_mul] at h1; omega
        have hrdA : (invJ j).read tA = omegaSym hA (A (Fin.mk i hi) (Fin.mk r hr)) := by
          dsimp only [MState.read, invJ, MState.setTape, MState.setHead]
          rw [ite_eq_right hAC, ite_eq_right hAC, ite_eq_right hAB, ite_eq_left rfl]
          exact hMA (Fin.mk i hi) (Fin.mk r hr)
        have hrdB : (invJ j).read tB = omegaSym hA (B (Fin.mk r hr) (Fin.mk j hj)) := by
          dsimp only [MState.read, invJ, MState.setTape, MState.setHead]
          rw [ite_eq_right hBC, ite_eq_right hBC, ite_eq_left rfl]
          exact hMB (Fin.mk r hr) (Fin.mk j hj)
        have hrdC : (invJ j).read tC = omegaSym hA (mulPartial A B (Fin.mk i hi) r hrLe (Fin.mk j hj)) := by
          dsimp only [MState.read, invJ, MState.setTape, MState.setHead]
          rw [ite_eq_left rfl, ite_eq_left rfl]
          dsimp only [innerCell]
          rw [dite_right_local (fun h => by omega)]
          dsimp only [midCell]
          have hrow : i * q <= i * q + j /\ i * q + j < (i + 1) * q := by rw [Nat.succ_mul]; omega
          rw [dite_left_local hrow]
          have hsub : Fin.mk (i * q + j - i * q) (by rw [Nat.succ_mul] at hrow; omega) = Fin.mk j hj :=
            Fin.ext (Nat.add_sub_cancel_left (i * q) j)
          rw [hsub]
        have hmod : EvalMProg S
            (.branchSym tA (fun a => .branchSym tB (fun b =>
              .modify tC (fun c => omegaMaxSym hA c (omegaAddSym hA a b)) (fun _ => .right))))
            (invJ j)
            ((invJ j).stepTape tC
              (omegaSym hA (mulPartial A B (Fin.mk i hi) (r + 1) hr1Le (Fin.mk j hj))) .right) := by
          refine EvalMProg.branchSym hspj (EvalMProg.branchSym hspj ?_)
          have hval : omegaMaxSym hA ((invJ j).read tC) (omegaAddSym hA ((invJ j).read tA) ((invJ j).read tB)) =
              omegaSym hA (mulPartial A B (Fin.mk i hi) (r + 1) hr1Le (Fin.mk j hj)) := by
            rw [hrdA, hrdB, hrdC, omegaAddSym_spec, omegaMaxSym_spec]; rfl
          rw [<- hval]
          exact EvalMProg.modify hspj (by
            dsimp only [invJ, MState.setTape, MState.setHead, applyMove]; rw [ite_eq_left rfl]; omega)
        have hmvB := EvalMProg.move (t := tB) (mv := .right) (evalMProg_inSpace hmod).2 (by
          dsimp only [MState.stepTape, MState.move, MState.write, invJ, MState.setTape, MState.setHead, applyMove]
          rw [ite_eq_right hBC, ite_eq_right hBC, ite_eq_left rfl]; omega)
        refine Exists.intro _ (And.intro (EvalMProg.seq hmod hmvB) (And.intro ?_ (And.intro ?_ ?_)))
        . dsimp only [MState.stepTape, MState.move, MState.write]
          rw [ite_eq_right h3B, ite_eq_right h3C]; exact hhdj
        . dsimp only [MState.stepTape, MState.move, MState.write]
          rw [ite_eq_right h3C, hinvJ0, hinvK_eq]; dsimp only [invJ, MState.setTape, MState.setHead]
          rw [ite_eq_right h3C, ite_eq_right h3C]
        . dsimp only [invJ, MState.stepTape, MState.move, MState.write, MState.setHead, MState.setTape, applyMove]
          congr 1
          . funext t'; by_cases ht3 : t' = tQ3
            . subst ht3; simp only [ite_true, ite_eq_right h3B, ite_eq_right h3C, ite_eq_right h3A]
            . by_cases htB : t' = tB
              . subst htB; simp only [ite_true, ite_eq_right ht3, ite_eq_right hBC]; omega
              . by_cases htC : t' = tC
                . subst htC; simp only [ite_true, ite_eq_right ht3, ite_eq_right htB]; omega
                . by_cases htA : t' = tA
                  . subst htA; simp only [ite_true, ite_eq_right ht3, ite_eq_right htB, ite_eq_right htC]
                  . by_cases ht2 : t' = tQ2
                    . subst ht2; simp only [ite_true, ite_eq_right ht3, ite_eq_right htB, ite_eq_right htC,
                        ite_eq_right htA]
                    . by_cases ht1 : t' = tQ1
                      . subst ht1; simp only [ite_true, ite_eq_right ht3, ite_eq_right htB, ite_eq_right htC,
                          ite_eq_right htA, ite_eq_right ht2]
                      . simp only [ite_eq_right ht3, ite_eq_right htB, ite_eq_right htC,
                          ite_eq_right htA, ite_eq_right ht2, ite_eq_right ht1]
          . funext t'; by_cases htC : t' = tC
            . subst htC; simp only [ite_true]; funext idx; dsimp only [innerCell]
              by_cases hEq : idx = i * q + j
              . subst hEq
                have hIn : i * q <= i * q + j /\ i * q + j < i * q + (j + 1) /\ i * q + j < (i + 1) * q := by
                  rw [Nat.succ_mul]; omega
                rw [writeTape_self, dite_left_local hIn]
                have hsub : Fin.mk (i * q + j - i * q) (by rw [Nat.succ_mul] at hIn; omega) = Fin.mk j hj :=
                  Fin.ext (Nat.add_sub_cancel_left (i * q) j)
                rw [hsub]
              . rw [writeTape_ne _ _ hEq]
                by_cases h1 : i * q <= idx /\ idx < i * q + j /\ idx < (i + 1) * q
                . have h2 : i * q <= idx /\ idx < i * q + (j + 1) /\ idx < (i + 1) * q := by omega
                  rw [dite_left_local h1, dite_left_local h2]
                . have h2 : Not (i * q <= idx /\ idx < i * q + (j + 1) /\ idx < (i + 1) * q) := by omega
                  rw [dite_right_local h1, dite_right_local h2]
            . simp only [ite_eq_right htC]
      rw [hinvJ0] at hforJ
      have hsh := shiftLeftBounded_eval (n := q) (tLim := tQ3) (tDst := tC) h3C (evalMProg_inSpace hforJ).2
        (MState.setHead_heads_self _ _ _) hq
        (by dsimp only [MState.setHead, invJ, MState.setTape]
            rw [ite_eq_right (ne_symm_local h3C), ite_eq_left rfl]; omega)
        (by dsimp only [MState.setHead, invJ, MState.setTape]; rw [ite_eq_right h3C]; exact hu3)
      have hmA := EvalMProg.move (t := tA) (mv := .right) (evalMProg_inSpace hsh).2 (by
        dsimp only [MState.setHead, invJ, MState.setTape, applyMove]
        rw [ite_eq_right hAC, ite_eq_right (ne_symm_local h3A), ite_eq_right hAC, ite_eq_right hAB, ite_eq_left rfl]
        have h1 : (i + 1) * q <= q * q := Nat.mul_le_mul_right q hi
        rw [Nat.succ_mul] at h1; omega)
      refine Exists.intro _ (And.intro (EvalMProg.seq hforJ (EvalMProg.seq hsh hmA)) (And.intro ?_ (And.intro ?_ ?_)))
      . dsimp only [MState.move, MState.setHead, invJ, MState.setTape]
        rw [ite_eq_right h2A, ite_eq_right h2C, ite_eq_right h23, ite_eq_right h2C, ite_eq_right h2B,
            ite_eq_right h2A, ite_eq_right h23, ite_eq_left rfl]
      . dsimp only [MState.move, MState.setHead, invJ, MState.setTape]
        rw [ite_eq_right h2C, hinvK0]; dsimp only [invI, MState.setTape, MState.setHead]; rw [ite_eq_right h2C]
      . dsimp only [invK]; rw [dite_left_local hr1Le]
        dsimp only [invJ, MState.move, MState.setHead, MState.setTape, applyMove]; congr 1
        . funext t'; by_cases ht2 : t' = tQ2
          . subst ht2; simp only [ite_true, ite_eq_right h2A, ite_eq_right h2C, ite_eq_right h23, ite_eq_right h2B]
          . by_cases htC : t' = tC
            . subst htC; simp only [ite_true, ite_eq_right ht2, ite_eq_right (ne_symm_local hAC),
                ite_eq_right (ne_symm_local h3C)]; omega
            . by_cases htB : t' = tB
              . subst htB; simp only [ite_true, ite_eq_right ht2, ite_eq_right htC,
                  ite_eq_right (ne_symm_local hAB), ite_eq_right (ne_symm_local h3B)]; rw [Nat.succ_mul]
              . by_cases htA : t' = tA
                . subst htA; simp only [ite_true, ite_eq_right ht2, ite_eq_right htC, ite_eq_right htB,
                    ite_eq_right (ne_symm_local h3A)]; omega
                . by_cases ht3 : t' = tQ3
                  . subst ht3; simp only [ite_true, ite_eq_right ht2, ite_eq_right htC, ite_eq_right htB,
                      ite_eq_right htA, ite_eq_right (ne_symm_local h13)]; exact hh3.symm
                  . by_cases ht1 : t' = tQ1
                    . subst ht1; simp only [ite_true, ite_eq_right ht2, ite_eq_right htC, ite_eq_right htB,
                        ite_eq_right htA, ite_eq_right ht3]
                    . simp only [ite_eq_right ht2, ite_eq_right htC, ite_eq_right htB,
                        ite_eq_right htA, ite_eq_right ht3, ite_eq_right ht1]
        . funext t'; by_cases htC : t' = tC
          . subst htC; simp only [ite_true]; funext idx; dsimp only [innerCell, midCell]
            by_cases hrow : i * q <= idx /\ idx < (i + 1) * q
            . have hmul : (i + 1) * q = i * q + q := Nat.succ_mul i q
              have hrow2 : i * q <= idx /\ idx < i * q + q /\ idx < (i + 1) * q := by omega
              rw [dite_left_local hrow2, dite_left_local hrow]
            . have hrow2 : Not (i * q <= idx /\ idx < i * q + q /\ idx < (i + 1) * q) := by omega
              rw [dite_right_local hrow2, dite_right_local hrow, dite_right_local hrow]
          . simp only [ite_eq_right htC]
    rw [hinvK0] at hforK
    have hinvKq : invK q = (((((st.setHead tQ1 i).setHead tQ2 q).setHead tA (i * q + q)).setHead tB
        (q * q)).setHead tC (i * q)).setTape tC (midCell q (Nat.le_refl q)) := by
      dsimp only [invK]; exact dite_left_local (Nat.le_refl q)
    have hrB := rewind_eval (t := tB) (evalMProg_inSpace hforK).2
    have hskC := seek1D_eval (n := q) (tIdx := tQ3) (tDst := tC) h3C (evalMProg_inSpace hrB).2
      (by rw [hinvKq]; dsimp only [MState.setHead, MState.setTape]
          rw [ite_eq_right h3B, ite_eq_right (ne_symm_local h23), ite_eq_right h3C, ite_eq_right h3B,
              ite_eq_right h3A, ite_eq_right (ne_symm_local h23), ite_eq_right (ne_symm_local h13)]; exact hh3)
      hq
      (by rw [hinvKq]; dsimp only [MState.setHead, MState.setTape]; rw [ite_eq_right h3C]; exact hu3)
      (by rw [hinvKq]; dsimp only [MState.setHead, MState.setTape]
          rw [ite_eq_right (ne_symm_local hBC), ite_eq_right (ne_symm_local h2C), ite_eq_left rfl]
          have h1 : (i + 1) * q <= q * q := Nat.mul_le_mul_right q hi
          rw [Nat.succ_mul] at h1; omega)
    refine Exists.intro _ (And.intro (EvalMProg.seq hforK (EvalMProg.seq hrB hskC)) (And.intro ?_ (And.intro ?_ ?_)))
    . rw [hinvKq]; dsimp only [MState.setHead, MState.setTape]
      rw [ite_eq_right h1C, ite_eq_right h1B, ite_eq_right h12, ite_eq_right h1C, ite_eq_right h1B,
          ite_eq_right h1A, ite_eq_right h12, ite_eq_left rfl]
    . rw [hinvKq]; dsimp only [MState.setHead, MState.setTape]
      rw [ite_eq_right h1C, hinvI0]; dsimp only [MState.setTape]; rw [ite_eq_right h1C]
    . rw [hinvKq]; dsimp only [invI, MState.move, MState.setHead, MState.setTape, applyMove]; congr 1
      . funext t'; by_cases ht1 : t' = tQ1
        . subst ht1; simp only [ite_true, ite_eq_right h1C, ite_eq_right h1B, ite_eq_right h12, ite_eq_right h1A]
        . by_cases htC : t' = tC
          . subst htC; simp only [ite_true, ite_eq_right ht1, ite_eq_right (ne_symm_local hBC),
              ite_eq_right (ne_symm_local h2C)]; rw [Nat.succ_mul]
          . by_cases htA : t' = tA
            . subst htA; simp only [ite_true, ite_eq_right ht1, ite_eq_right htC,
                ite_eq_right hAB, ite_eq_right (ne_symm_local h2A)]; rw [Nat.succ_mul]
            . by_cases htB : t' = tB
              . subst htB; simp only [ite_true, ite_eq_right ht1, ite_eq_right htC, ite_eq_right htA]; exact hhB.symm
              . by_cases ht2 : t' = tQ2
                . subst ht2; simp only [ite_true, ite_eq_right ht1, ite_eq_right htC, ite_eq_right htA,
                    ite_eq_right htB]; exact hh2.symm
                . simp only [ite_eq_right ht1, ite_eq_right htC, ite_eq_right htA, ite_eq_right htB, ite_eq_right ht2]
      . funext t'; by_cases htC : t' = tC
        . subst htC; simp only [ite_true]; funext idx; dsimp only [midCell, doneCell]
          by_cases hrow : i * q <= idx /\ idx < (i + 1) * q
          . have hltq2 : idx < q * q := by
              have h1 : (i + 1) * q <= q * q := Nat.mul_le_mul_right q hi
              omega
            rw [dite_left_local hrow, dite_left_local (And.intro hrow.2 hltq2)]
            have hcolLt : idx - i * q < q := by rw [Nat.succ_mul] at hrow; omega
            have hidxEq : i * q + (idx - i * q) = idx := by omega
            have hdiv : idx / q = i := by
              rw [<- hidxEq]; exact rowMajor_div_eq (Fin.mk i hi) (Fin.mk (idx - i * q) hcolLt)
            have hmod : idx % q = idx - i * q := by
              conv => lhs; rw [<- hidxEq]
              exact rowMajor_mod_eq (Fin.mk i hi) (Fin.mk (idx - i * q) hcolLt)
            have hfi : Fin.mk (idx / q) (rowMajor_div_lt hltq2) = Fin.mk i hi := Fin.ext hdiv
            have hfj : Fin.mk (idx % q) (rowMajor_mod_lt hltq2) = Fin.mk (idx - i * q) hcolLt := Fin.ext hmod
            rw [hfi, hfj]; rfl
          . rw [dite_right_local hrow]
            by_cases hprev : idx < i * q /\ idx < q * q
            . have hnext : idx < (i + 1) * q /\ idx < q * q := by rw [Nat.succ_mul]; omega
              rw [dite_left_local hprev, dite_left_local hnext]
            . have hnext : Not (idx < (i + 1) * q /\ idx < q * q) := by intro hc; exact hrow (by omega)
              rw [dite_right_local hprev, dite_right_local hnext]
        . simp only [ite_eq_right htC]
  rw [hinvI0] at hforI
  have hrA := rewind_eval (t := tA) (evalMProg_inSpace hforI).2
  have hrC := rewind_eval (t := tC) (evalMProg_inSpace hrA).2
  have hend : (((invI q).setHead tQ1 0).setHead tA 0).setHead tC 0 = st.setTape tC (doneCell q) := by
    dsimp only [invI, MState.setHead, MState.setTape]; congr 1
    funext t'; by_cases htC : t' = tC
    . subst htC; rw [ite_eq_left rfl, hhC]
    . by_cases htA : t' = tA
      . subst htA; rw [ite_eq_right htC, ite_eq_left rfl, hhA]
      . by_cases ht1 : t' = tQ1
        . subst ht1; rw [ite_eq_right htC, ite_eq_right htA, ite_eq_left rfl, hh1]
        . simp only [ite_eq_right htC, ite_eq_right htA, ite_eq_right ht1]
  rw [hend] at hrC
  refine Exists.intro (doneCell q) (And.intro (EvalMProg.seq hFill (EvalMProg.seq hforI (EvalMProg.seq hrA hrC))) ?_)
  intro i j
  dsimp only [doneCell]
  have hlt := rowMajor_lt i j
  rw [dite_left_local (And.intro hlt hlt)]
  have hfi : Fin.mk ((i.val * q + j.val) / q) (rowMajor_div_lt hlt) = i := Fin.ext (rowMajor_div_eq i j)
  have hfj : Fin.mk ((i.val * q + j.val) % q) (rowMajor_mod_lt hlt) = j := Fin.ext (rowMajor_mod_eq i j)
  rw [hfi, hfj]

/-- Deterministic `MProg` deciding `Mat.IsPathIdempotent M` on `tM` using scratch matrix tapes
    `tBar1`, `tBar2`, `tSq` and boolean result tape `tRes`. -/
def matIsPathIdemProg {k alpha : Nat} (hA : 5 <= alpha)
    (tQ1 tQ2 tQ3 tM tBar1 tBar2 tSq tRes : Fin k) : MProg k alpha :=
  have h3 : 3 <= alpha := by omega
  .seq (matBarProg hA tQ1 tQ2 tM tBar1)
    (.seq (copyMatProg tQ1 tQ2 tBar1 tBar2)
      (.seq (matMulOmegaProg hA tQ1 tQ2 tQ3 tBar1 tBar2 tSq)
            (matEqProg h3 tQ1 tQ2 tSq tBar1 tRes)))

/-- `matIsPathIdemProg` is deterministic. -/
theorem matIsPathIdemProg_isDet {k alpha : Nat} (hA : 5 <= alpha)
    (tQ1 tQ2 tQ3 tM tBar1 tBar2 tSq tRes : Fin k) :
    (matIsPathIdemProg hA tQ1 tQ2 tQ3 tM tBar1 tBar2 tSq tRes).isDet = true := by
  dsimp only [matIsPathIdemProg, MProg.isDet]
  rw [matBarProg_isDet, copyMatProg_isDet, matMulOmegaProg_isDet, matEqProg_isDet]; rfl

/-- Big-step specification of `matIsPathIdemProg`: writes `boolSym h3 (decide (Mat.IsPathIdempotent M))`
    at `tRes` while preserving all heads and all tapes outside `{tBar1, tBar2, tSq, tRes}`. -/
theorem matIsPathIdemProg_eval {k alpha S q : Nat} (hA : 5 <= alpha)
    {tQ1 tQ2 tQ3 tM tBar1 tBar2 tSq tRes : Fin k} {M : Mat Omega q q} {st : MState k alpha}
    (hDist : tapesDistinct [tQ1, tQ2, tQ3, tM, tBar1, tBar2, tSq, tRes] = true)
    (hsp : st.InSpace S)
    (hh1 : st.heads tQ1 = 0) (hh2 : st.heads tQ2 = 0) (hh3 : st.heads tQ3 = 0)
    (hhM : st.heads tM = 0) (hhB1 : st.heads tBar1 = 0) (hhB2 : st.heads tBar2 = 0) (hhSq : st.heads tSq = 0)
    (hq : q < S) (hq2 : q * q < S)
    (hu1 : IsUnaryLen (st.tapes tQ1) q) (hu2 : IsUnaryLen (st.tapes tQ2) q) (hu3 : IsUnaryLen (st.tapes tQ3) q)
    (hM : IsOmegaMatTape hA (st.tapes tM) M) :
    let h3 : 3 <= alpha := by omega
    exists stEnd : MState k alpha,
      EvalMProg S (matIsPathIdemProg hA tQ1 tQ2 tQ3 tM tBar1 tBar2 tSq tRes) st stEnd /\
      stEnd.read tRes = boolSym h3 (decide (Mat.IsPathIdempotent M)) /\
      stEnd.heads = st.heads /\
      (forall t, Not (t = tBar1) -> Not (t = tBar2) -> Not (t = tSq) -> Not (t = tRes) ->
        stEnd.tapes t = st.tapes t) := by
  have h3 : 3 <= alpha := by omega
  have hnd0 := (tapesDistinct_iff_noDup _).mp hDist
  have hnd1 := noDup_tail hnd0; have hnd2 := noDup_tail hnd1; have hnd3 := noDup_tail hnd2
  have hnd4 := noDup_tail hnd3; have hnd5 := noDup_tail hnd4; have hnd6 := noDup_tail hnd5
  have h12 : Not (tQ1 = tQ2) := noDup_head_ne hnd0 List.mem_cons_self
  have h13 : Not (tQ1 = tQ3) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h1M : Not (tQ1 = tM) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h1B1 : Not (tQ1 = tBar1) :=
    noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h1B2 : Not (tQ1 = tBar2) := noDup_head_ne hnd0
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have h1Sq : Not (tQ1 = tSq) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have h1R : Not (tQ1 = tRes) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have h23 : Not (tQ2 = tQ3) := noDup_head_ne hnd1 List.mem_cons_self
  have h2M : Not (tQ2 = tM) := noDup_head_ne hnd1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h2B1 : Not (tQ2 = tBar1) :=
    noDup_head_ne hnd1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h2B2 : Not (tQ2 = tBar2) :=
    noDup_head_ne hnd1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h2Sq : Not (tQ2 = tSq) := noDup_head_ne hnd1
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have h2R : Not (tQ2 = tRes) := noDup_head_ne hnd1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have h3B1 : Not (tQ3 = tBar1) := noDup_head_ne hnd2 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3B2 : Not (tQ3 = tBar2) :=
    noDup_head_ne hnd2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h3Sq : Not (tQ3 = tSq) :=
    noDup_head_ne hnd2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hMB1 : Not (tM = tBar1) := noDup_head_ne hnd3 List.mem_cons_self
  have hB1B2 : Not (tBar1 = tBar2) := noDup_head_ne hnd4 List.mem_cons_self
  have hB1Sq : Not (tBar1 = tSq) := noDup_head_ne hnd4 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hB1R : Not (tBar1 = tRes) :=
    noDup_head_ne hnd4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hB2Sq : Not (tBar2 = tSq) := noDup_head_ne hnd5 List.mem_cons_self
  have hSqR : Not (tSq = tRes) := noDup_head_ne hnd6 List.mem_cons_self
  cases matBarProg_eval hA h12 h1M h1B1 h2M h2B1 hMB1 hsp hh1 hh2 hhM hhB1 hq hq2 hu1 hu2 hM with | intro fB1 hfB1 =>
  let s1 := st.setTape tBar1 fB1
  cases copyMatProg_eval_mat hA h12 h1B1 h1B2 h2B1 h2B2 hB1B2 (evalMProg_inSpace hfB1.1).2
      hh1 hh2 hhB1 hhB2 hq hq2
      (by dsimp only [s1, MState.setTape]; rw [ite_eq_right h1B1]; exact hu1)
      (by dsimp only [s1, MState.setTape]; rw [ite_eq_right h2B1]; exact hu2)
      (by dsimp only [s1, MState.setTape]; rw [ite_eq_left rfl]; exact hfB1.2) with | intro fB2 hfB2 =>
  let s2 := s1.setTape tBar2 fB2
  have hDistMul : tapesDistinct [tQ1, tQ2, tQ3, tBar1, tBar2, tSq] = true := by
    simp only [tapesDistinct, memTape, decide_eq_false h12, decide_eq_false h13, decide_eq_false h1B1,
      decide_eq_false h1B2, decide_eq_false h1Sq, decide_eq_false h23, decide_eq_false h2B1, decide_eq_false h2B2,
      decide_eq_false h2Sq, decide_eq_false h3B1, decide_eq_false h3B2, decide_eq_false h3Sq,
      decide_eq_false hB1B2, decide_eq_false hB1Sq, decide_eq_false hB2Sq]; rfl
  cases matMulOmegaProg_eval hA hDistMul (evalMProg_inSpace hfB2.1).2 hh1 hh2 hh3 hhB1 hhB2 hhSq hq hq2
      (by dsimp only [s2, s1, MState.setTape]; rw [ite_eq_right h1B2, ite_eq_right h1B1]; exact hu1)
      (by dsimp only [s2, s1, MState.setTape]; rw [ite_eq_right h2B2, ite_eq_right h2B1]; exact hu2)
      (by dsimp only [s2, s1, MState.setTape]; rw [ite_eq_right h3B2, ite_eq_right h3B1]; exact hu3)
      (by dsimp only [s2, s1, MState.setTape]; rw [ite_eq_right hB1B2, ite_eq_left rfl]; exact hfB1.2)
      (by dsimp only [s2, MState.setTape]; rw [ite_eq_left rfl]; exact hfB2.2) with | intro fSq hfSq =>
  let s3 := s2.setTape tSq fSq
  have hDistEq : tapesDistinct [tQ1, tQ2, tSq, tBar1, tRes] = true := by
    simp only [tapesDistinct, memTape, decide_eq_false h12, decide_eq_false h1Sq, decide_eq_false h1B1,
      decide_eq_false h1R, decide_eq_false h2Sq, decide_eq_false h2B1, decide_eq_false h2R,
      decide_eq_false (ne_symm_local hB1Sq), decide_eq_false hSqR, decide_eq_false hB1R]; rfl
  have hEq := matEqProg_eval_mat hA hDistEq (evalMProg_inSpace hfSq.1).2 hh1 hh2 hhSq hhB1 hq hq2
    (by dsimp only [s3, s2, s1, MState.setTape]
        rw [ite_eq_right h1Sq, ite_eq_right h1B2, ite_eq_right h1B1]; exact hu1)
    (by dsimp only [s3, s2, s1, MState.setTape]
        rw [ite_eq_right h2Sq, ite_eq_right h2B2, ite_eq_right h2B1]; exact hu2)
    (by dsimp only [s3, MState.setTape]; rw [ite_eq_left rfl]; exact hfSq.2)
    (by dsimp only [s3, s2, s1, MState.setTape]
        rw [ite_eq_right hB1Sq, ite_eq_right hB1B2, ite_eq_left rfl]; exact hfB1.2)
  have hIdemIff : Mat.mul srOmega (Mat.ofBar (Mat.bar M)) (Mat.ofBar (Mat.bar M)) = Mat.ofBar (Mat.bar M) <->
      Mat.IsPathIdempotent M := by
    rw [<- Mat.ofBar_mul]
    constructor
    . intro h
      have hb := congrArg Mat.bar h
      rw [Mat.bar_ofBar, Mat.bar_ofBar] at hb
      exact hb
    . intro h; dsimp only [Mat.IsPathIdempotent, Mat.IsIdempotent] at h; rw [h]
  have hDecEq : decide (Mat.mul srOmega (Mat.ofBar (Mat.bar M)) (Mat.ofBar (Mat.bar M)) = Mat.ofBar (Mat.bar M)) =
      decide (Mat.IsPathIdempotent M) := by
    by_cases hp : Mat.IsPathIdempotent M
    . rw [decide_eq_true hp, decide_eq_true (hIdemIff.mpr hp)]
    . rw [decide_eq_false hp, decide_eq_false (fun hc => hp (hIdemIff.mp hc))]
  rw [hDecEq] at hEq
  refine Exists.intro _ (And.intro
    (EvalMProg.seq hfB1.1 (EvalMProg.seq hfB2.1 (EvalMProg.seq hfSq.1 hEq)))
    (And.intro ?_ (And.intro rfl ?_)))
  . dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
  . intro t htB1 htB2 htSq htR
    dsimp only [MState.write, s3, s2, s1, MState.setTape]
    rw [ite_eq_right htR, ite_eq_right htSq, ite_eq_right htB2, ite_eq_right htB1]

/-- Deterministic `MProg` computing matrix stabilisation `Mat.stab M = (M * diagStab M) * M`
    from `tM` into `tDst` using scratch tapes `tTmp1`, `tTmp2`. -/
def matStabProg {k alpha : Nat} (hA : 5 <= alpha)
    (tQ1 tQ2 tQ3 tM tTmp1 tTmp2 tDst : Fin k) : MProg k alpha :=
  .seq (matDiagStabProg hA tQ1 tQ2 tM tTmp1)
    (.seq (matMulOmegaProg hA tQ1 tQ2 tQ3 tM tTmp1 tTmp2)
          (matMulOmegaProg hA tQ1 tQ2 tQ3 tTmp2 tM tDst))

/-- `matStabProg` is deterministic. -/
theorem matStabProg_isDet {k alpha : Nat} (hA : 5 <= alpha)
    (tQ1 tQ2 tQ3 tM tTmp1 tTmp2 tDst : Fin k) :
    (matStabProg hA tQ1 tQ2 tQ3 tM tTmp1 tTmp2 tDst).isDet = true := by
  dsimp only [matStabProg, MProg.isDet]
  rw [matDiagStabProg_isDet, matMulOmegaProg_isDet, matMulOmegaProg_isDet]; rfl

/-- Big-step specification of `matStabProg`: computes `Mat.stab M` into `tDst` while preserving
    all heads and all tapes outside `{tTmp1, tTmp2, tDst}`. -/
theorem matStabProg_eval {k alpha S q : Nat} (hA : 5 <= alpha)
    {tQ1 tQ2 tQ3 tM tTmp1 tTmp2 tDst : Fin k} {M : Mat Omega q q} {st : MState k alpha}
    (hDist : tapesDistinct [tQ1, tQ2, tQ3, tM, tTmp1, tTmp2, tDst] = true)
    (hsp : st.InSpace S)
    (hh1 : st.heads tQ1 = 0) (hh2 : st.heads tQ2 = 0) (hh3 : st.heads tQ3 = 0)
    (hhM : st.heads tM = 0) (hhT1 : st.heads tTmp1 = 0) (hhT2 : st.heads tTmp2 = 0) (hhD : st.heads tDst = 0)
    (hq : q < S) (hqDiag : q * (q + 1) < S)
    (hu1 : IsUnaryLen (st.tapes tQ1) q) (hu2 : IsUnaryLen (st.tapes tQ2) q) (hu3 : IsUnaryLen (st.tapes tQ3) q)
    (hM : IsOmegaMatTape hA (st.tapes tM) M) :
    exists stEnd : MState k alpha,
      EvalMProg S (matStabProg hA tQ1 tQ2 tQ3 tM tTmp1 tTmp2 tDst) st stEnd /\
      IsOmegaMatTape hA (stEnd.tapes tDst) (Mat.stab M) /\
      stEnd.heads = st.heads /\
      (forall t, Not (t = tTmp1) -> Not (t = tTmp2) -> Not (t = tDst) -> stEnd.tapes t = st.tapes t) := by
  have hq2 : q * q < S := by rw [Nat.mul_succ] at hqDiag; omega
  have hnd0 := (tapesDistinct_iff_noDup _).mp hDist
  have hnd1 := noDup_tail hnd0; have hnd2 := noDup_tail hnd1; have hnd3 := noDup_tail hnd2
  have hnd4 := noDup_tail hnd3; have hnd5 := noDup_tail hnd4
  have h12 : Not (tQ1 = tQ2) := noDup_head_ne hnd0 List.mem_cons_self
  have h13 : Not (tQ1 = tQ3) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h1M : Not (tQ1 = tM) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h1T1 : Not (tQ1 = tTmp1) :=
    noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h1T2 : Not (tQ1 = tTmp2) := noDup_head_ne hnd0
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have h1D : Not (tQ1 = tDst) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have h23 : Not (tQ2 = tQ3) := noDup_head_ne hnd1 List.mem_cons_self
  have h2M : Not (tQ2 = tM) := noDup_head_ne hnd1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h2T1 : Not (tQ2 = tTmp1) :=
    noDup_head_ne hnd1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h2T2 : Not (tQ2 = tTmp2) :=
    noDup_head_ne hnd1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h2D : Not (tQ2 = tDst) := noDup_head_ne hnd1
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have h3M : Not (tQ3 = tM) := noDup_head_ne hnd2 List.mem_cons_self
  have h3T1 : Not (tQ3 = tTmp1) := noDup_head_ne hnd2 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3T2 : Not (tQ3 = tTmp2) :=
    noDup_head_ne hnd2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h3D : Not (tQ3 = tDst) :=
    noDup_head_ne hnd2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hMT1 : Not (tM = tTmp1) := noDup_head_ne hnd3 List.mem_cons_self
  have hMT2 : Not (tM = tTmp2) := noDup_head_ne hnd3 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hMD : Not (tM = tDst) := noDup_head_ne hnd3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hT1T2 : Not (tTmp1 = tTmp2) := noDup_head_ne hnd4 List.mem_cons_self
  have hT2D : Not (tTmp2 = tDst) := noDup_head_ne hnd5 List.mem_cons_self
  cases matDiagStabProg_eval hA h12 h1M h1T1 h2M h2T1 hMT1 hsp hh1 hh2 hhM hhT1 hq hqDiag hu1 hu2 hM with
  | intro f1 hf1 =>
  let s1 := st.setTape tTmp1 f1
  have hDist1 : tapesDistinct [tQ1, tQ2, tQ3, tM, tTmp1, tTmp2] = true := by
    simp only [tapesDistinct, memTape, decide_eq_false h12, decide_eq_false h13, decide_eq_false h1M,
      decide_eq_false h1T1, decide_eq_false h1T2, decide_eq_false h23, decide_eq_false h2M, decide_eq_false h2T1,
      decide_eq_false h2T2, decide_eq_false h3M, decide_eq_false h3T1, decide_eq_false h3T2,
      decide_eq_false hMT1, decide_eq_false hMT2, decide_eq_false hT1T2]; rfl
  cases matMulOmegaProg_eval hA hDist1 (evalMProg_inSpace hf1.1).2 hh1 hh2 hh3 hhM hhT1 hhT2 hq hq2
      (by dsimp only [s1, MState.setTape]; rw [ite_eq_right h1T1]; exact hu1)
      (by dsimp only [s1, MState.setTape]; rw [ite_eq_right h2T1]; exact hu2)
      (by dsimp only [s1, MState.setTape]; rw [ite_eq_right h3T1]; exact hu3)
      (by dsimp only [s1, MState.setTape]; rw [ite_eq_right hMT1]; exact hM)
      (by dsimp only [s1, MState.setTape]; rw [ite_eq_left rfl]; exact hf1.2) with | intro f2 hf2 =>
  let s2 := s1.setTape tTmp2 f2
  have hDist2 : tapesDistinct [tQ1, tQ2, tQ3, tTmp2, tM, tDst] = true := by
    simp only [tapesDistinct, memTape, decide_eq_false h12, decide_eq_false h13, decide_eq_false h1T2,
      decide_eq_false h1M, decide_eq_false h1D, decide_eq_false h23, decide_eq_false h2T2, decide_eq_false h2M,
      decide_eq_false h2D, decide_eq_false h3T2, decide_eq_false h3M, decide_eq_false h3D,
      decide_eq_false (ne_symm_local hMT2), decide_eq_false hT2D, decide_eq_false hMD]; rfl
  cases matMulOmegaProg_eval hA hDist2 (evalMProg_inSpace hf2.1).2 hh1 hh2 hh3 hhT2 hhM hhD hq hq2
      (by dsimp only [s2, s1, MState.setTape]; rw [ite_eq_right h1T2, ite_eq_right h1T1]; exact hu1)
      (by dsimp only [s2, s1, MState.setTape]; rw [ite_eq_right h2T2, ite_eq_right h2T1]; exact hu2)
      (by dsimp only [s2, s1, MState.setTape]; rw [ite_eq_right h3T2, ite_eq_right h3T1]; exact hu3)
      (by dsimp only [s2, MState.setTape]; rw [ite_eq_left rfl]; exact hf2.2)
      (by dsimp only [s2, s1, MState.setTape]; rw [ite_eq_right hMT2, ite_eq_right hMT1]; exact hM) with
  | intro f3 hf3 =>
  refine Exists.intro (s2.setTape tDst f3) (And.intro
    (EvalMProg.seq hf1.1 (EvalMProg.seq hf2.1 hf3.1))
    (And.intro (by dsimp only [MState.setTape]; rw [ite_eq_left rfl]; exact hf3.2) (And.intro rfl ?_)))
  intro t ht1 ht2 htD
  dsimp only [s2, s1, MState.setTape]
  rw [ite_eq_right htD, ite_eq_right ht2, ite_eq_right ht1]

/-- Deterministic `MProg` computing matrix flattening
    `Mat.flat M = (ofBar (bar M) * bracketDiag ((M * M) * M)) * ofBar (bar M)`
    from `tM` into `tDst` using scratch tapes `tTmp1`, `tTmp2`, `tTmp3`. -/
def matFlatProg {k alpha : Nat} (hA : 5 <= alpha)
    (tQ1 tQ2 tQ3 tM tTmp1 tTmp2 tTmp3 tDst : Fin k) : MProg k alpha :=
  .seq (copyMatProg tQ1 tQ2 tM tTmp1)
    (.seq (matMulOmegaProg hA tQ1 tQ2 tQ3 tM tTmp1 tTmp2)
      (.seq (matMulOmegaProg hA tQ1 tQ2 tQ3 tTmp2 tM tTmp1)
        (.seq (matBracketDiagProg hA tQ1 tQ2 tTmp1 tTmp2)
          (.seq (matBarProg hA tQ1 tQ2 tM tTmp3)
            (.seq (matMulOmegaProg hA tQ1 tQ2 tQ3 tTmp3 tTmp2 tTmp1)
                  (matMulOmegaProg hA tQ1 tQ2 tQ3 tTmp1 tTmp3 tDst))))))

/-- `matFlatProg` is deterministic. -/
theorem matFlatProg_isDet {k alpha : Nat} (hA : 5 <= alpha)
    (tQ1 tQ2 tQ3 tM tTmp1 tTmp2 tTmp3 tDst : Fin k) :
    (matFlatProg hA tQ1 tQ2 tQ3 tM tTmp1 tTmp2 tTmp3 tDst).isDet = true := by
  dsimp only [matFlatProg, MProg.isDet]
  rw [copyMatProg_isDet, matMulOmegaProg_isDet, matMulOmegaProg_isDet,
      matBracketDiagProg_isDet, matBarProg_isDet, matMulOmegaProg_isDet, matMulOmegaProg_isDet]; rfl

/-- Big-step specification of `matFlatProg`: computes `Mat.flat M` into `tDst` while preserving
    all heads and all tapes outside `{tTmp1, tTmp2, tTmp3, tDst}`. -/
theorem matFlatProg_eval {k alpha S q : Nat} (hA : 5 <= alpha)
    {tQ1 tQ2 tQ3 tM tTmp1 tTmp2 tTmp3 tDst : Fin k} {M : Mat Omega q q} {st : MState k alpha}
    (hDist : tapesDistinct [tQ1, tQ2, tQ3, tM, tTmp1, tTmp2, tTmp3, tDst] = true)
    (hsp : st.InSpace S)
    (hh1 : st.heads tQ1 = 0) (hh2 : st.heads tQ2 = 0) (hh3 : st.heads tQ3 = 0)
    (hhM : st.heads tM = 0) (hhT1 : st.heads tTmp1 = 0) (hhT2 : st.heads tTmp2 = 0)
    (hhT3 : st.heads tTmp3 = 0) (hhD : st.heads tDst = 0)
    (hq : q < S) (hqDiag : q * (q + 1) < S)
    (hu1 : IsUnaryLen (st.tapes tQ1) q) (hu2 : IsUnaryLen (st.tapes tQ2) q) (hu3 : IsUnaryLen (st.tapes tQ3) q)
    (hM : IsOmegaMatTape hA (st.tapes tM) M) :
    exists stEnd : MState k alpha,
      EvalMProg S (matFlatProg hA tQ1 tQ2 tQ3 tM tTmp1 tTmp2 tTmp3 tDst) st stEnd /\
      IsOmegaMatTape hA (stEnd.tapes tDst) (Mat.flat M) /\
      stEnd.heads = st.heads /\
      (forall t, Not (t = tTmp1) -> Not (t = tTmp2) -> Not (t = tTmp3) -> Not (t = tDst) ->
        stEnd.tapes t = st.tapes t) := by
  have hq2 : q * q < S := by rw [Nat.mul_succ] at hqDiag; omega
  have hnd0 := (tapesDistinct_iff_noDup _).mp hDist
  have hnd1 := noDup_tail hnd0; have hnd2 := noDup_tail hnd1; have hnd3 := noDup_tail hnd2
  have hnd4 := noDup_tail hnd3; have hnd5 := noDup_tail hnd4; have hnd6 := noDup_tail hnd5
  have h12 : Not (tQ1 = tQ2) := noDup_head_ne hnd0 List.mem_cons_self
  have h13 : Not (tQ1 = tQ3) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h1M : Not (tQ1 = tM) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h1T1 : Not (tQ1 = tTmp1) :=
    noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h1T2 : Not (tQ1 = tTmp2) := noDup_head_ne hnd0
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have h1T3 : Not (tQ1 = tTmp3) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have h1D : Not (tQ1 = tDst) := noDup_head_ne hnd0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have h23 : Not (tQ2 = tQ3) := noDup_head_ne hnd1 List.mem_cons_self
  have h2M : Not (tQ2 = tM) := noDup_head_ne hnd1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h2T1 : Not (tQ2 = tTmp1) :=
    noDup_head_ne hnd1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h2T2 : Not (tQ2 = tTmp2) :=
    noDup_head_ne hnd1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h2T3 : Not (tQ2 = tTmp3) := noDup_head_ne hnd1
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have h2D : Not (tQ2 = tDst) := noDup_head_ne hnd1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have h3M : Not (tQ3 = tM) := noDup_head_ne hnd2 List.mem_cons_self
  have h3T1 : Not (tQ3 = tTmp1) := noDup_head_ne hnd2 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3T2 : Not (tQ3 = tTmp2) :=
    noDup_head_ne hnd2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h3T3 : Not (tQ3 = tTmp3) :=
    noDup_head_ne hnd2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h3D : Not (tQ3 = tDst) := noDup_head_ne hnd2
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hMT1 : Not (tM = tTmp1) := noDup_head_ne hnd3 List.mem_cons_self
  have hMT2 : Not (tM = tTmp2) := noDup_head_ne hnd3 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hMT3 : Not (tM = tTmp3) :=
    noDup_head_ne hnd3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hT1T2 : Not (tTmp1 = tTmp2) := noDup_head_ne hnd4 List.mem_cons_self
  have hT1T3 : Not (tTmp1 = tTmp3) := noDup_head_ne hnd4 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hT1D : Not (tTmp1 = tDst) :=
    noDup_head_ne hnd4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hT2T3 : Not (tTmp2 = tTmp3) := noDup_head_ne hnd5 List.mem_cons_self
  have hT3D : Not (tTmp3 = tDst) := noDup_head_ne hnd6 List.mem_cons_self
  -- Step 1: tTmp1 := M
  cases copyMatProg_eval_mat hA h12 h1M h1T1 h2M h2T1 hMT1 hsp hh1 hh2 hhM hhT1 hq hq2 hu1 hu2 hM with
  | intro f1 hf1 =>
  let s1 := st.setTape tTmp1 f1
  -- Step 2: tTmp2 := M * M
  have hDist2 : tapesDistinct [tQ1, tQ2, tQ3, tM, tTmp1, tTmp2] = true := by
    simp only [tapesDistinct, memTape, decide_eq_false h12, decide_eq_false h13, decide_eq_false h1M,
      decide_eq_false h1T1, decide_eq_false h1T2, decide_eq_false h23, decide_eq_false h2M, decide_eq_false h2T1,
      decide_eq_false h2T2, decide_eq_false h3M, decide_eq_false h3T1, decide_eq_false h3T2,
      decide_eq_false hMT1, decide_eq_false hMT2, decide_eq_false hT1T2]; rfl
  cases matMulOmegaProg_eval hA hDist2 (evalMProg_inSpace hf1.1).2 hh1 hh2 hh3 hhM hhT1 hhT2 hq hq2
      (by dsimp only [s1, MState.setTape]; rw [ite_eq_right h1T1]; exact hu1)
      (by dsimp only [s1, MState.setTape]; rw [ite_eq_right h2T1]; exact hu2)
      (by dsimp only [s1, MState.setTape]; rw [ite_eq_right h3T1]; exact hu3)
      (by dsimp only [s1, MState.setTape]; rw [ite_eq_right hMT1]; exact hM)
      (by dsimp only [s1, MState.setTape]; rw [ite_eq_left rfl]; exact hf1.2) with | intro f2 hf2 =>
  let s2 := s1.setTape tTmp2 f2
  -- Step 3: tTmp1 := (M * M) * M
  have hDist3 : tapesDistinct [tQ1, tQ2, tQ3, tTmp2, tM, tTmp1] = true := by
    simp only [tapesDistinct, memTape, decide_eq_false h12, decide_eq_false h13, decide_eq_false h1T2,
      decide_eq_false h1M, decide_eq_false h1T1, decide_eq_false h23, decide_eq_false h2T2, decide_eq_false h2M,
      decide_eq_false h2T1, decide_eq_false h3T2, decide_eq_false h3M, decide_eq_false h3T1,
      decide_eq_false (ne_symm_local hMT2), decide_eq_false (ne_symm_local hT1T2), decide_eq_false hMT1]; rfl
  cases matMulOmegaProg_eval hA hDist3 (evalMProg_inSpace hf2.1).2 hh1 hh2 hh3 hhT2 hhM hhT1 hq hq2
      (by dsimp only [s2, s1, MState.setTape]; rw [ite_eq_right h1T2, ite_eq_right h1T1]; exact hu1)
      (by dsimp only [s2, s1, MState.setTape]; rw [ite_eq_right h2T2, ite_eq_right h2T1]; exact hu2)
      (by dsimp only [s2, s1, MState.setTape]; rw [ite_eq_right h3T2, ite_eq_right h3T1]; exact hu3)
      (by dsimp only [s2, MState.setTape]; rw [ite_eq_left rfl]; exact hf2.2)
      (by dsimp only [s2, s1, MState.setTape]; rw [ite_eq_right hMT2, ite_eq_right hMT1]; exact hM) with
  | intro f3 hf3 =>
  let s3 := s2.setTape tTmp1 f3
  -- Step 4: tTmp2 := bracketDiag ((M * M) * M)
  cases matBracketDiagProg_eval hA h12 h1T1 h1T2 h2T1 h2T2 hT1T2 (evalMProg_inSpace hf3.1).2
      hh1 hh2 hhT1 hhT2 hq hqDiag
      (by dsimp only [s3, s2, s1, MState.setTape]
          rw [ite_eq_right h1T1, ite_eq_right h1T2, ite_eq_right h1T1]; exact hu1)
      (by dsimp only [s3, s2, s1, MState.setTape]
          rw [ite_eq_right h2T1, ite_eq_right h2T2, ite_eq_right h2T1]; exact hu2)
      (by dsimp only [s3, MState.setTape]; rw [ite_eq_left rfl]; exact hf3.2) with | intro f4 hf4 =>
  let s4 := s3.setTape tTmp2 f4
  -- Step 5: tTmp3 := ofBar (bar M)
  cases matBarProg_eval hA h12 h1M h1T3 h2M h2T3 hMT3 (evalMProg_inSpace hf4.1).2
      hh1 hh2 hhM hhT3 hq hq2
      (by dsimp only [s4, s3, s2, s1, MState.setTape]
          rw [ite_eq_right h1T2, ite_eq_right h1T1, ite_eq_right h1T2, ite_eq_right h1T1]; exact hu1)
      (by dsimp only [s4, s3, s2, s1, MState.setTape]
          rw [ite_eq_right h2T2, ite_eq_right h2T1, ite_eq_right h2T2, ite_eq_right h2T1]; exact hu2)
      (by dsimp only [s4, s3, s2, s1, MState.setTape]
          rw [ite_eq_right hMT2, ite_eq_right hMT1, ite_eq_right hMT2, ite_eq_right hMT1]; exact hM) with
  | intro f5 hf5 =>
  let s5 := s4.setTape tTmp3 f5
  -- Step 6: tTmp1 := ofBar (bar M) * bracketDiag ((M * M) * M)
  have hDist6 : tapesDistinct [tQ1, tQ2, tQ3, tTmp3, tTmp2, tTmp1] = true := by
    simp only [tapesDistinct, memTape, decide_eq_false h12, decide_eq_false h13, decide_eq_false h1T3,
      decide_eq_false h1T2, decide_eq_false h1T1, decide_eq_false h23, decide_eq_false h2T3, decide_eq_false h2T2,
      decide_eq_false h2T1, decide_eq_false h3T3, decide_eq_false h3T2, decide_eq_false h3T1,
      decide_eq_false (ne_symm_local hT2T3), decide_eq_false (ne_symm_local hT1T3),
      decide_eq_false (ne_symm_local hT1T2)]; rfl
  cases matMulOmegaProg_eval hA hDist6 (evalMProg_inSpace hf5.1).2 hh1 hh2 hh3 hhT3 hhT2 hhT1 hq hq2
      (by dsimp only [s5, s4, s3, s2, s1, MState.setTape]
          rw [ite_eq_right h1T3, ite_eq_right h1T2, ite_eq_right h1T1, ite_eq_right h1T2, ite_eq_right h1T1]; exact hu1)
      (by dsimp only [s5, s4, s3, s2, s1, MState.setTape]
          rw [ite_eq_right h2T3, ite_eq_right h2T2, ite_eq_right h2T1, ite_eq_right h2T2, ite_eq_right h2T1]; exact hu2)
      (by dsimp only [s5, s4, s3, s2, s1, MState.setTape]
          rw [ite_eq_right h3T3, ite_eq_right h3T2, ite_eq_right h3T1, ite_eq_right h3T2, ite_eq_right h3T1]; exact hu3)
      (by dsimp only [s5, MState.setTape]; rw [ite_eq_left rfl]; exact hf5.2)
      (by dsimp only [s5, s4, MState.setTape]; rw [ite_eq_right hT2T3, ite_eq_left rfl]; exact hf4.2) with
  | intro f6 hf6 =>
  let s6 := s5.setTape tTmp1 f6
  -- Step 7: tDst := (ofBar (bar M) * bracketDiag ((M * M) * M)) * ofBar (bar M)
  have hDist7 : tapesDistinct [tQ1, tQ2, tQ3, tTmp1, tTmp3, tDst] = true := by
    simp only [tapesDistinct, memTape, decide_eq_false h12, decide_eq_false h13, decide_eq_false h1T1,
      decide_eq_false h1T3, decide_eq_false h1D, decide_eq_false h23, decide_eq_false h2T1, decide_eq_false h2T3,
      decide_eq_false h2D, decide_eq_false h3T1, decide_eq_false h3T3, decide_eq_false h3D,
      decide_eq_false hT1T3, decide_eq_false hT1D, decide_eq_false hT3D]; rfl
  cases matMulOmegaProg_eval hA hDist7 (evalMProg_inSpace hf6.1).2 hh1 hh2 hh3 hhT1 hhT3 hhD hq hq2
      (by dsimp only [s6, s5, s4, s3, s2, s1, MState.setTape]
          rw [ite_eq_right h1T1, ite_eq_right h1T3, ite_eq_right h1T2, ite_eq_right h1T1,
              ite_eq_right h1T2, ite_eq_right h1T1]; exact hu1)
      (by dsimp only [s6, s5, s4, s3, s2, s1, MState.setTape]
          rw [ite_eq_right h2T1, ite_eq_right h2T3, ite_eq_right h2T2, ite_eq_right h2T1,
              ite_eq_right h2T2, ite_eq_right h2T1]; exact hu2)
      (by dsimp only [s6, s5, s4, s3, s2, s1, MState.setTape]
          rw [ite_eq_right h3T1, ite_eq_right h3T3, ite_eq_right h3T2, ite_eq_right h3T1,
              ite_eq_right h3T2, ite_eq_right h3T1]; exact hu3)
      (by dsimp only [s6, MState.setTape]; rw [ite_eq_left rfl]; exact hf6.2)
      (by dsimp only [s6, s5, MState.setTape]
          rw [ite_eq_right (ne_symm_local hT1T3), ite_eq_left rfl]; exact hf5.2) with
  | intro f7 hf7 =>
  refine Exists.intro (s6.setTape tDst f7) (And.intro
    (EvalMProg.seq hf1.1 (EvalMProg.seq hf2.1 (EvalMProg.seq hf3.1
      (EvalMProg.seq hf4.1 (EvalMProg.seq hf5.1 (EvalMProg.seq hf6.1 hf7.1))))))
    (And.intro (by dsimp only [MState.setTape]; rw [ite_eq_left rfl]; exact hf7.2) (And.intro rfl ?_)))
  intro t ht1 ht2 ht3 htD
  dsimp only [s6, s5, s4, s3, s2, s1, MState.setTape]
  rw [ite_eq_right htD, ite_eq_right ht1, ite_eq_right ht3, ite_eq_right ht2,
      ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht1]

end PNP.DaviaudPT25
