/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EngelfrietH07TreeAndLogicCore

/-!
# Computation Closure, Stack Stratification, and Guarded Normalization (Engelfriet-Hoogeboom 2007, Section 5)

This module establishes the computation-closure and automaton-normalization core for Section 5 of:
- Joost Engelfriet and Hendrik Jan Hoogeboom, *"Automata with Nested Pebbles Capture First-Order
  Logic with Transitive Closure"*, *Logical Methods in Computer Science* (LMCS), Vol. 3(2:3),
  pp. 1-27 (2007), `doi:10.2168/LMCS-3(2:3)2007`.

## Main Components

1. **Computation Closure `Phi#` via McNaughton-Yamada (Lemma 5.1, pp. 11-12):**
   - `MatrixPhi`, `MatrixPathBounded`, `MatrixPath`, `IsDetMatrix`, `IsFinalState`,
     `IsSemiDetMatrix`, and `compClosure`.
   - Unified bounded-path determinism theorem yielding both `lemma5_1_part1_semiDet`
     (semi-determinism of `Phi#`) and functionality of intermediate predicates `Phi^(l)_{r, l}`
     for `lemma5_1_part3_foDTC` / `lemma5_1_part3_foPosDTC`.
   - Positive negation-free McNaughton-Yamada step `myStepMatrix` preserving `IsPosTC true`,
     `IsNNFPosTC`, and `IsLocal` (`lemma5_1_part2_foTC`).
2. **Stack Stratification, Guarded Root-Accept Normalization, and Negative Control (pp. 6, 13):**
   - `PreStratifiedNPWA` and `StratifiedNPWA` capturing canonical stack-depth stratification and
     assumptions (1)-(3) (halting accepting states with no outgoing instructions, non-accepting
     initial state, and a dummy test step separating every `drop` from any subsequent `retrieve`).
   - Exact stack-stratification bisimulation `stratifyNPWA` preserving `IsDet` and `Accepts`,
     together with exact root-halting characterization `isHalting_at_root_iff`.
   - Guarded root-accept normalizer (`normalizeNDet`) enforcing assumption (1) via a fresh halting
     `q_acc_final` state without unsound deletion, plus an explicit negative control
     (`naiveDeleteAccOutgoing_unsound`) on `c(a, a)` proving naive deletion flips acceptance.
-/

set_option autoImplicit false

open PNP.EngelfrietH07TreeAndLogicCore

namespace PNP.EngelfrietH07StratificationCore


/-! ## Section 1: Computation Closure `Phi#` via McNaughton-Yamada (Lemma 5.1) -/

/-- `renameVars` preserves `IsLocal`. -/
theorem isLocal_renameVars {A : RankedAlphabet} {k : Nat} :
    forall {n m : Nat} (f : Fin n -> Fin m) (phi : Formula A k n),
      IsLocal phi -> IsLocal (renameVars f phi)
  | _, _, _, .ff, _ | _, _, _, .tt, _ | _, _, _, .lab _ _, _
  | _, _, _, .edg _ _ _, _ | _, _, _, .eq _ _, _ => trivial
  | _, _, _, .anc _ _, h => False.elim h
  | _, _, f, .neg phi, h => isLocal_renameVars f phi h
  | _, _, f, .conj phi psi, h =>
    And.intro (isLocal_renameVars f phi h.1) (isLocal_renameVars f psi h.2)
  | _, _, f, .disj phi psi, h =>
    And.intro (isLocal_renameVars f phi h.1) (isLocal_renameVars f psi h.2)
  | _, _, f, .ex phi, h | _, _, f, .all phi, h => isLocal_renameVars (liftVar1 f) phi h
  | _, _, f, .tc phi _ _, h => isLocal_renameVars (liftVar2k k f) phi h

/-- Extend an environment `env : Fin c -> alpha` with an `r`-tuple `w : Fin r -> alpha`. -/
def appendTuple {alpha : Type} {c r : Nat} (env : Fin c -> alpha) (w : Fin r -> alpha) :
    Fin (c + r) -> alpha :=
  fun i => if h : i.val < c then env (Fin.mk i.val h) else w (Fin.mk (i.val - c) (by omega))

/-- `snocEnv` on `appendTuple` matches `appendTuple` with `snocEnv` on the suffix tuple. -/
theorem snocEnv_appendTuple {alpha : Type} {c r : Nat}
    (env : Fin c -> alpha) (w : Fin r -> alpha) (a : alpha) :
    snocEnv (appendTuple env w) a = appendTuple env (snocEnv w a) := by
  funext i
  unfold snocEnv appendTuple
  by_cases h1 : i.val < c
  . have h2 : i.val < c + r := by omega
    simp only [h1, h2, dite_true]
  . by_cases h2 : i.val < c + r
    . have h3 : i.val - c < r := by omega
      simp only [h1, h2, h3, dite_false, dite_true]
    . have h3 : Not (i.val - c < r) := by omega
      simp only [h1, h2, h3, dite_false]

/-- Existentially quantify `r` trailing variables `c .. c + r - 1`. -/
def exMany {A : RankedAlphabet} {k : Nat} :
    forall {c : Nat} (r : Nat), Formula A k (c + r) -> Formula A k c
  | _, 0, phi => phi
  | _, r + 1, phi => exMany r (.ex phi)

/-- Exact semantics of `exMany`. -/
theorem evalFormula_exMany {A : RankedAlphabet} (t : RankedTree A) {k : Nat} :
    forall {c : Nat} (r : Nat) (phi : Formula A k (c + r)) (env : Fin c -> Node t),
      evalFormula t (exMany r phi) env <->
        Exists fun w : Fin r -> Node t => evalFormula t phi (appendTuple env w)
  | c, 0, phi, env => by
    have happ : appendTuple env (Fin.elim0 : Fin 0 -> Node t) = env := by
      funext i; unfold appendTuple; simp
    constructor
    . intro h; exact Exists.intro Fin.elim0 (by rw [happ]; exact h)
    . intro h; cases h with | intro w hw =>
        have hweq : w = Fin.elim0 := funext fun i => Fin.elim0 i
        rw [hweq, happ] at hw; exact hw
  | c, r + 1, phi, env => by
    unfold exMany
    rw [evalFormula_exMany t r (.ex phi) env]
    simp only [evalFormula]
    constructor
    . intro h
      cases h with
      | intro w' hw' =>
        cases hw' with
        | intro a ha =>
          rw [snocEnv_appendTuple] at ha
          exact Exists.intro (snocEnv w' a) ha
    . intro h
      cases h with
      | intro w hw =>
        let w' : Fin r -> Node t := fun i => w (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))
        let a : Node t := w (Fin.mk r (Nat.lt_succ_self r))
        have hsnoc : snocEnv w' a = w := by
          funext i; unfold snocEnv w' a
          by_cases hi : i.val < r
          . simp only [hi, dite_true]
          . simp only [hi, dite_false]; congr 1; apply Fin.ext; dsimp only; omega
        refine Exists.intro w' (Exists.intro a ?_)
        rw [snocEnv_appendTuple, hsnoc]; exact hw

/-- `exMany` preserves `IsDTC`, `IsPosTC`, `IsNNFPosTC`, and `IsLocal`. -/
theorem exMany_preserves {A : RankedAlphabet} {k : Nat} :
    forall {c : Nat} (r : Nat) (phi : Formula A k (c + r)),
      (IsDTC phi -> IsDTC (exMany r phi)) /\
      (forall pol, IsPosTC pol phi -> IsPosTC pol (exMany r phi)) /\
      (IsNNFPosTC phi -> IsNNFPosTC (exMany r phi)) /\
      (IsLocal phi -> IsLocal (exMany r phi))
  | _, 0, _ =>
    And.intro (fun h => h) (And.intro (fun _ h => h) (And.intro (fun h => h) (fun h => h)))
  | _, r + 1, phi => exMany_preserves r (.ex phi)

/-- Existentially quantify a pair of `k`-tuples (`2 * k` trailing variables). -/
def ex2k {A : RankedAlphabet} {k c : Nat} (phi : Formula A k (c + 2 * k)) : Formula A k c :=
  exMany (2 * k) phi

/-- Exact semantics of `ex2k` using `append2k`. -/
theorem evalFormula_ex2k {A : RankedAlphabet} (t : RankedTree A) {k c : Nat}
    (phi : Formula A k (c + 2 * k)) (env : Fin c -> Node t) :
    evalFormula t (ex2k phi) env <->
      Exists fun a : Fin k -> Node t => Exists fun b : Fin k -> Node t =>
        evalFormula t phi (append2k env a b) := by
  unfold ex2k
  rw [evalFormula_exMany]
  constructor
  . intro h
    cases h with
    | intro w hw =>
      let a : Fin k -> Node t := fun i => w (Fin.mk i.val (by have := i.isLt; omega))
      let b : Fin k -> Node t := fun i => w (Fin.mk (k + i.val) (by have := i.isLt; omega))
      have heq : appendTuple env w = append2k env a b := by
        funext i; unfold appendTuple append2k a b
        by_cases h1 : i.val < c
        . simp only [h1, dite_true]
        . by_cases h2 : i.val < c + k
          . have h2' : i.val - c < k := by omega
            simp only [h1, h2, dite_false, dite_true]
          . simp only [h1, h2, dite_false]
            congr 1; apply Fin.ext; dsimp only; omega
      rw [heq] at hw
      exact Exists.intro a (Exists.intro b hw)
  . intro h
    cases h with
    | intro a ha =>
      cases ha with
      | intro b hab =>
        let w : Fin (2 * k) -> Node t := fun i =>
          if h1 : i.val < k then a (Fin.mk i.val h1) else b (Fin.mk (i.val - k) (by omega))
        have heq : appendTuple env w = append2k env a b := by
          funext i; unfold appendTuple append2k w
          by_cases h1 : i.val < c
          . simp only [h1, dite_true]
          . by_cases h2 : i.val < c + k
            . have h2' : i.val - c < k := by omega
              simp only [h1, h2, h2', dite_false, dite_true]
            . have h2' : Not (i.val - c < k) := by omega
              simp only [h1, h2, h2', dite_false]
              congr 1; apply Fin.ext; dsimp only; omega
        exact Exists.intro w (by rw [heq]; exact hab)

/-- `ex2k` preserves `IsDTC`, `IsPosTC`, `IsNNFPosTC`, and `IsLocal`. -/
theorem ex2k_preserves {A : RankedAlphabet} {k c : Nat} (phi : Formula A k (c + 2 * k)) :
    (IsDTC phi -> IsDTC (ex2k phi)) /\
    (forall pol, IsPosTC pol phi -> IsPosTC pol (ex2k phi)) /\
    (IsNNFPosTC phi -> IsNNFPosTC (ex2k phi)) /\
    (IsLocal phi -> IsLocal (ex2k phi)) :=
  exMany_preserves (2 * k) phi

/-- An `m x m` matrix of `2k`-ary transition formulas over `n` ambient free variables
(Section 5, p. 11). -/
abbrev MatrixPhi (A : RankedAlphabet) (k n m : Nat) : Type :=
  Fin m -> Fin m -> Formula A k (n + 2 * k)

/-- Nonempty `Phi`-paths (`length >= 1`) whose intermediate states all have index `< bound`. -/
inductive MatrixPathBounded {A : RankedAlphabet} {k n m : Nat}
    (Phi : MatrixPhi A k n m) (t : RankedTree A) (env : Fin n -> Node t)
    (bound : Nat) : Fin m -> (Fin k -> Node t) -> Fin m -> (Fin k -> Node t) -> Prop where
  -- Single-step path `Phi p q (u, v)`.
  | single {p q : Fin m} {u v : Fin k -> Node t}
      (h : evalFormula t (Phi p q) (append2k env u v)) :
      MatrixPathBounded Phi t env bound p u q v
  -- Multi-step path via an intermediate state `r` with `r.val < bound`.
  | step {p r q : Fin m} {u w v : Fin k -> Node t}
      (hr : r.val < bound)
      (h1 : evalFormula t (Phi p r) (append2k env u w))
      (h2 : MatrixPathBounded Phi t env bound r w q v) :
      MatrixPathBounded Phi t env bound p u q v

/-- Arbitrary nonempty `Phi`-paths (computation closure relation `Phi#`, p. 11-12). -/
def MatrixPath {A : RankedAlphabet} {k n m : Nat}
    (Phi : MatrixPhi A k n m) (t : RankedTree A) (env : Fin n -> Node t)
    (p : Fin m) (u : Fin k -> Node t) (q : Fin m) (v : Fin k -> Node t) : Prop :=
  MatrixPathBounded Phi t env m p u q v

/-- A matrix `Phi` is deterministic if its transition predicates are functional and exclusive
across target states (Section 5, p. 12). -/
def IsDetMatrix {A : RankedAlphabet} {k n m : Nat} (Phi : MatrixPhi A k n m) : Prop :=
  forall (t : RankedTree A) (env : Fin n -> Node t) (p q1 q2 : Fin m)
    (u v1 v2 : Fin k -> Node t),
    evalFormula t (Phi p q1) (append2k env u v1) ->
    evalFormula t (Phi p q2) (append2k env u v2) ->
    q1 = q2 /\ v1 = v2

/-- A state `q` is final in `Phi` if `Phi q r` is unsatisfiable for all `r` (Section 5, p. 12). -/
def IsFinalState {A : RankedAlphabet} {k n m : Nat} (Phi : MatrixPhi A k n m) (q : Fin m) : Prop :=
  forall (t : RankedTree A) (env : Fin n -> Node t) (r : Fin m) (u v : Fin k -> Node t),
    Not (evalFormula t (Phi q r) (append2k env u v))

/-- A matrix `Phi` is semi-deterministic if determinism holds for final target states `q1, q2`
(Section 5, p. 12). -/
def IsSemiDetMatrix {A : RankedAlphabet} {k n m : Nat} (Phi : MatrixPhi A k n m) : Prop :=
  forall (t : RankedTree A) (env : Fin n -> Node t) (p q1 q2 : Fin m)
    (u v1 v2 : Fin k -> Node t),
    IsFinalState Phi q1 -> IsFinalState Phi q2 ->
    evalFormula t (Phi p q1) (append2k env u v1) ->
    evalFormula t (Phi p q2) (append2k env u v2) ->
    q1 = q2 /\ v1 = v2

/-- At `bound = 0`, `MatrixPathBounded` coincides with single-step satisfaction `Phi p q`. -/
theorem matrixPathBounded_zero_iff {A : RankedAlphabet} {k n m : Nat}
    (Phi : MatrixPhi A k n m) (t : RankedTree A) (env : Fin n -> Node t)
    (p : Fin m) (u : Fin k -> Node t) (q : Fin m) (v : Fin k -> Node t) :
    MatrixPathBounded Phi t env 0 p u q v <-> evalFormula t (Phi p q) (append2k env u v) := by
  constructor
  . intro h
    cases h with
    | single hs => exact hs
    | step hr _ _ => exact absurd hr (Nat.not_lt_zero _)
  . exact MatrixPathBounded.single

/-- Monotonicity of `MatrixPathBounded` in the intermediate-state bound. -/
theorem matrixPathBounded_mono {A : RankedAlphabet} {k n m : Nat}
    {Phi : MatrixPhi A k n m} {t : RankedTree A} {env : Fin n -> Node t}
    {b1 b2 : Nat} (hle : b1 <= b2)
    {p : Fin m} {u : Fin k -> Node t} {q : Fin m} {v : Fin k -> Node t}
    (h : MatrixPathBounded Phi t env b1 p u q v) :
    MatrixPathBounded Phi t env b2 p u q v := by
  induction h with
  | single hs => exact MatrixPathBounded.single hs
  | step hr h1 _ ih => exact MatrixPathBounded.step (Nat.lt_of_lt_of_le hr hle) h1 ih

/-- Concatenation of two bounded paths through an intermediate state `r` with `r.val < bound`. -/
theorem matrixPathBounded_trans {A : RankedAlphabet} {k n m : Nat}
    {Phi : MatrixPhi A k n m} {t : RankedTree A} {env : Fin n -> Node t} {bound : Nat}
    {p r q : Fin m} {u w v : Fin k -> Node t}
    (h1 : MatrixPathBounded Phi t env bound p u r w) (hr : r.val < bound)
    (h2 : MatrixPathBounded Phi t env bound r w q v) :
    MatrixPathBounded Phi t env bound p u q v := by
  induction h1 with
  | single hs => exact MatrixPathBounded.step hr hs h2
  | step hr' hs _ ih => exact MatrixPathBounded.step hr' hs (ih hr h2)

/-- Exact McNaughton-Yamada decomposition of `MatrixPathBounded` at `bound = l + 1`
(Lemma 5.1(2), p. 12). -/
theorem matrixPathBounded_succ_iff {A : RankedAlphabet} {k n m : Nat}
    (Phi : MatrixPhi A k n m) (t : RankedTree A) (env : Fin n -> Node t)
    {l : Nat} (hl : l < m)
    (p : Fin m) (u : Fin k -> Node t) (q : Fin m) (v : Fin k -> Node t) :
    MatrixPathBounded Phi t env (l + 1) p u q v <->
      MatrixPathBounded Phi t env l p u q v \/
      Exists fun x' : Fin k -> Node t => Exists fun y' : Fin k -> Node t =>
        MatrixPathBounded Phi t env l p u (Fin.mk l hl) x' /\
        RTC (fun a b => MatrixPathBounded Phi t env l (Fin.mk l hl) a (Fin.mk l hl) b) x' y' /\
        MatrixPathBounded Phi t env l (Fin.mk l hl) y' q v := by
  let s : Fin m := Fin.mk l hl
  constructor
  . intro h
    induction h with
    | single hs => exact Or.inl (MatrixPathBounded.single hs)
    | @step p1 r1 q1 u1 w1 v1 hr1 hs1 _ ih =>
      by_cases hlt : r1.val < l
      . cases ih with
        | inl hrest => exact Or.inl (MatrixPathBounded.step hlt hs1 hrest)
        | inr hex =>
          cases hex with | intro x' hx' => cases hx' with | intro y' hy' =>
            exact Or.inr (Exists.intro x' (Exists.intro y'
              (And.intro (MatrixPathBounded.step hlt hs1 hy'.1) (And.intro hy'.2.1 hy'.2.2))))
      . have hrs : r1 = s := Fin.ext (by dsimp only [s]; omega)
        subst hrs
        cases ih with
        | inl hrest =>
          exact Or.inr (Exists.intro w1 (Exists.intro w1
            (And.intro (MatrixPathBounded.single hs1) (And.intro (RTC.refl w1) hrest))))
        | inr hex =>
          cases hex with | intro x' hx' => cases hx' with | intro y' hy' =>
            exact Or.inr (Exists.intro w1 (Exists.intro y'
              (And.intro (MatrixPathBounded.single hs1)
                (And.intro (RTC.step hy'.1 hy'.2.1) hy'.2.2))))
  . intro h
    cases h with
    | inl h0 => exact matrixPathBounded_mono (Nat.le_succ l) h0
    | inr hex =>
      cases hex with | intro x' hx' => cases hx' with | intro y' hy' =>
        have hpre : MatrixPathBounded Phi t env (l + 1) p u s x' :=
          matrixPathBounded_mono (Nat.le_succ l) hy'.1
        have hpost : MatrixPathBounded Phi t env (l + 1) s y' q v :=
          matrixPathBounded_mono (Nat.le_succ l) hy'.2.2
        have hrtc := hy'.2.1
        suffices forall a b, RTC (fun c d => MatrixPathBounded Phi t env l s c s d) a b ->
            MatrixPathBounded Phi t env (l + 1) p u s a ->
            MatrixPathBounded Phi t env (l + 1) p u s b by
          exact matrixPathBounded_trans (this x' y' hrtc hpre) (Nat.lt_succ_self l) hpost
        intro a b hr
        induction hr with
        | refl _ => intro hp; exact hp
        | step hss _ ih =>
          intro hp
          exact ih (matrixPathBounded_trans hp (Nat.lt_succ_self l)
            (matrixPathBounded_mono (Nat.le_succ l) hss))

/-- Any path starting at a final state of `Phi` is impossible. -/
theorem not_matrixPathBounded_of_final {A : RankedAlphabet} {k n m : Nat}
    {Phi : MatrixPhi A k n m} {t : RankedTree A} {env : Fin n -> Node t} {bound : Nat}
    {p q : Fin m} {u v : Fin k -> Node t}
    (hfin : IsFinalState Phi p) (hp : MatrixPathBounded Phi t env bound p u q v) : False := by
  cases hp with
  | single hs => exact hfin t env q u v hs
  | step _ hs _ => exact hfin t env _ u _ hs

/-- Unified determinism lemma for bounded paths terminating at states that either lie at or above
`bound` or are final in `Phi` (proves both Lemma 5.1(1) and Lemma 5.1(3), p. 12). -/
theorem matrixPathBounded_det_terminal {A : RankedAlphabet} {k n m : Nat}
    {Phi : MatrixPhi A k n m} (hdet : IsDetMatrix Phi)
    (t : RankedTree A) (env : Fin n -> Node t) (bound : Nat)
    {p q1 q2 : Fin m} {u v1 v2 : Fin k -> Node t}
    (ht1 : Not (q1.val < bound) \/ IsFinalState Phi q1)
    (ht2 : Not (q2.val < bound) \/ IsFinalState Phi q2)
    (h1 : MatrixPathBounded Phi t env bound p u q1 v1)
    (h2 : MatrixPathBounded Phi t env bound p u q2 v2) :
    q1 = q2 /\ v1 = v2 := by
  induction h1 with
  | @single p0 q0 u0 v0 hs1 =>
    cases h2 with
    | single hs2 => exact hdet t env p0 q0 q2 u0 v0 v2 hs1 hs2
    | step hr2 hs2 hrest2 =>
      have heq := hdet t env p0 q0 _ u0 v0 _ hs1 hs2
      have hq : q0 = _ := heq.1
      subst hq
      cases ht1 with
      | inl hge => exact absurd hr2 hge
      | inr hfin => exact False.elim (not_matrixPathBounded_of_final hfin hrest2)
  | @step p0 r1 q0 u0 w1 v0 hr1 hs1 hrest1 ih =>
    cases h2 with
    | single hs2 =>
      have heq := hdet t env p0 r1 q2 u0 w1 v2 hs1 hs2
      have hq : r1 = q2 := heq.1
      subst hq
      cases ht2 with
      | inl hge => exact absurd hr1 hge
      | inr hfin => exact False.elim (not_matrixPathBounded_of_final hfin hrest1)
    | step hr2 hs2 hrest2 =>
      have heq := hdet t env p0 r1 _ u0 w1 _ hs1 hs2
      cases heq with
      | intro hrEq hwEq =>
        subst hrEq; subst hwEq
        exact ih ht1 hrest2

/-- Lemma 5.1(1) at the semantic path level: determinism of `Phi` implies semi-determinism of
`MatrixPath Phi`. -/
theorem lemma5_1_part1_path_semiDet {A : RankedAlphabet} {k n m : Nat}
    {Phi : MatrixPhi A k n m} (hdet : IsDetMatrix Phi)
    (t : RankedTree A) (env : Fin n -> Node t)
    {p q1 q2 : Fin m} {u v1 v2 : Fin k -> Node t}
    (hf1 : IsFinalState Phi q1) (hf2 : IsFinalState Phi q2)
    (h1 : MatrixPath Phi t env p u q1 v1) (h2 : MatrixPath Phi t env p u q2 v2) :
    q1 = q2 /\ v1 = v2 :=
  matrixPathBounded_det_terminal hdet t env m (Or.inr hf1) (Or.inr hf2) h1 h2

/-- Variable map embedding `(env, x, x')` from `(env, x, y, x', y')` for `Phi^(l)_{p, s}(x, x')`. -/
def mapEnvXX' (n k : Nat) : Fin (n + 2 * k) -> Fin ((n + 2 * k) + 2 * k) :=
  fun i =>
    if h1 : i.val < n + k then Fin.mk i.val (by omega)
    else Fin.mk (n + 2 * k + (i.val - (n + k))) (by have := i.isLt; omega)

/-- Variable map embedding `(env, y', y)` from `(env, x, y, x', y')` for `Phi^(l)_{s, q}(y', y)`. -/
def mapEnvY'Y (n k : Nat) : Fin (n + 2 * k) -> Fin ((n + 2 * k) + 2 * k) :=
  fun i =>
    if h1 : i.val < n then Fin.mk i.val (by omega)
    else if h2 : i.val < n + k then Fin.mk (n + 3 * k + (i.val - n)) (by omega)
    else Fin.mk i.val (by have := i.isLt; omega)

/-- Ambient-variable inclusion `Fin n -> Fin ((n + 2 * k) + 2 * k)`. -/
def liftEnv4k (n k : Nat) : Fin n -> Fin ((n + 2 * k) + 2 * k) :=
  fun i => Fin.mk i.val (by have := i.isLt; omega)

/-- Environment composition for `mapEnvXX'`. -/
theorem append2k_comp_mapEnvXX' {alpha : Type} {n k : Nat}
    (env : Fin n -> alpha) (x y x' y' : Fin k -> alpha) :
    (fun i => append2k (append2k env x y) x' y' (mapEnvXX' n k i)) = append2k env x x' := by
  funext i
  unfold mapEnvXX' append2k
  by_cases h1 : i.val < n
  . have h1a : i.val < n + k := by omega
    have h1b : i.val < n + 2 * k := by omega
    simp only [h1, h1a, h1b, dite_true]
  . by_cases h2 : i.val < n + k
    . have h2b : i.val < n + 2 * k := by omega
      simp only [h1, h2, h2b, dite_false, dite_true]
    . have h3a : Not (n + 2 * k + (i.val - (n + k)) < n + 2 * k) := by omega
      have h3b : n + 2 * k + (i.val - (n + k)) < (n + 2 * k) + k := by have := i.isLt; omega
      simp only [h1, h2, h3a, h3b, dite_false, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega

/-- Environment composition for `mapEnvY'Y`. -/
theorem append2k_comp_mapEnvY'Y {alpha : Type} {n k : Nat}
    (env : Fin n -> alpha) (x y x' y' : Fin k -> alpha) :
    (fun i => append2k (append2k env x y) x' y' (mapEnvY'Y n k i)) = append2k env y' y := by
  funext i
  unfold mapEnvY'Y append2k
  by_cases h1 : i.val < n
  . have h1b : i.val < n + 2 * k := by omega
    simp only [h1, h1b, dite_true]
  . by_cases h2 : i.val < n + k
    . have h3a : Not (n + 3 * k + (i.val - n) < n + 2 * k) := by omega
      have h3b : Not (n + 3 * k + (i.val - n) < (n + 2 * k) + k) := by omega
      simp only [h1, h2, h3a, h3b, dite_false, dite_true]
      congr 1; apply Fin.ext; dsimp only; omega
    . have h3b : i.val < n + 2 * k := i.isLt
      simp only [h1, h2, h3b, dite_false, dite_true]

/-- Environment composition for `liftEnv4k`. -/
theorem append2k_comp_liftEnv4k {alpha : Type} {n k : Nat}
    (env : Fin n -> alpha) (x y x' y' : Fin k -> alpha) :
    (fun i => append2k (append2k env x y) x' y' (liftEnv4k n k i)) = env := by
  funext i
  unfold liftEnv4k append2k
  have h1 : i.val < n + 2 * k := by have := i.isLt; omega
  simp only [h1, i.isLt, dite_true]

/-- One McNaughton-Yamada update step `Phi^(l+1)_{p, q}` eliminating intermediate state `s`
(Section 5, Lemma 5.1(2), p. 12). -/
def myStepEntry {A : RankedAlphabet} {k n m : Nat}
    (M : MatrixPhi A k n m) (s p q : Fin m) : Formula A k (n + 2 * k) :=
  let uX' : Fin k -> Fin ((n + 2 * k) + 2 * k) :=
    fun i => Fin.mk (n + 2 * k + i.val) (by have := i.isLt; omega)
  let vY' : Fin k -> Fin ((n + 2 * k) + 2 * k) :=
    fun i => Fin.mk (n + 3 * k + i.val) (by have := i.isLt; omega)
  let f1 := renameVars (mapEnvXX' n k) (M p s)
  let f2 := Formula.tc (renameVars (liftVar2k k (liftEnv4k n k)) (M s s)) uX' vY'
  let f3 := renameVars (mapEnvY'Y n k) (M s q)
  .disj (M p q) (ex2k (.conj f1 (.conj f2 f3)))

/-- McNaughton-Yamada update applied entrywise across the matrix. -/
def myStepMatrix {A : RankedAlphabet} {k n m : Nat}
    (M : MatrixPhi A k n m) (s : Fin m) : MatrixPhi A k n m :=
  fun p q => myStepEntry M s p q

/-- Inductive McNaughton-Yamada matrix `Phi^(l)` allowing intermediate states `< l`. -/
def myMatrixAux {A : RankedAlphabet} {k n m : Nat}
    (Phi : MatrixPhi A k n m) : (l : Nat) -> l <= m -> MatrixPhi A k n m
  | 0, _ => Phi
  | l + 1, hl => myStepMatrix (myMatrixAux Phi l (Nat.le_of_succ_le hl)) (Fin.mk l hl)

/-- Computation closure matrix `Phi# := Phi^(m)` (Section 5, Lemma 5.1, pp. 11-12). -/
def compClosure {A : RankedAlphabet} {k n m : Nat}
    (Phi : MatrixPhi A k n m) : MatrixPhi A k n m :=
  myMatrixAux Phi m (Nat.le_refl m)

/-- Exact semantics of `myStepEntry`. -/
theorem evalFormula_myStepEntry {A : RankedAlphabet} (t : RankedTree A) {k n m : Nat}
    (M : MatrixPhi A k n m) (s p q : Fin m)
    (env : Fin n -> Node t) (x y : Fin k -> Node t) :
    evalFormula t (myStepEntry M s p q) (append2k env x y) <->
      evalFormula t (M p q) (append2k env x y) \/
      Exists fun x' : Fin k -> Node t => Exists fun y' : Fin k -> Node t =>
        evalFormula t (M p s) (append2k env x x') /\
        RTC (fun a b => evalFormula t (M s s) (append2k env a b)) x' y' /\
        evalFormula t (M s q) (append2k env y' y) := by
  unfold myStepEntry
  simp only [evalFormula, evalFormula_ex2k]
  apply or_congr Iff.rfl
  constructor
  . intro h
    cases h with | intro x' hx' => cases hx' with | intro y' hy' =>
      have h1 := (evalFormula_renameVars t (mapEnvXX' n k) (M p s)
        (append2k (append2k env x y) x' y')).mp hy'.1
      rw [append2k_comp_mapEnvXX'] at h1
      have h3 := (evalFormula_renameVars t (mapEnvY'Y n k) (M s q)
        (append2k (append2k env x y) x' y')).mp hy'.2.2
      rw [append2k_comp_mapEnvY'Y] at h3
      have hu : (fun i : Fin k => append2k (append2k env x y) x' y'
          (Fin.mk (n + 2 * k + i.val) (by have := i.isLt; omega))) = x' := by
        funext i; unfold append2k
        have ha : Not (n + 2 * k + i.val < n + 2 * k) := by omega
        have hb : n + 2 * k + i.val < (n + 2 * k) + k := by have := i.isLt; omega
        simp only [ha, hb, dite_false, dite_true]; congr 1; apply Fin.ext; dsimp only; omega
      have hv : (fun i : Fin k => append2k (append2k env x y) x' y'
          (Fin.mk (n + 3 * k + i.val) (by have := i.isLt; omega))) = y' := by
        funext i; unfold append2k
        have ha : Not (n + 3 * k + i.val < n + 2 * k) := by omega
        have hb : Not (n + 3 * k + i.val < (n + 2 * k) + k) := by omega
        simp only [ha, hb, dite_false]; congr 1; apply Fin.ext; dsimp only; omega
      have h2 := hy'.2.1
      rw [hu, hv] at h2
      have h2' : RTC (fun a b => evalFormula t (M s s) (append2k env a b)) x' y' :=
        RTC.mono (fun a b hab => by
          have hs := (evalFormula_renameVars t (liftVar2k k (liftEnv4k n k)) (M s s)
            (append2k (append2k (append2k env x y) x' y') a b)).mp hab
          rw [append2k_comp_liftVar2k, append2k_comp_liftEnv4k] at hs
          exact hs) h2
      exact Exists.intro x' (Exists.intro y' (And.intro h1 (And.intro h2' h3)))
  . intro h
    cases h with | intro x' hx' => cases hx' with | intro y' hy' =>
      refine Exists.intro x' (Exists.intro y' (And.intro ?_ (And.intro ?_ ?_)))
      . rw [evalFormula_renameVars, append2k_comp_mapEnvXX']; exact hy'.1
      . have hu : (fun i : Fin k => append2k (append2k env x y) x' y'
            (Fin.mk (n + 2 * k + i.val) (by have := i.isLt; omega))) = x' := by
          funext i; unfold append2k
          have ha : Not (n + 2 * k + i.val < n + 2 * k) := by omega
          have hb : n + 2 * k + i.val < (n + 2 * k) + k := by have := i.isLt; omega
          simp only [ha, hb, dite_false, dite_true]; congr 1; apply Fin.ext; dsimp only; omega
        have hv : (fun i : Fin k => append2k (append2k env x y) x' y'
            (Fin.mk (n + 3 * k + i.val) (by have := i.isLt; omega))) = y' := by
          funext i; unfold append2k
          have ha : Not (n + 3 * k + i.val < n + 2 * k) := by omega
          have hb : Not (n + 3 * k + i.val < (n + 2 * k) + k) := by omega
          simp only [ha, hb, dite_false]; congr 1; apply Fin.ext; dsimp only; omega
        rw [hu, hv]
        exact RTC.mono (fun a b hab => by
          rw [evalFormula_renameVars, append2k_comp_liftVar2k, append2k_comp_liftEnv4k]
          exact hab) hy'.2.1
      . rw [evalFormula_renameVars, append2k_comp_mapEnvY'Y]; exact hy'.2.2

/-- Inductive semantic equivalence of `myMatrixAux Phi l hl` with `MatrixPathBounded Phi t env l`. -/
theorem evalFormula_myMatrixAux {A : RankedAlphabet} (t : RankedTree A) {k n m : Nat}
    (Phi : MatrixPhi A k n m) :
    forall (l : Nat) (hl : l <= m) (env : Fin n -> Node t) (p q : Fin m)
      (x y : Fin k -> Node t),
      evalFormula t (myMatrixAux Phi l hl p q) (append2k env x y) <->
        MatrixPathBounded Phi t env l p x q y
  | 0, _, env, p, q, x, y => (matrixPathBounded_zero_iff Phi t env p x q y).symm
  | l + 1, hl, env, p, q, x, y => by
    unfold myMatrixAux myStepMatrix
    rw [evalFormula_myStepEntry, matrixPathBounded_succ_iff Phi t env hl]
    have ih := evalFormula_myMatrixAux t Phi l (Nat.le_of_succ_le hl) env
    apply or_congr (ih p q x y)
    constructor
    . intro h
      cases h with | intro x' hx' => cases hx' with | intro y' hy' =>
        exact Exists.intro x' (Exists.intro y' (And.intro ((ih p (Fin.mk l hl) x x').mp hy'.1)
          (And.intro (RTC.mono (fun a b hab => (ih (Fin.mk l hl) (Fin.mk l hl) a b).mp hab) hy'.2.1)
            ((ih (Fin.mk l hl) q y' y).mp hy'.2.2))))
    . intro h
      cases h with | intro x' hx' => cases hx' with | intro y' hy' =>
        exact Exists.intro x' (Exists.intro y' (And.intro ((ih p (Fin.mk l hl) x x').mpr hy'.1)
          (And.intro (RTC.mono (fun a b hab => (ih (Fin.mk l hl) (Fin.mk l hl) a b).mpr hab) hy'.2.1)
            ((ih (Fin.mk l hl) q y' y).mpr hy'.2.2))))

/-- Exact semantic equivalence of `compClosure Phi` (`Phi#`) with nonempty `Phi`-paths `MatrixPath`. -/
theorem evalFormula_compClosure {A : RankedAlphabet} (t : RankedTree A) {k n m : Nat}
    (Phi : MatrixPhi A k n m) (env : Fin n -> Node t) (p q : Fin m)
    (x y : Fin k -> Node t) :
    evalFormula t (compClosure Phi p q) (append2k env x y) <-> MatrixPath Phi t env p x q y :=
  evalFormula_myMatrixAux t Phi m (Nat.le_refl m) env p q x y

/-- Final states of `compClosure Phi` coincide with final states of `Phi`. -/
theorem isFinalState_compClosure_iff {A : RankedAlphabet} {k n m : Nat}
    (Phi : MatrixPhi A k n m) (q : Fin m) :
    IsFinalState (compClosure Phi) q <-> IsFinalState Phi q := by
  constructor
  . intro hf t env r u v hs
    exact hf t env r u v ((evalFormula_compClosure t Phi env q r u v).mpr (MatrixPathBounded.single hs))
  . intro hf t env r u v hp
    exact not_matrixPathBounded_of_final hf ((evalFormula_compClosure t Phi env q r u v).mp hp)

/-- Lemma 5.1(1): if `Phi` is deterministic, then `compClosure Phi` (`Phi#`) is semi-deterministic. -/
theorem lemma5_1_part1_semiDet {A : RankedAlphabet} {k n m : Nat}
    {Phi : MatrixPhi A k n m} (hdet : IsDetMatrix Phi) :
    IsSemiDetMatrix (compClosure Phi) := by
  intro t env p q1 q2 u v1 v2 hf1 hf2 h1 h2
  exact lemma5_1_part1_path_semiDet hdet t env
    ((isFinalState_compClosure_iff Phi q1).mp hf1)
    ((isFinalState_compClosure_iff Phi q2).mp hf2)
    ((evalFormula_compClosure t Phi env p q1 u v1).mp h1)
    ((evalFormula_compClosure t Phi env p q2 u v2).mp h2)

/-- `myStepEntry` preserves `IsPosTC true`, `IsNNFPosTC`, and `IsLocal` (zero negation introduced). -/
theorem myStepEntry_preserves {A : RankedAlphabet} {k n m : Nat}
    (M : MatrixPhi A k n m) (s p q : Fin m) :
    ((forall a b, IsPosTC true (M a b)) -> IsPosTC true (myStepEntry M s p q)) /\
    ((forall a b, IsNNFPosTC (M a b)) -> IsNNFPosTC (myStepEntry M s p q)) /\
    ((forall a b, IsLocal (M a b)) -> IsLocal (myStepEntry M s p q)) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro h
    refine And.intro (h p q) ((ex2k_preserves _).2.1 true ?_)
    exact And.intro (isPosTC_renameVars true _ _ (h p s))
      (And.intro (And.intro rfl (isPosTC_renameVars true _ _ (h s s)))
        (isPosTC_renameVars true _ _ (h s q)))
  . intro h
    refine And.intro (h p q) ((ex2k_preserves _).2.2.1 ?_)
    exact And.intro (isNNFPosTC_renameVars _ _ (h p s))
      (And.intro (isNNFPosTC_renameVars _ _ (h s s))
        (isNNFPosTC_renameVars _ _ (h s q)))
  . intro h
    refine And.intro (h p q) ((ex2k_preserves _).2.2.2 ?_)
    exact And.intro (isLocal_renameVars _ _ (h p s))
      (And.intro (isLocal_renameVars _ _ (h s s))
        (isLocal_renameVars _ _ (h s q)))

/-- Inductive fragment preservation for `myMatrixAux`: `IsPosTC true`, `IsNNFPosTC`, and `IsLocal`. -/
theorem myMatrixAux_preserves_pos {A : RankedAlphabet} {k n m : Nat}
    (Phi : MatrixPhi A k n m) :
    forall (l : Nat) (hl : l <= m),
      ((forall a b, IsPosTC true (Phi a b)) -> forall p q, IsPosTC true (myMatrixAux Phi l hl p q)) /\
      ((forall a b, IsNNFPosTC (Phi a b)) -> forall p q, IsNNFPosTC (myMatrixAux Phi l hl p q)) /\
      ((forall a b, IsLocal (Phi a b)) -> forall p q, IsLocal (myMatrixAux Phi l hl p q))
  | 0, _ => And.intro (fun h => h) (And.intro (fun h => h) (fun h => h))
  | l + 1, hl => by
    have ih := myMatrixAux_preserves_pos Phi l (Nat.le_of_succ_le hl)
    refine And.intro (fun h p q => (myStepEntry_preserves _ _ p q).1 (ih.1 h))
      (And.intro (fun h p q => (myStepEntry_preserves _ _ p q).2.1 (ih.2.1 h))
        (fun h p q => (myStepEntry_preserves _ _ p q).2.2 (ih.2.2 h)))

/-- Lemma 5.1(2): `compClosure Phi` expresses `MatrixPath Phi` in `FO+TC^k` and preserves
`IsPosTC true`, `IsNNFPosTC`, and `IsLocal`. -/
theorem lemma5_1_part2_foTC {A : RankedAlphabet} {k n m : Nat}
    (Phi : MatrixPhi A k n m) :
    (forall t env p q x y,
      evalFormula t (compClosure Phi p q) (append2k env x y) <-> MatrixPath Phi t env p x q y) /\
    ((forall a b, IsPosTC true (Phi a b)) -> forall p q, IsPosTC true (compClosure Phi p q)) /\
    ((forall a b, IsNNFPosTC (Phi a b)) -> forall p q, IsNNFPosTC (compClosure Phi p q)) /\
    ((forall a b, IsLocal (Phi a b)) -> forall p q, IsLocal (compClosure Phi p q)) :=
  let hp := myMatrixAux_preserves_pos Phi m (Nat.le_refl m)
  And.intro (fun t env p q x y => evalFormula_compClosure t Phi env p q x y)
    (And.intro hp.1 (And.intro hp.2.1 hp.2.2))

/-- Functionality of `Phi^(l)_{r, s}` at `s = Fin.mk l hl` whenever `Phi` is deterministic
(Lemma 5.1(3), p. 12). -/
theorem myMatrixAux_functional_at_bound {A : RankedAlphabet} {k n m : Nat}
    {Phi : MatrixPhi A k n m} (hdet : IsDetMatrix Phi)
    {l : Nat} (hl : l < m) (r : Fin m) :
    IsFunctional (myMatrixAux Phi l (Nat.le_of_lt hl) r (Fin.mk l hl)) := by
  intro t env a b1 b2 h1 h2
  have hp1 := (evalFormula_myMatrixAux t Phi l (Nat.le_of_lt hl) env r (Fin.mk l hl) a b1).mp h1
  have hp2 := (evalFormula_myMatrixAux t Phi l (Nat.le_of_lt hl) env r (Fin.mk l hl) a b2).mp h2
  exact (matrixPathBounded_det_terminal hdet t env l
    (Or.inl (Nat.lt_irrefl l)) (Or.inl (Nat.lt_irrefl l)) hp1 hp2).2

/-- Inductive `IsDTC` preservation for `myMatrixAux` under `IsDetMatrix Phi`. -/
theorem myMatrixAux_isDTC {A : RankedAlphabet} {k n m : Nat}
    {Phi : MatrixPhi A k n m} (hdet : IsDetMatrix Phi)
    (hdtc : forall a b, IsDTC (Phi a b)) :
    forall (l : Nat) (hl : l <= m) (p q : Fin m), IsDTC (myMatrixAux Phi l hl p q)
  | 0, _, p, q => hdtc p q
  | l + 1, hl, p, q => by
    have ih := myMatrixAux_isDTC hdet hdtc l (Nat.le_of_succ_le hl)
    have hfunc := myMatrixAux_functional_at_bound hdet hl (Fin.mk l hl)
    unfold myMatrixAux myStepMatrix myStepEntry
    refine And.intro (ih p q) ((ex2k_preserves _).1 ?_)
    exact And.intro (isDTC_renameVars _ _ (ih p (Fin.mk l hl)))
      (And.intro
        (And.intro (isDTC_renameVars _ _ (ih (Fin.mk l hl) (Fin.mk l hl)))
          (isFunctional_renameVars _ _ hfunc))
        (isDTC_renameVars _ _ (ih (Fin.mk l hl) q)))

/-- Lemma 5.1(3): if `Phi` is deterministic and in `FO+DTC^k`, then `compClosure Phi` (`Phi#`)
is in `FO+DTC^k`. -/
theorem lemma5_1_part3_foDTC {A : RankedAlphabet} {k n m : Nat}
    {Phi : MatrixPhi A k n m} (hdet : IsDetMatrix Phi)
    (hdtc : forall a b, IsDTC (Phi a b)) :
    forall p q, IsDTC (compClosure Phi p q) :=
  myMatrixAux_isDTC hdet hdtc m (Nat.le_refl m)

/-- Positive deterministic closure preservation: if `Phi` is deterministic and in `FO+posDTC^k`,
then `compClosure Phi` (`Phi#`) is in `FO+posDTC^k`. -/
theorem lemma5_1_part3_foPosDTC {A : RankedAlphabet} {k n m : Nat}
    {Phi : MatrixPhi A k n m} (hdet : IsDetMatrix Phi)
    (hpos : forall a b, IsPosDTC (Phi a b)) :
    forall p q, IsPosDTC (compClosure Phi p q) := fun p q =>
  And.intro (lemma5_1_part3_foDTC hdet (fun a b => (hpos a b).1) p q)
    ((lemma5_1_part2_foTC Phi).2.1 (fun a b => (hpos a b).2) p q)

/-! ## Section 2: Stack Stratification, Guarded Root-Accept Normalization, and Negative Control -/

/-- Extensionality for automaton configurations. -/
theorem config_ext {A : RankedAlphabet} {k : Nat} {M : NPWA A k} {t : RankedTree A}
    {c1 c2 : Config M t}
    (hs : c1.state = c2.state) (hh : c1.heads = c2.heads) (hst : c1.stack = c2.stack) : c1 = c2 := by
  cases c1; cases c2; dsimp only at hs hh hst; rw [hs, hh, hst]

/-- Exact `n`-step reachability relation on configurations of an `NPWA`. -/
inductive ReachN {A : RankedAlphabet} {k : Nat} (M : NPWA A k) (t : RankedTree A) :
    Nat -> Config M t -> Config M t -> Prop where
  -- Zero-step reachability.
  | zero (c : Config M t) : ReachN M t 0 c c
  -- One step followed by `n` steps.
  | succ {n : Nat} {c1 c2 c3 : Config M t}
      (hst : Step M t c1 c2) (hrest : ReachN M t n c2 c3) : ReachN M t (n + 1) c1 c3

/-- Convert `ReachN` to `Reach`. -/
theorem reach_of_reachN {A : RankedAlphabet} {k : Nat} {M : NPWA A k} {t : RankedTree A}
    {n : Nat} {c1 c2 : Config M t} (h : ReachN M t n c1 c2) : Reach M t c1 c2 := by
  induction h with
  | zero c => exact RTC.refl c
  | succ hst _ ih => exact RTC.step hst ih

/-- Convert `Reach` to `Exists n, ReachN`. -/
theorem reachN_of_reach {A : RankedAlphabet} {k : Nat} {M : NPWA A k} {t : RankedTree A}
    {c1 c2 : Config M t} (h : Reach M t c1 c2) : Exists fun n : Nat => ReachN M t n c1 c2 := by
  induction h with
  | refl c => exact Exists.intro 0 (ReachN.zero c)
  | step hst _ ih =>
    cases ih with | intro n hn => exact Exists.intro (n + 1) (ReachN.succ hst hn)

/-- Transitivity of `ReachN`. -/
theorem reachN_trans {A : RankedAlphabet} {k : Nat} {M : NPWA A k} {t : RankedTree A}
    {n1 n2 : Nat} {c1 c2 c3 : Config M t}
    (h1 : ReachN M t n1 c1 c2) (h2 : ReachN M t n2 c2 c3) : ReachN M t (n1 + n2) c1 c3 := by
  induction h1 with
  | zero _ => rw [Nat.zero_add]; exact h2
  | succ hst _ ih => rw [Nat.succ_add]; exact ReachN.succ hst (ih h2)

/-- Deterministic prefix cancellation for `ReachN`: if `M.IsDet` and `c0` reaches `c1` in `m`
steps and reaches halting `c2` in `n` steps, then `m <= n` and `c1` reaches `c2` in `n - m` steps. -/
theorem det_reachN_prefix {A : RankedAlphabet} {k : Nat} {M : NPWA A k} (hdet : M.IsDet)
    (t : RankedTree A) :
    forall {m n : Nat} {c0 c1 c2 : Config M t},
      ReachN M t m c0 c1 -> ReachN M t n c0 c2 -> IsHalting M t c2 ->
        m <= n /\ ReachN M t (n - m) c1 c2
  | 0, n, _, _, _, .zero _, h2, _ => And.intro (Nat.zero_le n) h2
  | m + 1, 0, _, _, _, .succ hst _, .zero _, hh => False.elim (hh _ hst)
  | m + 1, n + 1, _, _, _, .succ hst1 hr1, .succ hst2 hr2, hh => by
    have heq := step_deterministic hdet t hst1 hst2
    subst heq
    have ih := det_reachN_prefix hdet t hr1 hr2 hh
    exact And.intro (Nat.succ_le_succ ih.1) (by rw [Nat.succ_sub_succ]; exact ih.2)

/-- Decidable Boolean list membership helper. -/
def memBool {alpha : Type} [DecidableEq alpha] (x : alpha) : List alpha -> Bool
  | [] => false
  | y :: ys => decide (x = y) || memBool x ys

/-- Exact specification of `memBool`. -/
theorem memBool_eq_true_iff {alpha : Type} [DecidableEq alpha] (x : alpha) :
    forall xs : List alpha, memBool x xs = true <-> Membership.mem xs x
  | [] => by simp [memBool]
  | y :: ys => by
    simp only [memBool, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    exact or_congr Iff.rfl (memBool_eq_true_iff x ys)

/-- Duplicate-eliminating list filter preserving membership. -/
def dedupList {alpha : Type} [DecidableEq alpha] : List alpha -> List alpha
  | [] => []
  | x :: xs => if memBool x xs then dedupList xs else x :: dedupList xs

/-- `dedupList` preserves list membership. -/
theorem mem_dedupList_iff {alpha : Type} [DecidableEq alpha] (a : alpha) :
    forall xs : List alpha, Membership.mem (dedupList xs) a <-> Membership.mem xs a
  | [] => Iff.rfl
  | x :: xs => by
    unfold dedupList
    cases hm : memBool x xs with
    | true =>
      simp only [ite_true, List.mem_cons]
      have hx : Membership.mem xs x := (memBool_eq_true_iff x xs).mp hm
      rw [mem_dedupList_iff a xs]
      exact Iff.intro Or.inr (fun h => h.elim (fun he => by subst he; exact hx) (fun h => h))
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.mem_cons]
      exact or_congr Iff.rfl (mem_dedupList_iff a xs)

/-- `dedupList` always returns a duplicate-free list. -/
theorem nodup_dedupList {alpha : Type} [DecidableEq alpha] :
    forall xs : List alpha, (dedupList xs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    unfold dedupList
    cases hm : memBool x xs with
    | true => simp only [ite_true]; exact nodup_dedupList xs
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine List.nodup_cons.mpr (And.intro ?_ (nodup_dedupList xs))
      intro hmem
      have hx := (mem_dedupList_iff x xs).mp hmem
      have ht := (memBool_eq_true_iff x xs).mpr hx
      rw [hm] at ht; cases ht

/-- Remove the first occurrence of `x` from a list. -/
def removeFirst {alpha : Type} [DecidableEq alpha] (x : alpha) : List alpha -> List alpha
  | [] => []
  | y :: ys => if x = y then ys else y :: removeFirst x ys

/-- Removing an element present in `ys` reduces length by `1`. -/
theorem length_removeFirst {alpha : Type} [DecidableEq alpha] (x : alpha) :
    forall ys : List alpha, Membership.mem ys x -> (removeFirst x ys).length + 1 = ys.length
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    unfold removeFirst
    by_cases hxy : x = y
    . simp only [hxy, ite_true, List.length_cons]
    . simp only [hxy, ite_false, List.length_cons]
      cases List.mem_cons.mp h with
      | inl he => exact absurd he hxy
      | inr hmem => rw [length_removeFirst x ys hmem]

/-- Any element distinct from `x` in `ys` remains in `removeFirst x ys`. -/
theorem mem_removeFirst_of_ne {alpha : Type} [DecidableEq alpha] {x a : alpha} (hne : Not (a = x)) :
    forall ys : List alpha, Membership.mem ys a -> Membership.mem (removeFirst x ys) a
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    unfold removeFirst
    by_cases hxy : x = y
    . simp only [hxy, ite_true]
      cases List.mem_cons.mp h with
      | inl he => exact absurd (he.trans hxy.symm) hne
      | inr hmem => exact hmem
    . simp only [hxy, ite_false, List.mem_cons]
      cases List.mem_cons.mp h with
      | inl he => exact Or.inl he
      | inr hmem => exact Or.inr (mem_removeFirst_of_ne hne ys hmem)

/-- Pigeonhole length bound for duplicate-free lists contained in another list. -/
theorem nodup_length_le_of_subset {alpha : Type} [DecidableEq alpha] :
    forall (xs ys : List alpha),
      xs.Nodup -> (forall a, Membership.mem xs a -> Membership.mem ys a) ->
        xs.length <= ys.length
  | [], ys, _, _ => Nat.zero_le ys.length
  | x :: xs, ys, hnd, hsub => by
    have hnd' := List.nodup_cons.mp hnd
    have hx : Membership.mem ys x := hsub x (List.mem_cons_self ..)
    have hsub' : forall a, Membership.mem xs a -> Membership.mem (removeFirst x ys) a := fun a ha =>
      mem_removeFirst_of_ne (fun hax => hnd'.1 (by rw [<- hax]; exact ha)) ys
        (hsub a (List.mem_cons_of_mem x ha))
    have ih := nodup_length_le_of_subset xs (removeFirst x ys) hnd'.2 hsub'
    have hlen := length_removeFirst x ys hx
    simp only [List.length_cons]
    omega

/-- Any duplicate-free list over `Fin P` has length at most `P`. -/
theorem nodup_fin_length_le (P : Nat) (s : List (Fin P)) (hs : s.Nodup) : s.length <= P := by
  have h := nodup_length_le_of_subset s (List.finRange P) hs (fun a _ => List.mem_finRange a)
  rw [List.length_finRange] at h
  exact h

/-- If `s : List (Fin P)` is duplicate-free and `x` is not in `s`, then `s.length < P`. -/
theorem nodup_not_mem_length_lt (P : Nat) (x : Fin P) (s : List (Fin P))
    (hx : Not (Membership.mem s x)) (hs : s.Nodup) : s.length < P := by
  have hle := nodup_fin_length_le P (x :: s) (List.nodup_cons.mpr (And.intro hx hs))
  simp only [List.length_cons] at hle
  omega

/-- Index of the first occurrence of `x` in `xs` (`xs.length` if absent). -/
def findIdxOf {alpha : Type} [DecidableEq alpha] (x : alpha) : List alpha -> Nat
  | [] => 0
  | y :: ys => if x = y then 0 else findIdxOf x ys + 1

/-- If `x` occurs in `xs`, then `findIdxOf x xs < xs.length`. -/
theorem findIdxOf_lt {alpha : Type} [DecidableEq alpha] (x : alpha) :
    forall xs : List alpha, Membership.mem xs x -> findIdxOf x xs < xs.length
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    unfold findIdxOf
    by_cases hxy : x = y
    . simp only [hxy, ite_true, List.length_cons]; omega
    . simp only [hxy, ite_false, List.length_cons]
      cases List.mem_cons.mp h with
      | inl he => exact absurd he hxy
      | inr hmem => exact Nat.succ_lt_succ (findIdxOf_lt x ys hmem)

/-- Looking up `findIdxOf x xs` recovers `x`. -/
theorem getElem_findIdxOf {alpha : Type} [DecidableEq alpha] (x : alpha) :
    forall (xs : List alpha) (h : Membership.mem xs x),
      xs[findIdxOf x xs]'(findIdxOf_lt x xs h) = x
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    unfold findIdxOf
    by_cases hxy : x = y
    . simp only [hxy, ite_true, List.getElem_cons_zero]
    . simp only [hxy, ite_false, List.getElem_cons_succ]
      cases List.mem_cons.mp h with
      | inl he => exact absurd he hxy
      | inr hmem => exact getElem_findIdxOf x ys hmem

/-- All duplicate-free lists of length `len` over `Fin P`. -/
def nodupListsOfLen (P : Nat) : Nat -> List (List (Fin P))
  | 0 => [[]]
  | len + 1 =>
    (nodupListsOfLen P len).flatMap fun s =>
      ((List.finRange P).filter fun x => !(memBool x s)).map fun x => x :: s

/-- Exact membership characterization for `nodupListsOfLen`. -/
theorem mem_nodupListsOfLen_iff (P : Nat) :
    forall (len : Nat) (s : List (Fin P)),
      Membership.mem (nodupListsOfLen P len) s <-> s.Nodup /\ s.length = len
  | 0, s => by
    simp only [nodupListsOfLen, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    . intro he; subst he; exact And.intro List.nodup_nil rfl
    . intro h; exact List.eq_nil_of_length_eq_zero h.2
  | len + 1, s => by
    unfold nodupListsOfLen
    rw [List.mem_flatMap]
    constructor
    . intro h
      cases h with | intro s' hs' =>
        cases List.mem_map.mp hs'.2 with | intro x hx =>
          rw [<- hx.2]
          have hflt := List.mem_filter.mp hx.1
          have hnotm : Not (Membership.mem s' x) := fun hm => by
            have ht := (memBool_eq_true_iff x s').mpr hm
            have hf := hflt.2; rw [ht] at hf; cases hf
          have ih := (mem_nodupListsOfLen_iff P len s').mp hs'.1
          exact And.intro (List.nodup_cons.mpr (And.intro hnotm ih.1))
            (by simp only [List.length_cons, ih.2])
    . intro h
      cases s with
      | nil => simp at h
      | cons x s' =>
        have hnd := List.nodup_cons.mp h.1
        have hlen : s'.length = len := by have := h.2; simp only [List.length_cons] at this; omega
        refine Exists.intro s' (And.intro ((mem_nodupListsOfLen_iff P len s').mpr
          (And.intro hnd.2 hlen)) ?_)
        refine List.mem_map.mpr (Exists.intro x (And.intro ?_ rfl))
        refine List.mem_filter.mpr (And.intro (List.mem_finRange x) ?_)
        cases hm : memBool x s' with
        | false => rfl
        | true => exact absurd ((memBool_eq_true_iff x s').mp hm) hnd.1

/-- Finite enumeration of all duplicate-free pebble stacks over `Fin P`. -/
def allNodupLists (P : Nat) : List (List (Fin P)) :=
  (List.range (P + 1)).flatMap (nodupListsOfLen P)

/-- Exact membership characterization for `allNodupLists`. -/
theorem mem_allNodupLists_iff (P : Nat) (s : List (Fin P)) :
    Membership.mem (allNodupLists P) s <-> s.Nodup := by
  unfold allNodupLists
  rw [List.mem_flatMap]
  constructor
  . intro h; cases h with | intro len hlen => exact ((mem_nodupListsOfLen_iff P len s).mp hlen.2).1
  . intro hs
    exact Exists.intro s.length (And.intro
      (List.mem_range.mpr (Nat.lt_succ_of_le (nodup_fin_length_le P s hs)))
      ((mem_nodupListsOfLen_iff P s.length s).mpr (And.intro hs rfl)))

/-- `allNodupLists P` is nonempty (it always contains `[]`). -/
theorem allNodupLists_length_pos (P : Nat) : 0 < (allNodupLists P).length := by
  have h := (mem_allNodupLists_iff P []).mpr List.nodup_nil
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (findIdxOf_lt [] (allNodupLists P) h)

/-- Look up the duplicate-free pebble list at index `si : Fin (allNodupLists P).length`. -/
def stackOfIdx (P : Nat) (si : Fin (allNodupLists P).length) : List (Fin P) :=
  (allNodupLists P)[si.val]'si.isLt

/-- Every `stackOfIdx P si` is duplicate-free. -/
theorem stackOfIdx_nodup (P : Nat) (si : Fin (allNodupLists P).length) :
    (stackOfIdx P si).Nodup :=
  (mem_allNodupLists_iff P (stackOfIdx P si)).mp (List.getElem_mem si.isLt)

/-- Canonical index of any duplicate-free list `s` in `allNodupLists P`. -/
def idxOfStack (P : Nat) (s : List (Fin P)) (hs : s.Nodup) : Fin (allNodupLists P).length :=
  Fin.mk (findIdxOf s (allNodupLists P))
    (findIdxOf_lt s (allNodupLists P) ((mem_allNodupLists_iff P s).mpr hs))

/-- `stackOfIdx` is a left inverse to `idxOfStack`. -/
theorem stackOfIdx_idxOfStack (P : Nat) (s : List (Fin P)) (hs : s.Nodup) :
    stackOfIdx P (idxOfStack P s hs) = s :=
  getElem_findIdxOf s (allNodupLists P) ((mem_allNodupLists_iff P s).mpr hs)

/-- Euclidean-quotient injectivity helper for flat state-pair encodings. -/
theorem mul_add_inj {a1 b1 a2 b2 K : Nat} (hb1 : b1 < K) (hb2 : b2 < K)
    (heq : a1 * K + b1 = a2 * K + b2) : a1 = a2 /\ b1 = b2 := by
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le b1) hb1
  have h1 : (a1 * K + b1) / K = a1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hb1, Nat.zero_add]
  have h2 : (a2 * K + b2) / K = a2 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hb2, Nat.zero_add]
  have ha : a1 = a2 := h1.symm.trans ((congrArg (fun x => x / K) heq).trans h2)
  subst ha
  exact And.intro rfl (by omega)

/-- Inductive correspondence between an arbitrary LIFO pebble stack `alpha` with key list `s`
and a canonically numbered stack `beta` using slots `0, ..., s.length - 1` bottom-up. -/
inductive StackMatch {A : RankedAlphabet} {t : RankedTree A} {P : Nat} :
    List (Fin P) -> PebStack t P -> PebStack t P -> Prop where
  -- Empty stacks correspond to `[]`.
  | nil : StackMatch [] [] []
  -- Pushing `(x, w)` onto `alpha` corresponds to pushing slot `s.length` with node `w` onto `beta`.
  | cons {x : Fin P} {w : Node t} {s : List (Fin P)} {alpha beta : PebStack t P}
      (hlt : s.length < P) (h : StackMatch s alpha beta) :
      StackMatch (x :: s) (Prod.mk x w :: alpha) (Prod.mk (Fin.mk s.length hlt) w :: beta)

/-- Under `StackMatch s alpha beta`, the keys of `alpha` equal `s`. -/
theorem stackMatch_alpha_fst {A : RankedAlphabet} {t : RankedTree A} {P : Nat}
    {s : List (Fin P)} {alpha beta : PebStack t P} (h : StackMatch s alpha beta) :
    alpha.map Prod.fst = s := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, ih]

/-- Under `StackMatch s alpha beta`, every pebble key in `beta` is `< s.length`. -/
theorem stackMatch_beta_lt {A : RankedAlphabet} {t : RankedTree A} {P : Nat}
    {s : List (Fin P)} {alpha beta : PebStack t P} (h : StackMatch s alpha beta) :
    forall p w, Membership.mem beta (Prod.mk p w) -> p.val < s.length := by
  induction h with
  | nil => intro _ _ hm; cases hm
  | cons _ _ ih =>
    intro p w hm
    cases List.mem_cons.mp hm with
    | inl he =>
      have hp : p = Fin.mk _ _ := (Prod.mk.inj he).1
      rw [hp]; simp only [List.length_cons]; omega
    | inr hrest =>
      have := ih p w hrest
      simp only [List.length_cons]; omega

/-- Under `StackMatch s alpha beta`, `beta` has length `s.length`. -/
theorem stackMatch_beta_length {A : RankedAlphabet} {t : RankedTree A} {P : Nat}
    {s : List (Fin P)} {alpha beta : PebStack t P} (h : StackMatch s alpha beta) :
    beta.length = s.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

/-- Remap a pebble ID `x` relative to the duplicate-free key stack `s`: if `x` is in `s`, return
its bottom-up slot index `s.length - 1 - findIdxOf x s`; otherwise return unused slot `s.length`. -/
def remapPebId (P : Nat) (s : List (Fin P)) (hs : s.Nodup) (x : Fin P) : Fin P :=
  if hx : Membership.mem s x then
    Fin.mk (s.length - 1 - findIdxOf x s)
      (Nat.lt_of_lt_of_le (by have := findIdxOf_lt x s hx; omega) (nodup_fin_length_le P s hs))
  else
    Fin.mk s.length (nodup_not_mem_length_lt P x s hx hs)

/-- Remap pebble references inside an atomic `PebTest` relative to stack `s`. -/
def remapPebTest {A : RankedAlphabet} {k P : Nat} (s : List (Fin P)) (hs : s.Nodup) :
    PebTest A k P -> PebTest A k P
  | .lab i sigma => .lab i sigma
  | .peb i x => .peb i (remapPebId P s hs x)
  | .chno i j => .chno i j

/-- Exact membership correspondence under `StackMatch` and `remapPebId`. -/
theorem stackMatch_mem_remapPebId {A : RankedAlphabet} {t : RankedTree A} {P : Nat}
    {s : List (Fin P)} {alpha beta : PebStack t P} (h : StackMatch s alpha beta)
    (hs : s.Nodup) (x : Fin P) (w : Node t) :
    Membership.mem alpha (Prod.mk x w) <->
      Membership.mem beta (Prod.mk (remapPebId P s hs x) w) := by
  induction h with
  | nil =>
    have hnot : Not (Membership.mem ([] : List (Fin P)) x) := List.not_mem_nil
    simp only [List.not_mem_nil]
  | @cons y w0 s' alpha' beta' hlt h' ih =>
    have hnd := List.nodup_cons.mp hs
    by_cases hxy : x = y
    . subst hxy
      have hmem : Membership.mem (x :: s') x := List.mem_cons_self ..
      have hslot : remapPebId P (x :: s') hs x = Fin.mk s'.length hlt := by
        unfold remapPebId
        simp only [hmem, dite_true]
        apply Fin.ext; dsimp only [findIdxOf, List.length_cons]
        simp only [ite_true]; omega
      rw [hslot]
      simp only [List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      . intro hm
        cases hm with
        | inl he => exact Or.inl he
        | inr hrest =>
          have hfst : Membership.mem (alpha'.map Prod.fst) x :=
            List.mem_map.mpr (Exists.intro (Prod.mk x w) (And.intro hrest rfl))
          rw [stackMatch_alpha_fst h'] at hfst
          exact absurd hfst hnd.1
      . intro hm
        cases hm with
        | inl he => exact Or.inl he
        | inr hrest =>
          have hblt := stackMatch_beta_lt h' (Fin.mk s'.length hlt) w hrest
          exact absurd hblt (Nat.lt_irrefl s'.length)
    . have ih' := ih hnd.2
      by_cases hms : Membership.mem s' x
      . have hmem : Membership.mem (y :: s') x := List.mem_cons_of_mem y hms
        have hslot : remapPebId P (y :: s') hs x = remapPebId P s' hnd.2 x := by
          unfold remapPebId
          simp only [hmem, hms, dite_true]
          apply Fin.ext; dsimp only [findIdxOf, List.length_cons]
          simp only [hxy, ite_false]; omega
        have hltSlot : (remapPebId P s' hnd.2 x).val < s'.length := by
          unfold remapPebId; simp only [hms, dite_true]
          have := findIdxOf_lt x s' hms; omega
        rw [hslot]
        simp only [List.mem_cons, Prod.mk.injEq, hxy, false_and, false_or]
        have hneSlot : Not (remapPebId P s' hnd.2 x = Fin.mk s'.length hlt) := fun he => by
          have := congrArg Fin.val he; dsimp only at this; omega
        simp only [hneSlot, false_and, false_or]
        exact ih'
      . have hnot : Not (Membership.mem (y :: s') x) := fun hm =>
          (List.mem_cons.mp hm).elim hxy hms
        have hslot : remapPebId P (y :: s') hs x =
            Fin.mk (s'.length + 1) (nodup_not_mem_length_lt P x (y :: s') hnot hs) := by
          unfold remapPebId; simp only [hnot, dite_false, List.length_cons]
        rw [hslot]
        constructor
        . intro hm
          have hfst : Membership.mem ((Prod.mk y w0 :: alpha').map Prod.fst) x :=
            List.mem_map.mpr (Exists.intro (Prod.mk x w) (And.intro hm rfl))
          simp only [List.map_cons, stackMatch_alpha_fst h'] at hfst
          exact absurd hfst hnot
        . intro hm
          have hblt := stackMatch_beta_lt (StackMatch.cons (x := y) hlt h') _ w hm
          simp only [List.length_cons] at hblt
          exact absurd hblt (Nat.lt_irrefl _)

/-- Under `StackMatch`, `evalTest` commutes with `remapPebTest`. -/
theorem stackMatch_evalTest {A : RankedAlphabet} {t : RankedTree A} {k P : Nat}
    {s : List (Fin P)} {alpha beta : PebStack t P} (h : StackMatch s alpha beta)
    (hs : s.Nodup) (u : Fin k -> Node t) (tst : PebTest A k P) :
    evalTest t u alpha tst <-> evalTest t u beta (remapPebTest s hs tst) := by
  cases tst with
  | lab i sigma => exact Iff.rfl
  | peb i x => exact stackMatch_mem_remapPebId h hs x (u i)
  | chno i j => exact Iff.rfl

/-- Helper lemma: distinct indices in a `Nodup` list point to distinct elements. -/
theorem nodup_getElem_inj {alpha : Type} :
    forall {xs : List alpha} (_hnd : xs.Nodup) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj -> i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    have hcons := List.nodup_cons.mp hnd
    have hmem : Membership.mem xs x := by
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      rw [heq]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
    exact absurd hmem hcons.1
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    have hcons := List.nodup_cons.mp hnd
    have hmem : Membership.mem xs x := by
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      rw [<- heq]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
    exact absurd hmem hcons.1
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    have hcons := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (nodup_getElem_inj hcons.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

/-- Predicate stating that an instruction label is not a `retrieve` operation. -/
def isNotRetrieve {A : RankedAlphabet} {k P : Nat} : PebLabel A k P -> Prop
  | .op (.retrieve _) => False
  | _ => True

/-- Stack-stratified automaton before root-accept normalization: satisfies canonical pebble-depth
stratification plus assumptions (2) (`init` not accepting) and (3) (no immediate `retrieve`
after `drop`), with accepting states at depth `0`. -/
structure PreStratifiedNPWA (A : RankedAlphabet) (k : Nat) where
  -- Underlying `k`-head nested-pebble automaton.
  M : NPWA A k
  -- Fixed stack depth assigned to every control state.
  depth : Fin M.numStates -> Nat
  -- Every state's depth is bounded by the number of pebbles.
  depth_le : forall q : Fin M.numStates, depth q <= M.numPebbles
  -- Initial state has depth `0` (empty stack).
  init_depth : depth M.init = 0
  -- Assumption (2): initial state is not accepting.
  init_not_acc : M.acc M.init = false
  -- Accepting states live at depth `0` (empty stack).
  acc_depth : forall q : Fin M.numStates, M.acc q = true -> depth q = 0
  -- Every instruction obeys strict depth stratification and no-immediate-retrieve (assumption (3)).
  instr_strat : forall ins : PebInstr A k M.numStates M.numPebbles,
    Membership.mem M.instrs ins ->
      match ins.lbl with
      | .op (.drop _ x) =>
        depth ins.src < M.numPebbles /\
        x.val = depth ins.src /\
        depth ins.dst = depth ins.src + 1 /\
        (forall ins2 : PebInstr A k M.numStates M.numPebbles,
          Membership.mem M.instrs ins2 -> ins2.src = ins.dst -> isNotRetrieve ins2.lbl)
      | .op (.retrieve x) =>
        depth ins.src = depth ins.dst + 1 /\ x.val = depth ins.dst
      | _ => depth ins.dst = depth ins.src

/-- Fully normalized stack-stratified automaton satisfying assumptions (1), (2), and (3)
(Engelfriet-Hoogeboom 2007, Section 5, p. 13). -/
structure StratifiedNPWA (A : RankedAlphabet) (k : Nat) extends PreStratifiedNPWA A k where
  -- Assumption (1): accepting states have no outgoing instructions.
  acc_noOutgoing : forall q : Fin M.numStates, M.acc q = true ->
    forall ins : PebInstr A k M.numStates M.numPebbles,
      Membership.mem M.instrs ins -> Not (ins.src = q)

/-- State index constructors for Step A (`stratifyNPWA`). -/
def stratInitState (S L K : Nat) : Fin (1 + S * K + L * K) :=
  Fin.mk 0 (by omega)

/-- State index for `(q, si)` in `stratifyNPWA`. -/
def stratPairState {S K : Nat} (L : Nat) (q : Fin S) (si : Fin K) : Fin (1 + S * K + L * K) :=
  Fin.mk (1 + q.val * K + si.val) (by
    have hq : q.val + 1 <= S := q.isLt
    have hmul : (q.val + 1) * K <= S * K := Nat.mul_le_mul_right K hq
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have := si.isLt; omega)

/-- State index for the post-`drop` intermediate state `(insIdx, si)` in `stratifyNPWA`. -/
def stratMidState {L K : Nat} (S : Nat) (insIdx : Fin L) (si : Fin K) : Fin (1 + S * K + L * K) :=
  Fin.mk (1 + S * K + insIdx.val * K + si.val) (by
    have hi : insIdx.val + 1 <= L := insIdx.isLt
    have hmul : (insIdx.val + 1) * K <= L * K := Nat.mul_le_mul_right K hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have := si.isLt; omega)

/-- `stratPairState` is injective in `(q, si)`. -/
theorem stratPairState_inj {S L K : Nat} {q1 q2 : Fin S} {si1 si2 : Fin K}
    (h : stratPairState L q1 si1 = stratPairState L q2 si2) : q1 = q2 /\ si1 = si2 := by
  have hv := congrArg Fin.val h
  dsimp only [stratPairState] at hv
  have hdm := mul_add_inj si1.isLt si2.isLt (by omega : q1.val * K + si1.val = q2.val * K + si2.val)
  exact And.intro (Fin.ext hdm.1) (Fin.ext hdm.2)

/-- `stratMidState` is injective in `(insIdx, si)`. -/
theorem stratMidState_inj {S L K : Nat} {i1 i2 : Fin L} {si1 si2 : Fin K}
    (h : stratMidState S i1 si1 = stratMidState S i2 si2) : i1 = i2 /\ si1 = si2 := by
  have hv := congrArg Fin.val h
  dsimp only [stratMidState] at hv
  have hdm := mul_add_inj si1.isLt si2.isLt (by omega : i1.val * K + si1.val = i2.val * K + si2.val)
  exact And.intro (Fin.ext hdm.1) (Fin.ext hdm.2)

/-- `stratPairState` is never equal to `stratInitState`. -/
theorem stratPairState_ne_init {S L K : Nat} (q : Fin S) (si : Fin K) :
    Not (stratPairState L q si = stratInitState S L K) := fun h => by
  have hv := congrArg Fin.val h; dsimp only [stratPairState, stratInitState] at hv; omega

/-- `stratMidState` is never equal to `stratInitState`. -/
theorem stratMidState_ne_init {S L K : Nat} (i : Fin L) (si : Fin K) :
    Not (stratMidState S i si = stratInitState S L K) := fun h => by
  have hv := congrArg Fin.val h; dsimp only [stratMidState, stratInitState] at hv; omega

/-- `stratPairState` is never equal to `stratMidState`. -/
theorem stratPairState_ne_mid {S L K : Nat} (q : Fin S) (si1 : Fin K) (i : Fin L) (si2 : Fin K) :
    Not (stratPairState L q si1 = stratMidState S i si2) := fun h => by
  have hv := congrArg Fin.val h; dsimp only [stratPairState, stratMidState] at hv
  have hq : q.val + 1 <= S := q.isLt
  have hmul : (q.val + 1) * K <= S * K := Nat.mul_le_mul_right K hq
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have := si1.isLt; omega

/-- Helper for translating a single `retrieve` instruction at stack index `si`. -/
def stratRetrieveInstr {A : RankedAlphabet} {k : Nat} (M : NPWA A k)
    (I0 : List (PebInstr A k M.numStates M.numPebbles))
    (src dst : Fin M.numStates) (x : Fin M.numPebbles)
    (si : Fin (allNodupLists M.numPebbles).length) :
    (s : List (Fin M.numPebbles)) -> s.Nodup ->
      List (PebInstr A k (1 + M.numStates * (allNodupLists M.numPebbles).length +
        I0.length * (allNodupLists M.numPebbles).length) M.numPebbles)
  | [], _ => []
  | y :: s', hs =>
    if x = y then
      let hs' : s'.Nodup := (List.nodup_cons.mp hs).2
      let hlt : s'.length < M.numPebbles := by
        have hle := nodup_fin_length_le M.numPebbles (y :: s') hs
        simp only [List.length_cons] at hle; omega
      [PebInstr.mk (stratPairState I0.length src si) (.op (.retrieve (Fin.mk s'.length hlt)))
        (stratPairState I0.length dst (idxOfStack M.numPebbles s' hs'))]
    else []

/-- Translate one instruction `I0[insIdx]` at stack index `si` into `0`, `1`, or `3` stratified
instructions (inserting a 1-step `nop` state `stratMidState` after every `drop`). -/
def stratInstrsFor {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (M : NPWA A k) (I0 : List (PebInstr A k M.numStates M.numPebbles))
    (insIdx : Fin I0.length) (si : Fin (allNodupLists M.numPebbles).length) :
    List (PebInstr A k (1 + M.numStates * (allNodupLists M.numPebbles).length +
      I0.length * (allNodupLists M.numPebbles).length) M.numPebbles) :=
  let P := M.numPebbles
  let S := M.numStates
  let L := I0.length
  let ins := I0[insIdx.val]'insIdx.isLt
  let s := stackOfIdx P si
  let hs := stackOfIdx_nodup P si
  let h0 : Fin k := Fin.mk 0 hk
  let s0 : Fin A.numSyms := Fin.mk 0 hA
  match ins.lbl with
  | .op (.up i) =>
    [PebInstr.mk (stratPairState L ins.src si) (.op (.up i)) (stratPairState L ins.dst si)]
  | .op (.down i j) =>
    [PebInstr.mk (stratPairState L ins.src si) (.op (.down i j)) (stratPairState L ins.dst si)]
  | .op (.drop i x) =>
    if hx : Membership.mem s x then []
    else
      let hlt := nodup_not_mem_length_lt P x s hx hs
      let si' := idxOfStack P (x :: s) (List.nodup_cons.mpr (And.intro hx hs))
      [ PebInstr.mk (stratPairState L ins.src si) (.op (.drop i (Fin.mk s.length hlt)))
          (stratMidState S insIdx si),
        PebInstr.mk (stratMidState S insIdx si) (.posTest (.lab h0 s0)) (stratPairState L ins.dst si'),
        PebInstr.mk (stratMidState S insIdx si) (.negTest (.lab h0 s0)) (stratPairState L ins.dst si') ]
  | .op (.retrieve x) => stratRetrieveInstr M I0 ins.src ins.dst x si s hs
  | .posTest tst =>
    [PebInstr.mk (stratPairState L ins.src si) (.posTest (remapPebTest s hs tst))
      (stratPairState L ins.dst si)]
  | .negTest tst =>
    [PebInstr.mk (stratPairState L ins.src si) (.negTest (remapPebTest s hs tst))
      (stratPairState L ins.dst si)]

/-- Instruction list of `stratifyRawNPWA`. -/
def stratifyInstrs {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (M : NPWA A k) :
    List (PebInstr A k (1 + M.numStates * (allNodupLists M.numPebbles).length +
      (dedupList M.instrs).length * (allNodupLists M.numPebbles).length) M.numPebbles) :=
  let P := M.numPebbles
  let S := M.numStates
  let I0 := dedupList M.instrs
  let L := I0.length
  let K := (allNodupLists P).length
  let h0 : Fin k := Fin.mk 0 hk
  let s0 : Fin A.numSyms := Fin.mk 0 hA
  let idxNil := idxOfStack P [] List.nodup_nil
  [ PebInstr.mk (stratInitState S L K) (.posTest (.lab h0 s0)) (stratPairState L M.init idxNil),
    PebInstr.mk (stratInitState S L K) (.negTest (.lab h0 s0)) (stratPairState L M.init idxNil) ] ++
  (List.finRange L).flatMap fun insIdx =>
    (List.finRange K).flatMap fun si => stratInstrsFor hA hk M I0 insIdx si

/-- Underlying `NPWA` produced by Step A stack stratification. -/
def stratifyRawNPWA {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (M : NPWA A k) : NPWA A k :=
  let P := M.numPebbles
  let S := M.numStates
  let L := (dedupList M.instrs).length
  let K := (allNodupLists P).length
  NPWA.mk (1 + S * K + L * K) P (stratInitState S L K)
    (fun st =>
      if h1 : st.val = 0 then false
      else if h2 : st.val < 1 + S * K then
        let qv := (st.val - 1) / K
        let siv := (st.val - 1) % K
        let hK := allNodupLists_length_pos P
        have hq : qv < S :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by omega : st.val - 1 < S * K) (Nat.mul_comm S K))
        have hsi : siv < K := Nat.mod_lt _ hK
        M.acc (Fin.mk qv hq) && decide (stackOfIdx P (Fin.mk siv hsi) = [])
      else false)
    (stratifyInstrs hA hk M)

/-- Depth assignment for every state of `stratifyRawNPWA`. -/
def stratifyDepth {A : RankedAlphabet} {k : Nat} (M : NPWA A k)
    (st : Fin (1 + M.numStates * (allNodupLists M.numPebbles).length +
      (dedupList M.instrs).length * (allNodupLists M.numPebbles).length)) : Nat :=
  let P := M.numPebbles
  let S := M.numStates
  let K := (allNodupLists P).length
  let hK := allNodupLists_length_pos P
  if st.val = 0 then 0
  else if st.val < 1 + S * K then
    (stackOfIdx P (Fin.mk ((st.val - 1) % K) (Nat.mod_lt _ hK))).length
  else
    min P ((stackOfIdx P (Fin.mk ((st.val - (1 + S * K)) % K) (Nat.mod_lt _ hK))).length + 1)

/-- Evaluate `stratifyDepth` on `stratInitState`. -/
theorem stratifyDepth_init {A : RankedAlphabet} {k : Nat} (M : NPWA A k) :
    stratifyDepth M
      (stratInitState M.numStates (dedupList M.instrs).length (allNodupLists M.numPebbles).length) = 0 := by
  unfold stratifyDepth stratInitState
  simp

/-- Evaluate `stratifyDepth` on `stratPairState`. -/
theorem stratifyDepth_pair {A : RankedAlphabet} {k : Nat}
    (M : NPWA A k) (q : Fin M.numStates) (si : Fin (allNodupLists M.numPebbles).length) :
    stratifyDepth M (stratPairState (dedupList M.instrs).length q si) =
      (stackOfIdx M.numPebbles si).length := by
  let K := (allNodupLists M.numPebbles).length
  have hlt : 1 + q.val * K + si.val < 1 + M.numStates * K := by
    have hq : q.val + 1 <= M.numStates := q.isLt
    have hmul : (q.val + 1) * K <= M.numStates * K := Nat.mul_le_mul_right K hq
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have := si.isLt; omega
  have hnz : Not (1 + q.val * K + si.val = 0) := by omega
  have hmod : (1 + q.val * K + si.val - 1) % K = si.val := by
    have he : 1 + q.val * K + si.val - 1 = si.val + q.val * K := by omega
    rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt si.isLt]
  dsimp only [K] at hlt hnz hmod
  unfold stratifyDepth
  dsimp only [stratPairState]
  simp only [hnz, hlt, ite_false, ite_true]
  congr 2; apply Fin.ext; exact hmod

/-- Evaluate `stratifyDepth` on `stratMidState`. -/
theorem stratifyDepth_mid {A : RankedAlphabet} {k : Nat}
    (M : NPWA A k) (insIdx : Fin (dedupList M.instrs).length)
    (si : Fin (allNodupLists M.numPebbles).length) :
    stratifyDepth M (stratMidState M.numStates insIdx si) =
      min M.numPebbles ((stackOfIdx M.numPebbles si).length + 1) := by
  let K := (allNodupLists M.numPebbles).length
  have hnz : Not (1 + M.numStates * K + insIdx.val * K + si.val = 0) := by omega
  have hge : Not (1 + M.numStates * K + insIdx.val * K + si.val < 1 + M.numStates * K) := by omega
  have hmod : (1 + M.numStates * K + insIdx.val * K + si.val - (1 + M.numStates * K)) % K = si.val := by
    have he : 1 + M.numStates * K + insIdx.val * K + si.val - (1 + M.numStates * K) =
        si.val + insIdx.val * K := by omega
    rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt si.isLt]
  dsimp only [K] at hnz hge hmod
  unfold stratifyDepth
  dsimp only [stratMidState]
  simp only [hnz, hge, ite_false]
  congr 4; apply Fin.ext; exact hmod

/-- Evaluate `(stratifyRawNPWA hA hk M).acc` on `stratPairState`. -/
theorem stratifyRawNPWA_acc_pair {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (M : NPWA A k) (q : Fin M.numStates) (si : Fin (allNodupLists M.numPebbles).length) :
    (stratifyRawNPWA hA hk M).acc (stratPairState (dedupList M.instrs).length q si) =
      (M.acc q && decide (stackOfIdx M.numPebbles si = [])) := by
  let K := (allNodupLists M.numPebbles).length
  have hK := allNodupLists_length_pos M.numPebbles
  have hlt : 1 + q.val * K + si.val < 1 + M.numStates * K := by
    have hq : q.val + 1 <= M.numStates := q.isLt
    have hmul : (q.val + 1) * K <= M.numStates * K := Nat.mul_le_mul_right K hq
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have := si.isLt; omega
  have hnz : Not (1 + q.val * K + si.val = 0) := by omega
  have hdiv : (1 + q.val * K + si.val - 1) / K = q.val := by
    have he : 1 + q.val * K + si.val - 1 = si.val + q.val * K := by omega
    rw [he, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt si.isLt, Nat.zero_add]
  have hmod : (1 + q.val * K + si.val - 1) % K = si.val := by
    have he : 1 + q.val * K + si.val - 1 = si.val + q.val * K := by omega
    rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt si.isLt]
  dsimp only [K] at hlt hnz hdiv hmod
  dsimp only [stratifyRawNPWA, stratPairState]
  simp only [hnz, hlt, dite_false, dite_true]
  have hqf : Fin.mk ((1 + q.val * (allNodupLists M.numPebbles).length + si.val - 1) /
        (allNodupLists M.numPebbles).length)
      (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq
        (by omega : 1 + q.val * (allNodupLists M.numPebbles).length + si.val - 1 <
          M.numStates * (allNodupLists M.numPebbles).length)
        (Nat.mul_comm M.numStates (allNodupLists M.numPebbles).length))) = q :=
    Fin.ext hdiv
  have hsif : Fin.mk ((1 + q.val * (allNodupLists M.numPebbles).length + si.val - 1) %
        (allNodupLists M.numPebbles).length) (Nat.mod_lt _ hK) = si :=
    Fin.ext hmod
  rw [hqf, hsif]

/-- Every instruction in `stratInstrsFor` has source either `stratPairState` or `stratMidState`,
and obeys the stratification properties. -/
theorem mem_stratInstrsFor_spec {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (M : NPWA A k) (I0 : List (PebInstr A k M.numStates M.numPebbles))
    (insIdx : Fin I0.length) (si : Fin (allNodupLists M.numPebbles).length)
    (ins' : PebInstr A k (1 + M.numStates * (allNodupLists M.numPebbles).length +
      I0.length * (allNodupLists M.numPebbles).length) M.numPebbles)
    (hmem : Membership.mem (stratInstrsFor hA hk M I0 insIdx si) ins') :
    let orig := I0[insIdx.val]'insIdx.isLt
    let s := stackOfIdx M.numPebbles si
    let hs := stackOfIdx_nodup M.numPebbles si
    let h0 : Fin k := Fin.mk 0 hk
    let s0 : Fin A.numSyms := Fin.mk 0 hA
    (ins'.src = stratPairState I0.length orig.src si /\
      match orig.lbl with
      | .op (.up i) => ins'.lbl = .op (.up i) /\ ins'.dst = stratPairState I0.length orig.dst si
      | .op (.down i j) => ins'.lbl = .op (.down i j) /\ ins'.dst = stratPairState I0.length orig.dst si
      | .op (.drop i x) =>
        Exists fun hx : Not (Membership.mem s x) =>
          ins'.lbl = .op (.drop i (Fin.mk s.length (nodup_not_mem_length_lt M.numPebbles x s hx hs))) /\
          ins'.dst = stratMidState M.numStates insIdx si
      | .op (.retrieve x) =>
        Exists fun s' : List (Fin M.numPebbles) =>
          Exists fun hseq : s = x :: s' =>
            Exists fun hlt : s'.length < M.numPebbles =>
              ins'.lbl = .op (.retrieve (Fin.mk s'.length hlt)) /\
              ins'.dst = stratPairState I0.length orig.dst
                (idxOfStack M.numPebbles s' (List.nodup_cons.mp (by rw [<- hseq]; exact hs)).2)
      | .posTest tst =>
        ins'.lbl = .posTest (remapPebTest s hs tst) /\ ins'.dst = stratPairState I0.length orig.dst si
      | .negTest tst =>
        ins'.lbl = .negTest (remapPebTest s hs tst) /\ ins'.dst = stratPairState I0.length orig.dst si) \/
    (ins'.src = stratMidState M.numStates insIdx si /\
      (ins'.lbl = .posTest (.lab h0 s0) \/ ins'.lbl = .negTest (.lab h0 s0)) /\
      Exists fun i : Fin k => Exists fun x : Fin M.numPebbles =>
        orig.lbl = .op (.drop i x) /\
        Exists fun hx : Not (Membership.mem s x) =>
          ins'.dst = stratPairState I0.length orig.dst
            (idxOfStack M.numPebbles (x :: s) (List.nodup_cons.mpr (And.intro hx hs)))) := by
  unfold stratInstrsFor at hmem
  dsimp only at hmem |-
  generalize hlbl : (I0[insIdx.val]'insIdx.isLt).lbl = lbl at hmem |-
  cases lbl with
  | op o =>
    cases o with
    | up i =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; exact Or.inl (And.intro rfl (And.intro rfl rfl))
    | down i j =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; exact Or.inl (And.intro rfl (And.intro rfl rfl))
    | drop i x =>
      dsimp only at hmem
      by_cases hx : Membership.mem (stackOfIdx M.numPebbles si) x
      . simp only [hx, dite_true, List.not_mem_nil] at hmem
      . simp only [hx, dite_false, List.mem_cons, List.not_mem_nil, or_false] at hmem
        cases hmem with
        | inl he =>
          subst he; exact Or.inl (And.intro rfl (Exists.intro hx (And.intro rfl rfl)))
        | inr hr =>
          cases hr with
          | inl he =>
            subst he; exact Or.inr (And.intro rfl (And.intro (Or.inl rfl)
              (Exists.intro i (Exists.intro x (And.intro rfl (Exists.intro hx rfl))))))
          | inr he =>
            subst he; exact Or.inr (And.intro rfl (And.intro (Or.inr rfl)
              (Exists.intro i (Exists.intro x (And.intro rfl (Exists.intro hx rfl))))))
    | retrieve x =>
      dsimp only at hmem
      have hsAll : forall (sVal : List (Fin M.numPebbles)) (hsVal : sVal.Nodup)
          (hseq : stackOfIdx M.numPebbles si = sVal),
          Membership.mem (stratRetrieveInstr M I0 (I0[insIdx.val]'insIdx.isLt).src
            (I0[insIdx.val]'insIdx.isLt).dst x si sVal hsVal) ins' ->
          ins'.src = stratPairState I0.length (I0[insIdx.val]'insIdx.isLt).src si /\
          Exists fun s' : List (Fin M.numPebbles) =>
            Exists fun hseq' : stackOfIdx M.numPebbles si = x :: s' =>
              Exists fun hlt : s'.length < M.numPebbles =>
                ins'.lbl = .op (.retrieve (Fin.mk s'.length hlt)) /\
                ins'.dst = stratPairState I0.length (I0[insIdx.val]'insIdx.isLt).dst
                  (idxOfStack M.numPebbles s'
                    (List.nodup_cons.mp (by rw [<- hseq']; exact stackOfIdx_nodup M.numPebbles si)).2) := by
        intro sVal hsVal hseq hm'
        cases sVal with
        | nil => cases hm'
        | cons y s' =>
          unfold stratRetrieveInstr at hm'
          by_cases hxy : x = y
          . subst hxy
            simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hm'
            subst hm'
            have hlt : s'.length < M.numPebbles := by
              have hle := nodup_fin_length_le M.numPebbles (x :: s') hsVal
              simp only [List.length_cons] at hle; omega
            exact And.intro rfl (Exists.intro s' (Exists.intro hseq (Exists.intro hlt (And.intro rfl rfl))))
          . simp only [hxy, ite_false, List.not_mem_nil] at hm'
      exact Or.inl (hsAll (stackOfIdx M.numPebbles si) (stackOfIdx_nodup M.numPebbles si) rfl hmem)
  | posTest tst =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem; exact Or.inl (And.intro rfl (And.intro rfl rfl))
  | negTest tst =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem; exact Or.inl (And.intro rfl (And.intro rfl rfl))

/-- Characterize membership in `(stratifyRawNPWA hA hk M).instrs`. -/
theorem mem_stratifyRawNPWA_instrs {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (M : NPWA A k)
    (ins' : PebInstr A k (1 + M.numStates * (allNodupLists M.numPebbles).length +
      (dedupList M.instrs).length * (allNodupLists M.numPebbles).length) M.numPebbles) :
    Membership.mem (stratifyRawNPWA hA hk M).instrs ins' <->
      (ins' = PebInstr.mk (stratInitState M.numStates (dedupList M.instrs).length
          (allNodupLists M.numPebbles).length)
        (.posTest (.lab (Fin.mk 0 hk) (Fin.mk 0 hA)))
        (stratPairState (dedupList M.instrs).length M.init
          (idxOfStack M.numPebbles [] List.nodup_nil)) \/
       ins' = PebInstr.mk (stratInitState M.numStates (dedupList M.instrs).length
          (allNodupLists M.numPebbles).length)
        (.negTest (.lab (Fin.mk 0 hk) (Fin.mk 0 hA)))
        (stratPairState (dedupList M.instrs).length M.init
          (idxOfStack M.numPebbles [] List.nodup_nil))) \/
      Exists fun insIdx : Fin (dedupList M.instrs).length =>
        Exists fun si : Fin (allNodupLists M.numPebbles).length =>
          Membership.mem (stratInstrsFor hA hk M (dedupList M.instrs) insIdx si) ins' := by
  change Membership.mem (stratifyInstrs hA hk M) ins' <-> _
  unfold stratifyInstrs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_finRange, true_and]

/-- `stratifyRawNPWA` satisfies all `PreStratifiedNPWA` invariants. -/
def stratifyNPWA {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (M : NPWA A k) : PreStratifiedNPWA A k where
  M := stratifyRawNPWA hA hk M
  depth := stratifyDepth M
  depth_le := fun st => by
    unfold stratifyDepth
    by_cases h1 : st.val = 0
    . simp only [h1, ite_true]; exact Nat.zero_le _
    . by_cases h2 : st.val < 1 + M.numStates * (allNodupLists M.numPebbles).length
      . simp only [h1, h2, ite_false, ite_true]
        exact nodup_fin_length_le M.numPebbles _ (stackOfIdx_nodup M.numPebbles _)
      . simp only [h1, h2, ite_false]
        exact Nat.min_le_left _ _
  init_depth := stratifyDepth_init M
  init_not_acc := by dsimp only [stratifyRawNPWA, stratInitState]; simp
  acc_depth := fun st hacc => by
    dsimp only [stratifyRawNPWA] at hacc
    unfold stratifyDepth
    by_cases h1 : st.val = 0
    . simp only [h1, dite_true] at hacc; cases hacc
    . by_cases h2 : st.val < 1 + M.numStates * (allNodupLists M.numPebbles).length
      . simp only [h1, h2, dite_false, dite_true, Bool.and_eq_true, decide_eq_true_eq] at hacc
        simp only [h1, h2, ite_false, ite_true]
        rw [hacc.2]; rfl
      . simp only [h1, h2, dite_false] at hacc; cases hacc
  instr_strat := fun ins' hmem => by
    have hnoRetMid : forall (insIdx : Fin (dedupList M.instrs).length)
        (si : Fin (allNodupLists M.numPebbles).length) (ins2 : _),
        Membership.mem (stratifyRawNPWA hA hk M).instrs ins2 ->
        ins2.src = stratMidState M.numStates insIdx si -> isNotRetrieve ins2.lbl := by
      intro insIdx si ins2 hm2 hsrc2
      cases (mem_stratifyRawNPWA_instrs hA hk M ins2).mp hm2 with
      | inl hinit =>
        cases hinit with
        | inl he => rw [he] at hsrc2; exact False.elim (stratMidState_ne_init insIdx si hsrc2.symm)
        | inr he => rw [he] at hsrc2; exact False.elim (stratMidState_ne_init insIdx si hsrc2.symm)
      | inr hbody =>
        cases hbody with | intro i2 hi2 => cases hi2 with | intro si2 hsi2 =>
          cases mem_stratInstrsFor_spec hA hk M (dedupList M.instrs) i2 si2 ins2 hsi2 with
          | inl hp =>
            exact False.elim (stratPairState_ne_mid _ si2 insIdx si (hp.1.symm.trans hsrc2))
          | inr hm =>
            cases hm.2.1 with
            | inl hl => rw [hl]; trivial
            | inr hl => rw [hl]; trivial
    cases (mem_stratifyRawNPWA_instrs hA hk M ins').mp hmem with
    | inl hinit =>
      cases hinit with
      | inl he =>
        rw [he]; dsimp only
        rw [stratifyDepth_pair, stackOfIdx_idxOfStack, stratifyDepth_init]; rfl
      | inr he =>
        rw [he]; dsimp only
        rw [stratifyDepth_pair, stackOfIdx_idxOfStack, stratifyDepth_init]; rfl
    | inr hbody =>
      cases hbody with | intro insIdx hinsIdx => cases hinsIdx with | intro si hsi =>
        cases mem_stratInstrsFor_spec hA hk M (dedupList M.instrs) insIdx si ins' hsi with
        | inl hp =>
          have hsrc := hp.1
          have hsp := hp.2
          generalize hlbl : ((dedupList M.instrs)[insIdx.val]'insIdx.isLt).lbl = origLbl at hsp
          cases origLbl with
          | op o =>
            cases o with
            | up i =>
              rw [hsp.1, hsrc, hsp.2]; dsimp only
              rw [stratifyDepth_pair, stratifyDepth_pair]
            | down i j =>
              rw [hsp.1, hsrc, hsp.2]; dsimp only
              rw [stratifyDepth_pair, stratifyDepth_pair]
            | drop i x =>
              cases hsp with | intro hx hdx =>
                rw [hdx.1, hsrc, hdx.2]; dsimp only
                rw [stratifyDepth_pair, stratifyDepth_mid]
                have hlt := nodup_not_mem_length_lt M.numPebbles x _ hx (stackOfIdx_nodup M.numPebbles si)
                refine And.intro hlt (And.intro rfl (And.intro (Nat.min_eq_right hlt) ?_))
                intro ins2 hm2 hsrc2
                exact hnoRetMid insIdx si ins2 hm2 hsrc2
            | retrieve x =>
              cases hsp with | intro s' hs' => cases hs' with | intro hseq hreq =>
                cases hreq with | intro hlt hrt =>
                  rw [hrt.1, hsrc, hrt.2]; dsimp only
                  rw [stratifyDepth_pair, stratifyDepth_pair, stackOfIdx_idxOfStack, hseq]
                  exact And.intro rfl rfl
          | posTest tst =>
            rw [hsp.1, hsrc, hsp.2]; dsimp only
            rw [stratifyDepth_pair, stratifyDepth_pair]
          | negTest tst =>
            rw [hsp.1, hsrc, hsp.2]; dsimp only
            rw [stratifyDepth_pair, stratifyDepth_pair]
        | inr hm =>
          have hsrc := hm.1
          cases hm.2.2 with | intro i hi => cases hi with | intro x hx =>
            cases hx.2 with | intro hnot hdst =>
              have hlt := nodup_not_mem_length_lt M.numPebbles x _ hnot (stackOfIdx_nodup M.numPebbles si)
              have hdeq : stratifyDepth M ins'.dst = stratifyDepth M ins'.src := by
                rw [hdst, hsrc, stratifyDepth_pair, stratifyDepth_mid, stackOfIdx_idxOfStack,
                  List.length_cons, Nat.min_eq_right hlt]
              cases hm.2.1 with
              | inl hl => rw [hl]; exact hdeq
              | inr hl => rw [hl]; exact hdeq

/-- `stratifyNPWA` preserves determinism (`M.IsDet -> (stratifyNPWA hA hk M).M.IsDet`). -/
theorem stratifyNPWA_isDet {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    {M : NPWA A k} (hdet : M.IsDet) : (stratifyNPWA hA hk M).M.IsDet := by
  intro i1 i2 hm1 hm2 hsrc hne
  change Membership.mem (stratifyRawNPWA hA hk M).instrs i1 at hm1
  change Membership.mem (stratifyRawNPWA hA hk M).instrs i2 at hm2
  cases (mem_stratifyRawNPWA_instrs hA hk M i1).mp hm1 with
  | inl hi1 =>
    cases (mem_stratifyRawNPWA_instrs hA hk M i2).mp hm2 with
    | inl hi2 =>
      cases hi1 with
      | inl h1 =>
        cases hi2 with
        | inl h2 => exact absurd (h1.trans h2.symm) hne
        | inr h2 => rw [h1, h2]; exact rfl
      | inr h1 =>
        cases hi2 with
        | inl h2 => rw [h1, h2]; exact rfl
        | inr h2 => exact absurd (h1.trans h2.symm) hne
    | inr hb2 =>
      have hs1 : i1.src = stratInitState M.numStates (dedupList M.instrs).length
          (allNodupLists M.numPebbles).length := hi1.elim (fun h => by rw [h]) (fun h => by rw [h])
      cases hb2 with | intro idx2 hidx2 => cases hidx2 with | intro si2 hsi2 =>
        cases mem_stratInstrsFor_spec hA hk M (dedupList M.instrs) idx2 si2 i2 hsi2 with
        | inl hp2 => exact False.elim (stratPairState_ne_init _ si2 (hp2.1.symm.trans (hsrc.symm.trans hs1)))
        | inr hm2' => exact False.elim (stratMidState_ne_init idx2 si2 (hm2'.1.symm.trans (hsrc.symm.trans hs1)))
  | inr hb1 =>
    cases hb1 with | intro idx1 hidx1 => cases hidx1 with | intro si1 hsi1 =>
      cases (mem_stratifyRawNPWA_instrs hA hk M i2).mp hm2 with
      | inl hi2 =>
        have hs2 : i2.src = stratInitState M.numStates (dedupList M.instrs).length
            (allNodupLists M.numPebbles).length := hi2.elim (fun h => by rw [h]) (fun h => by rw [h])
        cases mem_stratInstrsFor_spec hA hk M (dedupList M.instrs) idx1 si1 i1 hsi1 with
        | inl hp1 => exact False.elim (stratPairState_ne_init _ si1 (hp1.1.symm.trans (hsrc.trans hs2)))
        | inr hm1' => exact False.elim (stratMidState_ne_init idx1 si1 (hm1'.1.symm.trans (hsrc.trans hs2)))
      | inr hb2 =>
        cases hb2 with | intro idx2 hidx2 => cases hidx2 with | intro si2 hsi2 =>
          cases mem_stratInstrsFor_spec hA hk M (dedupList M.instrs) idx1 si1 i1 hsi1 with
          | inl hp1 =>
            cases mem_stratInstrsFor_spec hA hk M (dedupList M.instrs) idx2 si2 i2 hsi2 with
            | inr hm2' =>
              exact False.elim (stratPairState_ne_mid _ si1 idx2 si2 (hp1.1.symm.trans (hsrc.trans hm2'.1)))
            | inl hp2 =>
              have hpair := stratPairState_inj (hp1.1.symm.trans (hsrc.trans hp2.1))
              have hsiEq : si1 = si2 := hpair.2
              subst hsiEq
              have horig1Mem : Membership.mem M.instrs ((dedupList M.instrs)[idx1.val]'idx1.isLt) :=
                (mem_dedupList_iff _ M.instrs).mp (List.getElem_mem idx1.isLt)
              have horig2Mem : Membership.mem M.instrs ((dedupList M.instrs)[idx2.val]'idx2.isLt) :=
                (mem_dedupList_iff _ M.instrs).mp (List.getElem_mem idx2.isLt)
              have hidxNe : Not (idx1 = idx2) := fun heq => by
                subst heq
                have hsp1 := hp1.2; have hsp2 := hp2.2
                generalize hlbl : ((dedupList M.instrs)[idx1.val]'idx1.isLt).lbl = ol at hsp1 hsp2
                have hiEq : i1 = i2 := by
                  cases i1 with | mk s1 l1 d1 => cases i2 with | mk s2 l2 d2 =>
                    dsimp only at hsrc hsp1 hsp2; subst hsrc
                    cases ol with
                    | op o =>
                      cases o with
                      | up _ => rw [hsp1.1, hsp2.1, hsp1.2, hsp2.2]
                      | down _ _ => rw [hsp1.1, hsp2.1, hsp1.2, hsp2.2]
                      | drop _ _ =>
                        cases hsp1 with | intro _ h1 => cases hsp2 with | intro _ h2 =>
                          rw [h1.1, h2.1, h1.2, h2.2]
                      | retrieve _ =>
                        cases hsp1 with | intro s1' hs1' => cases hs1' with | intro hq1 hr1 =>
                          cases hr1 with | intro _ ha1 =>
                            cases hsp2 with | intro s2' hs2' => cases hs2' with | intro hq2 hr2 =>
                              cases hr2 with | intro _ ha2 =>
                                have hse : s1' = s2' := (List.cons.inj (hq1.symm.trans hq2)).2
                                subst hse; rw [ha1.1, ha2.1, ha1.2, ha2.2]
                    | posTest _ => rw [hsp1.1, hsp2.1, hsp1.2, hsp2.2]
                    | negTest _ => rw [hsp1.1, hsp2.1, hsp1.2, hsp2.2]
                exact hne hiEq
              have horigNe : Not ((dedupList M.instrs)[idx1.val]'idx1.isLt =
                  (dedupList M.instrs)[idx2.val]'idx2.isLt) := fun heq =>
                hidxNe (Fin.ext (nodup_getElem_inj (nodup_dedupList M.instrs) idx1.isLt idx2.isLt heq))
              have hcomp := hdet _ _ horig1Mem horig2Mem hpair.1 horigNe
              have hsp1 := hp1.2; have hsp2 := hp2.2
              cases hl1 : ((dedupList M.instrs)[idx1.val]'idx1.isLt).lbl <;>
                cases hl2 : ((dedupList M.instrs)[idx2.val]'idx2.isLt).lbl <;>
                simp only [hl1, hl2, PebLabel.IsComplement] at hcomp hsp1 hsp2
              . subst hcomp; rw [hsp1.1, hsp2.1]; exact rfl
              . subst hcomp; rw [hsp1.1, hsp2.1]; exact rfl
          | inr hm1' =>
            cases mem_stratInstrsFor_spec hA hk M (dedupList M.instrs) idx2 si2 i2 hsi2 with
            | inl hp2 =>
              exact False.elim (stratPairState_ne_mid _ si2 idx1 si1 (hp2.1.symm.trans (hsrc.symm.trans hm1'.1)))
            | inr hm2' =>
              have hmid := stratMidState_inj (hm1'.1.symm.trans (hsrc.trans hm2'.1))
              have hiEq : idx1 = idx2 := hmid.1
              have hsiEq : si1 = si2 := hmid.2
              subst hiEq; subst hsiEq
              cases hm1'.2.2 with | intro _ h1 => cases h1 with | intro _ h1 =>
                cases h1.2 with | intro _ hd1 =>
                  cases hm2'.2.2 with | intro _ h2 => cases h2 with | intro _ h2 =>
                    cases h2.2 with | intro _ hd2 =>
                      have hdst : i1.dst = i2.dst := by
                        rw [hd1, hd2]
                        have hxEq : _ = _ := h1.1.symm.trans h2.1
                        cases hxEq; rfl
                      cases hm1'.2.1 with
                      | inl hl1 =>
                        cases hm2'.2.1 with
                        | inl hl2 =>
                          exact absurd (by
                            cases i1; cases i2; dsimp only at hsrc hl1 hl2 hdst
                            rw [hsrc, hl1, hl2, hdst]) hne
                        | inr hl2 => rw [hl1, hl2]; exact rfl
                      | inr hl1 =>
                        cases hm2'.2.1 with
                        | inl hl2 => rw [hl1, hl2]; exact rfl
                        | inr hl2 =>
                          exact absurd (by
                            cases i1; cases i2; dsimp only at hsrc hl1 hl2 hdst
                            rw [hsrc, hl1, hl2, hdst]) hne

/-- Forward single-step simulation from `M` to `stratifyNPWA hA hk M` (taking `>= 1` step). -/
theorem stratifyNPWA_step_fwd {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (M : NPWA A k) (t : RankedTree A)
    {q1 q2 : Fin M.numStates} {u1 u2 : Fin k -> Node t} {s1 : List (Fin M.numPebbles)}
    (hs1 : s1.Nodup) {alpha1 alpha2 beta1 : PebStack t M.numPebbles}
    (hm1 : StackMatch s1 alpha1 beta1)
    (hst : Step M t (Config.mk q1 u1 alpha1) (Config.mk q2 u2 alpha2)) :
    Exists fun s2 : List (Fin M.numPebbles) => Exists fun hs2 : s2.Nodup =>
      Exists fun beta2 : PebStack t M.numPebbles => Exists fun n : Nat =>
        StackMatch s2 alpha2 beta2 /\
        ReachN (stratifyNPWA hA hk M).M t (n + 1)
          (Config.mk (stratPairState (dedupList M.instrs).length q1 (idxOfStack M.numPebbles s1 hs1)) u1 beta1)
          (Config.mk (stratPairState (dedupList M.instrs).length q2 (idxOfStack M.numPebbles s2 hs2)) u2 beta2) := by
  let I0 := dedupList M.instrs
  let si1 := idxOfStack M.numPebbles s1 hs1
  have hs1Eq : stackOfIdx M.numPebbles si1 = s1 := stackOfIdx_idxOfStack M.numPebbles s1 hs1
  cases hst with | intro ins hins =>
    have hmI0 : Membership.mem I0 ins := (mem_dedupList_iff ins M.instrs).mpr hins.1
    let insIdx : Fin I0.length := Fin.mk (findIdxOf ins I0) (findIdxOf_lt ins I0 hmI0)
    have hinsGet : I0[insIdx.val]'insIdx.isLt = ins := getElem_findIdxOf ins I0 hmI0
    have hsrc : ins.src = q1 := hins.2.1.symm
    have hdst : ins.dst = q2 := hins.2.2.1.symm
    have hbody := hins.2.2.2
    have hEmit : forall ins', Membership.mem (stratInstrsFor hA hk M I0 insIdx si1) ins' ->
        Membership.mem (stratifyRawNPWA hA hk M).instrs ins' := fun ins' hm' =>
      (mem_stratifyRawNPWA_instrs hA hk M ins').mpr (Or.inr (Exists.intro insIdx (Exists.intro si1 hm')))
    cases hl : ins.lbl with
    | op o =>
      rw [hl] at hbody
      cases o with
      | up i =>
        dsimp only at hbody
        have hmIns : Membership.mem (stratInstrsFor hA hk M I0 insIdx si1)
            (PebInstr.mk (stratPairState I0.length q1 si1) (.op (.up i)) (stratPairState I0.length q2 si1)) := by
          unfold stratInstrsFor; simp [hinsGet, hl, hsrc, hdst]
        have hstep : Step (stratifyNPWA hA hk M).M t
            (Config.mk (stratPairState I0.length q1 si1) u1 beta1)
            (Config.mk (stratPairState I0.length q2 si1) u2 beta1) :=
          Exists.intro _ (And.intro (hEmit _ hmIns)
            (And.intro rfl (And.intro rfl (And.intro hbody.1 (And.intro hbody.2.1 rfl)))))
        rw [hbody.2.2]
        exact Exists.intro s1 (Exists.intro hs1 (Exists.intro beta1 (Exists.intro 0
          (And.intro hm1 (ReachN.succ hstep (ReachN.zero _))))))
      | down i j =>
        dsimp only at hbody
        have hmIns : Membership.mem (stratInstrsFor hA hk M I0 insIdx si1)
            (PebInstr.mk (stratPairState I0.length q1 si1) (.op (.down i j)) (stratPairState I0.length q2 si1)) := by
          unfold stratInstrsFor; simp [hinsGet, hl, hsrc, hdst]
        have hstep : Step (stratifyNPWA hA hk M).M t
            (Config.mk (stratPairState I0.length q1 si1) u1 beta1)
            (Config.mk (stratPairState I0.length q2 si1) u2 beta1) :=
          Exists.intro _ (And.intro (hEmit _ hmIns)
            (And.intro rfl (And.intro rfl (And.intro hbody.1 (And.intro hbody.2.1 rfl)))))
        rw [hbody.2.2]
        exact Exists.intro s1 (Exists.intro hs1 (Exists.intro beta1 (Exists.intro 0
          (And.intro hm1 (ReachN.succ hstep (ReachN.zero _))))))
      | drop i x =>
        dsimp only at hbody
        have hnotx : Not (Membership.mem s1 x) := by rw [<- stackMatch_alpha_fst hm1]; exact hbody.1
        have hlt := nodup_not_mem_length_lt M.numPebbles x s1 hnotx hs1
        have hs2 : (x :: s1).Nodup := List.nodup_cons.mpr (And.intro hnotx hs1)
        let si2 := idxOfStack M.numPebbles (x :: s1) hs2
        let beta2 := Prod.mk (Fin.mk s1.length hlt) (u1 i) :: beta1
        have hnotB : Not (Membership.mem (beta1.map Prod.fst) (Fin.mk s1.length hlt)) := fun hm => by
          cases List.mem_map.mp hm with | intro pw hpw =>
            have hlt' := stackMatch_beta_lt hm1 pw.1 pw.2 hpw.1
            have := congrArg Fin.val hpw.2; dsimp only at this; omega
        have hm1' : Membership.mem (stratInstrsFor hA hk M I0 insIdx si1)
            (PebInstr.mk (stratPairState I0.length q1 si1) (.op (.drop i (Fin.mk s1.length hlt)))
              (stratMidState M.numStates insIdx si1)) := by
          unfold stratInstrsFor; simp [hinsGet, hl, hsrc, hdst, hs1Eq, hnotx]
        have hm2p : Membership.mem (stratInstrsFor hA hk M I0 insIdx si1)
            (PebInstr.mk (stratMidState M.numStates insIdx si1)
              (.posTest (.lab (Fin.mk 0 hk) (Fin.mk 0 hA))) (stratPairState I0.length q2 si2)) := by
          unfold stratInstrsFor; simp [hinsGet, hl, hsrc, hdst, hs1Eq, hnotx, si2]
        have hm2n : Membership.mem (stratInstrsFor hA hk M I0 insIdx si1)
            (PebInstr.mk (stratMidState M.numStates insIdx si1)
              (.negTest (.lab (Fin.mk 0 hk) (Fin.mk 0 hA))) (stratPairState I0.length q2 si2)) := by
          unfold stratInstrsFor; simp [hinsGet, hl, hsrc, hdst, hs1Eq, hnotx, si2]
        have hstep1 : Step (stratifyNPWA hA hk M).M t
            (Config.mk (stratPairState I0.length q1 si1) u1 beta1)
            (Config.mk (stratMidState M.numStates insIdx si1) u1 beta2) :=
          Exists.intro _ (And.intro (hEmit _ hm1')
            (And.intro rfl (And.intro rfl (And.intro hnotB (And.intro rfl rfl)))))
        have hstep2 : Step (stratifyNPWA hA hk M).M t
            (Config.mk (stratMidState M.numStates insIdx si1) u1 beta2)
            (Config.mk (stratPairState I0.length q2 si2) u1 beta2) := by
          by_cases hlab : nodeLabel t (u1 (Fin.mk 0 hk)) = Fin.mk 0 hA
          . exact Exists.intro _ (And.intro (hEmit _ hm2p)
              (And.intro rfl (And.intro rfl (And.intro hlab (And.intro rfl rfl)))))
          . exact Exists.intro _ (And.intro (hEmit _ hm2n)
              (And.intro rfl (And.intro rfl (And.intro hlab (And.intro rfl rfl)))))
        rw [hbody.2.1, hbody.2.2]
        exact Exists.intro (x :: s1) (Exists.intro hs2 (Exists.intro beta2 (Exists.intro 1
          (And.intro (StackMatch.cons hlt hm1) (ReachN.succ hstep1 (ReachN.succ hstep2 (ReachN.zero _)))))))
      | retrieve x =>
        dsimp only at hbody
        cases hbody.2 with | intro w hw =>
          cases hm1 with
          | nil => cases hw
          | @cons y w0 s' alpha' beta' hlt h' =>
            have hcons := List.cons.inj hw
            have hxy : x = y := (Prod.mk.inj hcons.1).1.symm
            have halphaEq : alpha2 = alpha' := hcons.2.symm
            subst hxy; subst halphaEq
            have hs' : s'.Nodup := (List.nodup_cons.mp hs1).2
            let si2 := idxOfStack M.numPebbles s' hs'
            have hmIns : Membership.mem (stratInstrsFor hA hk M I0 insIdx si1)
                (PebInstr.mk (stratPairState I0.length q1 si1) (.op (.retrieve (Fin.mk s'.length hlt)))
                  (stratPairState I0.length q2 si2)) := by
              unfold stratInstrsFor
              have hRet : stratRetrieveInstr M I0 q1 q2 x si1
                  (stackOfIdx M.numPebbles si1) (stackOfIdx_nodup M.numPebbles si1) =
                  stratRetrieveInstr M I0 q1 q2 x si1 (x :: s') hs1 := by
                have hGen : forall (sA sB : List (Fin M.numPebbles)) (hA' : sA.Nodup) (hB' : sB.Nodup),
                    sA = sB -> stratRetrieveInstr M I0 q1 q2 x si1 sA hA' =
                      stratRetrieveInstr M I0 q1 q2 x si1 sB hB' := fun _ _ _ _ he => by subst he; rfl
                exact hGen _ _ _ _ hs1Eq
              simp only [hinsGet, hl, hsrc, hdst]
              rw [hRet]; unfold stratRetrieveInstr; simp [si2]
            have hstep : Step (stratifyNPWA hA hk M).M t
                (Config.mk (stratPairState I0.length q1 si1) u1 (Prod.mk (Fin.mk s'.length hlt) w0 :: beta'))
                (Config.mk (stratPairState I0.length q2 si2) u1 beta') :=
              Exists.intro _ (And.intro (hEmit _ hmIns)
                (And.intro rfl (And.intro rfl (And.intro rfl (Exists.intro w0 rfl)))))
            rw [hbody.1]
            exact Exists.intro s' (Exists.intro hs' (Exists.intro beta' (Exists.intro 0
              (And.intro h' (ReachN.succ hstep (ReachN.zero _))))))
    | posTest tst =>
      rw [hl] at hbody; dsimp only at hbody
      have hmIns : Membership.mem (stratInstrsFor hA hk M I0 insIdx si1)
          (PebInstr.mk (stratPairState I0.length q1 si1)
            (.posTest (remapPebTest (stackOfIdx M.numPebbles si1) (stackOfIdx_nodup M.numPebbles si1) tst))
            (stratPairState I0.length q2 si1)) := by
        unfold stratInstrsFor; simp [hinsGet, hl, hsrc, hdst]
      have ht' : evalTest t u1 beta1
          (remapPebTest (stackOfIdx M.numPebbles si1) (stackOfIdx_nodup M.numPebbles si1) tst) := by
        have h1 := (stackMatch_evalTest hm1 hs1 u1 tst).mp hbody.1
        have h2 : remapPebTest (stackOfIdx M.numPebbles si1) (stackOfIdx_nodup M.numPebbles si1) tst =
            remapPebTest s1 hs1 tst := by
          cases tst <;> simp only [remapPebTest]
          congr 1; unfold remapPebId
          simp only [hs1Eq]
        rw [h2]; exact h1
      have hstep : Step (stratifyNPWA hA hk M).M t
          (Config.mk (stratPairState I0.length q1 si1) u1 beta1)
          (Config.mk (stratPairState I0.length q2 si1) u1 beta1) :=
        Exists.intro _ (And.intro (hEmit _ hmIns)
          (And.intro rfl (And.intro rfl (And.intro ht' (And.intro rfl rfl)))))
      rw [hbody.2.1, hbody.2.2]
      exact Exists.intro s1 (Exists.intro hs1 (Exists.intro beta1 (Exists.intro 0
        (And.intro hm1 (ReachN.succ hstep (ReachN.zero _))))))
    | negTest tst =>
      rw [hl] at hbody; dsimp only at hbody
      have hmIns : Membership.mem (stratInstrsFor hA hk M I0 insIdx si1)
          (PebInstr.mk (stratPairState I0.length q1 si1)
            (.negTest (remapPebTest (stackOfIdx M.numPebbles si1) (stackOfIdx_nodup M.numPebbles si1) tst))
            (stratPairState I0.length q2 si1)) := by
        unfold stratInstrsFor; simp [hinsGet, hl, hsrc, hdst]
      have ht' : Not (evalTest t u1 beta1
          (remapPebTest (stackOfIdx M.numPebbles si1) (stackOfIdx_nodup M.numPebbles si1) tst)) := by
        have h1 : Not (evalTest t u1 beta1 (remapPebTest s1 hs1 tst)) :=
          fun h => hbody.1 ((stackMatch_evalTest hm1 hs1 u1 tst).mpr h)
        have h2 : remapPebTest (stackOfIdx M.numPebbles si1) (stackOfIdx_nodup M.numPebbles si1) tst =
            remapPebTest s1 hs1 tst := by
          cases tst <;> simp only [remapPebTest]
          congr 1; unfold remapPebId
          simp only [hs1Eq]
        rw [h2]; exact h1
      have hstep : Step (stratifyNPWA hA hk M).M t
          (Config.mk (stratPairState I0.length q1 si1) u1 beta1)
          (Config.mk (stratPairState I0.length q2 si1) u1 beta1) :=
        Exists.intro _ (And.intro (hEmit _ hmIns)
          (And.intro rfl (And.intro rfl (And.intro ht' (And.intro rfl rfl)))))
      rw [hbody.2.1, hbody.2.2]
      exact Exists.intro s1 (Exists.intro hs1 (Exists.intro beta1 (Exists.intro 0
        (And.intro hm1 (ReachN.succ hstep (ReachN.zero _))))))

/-- Backward single-step inversion from `stratifyNPWA hA hk M` back to `M`. -/
theorem stratifyNPWA_step_bwd {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (M : NPWA A k) (t : RankedTree A)
    {q1 : Fin M.numStates} {u1 : Fin k -> Node t} {s1 : List (Fin M.numPebbles)}
    (hs1 : s1.Nodup) {alpha1 beta1 : PebStack t M.numPebbles}
    (hm1 : StackMatch s1 alpha1 beta1)
    {c2 : Config (stratifyNPWA hA hk M).M t}
    (hst : Step (stratifyNPWA hA hk M).M t
      (Config.mk (stratPairState (dedupList M.instrs).length q1 (idxOfStack M.numPebbles s1 hs1)) u1 beta1) c2) :
    (Exists fun q2 : Fin M.numStates => Exists fun s2 : List (Fin M.numPebbles) =>
      Exists fun hs2 : s2.Nodup => Exists fun alpha2 : PebStack t M.numPebbles =>
        Exists fun beta2 : PebStack t M.numPebbles =>
          c2 = Config.mk (M := (stratifyNPWA hA hk M).M)
              (stratPairState (dedupList M.instrs).length q2
              (idxOfStack M.numPebbles s2 hs2)) c2.heads beta2 /\
          StackMatch s2 alpha2 beta2 /\
          Step M t (Config.mk q1 u1 alpha1) (Config.mk q2 c2.heads alpha2)) \/
    (Exists fun insIdx : Fin (dedupList M.instrs).length =>
      Exists fun q2 : Fin M.numStates => Exists fun x : Fin M.numPebbles =>
        Exists fun hx : Not (Membership.mem s1 x) =>
          Exists fun i : Fin k =>
            let hlt := nodup_not_mem_length_lt M.numPebbles x s1 hx hs1
            c2 = Config.mk (M := (stratifyNPWA hA hk M).M)
              (stratMidState M.numStates insIdx (idxOfStack M.numPebbles s1 hs1)) u1
              (Prod.mk (Fin.mk s1.length hlt) (u1 i) :: beta1) /\
            ((dedupList M.instrs)[insIdx.val]'insIdx.isLt).lbl = .op (.drop i x) /\
            ((dedupList M.instrs)[insIdx.val]'insIdx.isLt).dst = q2 /\
            Step M t (Config.mk q1 u1 alpha1) (Config.mk q2 u1 (Prod.mk x (u1 i) :: alpha1))) := by
  let I0 := dedupList M.instrs
  let si1 := idxOfStack M.numPebbles s1 hs1
  have hs1Eq : stackOfIdx M.numPebbles si1 = s1 := stackOfIdx_idxOfStack M.numPebbles s1 hs1
  cases hst with | intro ins' hins' =>
    have hsrc' : ins'.src = stratPairState I0.length q1 si1 := hins'.2.1.symm
    cases (mem_stratifyRawNPWA_instrs hA hk M ins').mp hins'.1 with
    | inl hinit =>
      cases hinit with
      | inl he => rw [he] at hsrc'; exact False.elim (stratPairState_ne_init q1 si1 hsrc'.symm)
      | inr he => rw [he] at hsrc'; exact False.elim (stratPairState_ne_init q1 si1 hsrc'.symm)
    | inr hbody =>
      cases hbody with | intro insIdx hinsIdx => cases hinsIdx with | intro si hsi =>
        cases mem_stratInstrsFor_spec hA hk M I0 insIdx si ins' hsi with
        | inr hmid =>
          exact False.elim (stratPairState_ne_mid q1 si1 insIdx si (hsrc'.symm.trans hmid.1))
        | inl hp =>
          have hpair := stratPairState_inj (hsrc'.symm.trans hp.1)
          have hsiEq : si = si1 := hpair.2.symm
          subst hsiEq
          let orig := I0[insIdx.val]'insIdx.isLt
          have horigMem : Membership.mem M.instrs orig :=
            (mem_dedupList_iff orig M.instrs).mp (List.getElem_mem insIdx.isLt)
          have horigSrc : orig.src = q1 := hpair.1.symm
          have hstepBody := hins'.2.2.2
          have hsp := hp.2
          generalize hlbl : orig.lbl = ol at hsp
          cases ol with
          | op o =>
            cases o with
            | up i =>
              rw [hsp.1] at hstepBody; dsimp only at hstepBody
              refine Or.inl (Exists.intro orig.dst (Exists.intro s1 (Exists.intro hs1
                (Exists.intro alpha1 (Exists.intro beta1 (And.intro ?_ (And.intro hm1 ?_)))))))
              . exact config_ext (hins'.2.2.1.trans hsp.2) rfl hstepBody.2.2
              . refine Exists.intro orig (And.intro horigMem (And.intro horigSrc.symm (And.intro rfl ?_)))
                rw [hlbl]; exact And.intro hstepBody.1 (And.intro hstepBody.2.1 rfl)
            | down i j =>
              rw [hsp.1] at hstepBody; dsimp only at hstepBody
              refine Or.inl (Exists.intro orig.dst (Exists.intro s1 (Exists.intro hs1
                (Exists.intro alpha1 (Exists.intro beta1 (And.intro ?_ (And.intro hm1 ?_)))))))
              . exact config_ext (hins'.2.2.1.trans hsp.2) rfl hstepBody.2.2
              . refine Exists.intro orig (And.intro horigMem (And.intro horigSrc.symm (And.intro rfl ?_)))
                rw [hlbl]; exact And.intro hstepBody.1 (And.intro hstepBody.2.1 rfl)
            | drop i x =>
              cases hsp with | intro hx hdx =>
                rw [hdx.1] at hstepBody; dsimp only at hstepBody
                have hx1 : Not (Membership.mem s1 x) := by rw [<- hs1Eq]; exact hx
                have hnotA : Not (Membership.mem (alpha1.map Prod.fst) x) := by
                  rw [stackMatch_alpha_fst hm1]; exact hx1
                refine Or.inr (Exists.intro insIdx (Exists.intro orig.dst
                  (Exists.intro x (Exists.intro hx1 (Exists.intro i (And.intro ?_
                    (And.intro hlbl (And.intro rfl ?_))))))))
                . refine config_ext (hins'.2.2.1.trans hdx.2) hstepBody.2.1 ?_
                  rw [hstepBody.2.2]; congr 3; rw [hs1Eq]
                . refine Exists.intro orig (And.intro horigMem (And.intro horigSrc.symm (And.intro rfl ?_)))
                  rw [hlbl]; exact And.intro hnotA (And.intro rfl rfl)
            | retrieve x =>
              cases hsp with | intro s' hs' => cases hs' with | intro hseq hreq =>
                cases hreq with | intro hlt hrt =>
                  rw [hrt.1] at hstepBody; dsimp only at hstepBody
                  have hs1cons : s1 = x :: s' := hs1Eq.symm.trans hseq
                  cases hm1 with
                  | nil => cases hs1cons
                  | @cons y w0 s'' alpha' beta' hlt' h' =>
                    have hcons := List.cons.inj hs1cons
                    have hxy : y = x := hcons.1
                    have hs'' : s'' = s' := hcons.2
                    subst hxy; subst hs''
                    cases hstepBody.2 with | intro w1 hw1 =>
                      have hbetaEq : c2.stack = beta' := (List.cons.inj hw1).2.symm
                      have hs'nd : s''.Nodup := (List.nodup_cons.mp hs1).2
                      refine Or.inl (Exists.intro orig.dst (Exists.intro s'' (Exists.intro hs'nd
                        (Exists.intro alpha' (Exists.intro beta' (And.intro ?_ (And.intro h' ?_)))))))
                      . exact config_ext (hins'.2.2.1.trans hrt.2) rfl hbetaEq
                      . refine Exists.intro orig (And.intro horigMem (And.intro horigSrc.symm (And.intro rfl ?_)))
                        rw [hlbl]; exact And.intro hstepBody.1 (Exists.intro w0 rfl)
          | posTest tst =>
            rw [hsp.1] at hstepBody; dsimp only at hstepBody
            have htOrig : evalTest t u1 alpha1 tst := by
              have h1 := hstepBody.1
              have h2 : remapPebTest (stackOfIdx M.numPebbles si1) (stackOfIdx_nodup M.numPebbles si1) tst =
                  remapPebTest s1 hs1 tst := by
                cases tst <;> simp only [remapPebTest]; congr 1; unfold remapPebId; simp only [hs1Eq]
              rw [h2] at h1; exact (stackMatch_evalTest hm1 hs1 u1 tst).mpr h1
            refine Or.inl (Exists.intro orig.dst (Exists.intro s1 (Exists.intro hs1
              (Exists.intro alpha1 (Exists.intro beta1 (And.intro ?_ (And.intro hm1 ?_)))))))
            . exact config_ext (hins'.2.2.1.trans hsp.2) rfl hstepBody.2.2
            . refine Exists.intro orig (And.intro horigMem (And.intro horigSrc.symm (And.intro rfl ?_)))
              rw [hlbl]; exact And.intro htOrig (And.intro hstepBody.2.1 rfl)
          | negTest tst =>
            rw [hsp.1] at hstepBody; dsimp only at hstepBody
            have htOrig : Not (evalTest t u1 alpha1 tst) := by
              have h1 := hstepBody.1
              have h2 : remapPebTest (stackOfIdx M.numPebbles si1) (stackOfIdx_nodup M.numPebbles si1) tst =
                  remapPebTest s1 hs1 tst := by
                cases tst <;> simp only [remapPebTest]; congr 1; unfold remapPebId; simp only [hs1Eq]
              rw [h2] at h1; exact fun h => h1 ((stackMatch_evalTest hm1 hs1 u1 tst).mp h)
            refine Or.inl (Exists.intro orig.dst (Exists.intro s1 (Exists.intro hs1
              (Exists.intro alpha1 (Exists.intro beta1 (And.intro ?_ (And.intro hm1 ?_)))))))
            . exact config_ext (hins'.2.2.1.trans hsp.2) rfl hstepBody.2.2
            . refine Exists.intro orig (And.intro horigMem (And.intro horigSrc.symm (And.intro rfl ?_)))
              rw [hlbl]; exact And.intro htOrig (And.intro hstepBody.2.1 rfl)

/-- Under `StackMatch`, halting coincides between `M` and `stratifyNPWA hA hk M`. -/
theorem stratifyNPWA_halting_iff {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (M : NPWA A k) (t : RankedTree A)
    {q : Fin M.numStates} {u : Fin k -> Node t} {s : List (Fin M.numPebbles)}
    (hs : s.Nodup) {alpha beta : PebStack t M.numPebbles} (hm : StackMatch s alpha beta) :
    IsHalting M t (Config.mk q u alpha) <->
      IsHalting (stratifyNPWA hA hk M).M t
        (Config.mk (stratPairState (dedupList M.instrs).length q (idxOfStack M.numPebbles s hs)) u beta) := by
  constructor
  . intro hh c2 hst
    cases stratifyNPWA_step_bwd hA hk M t hs hm hst with
    | inl h1 =>
      cases h1 with | intro _ h1 => cases h1 with | intro _ h1 => cases h1 with | intro _ h1 =>
        cases h1 with | intro _ h1 => cases h1 with | intro _ h1 => exact hh _ h1.2.2
    | inr h2 =>
      cases h2 with | intro _ h2 => cases h2 with | intro _ h2 => cases h2 with | intro _ h2 =>
        cases h2 with | intro _ h2 => cases h2 with | intro _ h2 => exact hh _ h2.2.2.2
  . intro hh c2 hst
    cases c2 with | mk q2 u2 alpha2 =>
      cases stratifyNPWA_step_fwd hA hk M t hs hm hst with
      | intro s2 hs2 => cases hs2 with | intro hs2' h2 => cases h2 with | intro beta2 h2 =>
        cases h2 with | intro n hn =>
          cases hn.2 with
          | succ hs1 _ => exact hh _ hs1

/-- Exact language equivalence of Step A stack stratification:
`Accepts (stratifyNPWA hA hk M).M t <-> Accepts M t`. -/
theorem stratifyNPWA_accepts_iff {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (M : NPWA A k) (t : RankedTree A) :
    Accepts (stratifyNPWA hA hk M).M t <-> Accepts M t := by
  let S := stratifyNPWA hA hk M
  let I0 := dedupList M.instrs
  let idxNil := idxOfStack M.numPebbles [] List.nodup_nil
  constructor
  . intro hacc
    cases hacc with | intro cFinal hcF =>
      cases reachN_of_reach hcF.1 with | intro n0 hn0 =>
        cases hn0 with
        | zero _ =>
          have hna := S.init_not_acc
          have ha : S.M.acc S.M.init = true := hcF.2.2.2.2
          rw [hna] at ha; cases ha
        | @succ n1 _ c1 _ hst0 hrest0 =>
          have hc1Eq : c1 = Config.mk (M := S.M) (stratPairState I0.length M.init idxNil)
              (rootTuple t k) [] := by
            cases hst0 with | intro ins0 hins0 =>
              have hsrc0 : ins0.src = stratInitState M.numStates I0.length
                  (allNodupLists M.numPebbles).length := hins0.2.1.symm
              cases (mem_stratifyRawNPWA_instrs hA hk M ins0).mp hins0.1 with
              | inl hinit =>
                cases hinit with
                | inl he =>
                  have hst := hins0.2; rw [he] at hst
                  cases c1 with | mk s1' h1' st1' =>
                    have hsEq : s1' = stratPairState I0.length M.init idxNil := hst.2.1
                    have hhEq : h1' = rootTuple t k := hst.2.2.2.1
                    have hstEq : st1' = [] := hst.2.2.2.2
                    rw [hsEq, hhEq, hstEq]
                | inr he =>
                  have hst := hins0.2; rw [he] at hst
                  cases c1 with | mk s1' h1' st1' =>
                    have hsEq : s1' = stratPairState I0.length M.init idxNil := hst.2.1
                    have hhEq : h1' = rootTuple t k := hst.2.2.2.1
                    have hstEq : st1' = [] := hst.2.2.2.2
                    rw [hsEq, hhEq, hstEq]
              | inr hbody =>
                cases hbody with | intro i0 hi0 => cases hi0 with | intro si0 hsi0 =>
                  cases mem_stratInstrsFor_spec hA hk M I0 i0 si0 ins0 hsi0 with
                  | inl hp => exact False.elim (stratPairState_ne_init _ si0 (hp.1.symm.trans hsrc0))
                  | inr hm => exact False.elim (stratMidState_ne_init i0 si0 (hm.1.symm.trans hsrc0))
          rw [hc1Eq] at hrest0
          suffices forall (m : Nat) (n : Nat), n <= m ->
              forall (q1 : Fin M.numStates) (u1 : Fin k -> Node t)
                (s1 : List (Fin M.numPebbles)) (hs1 : s1.Nodup)
                (alpha1 beta1 : PebStack t M.numPebbles),
                StackMatch s1 alpha1 beta1 ->
                ReachN S.M t n (Config.mk (stratPairState I0.length q1 (idxOfStack M.numPebbles s1 hs1)) u1 beta1)
                  cFinal ->
                Exists fun cM : Config M t => Reach M t (Config.mk q1 u1 alpha1) cM /\
                  IsAcceptingConfig M t cM by
            exact this n1 n1 (Nat.le_refl n1) M.init (rootTuple t k) [] List.nodup_nil [] []
              StackMatch.nil hrest0
          intro m
          induction m with
          | zero =>
            intro n hle q1 u1 s1 hs1 alpha1 beta1 hm1 hr
            have hn0 : n = 0 := Nat.eq_zero_of_le_zero hle
            subst hn0
            cases hr with
            | zero _ =>
              have hbeta : beta1 = [] := hcF.2.2.2.1
              have hslen : s1.length = 0 := (stackMatch_beta_length hm1).symm.trans (by rw [hbeta]; rfl)
              have hsNil : s1 = [] := List.eq_nil_of_length_eq_zero hslen
              subst hsNil
              cases hm1 with
              | nil =>
                have hacc1 := hcF.2.2.2.2
                dsimp only [S, stratifyNPWA] at hacc1
                rw [stratifyRawNPWA_acc_pair, stackOfIdx_idxOfStack] at hacc1
                simp only [decide_true, Bool.and_true] at hacc1
                exact Exists.intro (Config.mk q1 u1 []) (And.intro (RTC.refl _)
                  (And.intro ((stratifyNPWA_halting_iff hA hk M t hs1 StackMatch.nil).mpr hcF.2.1)
                    (And.intro hcF.2.2.1 (And.intro rfl hacc1))))
          | succ m' ih =>
            intro n hle q1 u1 s1 hs1 alpha1 beta1 hm1 hr
            cases hr with
            | zero _ =>
              have hbeta : beta1 = [] := hcF.2.2.2.1
              have hslen : s1.length = 0 := (stackMatch_beta_length hm1).symm.trans (by rw [hbeta]; rfl)
              have hsNil : s1 = [] := List.eq_nil_of_length_eq_zero hslen
              subst hsNil
              cases hm1 with
              | nil =>
                have hacc1 := hcF.2.2.2.2
                dsimp only [S, stratifyNPWA] at hacc1
                rw [stratifyRawNPWA_acc_pair, stackOfIdx_idxOfStack] at hacc1
                simp only [decide_true, Bool.and_true] at hacc1
                exact Exists.intro (Config.mk q1 u1 []) (And.intro (RTC.refl _)
                  (And.intro ((stratifyNPWA_halting_iff hA hk M t hs1 StackMatch.nil).mpr hcF.2.1)
                    (And.intro hcF.2.2.1 (And.intro rfl hacc1))))
            | @succ n' _ cMid _ hst hrest =>
              cases stratifyNPWA_step_bwd hA hk M t hs1 hm1 hst with
              | inl hdirect =>
                cases hdirect with | intro q2 h1 => cases h1 with | intro s2 h1 =>
                  cases h1 with | intro hs2 h1 => cases h1 with | intro alpha2 h1 =>
                    cases h1 with | intro beta2 h1 =>
                      rw [h1.1] at hrest
                      cases ih n' (by omega) q2 cMid.heads s2 hs2 alpha2 beta2 h1.2.1 hrest with
                      | intro cM hcM =>
                        exact Exists.intro cM (And.intro (RTC.step h1.2.2 hcM.1) hcM.2)
              | inr hdrop =>
                cases hdrop with | intro insIdx h1 => cases h1 with | intro q2 h1 =>
                  cases h1 with | intro x h1 => cases h1 with | intro hx h1 =>
                    cases h1 with | intro i h1 =>
                      rw [h1.1] at hrest
                      cases hrest with
                      | zero _ =>
                        have ha := hcF.2.2.2.2
                        dsimp only [S, stratifyNPWA, stratifyRawNPWA, stratMidState] at ha
                        have hnz : Not (1 + M.numStates * (allNodupLists M.numPebbles).length +
                            insIdx.val * (allNodupLists M.numPebbles).length +
                            (idxOfStack M.numPebbles s1 hs1).val = 0) := by omega
                        have hge : Not (1 + M.numStates * (allNodupLists M.numPebbles).length +
                            insIdx.val * (allNodupLists M.numPebbles).length +
                            (idxOfStack M.numPebbles s1 hs1).val <
                            1 + M.numStates * (allNodupLists M.numPebbles).length) := by omega
                        simp only [hnz, hge, dite_false] at ha; cases ha
                      | @succ n'' _ cAfter _ hstMid hrestMid =>
                        have hlt := nodup_not_mem_length_lt M.numPebbles x s1 hx hs1
                        have hs2 : (x :: s1).Nodup := List.nodup_cons.mpr (And.intro hx hs1)
                        have hcAfterEq : cAfter = Config.mk (M := S.M)
                            (stratPairState I0.length q2 (idxOfStack M.numPebbles (x :: s1) hs2))
                            u1 (Prod.mk (Fin.mk s1.length hlt) (u1 i) :: beta1) := by
                          cases hstMid with | intro insM hinsM =>
                            have hsrcM : insM.src = stratMidState M.numStates insIdx
                                (idxOfStack M.numPebbles s1 hs1) := hinsM.2.1.symm
                            cases (mem_stratifyRawNPWA_instrs hA hk M insM).mp hinsM.1 with
                            | inl hinit =>
                              cases hinit with
                              | inl he => rw [he] at hsrcM; exact False.elim (stratMidState_ne_init _ _ hsrcM.symm)
                              | inr he => rw [he] at hsrcM; exact False.elim (stratMidState_ne_init _ _ hsrcM.symm)
                            | inr hbody =>
                              cases hbody with | intro iM hiM => cases hiM with | intro siM hsiM =>
                                cases mem_stratInstrsFor_spec hA hk M I0 iM siM insM hsiM with
                                | inl hp =>
                                  exact False.elim (stratPairState_ne_mid _ siM insIdx _ (hp.1.symm.trans hsrcM))
                                | inr hm =>
                                  have hmi := stratMidState_inj (hm.1.symm.trans hsrcM)
                                  have hiEq : iM = insIdx := hmi.1
                                  have hsiEq : siM = idxOfStack M.numPebbles s1 hs1 := hmi.2
                                  subst hiEq; subst hsiEq
                                  cases hm.2.2 with | intro i' hi' => cases hi' with | intro x' hx' =>
                                    cases hx'.2 with | intro hx'not hdstM =>
                                      have hdropEq : PebOp.drop i' x' = PebOp.drop i x :=
                                        PebLabel.op.inj (hx'.1.symm.trans h1.2.1)
                                      have hxEq : x' = x := (PebOp.drop.inj hdropEq).2
                                      have hdstEq : insM.dst = stratPairState I0.length q2
                                          (idxOfStack M.numPebbles (x :: s1) hs2) := by
                                        rw [hdstM, h1.2.2.1]; congr 1
                                        have hS := stackOfIdx_idxOfStack M.numPebbles s1 hs1
                                        have hGen : forall (a b : List (Fin M.numPebbles))
                                            (ha' : a.Nodup) (hb' : b.Nodup), a = b ->
                                            idxOfStack M.numPebbles a ha' = idxOfStack M.numPebbles b hb' :=
                                          fun _ _ _ _ he => by subst he; rfl
                                        exact hGen _ _ _ _ (by rw [hxEq, hS])
                                      have hsb := hinsM.2.2.2
                                      cases hm.2.1 with
                                      | inl hl =>
                                        rw [hl] at hsb; dsimp only at hsb
                                        exact config_ext (hinsM.2.2.1.trans hdstEq) hsb.2.1 hsb.2.2
                                      | inr hl =>
                                        rw [hl] at hsb; dsimp only at hsb
                                        exact config_ext (hinsM.2.2.1.trans hdstEq) hsb.2.1 hsb.2.2
                        rw [hcAfterEq] at hrestMid
                        cases ih n'' (by omega) q2 u1 (x :: s1) hs2
                            (Prod.mk x (u1 i) :: alpha1)
                            (Prod.mk (Fin.mk s1.length hlt) (u1 i) :: beta1)
                            (StackMatch.cons hlt hm1) hrestMid with
                        | intro cM hcM =>
                          exact Exists.intro cM (And.intro (RTC.step h1.2.2.2 hcM.1) hcM.2)
  . intro hacc
    cases hacc with | intro cFinal hcF =>
      have hInitStep : Step S.M t (initConfig S.M t)
          (Config.mk (stratPairState I0.length M.init idxNil) (rootTuple t k) []) := by
        by_cases hlab : nodeLabel t (rootNode t) = Fin.mk 0 hA
        . refine Exists.intro (PebInstr.mk (stratInitState M.numStates I0.length
              (allNodupLists M.numPebbles).length) (.posTest (.lab (Fin.mk 0 hk) (Fin.mk 0 hA)))
              (stratPairState I0.length M.init idxNil))
            (And.intro ((mem_stratifyRawNPWA_instrs hA hk M _).mpr (Or.inl (Or.inl rfl)))
              (And.intro rfl (And.intro rfl (And.intro hlab (And.intro rfl rfl)))))
        . refine Exists.intro (PebInstr.mk (stratInitState M.numStates I0.length
              (allNodupLists M.numPebbles).length) (.negTest (.lab (Fin.mk 0 hk) (Fin.mk 0 hA)))
              (stratPairState I0.length M.init idxNil))
            (And.intro ((mem_stratifyRawNPWA_instrs hA hk M _).mpr (Or.inl (Or.inr rfl)))
              (And.intro rfl (And.intro rfl (And.intro hlab (And.intro rfl rfl)))))
      have hSim : forall c1 c2 : Config M t, Reach M t c1 c2 ->
          forall (s1 : List (Fin M.numPebbles)) (hs1 : s1.Nodup) (beta1 : PebStack t M.numPebbles),
            StackMatch s1 c1.stack beta1 ->
            Exists fun s2 : List (Fin M.numPebbles) => Exists fun hs2 : s2.Nodup =>
              Exists fun beta2 : PebStack t M.numPebbles =>
                StackMatch s2 c2.stack beta2 /\
                Reach S.M t
                  (Config.mk (stratPairState I0.length c1.state (idxOfStack M.numPebbles s1 hs1)) c1.heads beta1)
                  (Config.mk (stratPairState I0.length c2.state (idxOfStack M.numPebbles s2 hs2)) c2.heads beta2) := by
        intro c1 c2 hr
        induction hr with
        | refl c =>
          intro s1 hs1 beta1 hm1
          exact Exists.intro s1 (Exists.intro hs1 (Exists.intro beta1 (And.intro hm1 (RTC.refl _))))
        | @step ca cb cc hst _ ih =>
          intro s1 hs1 beta1 hm1
          cases ca with | mk qa ua aa => cases cb with | mk qb ub ab =>
            cases stratifyNPWA_step_fwd hA hk M t hs1 hm1 hst with
            | intro s2 h2 => cases h2 with | intro hs2 h2 => cases h2 with | intro beta2 h2 =>
              cases h2 with | intro n hn =>
                cases ih s2 hs2 beta2 hn.1 with
                | intro s3 h3 => cases h3 with | intro hs3 h3 => cases h3 with | intro beta3 h3 =>
                  exact Exists.intro s3 (Exists.intro hs3 (Exists.intro beta3
                    (And.intro h3.1 (RTC.trans (reach_of_reachN hn.2) h3.2))))
      cases hSim (initConfig M t) cFinal hcF.1 [] List.nodup_nil [] StackMatch.nil with
      | intro s2 h2 => cases h2 with | intro hs2 h2 => cases h2 with | intro beta2 h2 =>
        have hs2Nil : s2 = [] := by
          have := stackMatch_alpha_fst h2.1; rw [hcF.2.2.2.1] at this; exact this.symm
        subst hs2Nil
        have hbeta2Nil : beta2 = [] := by
          have hlen := stackMatch_beta_length h2.1; exact List.eq_nil_of_length_eq_zero hlen
        subst hbeta2Nil
        refine Exists.intro (Config.mk (stratPairState I0.length cFinal.state
            (idxOfStack M.numPebbles [] hs2)) cFinal.heads [])
          (And.intro (RTC.step hInitStep h2.2) (And.intro ?_ (And.intro hcF.2.2.1 (And.intro rfl ?_))))
        . exact (stratifyNPWA_halting_iff hA hk M t hs2 h2.1).mp hcF.2.1
        . dsimp only [S, stratifyNPWA]
          rw [stratifyRawNPWA_acc_pair, stackOfIdx_idxOfStack]
          simp [hcF.2.2.2.2]


/-- Boolean check whether instruction `ins` can fire from `(ins.src, rootTuple t k, [])` on a tree
whose root is labeled `sigma`. -/
def instrEnabledAtRoot {A : RankedAlphabet} {k S P : Nat}
    (ins : PebInstr A k S P) (sigma : Fin A.numSyms) : Bool :=
  match ins.lbl with
  | .op (.up _) => false
  | .op (.down _ j) => decide (j.val < A.rank sigma)
  | .op (.drop _ _) => true
  | .op (.retrieve _) => false
  | .posTest (.lab _ tau) => decide (sigma = tau)
  | .negTest (.lab _ tau) => decide (Not (sigma = tau))
  | .posTest (.peb _ _) => false
  | .negTest (.peb _ _) => true
  | .posTest (.chno _ _) => false
  | .negTest (.chno _ _) => true

/-- Boolean check whether state `q` halts at `(rootTuple t k, [])` on a tree with root label `sigma`. -/
def haltingAtRootOnLabel {A : RankedAlphabet} {k : Nat} (M : NPWA A k)
    (q : Fin M.numStates) (sigma : Fin A.numSyms) : Bool :=
  M.instrs.all fun ins => !(decide (ins.src = q)) || !(instrEnabledAtRoot ins sigma)

/-- Exact characterization of when a single instruction can fire at `(q, rootTuple t k, [])`. -/
theorem stepInstr_at_root_iff {A : RankedAlphabet} {k : Nat} (M : NPWA A k) (t : RankedTree A)
    (ins : PebInstr A k M.numStates M.numPebbles) (q : Fin M.numStates) :
    (Exists fun c2 : Config M t => StepInstr M t ins (Config.mk q (rootTuple t k) []) c2) <->
      (ins.src = q /\ instrEnabledAtRoot ins t.rootLabel = true) := by
  have hrl : forall i : Fin k, nodeLabel t (rootTuple t k i) = t.rootLabel := fun _ => by
    unfold nodeLabel rootTuple rootNode; cases t; rfl
  have hc0 : forall i : Fin k, childNo (rootTuple t k i) = 0 := fun _ =>
    (childNo_eq_zero_iff (rootNode t)).mpr rfl
  have hpar : forall i : Fin k, parentNode? t (rootTuple t k i) = none := fun _ =>
    (parentNode?_eq_none_iff t (rootNode t)).mpr rfl
  unfold StepInstr instrEnabledAtRoot
  cases hl : ins.lbl with
  | op o =>
    cases o with
    | up i =>
      simp only [hpar, Bool.false_eq_true, and_false, iff_false]
      intro h; cases h with | intro _ hc => cases hc.2.2.1
    | down i j =>
      simp only [decide_eq_true_eq]
      constructor
      . intro h
        cases h with | intro c2 hc2 =>
          refine And.intro hc2.1.symm ?_
          have hch := (childNode?_eq_some_iff t (rootNode t) (c2.heads i) j).mp hc2.2.2.1
          have hval : validPath t ([] ++ [j.val]) = true := by
            have hp := (c2.heads i).property; rw [hch, rootNode_val] at hp; exact hp
          cases (validPath_append_singleton_iff t [] j.val).mp hval with
          | intro _ hjlt => simpa [subtreeAt_nil] using hjlt
      . intro h
        have hv : validPath t ((rootNode t).val ++ [j.val]) = true := by
          rw [rootNode_val]
          exact (validPath_append_singleton_iff t [] j.val).mpr
            (Exists.intro (validPath_nil t) (by simpa [subtreeAt_nil] using h.2))
        let chNode : Node t := Subtype.mk ((rootNode t).val ++ [j.val]) hv
        refine Exists.intro (Config.mk ins.dst (updateHead (rootTuple t k) i chNode) [])
          (And.intro h.1.symm (And.intro rfl (And.intro ?_ (And.intro ?_ rfl))))
        . unfold updateHead; simp only [ite_true]
          exact (childNode?_eq_some_iff t (rootNode t) chNode j).mpr rfl
        . intro h' hne; unfold updateHead; simp [hne]
    | drop i x =>
      simp only [List.map_nil, List.not_mem_nil, not_false_eq_true, true_and, and_true]
      constructor
      . intro h; cases h with | intro _ hc => exact hc.1.symm
      . intro h
        exact Exists.intro (Config.mk ins.dst (rootTuple t k) [Prod.mk x (rootTuple t k i)])
          (And.intro h.symm (And.intro rfl (And.intro rfl rfl)))
    | retrieve x =>
      simp only [Bool.false_eq_true, and_false, iff_false]
      intro h; cases h with | intro _ hc => cases hc.2.2.2 with | intro _ hw => cases hw
  | posTest tst =>
    cases tst with
    | lab i tau =>
      simp only [evalTest, hrl, decide_eq_true_eq]
      constructor
      . intro h; cases h with | intro _ hc => exact And.intro hc.1.symm hc.2.2.1
      . intro h; exact Exists.intro (Config.mk ins.dst (rootTuple t k) [])
          (And.intro h.1.symm (And.intro rfl (And.intro h.2 (And.intro rfl rfl))))
    | peb i x =>
      simp only [evalTest, List.not_mem_nil, false_and, and_false, Bool.false_eq_true, iff_false]
      intro h; cases h with | intro _ hc => exact hc
    | chno i j =>
      simp only [evalTest, hc0, Bool.false_eq_true, and_false, iff_false]
      intro h; cases h with | intro _ hc => exact Nat.succ_ne_zero j.val hc.2.2.1.symm
  | negTest tst =>
    cases tst with
    | lab i tau =>
      simp only [evalTest, hrl, decide_eq_true_eq]
      constructor
      . intro h; cases h with | intro _ hc => exact And.intro hc.1.symm hc.2.2.1
      . intro h; exact Exists.intro (Config.mk ins.dst (rootTuple t k) [])
          (And.intro h.1.symm (And.intro rfl (And.intro h.2 (And.intro rfl rfl))))
    | peb i x =>
      simp only [evalTest, List.not_mem_nil, not_false_eq_true, true_and, and_true]
      constructor
      . intro h; cases h with | intro _ hc => exact hc.1.symm
      . intro h; exact Exists.intro (Config.mk ins.dst (rootTuple t k) [])
          (And.intro h.symm (And.intro rfl (And.intro rfl rfl)))
    | chno i j =>
      simp only [evalTest, hc0, and_true]
      constructor
      . intro h; cases h with | intro _ hc => exact hc.1.symm
      . intro h; exact Exists.intro (Config.mk ins.dst (rootTuple t k) [])
          (And.intro h.symm (And.intro rfl (And.intro (fun he => Nat.succ_ne_zero j.val he.symm)
            (And.intro rfl rfl))))

/-- Exact characterization of halting at `(q, rootTuple t k, [])` via `haltingAtRootOnLabel`. -/
theorem isHalting_at_root_iff {A : RankedAlphabet} {k : Nat} (M : NPWA A k) (t : RankedTree A)
    (q : Fin M.numStates) :
    IsHalting M t (Config.mk q (rootTuple t k) []) <-> haltingAtRootOnLabel M q t.rootLabel = true := by
  unfold IsHalting Step haltingAtRootOnLabel
  rw [List.all_eq_true]
  constructor
  . intro hh ins hm
    cases heq : decide (ins.src = q) with
    | false => simp
    | true =>
      have hsrc : ins.src = q := of_decide_eq_true heq
      cases hen : instrEnabledAtRoot ins t.rootLabel with
      | false => simp
      | true =>
        cases (stepInstr_at_root_iff M t ins q).mpr (And.intro hsrc hen) with
        | intro c2 hc2 => exact False.elim (hh c2 (Exists.intro ins (And.intro hm hc2)))
  . intro hall c2 hst
    cases hst with | intro ins hins =>
      have hi := hall ins hins.1
      have h2 := (stepInstr_at_root_iff M t ins q).mp (Exists.intro c2 hins.2)
      simp only [h2.1, h2.2, decide_true, Bool.not_true, Bool.false_or] at hi
      cases hi

/-! ## Section 3: Negative Control for Naive Accepting-State Deletion & Guarded Normalization -/

/-- Naive (unsound) normalization that deletes every outgoing instruction from accepting states. -/
def naiveDeleteAccOutgoing {A : RankedAlphabet} {k : Nat} (M : NPWA A k) : NPWA A k where
  numStates := M.numStates
  numPebbles := M.numPebbles
  init := M.init
  acc := M.acc
  instrs := M.instrs.filter fun ins => !(M.acc ins.src)

/-- Concrete 2-state deterministic 1-head 0-pebble counterexample automaton over `abcAlphabet`:
steps down to left child (`0 -> 1`), then steps back up to root (`1 -> 1`), where `up` is
disabled and state `1` halts and accepts. -/
def naiveDeleteCEAutomaton : NPWA abcAlphabet 1 where
  numStates := 2
  numPebbles := 0
  init := Fin.mk 0 (by decide)
  acc := fun q => decide (q.val = 1)
  instrs :=
    [ PebInstr.mk (Fin.mk 0 (by decide)) (.op (.down ex32Head0 leftIdx)) (Fin.mk 1 (by decide)),
      PebInstr.mk (Fin.mk 1 (by decide)) (.op (.up ex32Head0)) (Fin.mk 1 (by decide)) ]

/-- `naiveDeleteCEAutomaton` is deterministic (`IsDet`). -/
theorem naiveDeleteCEAutomaton_isDet : naiveDeleteCEAutomaton.IsDet :=
  naiveDeleteCEAutomaton.isDet_of_isDetBool (by decide)

/-- Negative control: deleting outgoing instructions from accepting states is UNSOUND on
`naiveDeleteCEAutomaton` and `c(a, a)`: the original automaton accepts `c(a, a)`, while
`naiveDeleteAccOutgoing` halts at the left child and rejects `c(a, a)`. -/
theorem naiveDeleteAccOutgoing_unsound :
    naiveDeleteCEAutomaton.IsDet /\
    Accepts naiveDeleteCEAutomaton (treeC treeA treeA) /\
    Not (Accepts (naiveDeleteAccOutgoing naiveDeleteCEAutomaton) (treeC treeA treeA)) := by
  let t := treeC treeA treeA
  let rt : Node t := rootNode t
  let lNode : Node t := Subtype.mk [0] (by decide)
  have h0only : forall h : Fin 1, Not (h = ex32Head0) -> False :=
    fun h hne => hne (Fin.ext (by dsimp only [ex32Head0]; have := h.isLt; omega))
  have hDown : Step naiveDeleteCEAutomaton t
      (Config.mk (Fin.mk 0 (by decide)) (fun _ => rt) [])
      (Config.mk (Fin.mk 1 (by decide)) (fun _ => lNode) []) :=
    Exists.intro (PebInstr.mk (Fin.mk 0 (by decide)) (.op (.down ex32Head0 leftIdx)) (Fin.mk 1 (by decide)))
      (And.intro (by unfold naiveDeleteCEAutomaton; decide)
        (And.intro rfl (And.intro rfl (And.intro ((childNode?_eq_some_iff t rt lNode leftIdx).mpr rfl)
          (And.intro (fun h hh => False.elim (h0only h hh)) rfl)))))
  have hUp : Step naiveDeleteCEAutomaton t
      (Config.mk (Fin.mk 1 (by decide)) (fun _ => lNode) [])
      (Config.mk (Fin.mk 1 (by decide)) (fun _ => rt) []) :=
    Exists.intro (PebInstr.mk (Fin.mk 1 (by decide)) (.op (.up ex32Head0)) (Fin.mk 1 (by decide)))
      (And.intro (by unfold naiveDeleteCEAutomaton; decide)
        (And.intro rfl (And.intro rfl (And.intro ((parentNode?_eq_some_iff t lNode rt).mpr (Exists.intro leftIdx rfl))
          (And.intro (fun h hh => False.elim (h0only h hh)) rfl)))))
  have hHaltRoot : IsHalting naiveDeleteCEAutomaton t
      (Config.mk (Fin.mk 1 (by decide)) (fun _ => rt) []) := by
    change IsHalting naiveDeleteCEAutomaton t (Config.mk (Fin.mk 1 (by decide)) (rootTuple t 1) [])
    rw [isHalting_at_root_iff]; decide
  refine And.intro naiveDeleteCEAutomaton_isDet (And.intro ?_ ?_)
  . exact Exists.intro (Config.mk (Fin.mk 1 (by decide)) (fun _ => rt) [])
      (And.intro (RTC.step hDown (RTC.of_rel hUp)) (And.intro hHaltRoot (And.intro rfl (And.intro rfl rfl))))
  . intro hacc
    let Md := naiveDeleteAccOutgoing naiveDeleteCEAutomaton
    have hDetD : Md.IsDet := Md.isDet_of_isDetBool (by decide)
    have hDownD : Step Md t
        (Config.mk (Fin.mk 0 (by decide)) (fun _ => rt) [])
        (Config.mk (Fin.mk 1 (by decide)) (fun _ => lNode) []) :=
      Exists.intro (PebInstr.mk (Fin.mk 0 (by decide)) (.op (.down ex32Head0 leftIdx)) (Fin.mk 1 (by decide)))
        (And.intro (by unfold Md naiveDeleteAccOutgoing naiveDeleteCEAutomaton; decide)
          (And.intro rfl (And.intro rfl (And.intro ((childNode?_eq_some_iff t rt lNode leftIdx).mpr rfl)
            (And.intro (fun h hh => False.elim (h0only h hh)) rfl)))))
    have hHaltD : IsHalting Md t (Config.mk (Fin.mk 1 (by decide)) (fun _ => lNode) []) := by
      intro c' hst
      cases hst with | intro ins hins =>
        have hmem : ins =
            PebInstr.mk (Fin.mk 0 (by decide)) (.op (.down ex32Head0 leftIdx)) (Fin.mk 1 (by decide)) := by
          have hm := hins.1
          simp [Md, naiveDeleteAccOutgoing, naiveDeleteCEAutomaton] at hm
          exact List.mem_singleton.mp hm
        have hsrc := hins.2.1; rw [hmem] at hsrc; cases hsrc
    cases hacc with | intro c hc =>
      have heq := reach_halting_unique hDetD t hc.1 hc.2.1 (RTC.of_rel hDownD) hHaltD
      have hhd := hc.2.2.1; rw [heq] at hhd
      have h0 := congrArg (fun f : Fin 1 -> Node t => (f ex32Head0).val) hhd
      cases h0

/-- Stack-length invariant for any `PreStratifiedNPWA`: reachable configurations from `initConfig`
have stack length equal to `S.depth c.state`. -/
theorem preStrat_reach_stack_length {A : RankedAlphabet} {k : Nat} (S : PreStratifiedNPWA A k)
    (t : RankedTree A) {c1 c2 : Config S.M t} (hr : Reach S.M t c1 c2) :
    c1.stack.length = S.depth c1.state -> c2.stack.length = S.depth c2.state := by
  induction hr with
  | refl _ => intro h; exact h
  | @step ca cb cc hst _ ih =>
    intro hlen; apply ih
    cases hst with | intro ins hins =>
      have hsp := S.instr_strat ins hins.1
      have hsrc : ca.state = ins.src := hins.2.1
      have hdst : cb.state = ins.dst := hins.2.2.1
      have hsb := hins.2.2.2
      cases hl : ins.lbl with
      | op o =>
        rw [hl] at hsp hsb
        cases o with
        | up _ | down _ _ => rw [hsb.2.2, hdst, hsp, <- hsrc, hlen]
        | drop _ _ => rw [hsb.2.2, List.length_cons, hdst, hsp.2.2.1, <- hsrc, hlen]
        | retrieve _ =>
          cases hsb.2 with | intro w hw =>
            rw [hw, List.length_cons] at hlen; rw [hsrc, hsp.1] at hlen; rw [hdst]; omega
      | posTest _ | negTest _ => rw [hl] at hsp hsb; rw [hsb.2.2, hdst, hsp, <- hsrc, hlen]

/-- State index constructors for guarded nondeterministic root-accept normalization (`normalizeNDet`). -/
def nndOrig {NS : Nat} (k mr : Nat) (q : Fin NS) : Fin (NS + k * mr + 2) :=
  Fin.mk q.val (by have := q.isLt; omega)

/-- Root-check chain state `idx <= k * mr` in `normalizeNDet`. -/
def nndRoot (NS k mr : Nat) (idx : Fin (k * mr + 1)) : Fin (NS + k * mr + 2) :=
  Fin.mk (NS + idx.val) (by have := idx.isLt; omega)

/-- Unique halting accepting state `q_acc_final` in `normalizeNDet`. -/
def nndAcc (NS k mr : Nat) : Fin (NS + k * mr + 2) :=
  Fin.mk (NS + k * mr + 1) (by omega)

/-- Root-check chain instructions verifying `forall h j, ~chno_{h, j}` then taking a 1-step `nop`
to `nndAcc`. -/
def nndRootInstrs {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k) (NS P : Nat) :
    List (PebInstr A k (NS + k * A.maxRank + 2) P) :=
  let R := k * A.maxRank
  let h0 : Fin k := Fin.mk 0 hk
  let s0 : Fin A.numSyms := Fin.mk 0 hA
  let chain :=
    if hmr : 0 < A.maxRank then
      (List.finRange R).map fun idx =>
        let h : Fin k := Fin.mk (idx.val / A.maxRank)
          (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm k A.maxRank)))
        let j : Fin A.maxRank := Fin.mk (idx.val % A.maxRank) (Nat.mod_lt _ hmr)
        PebInstr.mk (nndRoot NS k A.maxRank (Fin.mk idx.val (Nat.lt_succ_of_lt idx.isLt)))
          (.negTest (.chno h j))
          (nndRoot NS k A.maxRank (Fin.mk (idx.val + 1) (Nat.succ_lt_succ idx.isLt)))
    else []
  chain ++
    [ PebInstr.mk (nndRoot NS k A.maxRank (Fin.mk R (Nat.lt_succ_self R)))
        (.posTest (.lab h0 s0)) (nndAcc NS k A.maxRank),
      PebInstr.mk (nndRoot NS k A.maxRank (Fin.mk R (Nat.lt_succ_self R)))
        (.negTest (.lab h0 s0)) (nndAcc NS k A.maxRank) ]

/-- Instruction list for guarded nondeterministic root-accept normalizer `normalizeNDet`. -/
def normalizeNDetInstrs {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (S : PreStratifiedNPWA A k) :
    List (PebInstr A k (S.M.numStates + k * A.maxRank + 2) S.M.numPebbles) :=
  let NS := S.M.numStates
  let h0 : Fin k := Fin.mk 0 hk
  let orig := S.M.instrs.map fun ins =>
    PebInstr.mk (nndOrig k A.maxRank ins.src) ins.lbl (nndOrig k A.maxRank ins.dst)
  let guards :=
    ((List.finRange NS).filter fun q => S.M.acc q).flatMap fun q =>
      ((List.finRange A.numSyms).filter fun sigma => haltingAtRootOnLabel S.M q sigma).map fun sigma =>
        PebInstr.mk (nndOrig k A.maxRank q) (.posTest (.lab h0 sigma))
          (nndRoot NS k A.maxRank (Fin.mk 0 (Nat.zero_lt_succ _)))
  orig ++ guards ++ nndRootInstrs hA hk NS S.M.numPebbles

/-- Underlying `NPWA` of guarded nondeterministic root-accept normalizer `normalizeNDet`. -/
def normalizeNDetRaw {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (S : PreStratifiedNPWA A k) : NPWA A k where
  numStates := S.M.numStates + k * A.maxRank + 2
  numPebbles := S.M.numPebbles
  init := nndOrig k A.maxRank S.M.init
  acc := fun st => decide (st.val = S.M.numStates + k * A.maxRank + 1)
  instrs := normalizeNDetInstrs hA hk S

/-- Depth map for `normalizeNDetRaw`: original states keep `S.depth`, new root/acc states have `0`. -/
def normalizeNDetDepth {A : RankedAlphabet} {k : Nat} (S : PreStratifiedNPWA A k)
    (st : Fin (S.M.numStates + k * A.maxRank + 2)) : Nat :=
  if h : st.val < S.M.numStates then S.depth (Fin.mk st.val h) else 0

/-- Guarded nondeterministic root-accept normalizer producing a full `StratifiedNPWA` satisfying
assumptions (1), (2), and (3) (unique halting accepting state `q_acc_final`, zero outgoing
instructions from accepting states, non-accepting initial state, and post-`drop` separation). -/
def normalizeNDet {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (S : PreStratifiedNPWA A k) : StratifiedNPWA A k where
  M := normalizeNDetRaw hA hk S
  depth := normalizeNDetDepth S
  depth_le := fun st => by
    unfold normalizeNDetDepth
    by_cases h : st.val < S.M.numStates
    . simp only [h, dite_true]; exact S.depth_le _
    . simp only [h, dite_false]; exact Nat.zero_le _
  init_depth := by
    unfold normalizeNDetDepth normalizeNDetRaw nndOrig
    simp only [S.M.init.isLt, dite_true]; exact S.init_depth
  init_not_acc := by
    dsimp only [normalizeNDetRaw, nndOrig]
    exact decide_eq_false (by have := S.M.init.isLt; omega)
  acc_depth := fun st hacc => by
    dsimp only [normalizeNDetRaw] at hacc
    have heq : st.val = S.M.numStates + k * A.maxRank + 1 := of_decide_eq_true hacc
    unfold normalizeNDetDepth
    have hnot : Not (st.val < S.M.numStates) := by omega
    simp only [hnot, dite_false]
  instr_strat := fun ins hm => by
    have hDepthOrig : forall q : Fin S.M.numStates, normalizeNDetDepth S (nndOrig k A.maxRank q) = S.depth q :=
      fun q => by unfold normalizeNDetDepth nndOrig; simp [q.isLt]
    have hDepthRoot : forall idx : Fin (k * A.maxRank + 1),
        normalizeNDetDepth S (nndRoot S.M.numStates k A.maxRank idx) = 0 := fun idx => by
      unfold normalizeNDetDepth nndRoot
      have hnot : Not (S.M.numStates + idx.val < S.M.numStates) := by omega
      simp only [hnot, dite_false]
    have hDepthAcc : normalizeNDetDepth S (nndAcc S.M.numStates k A.maxRank) = 0 := by
      unfold normalizeNDetDepth nndAcc
      have hnot : Not (S.M.numStates + k * A.maxRank + 1 < S.M.numStates) := by omega
      simp only [hnot, dite_false]
    change Membership.mem (normalizeNDetInstrs hA hk S) ins at hm
    unfold normalizeNDetInstrs at hm
    cases List.mem_append.mp hm with
    | inl hmOG =>
      cases List.mem_append.mp hmOG with
      | inl hmO =>
        cases List.mem_map.mp hmO with | intro orig horig =>
          rw [<- horig.2]; dsimp only
          have hsp := S.instr_strat orig horig.1
          cases hl : orig.lbl with
          | op o =>
            rw [hl] at hsp
            cases o with
            | up _ | down _ _ => rw [hDepthOrig, hDepthOrig]; exact hsp
            | drop i x =>
              rw [hDepthOrig, hDepthOrig]
              refine And.intro hsp.1 (And.intro hsp.2.1 (And.intro hsp.2.2.1 ?_))
              intro ins2 hm2 hsrc2
              change Membership.mem (normalizeNDetInstrs hA hk S) ins2 at hm2
              unfold normalizeNDetInstrs at hm2
              cases List.mem_append.mp hm2 with
              | inl hm2OG =>
                cases List.mem_append.mp hm2OG with
                | inl hm2O =>
                  cases List.mem_map.mp hm2O with | intro o2 ho2 =>
                    rw [<- ho2.2] at hsrc2 |-
                    have hq2 : o2.src = orig.dst := Fin.ext (by
                      have := congrArg Fin.val hsrc2; dsimp only [nndOrig] at this; exact this)
                    exact hsp.2.2.2 o2 ho2.1 hq2
                | inr hm2G =>
                  cases List.mem_flatMap.mp hm2G with | intro _ hg =>
                    cases List.mem_map.mp hg.2 with | intro _ hs => rw [<- hs.2]; trivial
              | inr hm2R =>
                unfold nndRootInstrs at hm2R
                cases List.mem_append.mp hm2R with
                | inl hc =>
                  dsimp only at hc
                  by_cases hmr : 0 < A.maxRank
                  . simp only [hmr, dite_true] at hc
                    cases List.mem_map.mp hc with | intro _ hi => rw [<- hi.2]; trivial
                  . simp only [hmr, dite_false] at hc; cases hc
                | inr ht =>
                  cases List.mem_cons.mp ht with
                  | inl h1 => rw [h1]; trivial
                  | inr h2 => rw [List.mem_singleton.mp h2]; trivial
            | retrieve _ => rw [hDepthOrig, hDepthOrig]; exact hsp
          | posTest _ | negTest _ => rw [hl] at hsp; rw [hDepthOrig, hDepthOrig]; exact hsp
      | inr hmG =>
        cases List.mem_flatMap.mp hmG with | intro q hq =>
          have haccQ : S.M.acc q = true := (List.mem_filter.mp hq.1).2
          cases List.mem_map.mp hq.2 with | intro sigma hsig =>
            rw [<- hsig.2]; dsimp only
            rw [hDepthRoot, hDepthOrig, S.acc_depth q haccQ]
    | inr hmR =>
      unfold nndRootInstrs at hmR
      cases List.mem_append.mp hmR with
      | inl hc =>
        dsimp only at hc
        by_cases hmr : 0 < A.maxRank
        . simp only [hmr, dite_true] at hc
          cases List.mem_map.mp hc with | intro _ hi =>
            rw [<- hi.2]; dsimp only; rw [hDepthRoot, hDepthRoot]
        . simp only [hmr, dite_false] at hc; cases hc
      | inr ht =>
        cases List.mem_cons.mp ht with
        | inl h1 => rw [h1]; dsimp only; rw [hDepthAcc, hDepthRoot]
        | inr h2 => rw [List.mem_singleton.mp h2]; dsimp only; rw [hDepthAcc, hDepthRoot]
  acc_noOutgoing := fun q hacc ins hm hsrc => by
    dsimp only [normalizeNDetRaw] at hacc
    have hqVal : q.val = S.M.numStates + k * A.maxRank + 1 := of_decide_eq_true hacc
    have hval := (congrArg Fin.val hsrc).trans hqVal
    change Membership.mem (normalizeNDetInstrs hA hk S) ins at hm
    unfold normalizeNDetInstrs at hm
    cases List.mem_append.mp hm with
    | inl hmOG =>
      cases List.mem_append.mp hmOG with
      | inl hmO =>
        cases List.mem_map.mp hmO with | intro o ho =>
          rw [<- ho.2] at hval; dsimp only [nndOrig] at hval; have := o.src.isLt; omega
      | inr hmG =>
        cases List.mem_flatMap.mp hmG with | intro q' hq' =>
          cases List.mem_map.mp hq'.2 with | intro _ hs =>
            rw [<- hs.2] at hval; dsimp only [nndOrig] at hval; have := q'.isLt; omega
    | inr hmR =>
      unfold nndRootInstrs at hmR
      cases List.mem_append.mp hmR with
      | inl hc =>
        dsimp only at hc
        by_cases hmr : 0 < A.maxRank
        . simp only [hmr, dite_true] at hc
          cases List.mem_map.mp hc with | intro idx hi =>
            rw [<- hi.2] at hval; dsimp only [nndRoot] at hval; have := idx.isLt; omega
        . simp only [hmr, dite_false] at hc; cases hc
      | inr ht =>
        cases List.mem_cons.mp ht with
        | inl h1 => rw [h1] at hval; dsimp only [nndRoot] at hval; omega
        | inr h2 => rw [List.mem_singleton.mp h2] at hval; dsimp only [nndRoot] at hval; omega

/-- Exact language equivalence of guarded nondeterministic root-accept normalization:
`Accepts (normalizeNDet hA hk S).M t <-> Accepts S.M t`. -/
theorem normalizeNDet_accepts_iff {A : RankedAlphabet} {k : Nat} (hA : 0 < A.numSyms) (hk : 1 <= k)
    (S : PreStratifiedNPWA A k) (t : RankedTree A) :
    Accepts (normalizeNDet hA hk S).M t <-> Accepts S.M t := by
  let N := normalizeNDet hA hk S
  let NS := S.M.numStates
  let R := k * A.maxRank
  have hEmitR : forall ins, Membership.mem (nndRootInstrs hA hk NS S.M.numPebbles) ins ->
      Membership.mem N.M.instrs ins := fun ins hm => List.mem_append_right _ hm
  have hRootFwd : forall (rem : Nat) (idx : Nat) (hidx : idx <= R), R - idx = rem ->
      Reach N.M t
        (Config.mk (nndRoot NS k A.maxRank (Fin.mk idx (Nat.lt_succ_of_le hidx))) (rootTuple t k) [])
        (Config.mk (nndAcc NS k A.maxRank) (rootTuple t k) []) := by
    intro rem; induction rem with
    | zero =>
      intro idx hidx hrem
      have hEq : idx = R := by omega
      subst hEq
      by_cases hlab : nodeLabel t (rootNode t) = Fin.mk 0 hA
      . refine RTC.of_rel (Exists.intro (PebInstr.mk (nndRoot NS k A.maxRank (Fin.mk R (Nat.lt_succ_self R)))
            (.posTest (.lab (Fin.mk 0 hk) (Fin.mk 0 hA))) (nndAcc NS k A.maxRank))
          (And.intro (hEmitR _ (List.mem_append_right _ (List.mem_cons_self ..)))
            (And.intro rfl (And.intro rfl (And.intro hlab (And.intro rfl rfl))))))
      . refine RTC.of_rel (Exists.intro (PebInstr.mk (nndRoot NS k A.maxRank (Fin.mk R (Nat.lt_succ_self R)))
            (.negTest (.lab (Fin.mk 0 hk) (Fin.mk 0 hA))) (nndAcc NS k A.maxRank))
          (And.intro (hEmitR _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
            (And.intro rfl (And.intro rfl (And.intro hlab (And.intro rfl rfl))))))
    | succ rem' ih =>
      intro idx hidx hrem
      have hltR : idx < R := by omega
      have hmr : 0 < A.maxRank := by
        cases h0 : A.maxRank with
        | zero => dsimp only [R] at hltR; rw [h0, Nat.mul_zero] at hltR; exact absurd hltR (Nat.not_lt_zero _)
        | succ _ => exact Nat.succ_pos _
      let h : Fin k := Fin.mk (idx / A.maxRank)
        (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hltR (Nat.mul_comm k A.maxRank)))
      let j : Fin A.maxRank := Fin.mk (idx % A.maxRank) (Nat.mod_lt _ hmr)
      have hmemC : Membership.mem (nndRootInstrs hA hk NS S.M.numPebbles)
          (PebInstr.mk (nndRoot NS k A.maxRank (Fin.mk idx (Nat.lt_succ_of_lt hltR)))
            (.negTest (.chno h j))
            (nndRoot NS k A.maxRank (Fin.mk (idx + 1) (Nat.succ_lt_succ hltR)))) := by
        unfold nndRootInstrs; refine List.mem_append_left _ ?_
        simp only [hmr, dite_true]
        exact List.mem_map.mpr (Exists.intro (Fin.mk idx hltR) (And.intro (List.mem_finRange _) rfl))
      have hstep : Step N.M t
          (Config.mk (nndRoot NS k A.maxRank (Fin.mk idx (Nat.lt_succ_of_le hidx))) (rootTuple t k) [])
          (Config.mk (nndRoot NS k A.maxRank (Fin.mk (idx + 1) (Nat.succ_lt_succ hltR))) (rootTuple t k) []) :=
        Exists.intro _ (And.intro (hEmitR _ hmemC) (And.intro rfl (And.intro rfl
          (And.intro (by
            have hc0 : childNo (rootNode t) = 0 := (childNo_eq_zero_iff (rootNode t)).mpr rfl
            change Not (childNo (rootNode t) = j.val + 1)
            rw [hc0]; exact fun he => Nat.succ_ne_zero j.val he.symm)
            (And.intro rfl rfl)))))
      exact RTC.step hstep (ih (idx + 1) (by omega) (by omega))
  have hRootBwd : forall (n : Nat) (idx : Fin (R + 1)) (u u' : Fin k -> Node t)
      (a a' : PebStack t S.M.numPebbles),
      ReachN N.M t n (Config.mk (nndRoot NS k A.maxRank idx) u a)
        (Config.mk (nndAcc NS k A.maxRank) u' a') ->
      u' = u /\ a' = a /\
      forall idx' : Fin R, idx.val <= idx'.val ->
        forall hmr : 0 < A.maxRank,
          Not (childNo (u (Fin.mk (idx'.val / A.maxRank)
            (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx'.isLt (Nat.mul_comm k A.maxRank))))) =
            idx'.val % A.maxRank + 1) := by
    intro n; induction n with
    | zero =>
      intro idx u u' a a' hr
      generalize hc1 : Config.mk (M := N.M) (nndRoot NS k A.maxRank idx) u a = c1 at hr
      generalize hc2 : Config.mk (M := N.M) (nndAcc NS k A.maxRank) u' a' = c2 at hr
      cases hr with
      | zero _ =>
        have hv := congrArg Fin.val (congrArg Config.state (hc1.trans hc2.symm))
        dsimp only [nndRoot, nndAcc] at hv; have := idx.isLt; omega
    | succ n' ih =>
      intro idx u u' a a' hr
      cases hr with | @succ _ _ cMid _ hst hrest =>
        cases hst with | intro ins hins =>
          have hsrc : ins.src = nndRoot NS k A.maxRank idx := hins.2.1.symm
          have hsrcV := congrArg Fin.val hsrc; dsimp only [nndRoot] at hsrcV
          have hmN : Membership.mem (normalizeNDetInstrs hA hk S) ins := hins.1
          unfold normalizeNDetInstrs at hmN
          cases List.mem_append.mp hmN with
          | inl hmOG =>
            cases List.mem_append.mp hmOG with
            | inl hmO =>
              cases List.mem_map.mp hmO with | intro o ho =>
                rw [<- ho.2] at hsrcV; dsimp only [nndOrig] at hsrcV; have := o.src.isLt; omega
            | inr hmG =>
              cases List.mem_flatMap.mp hmG with | intro q' hq' =>
                cases List.mem_map.mp hq'.2 with | intro _ hs =>
                  rw [<- hs.2] at hsrcV; dsimp only [nndOrig] at hsrcV; have := q'.isLt; omega
          | inr hmR =>
            unfold nndRootInstrs at hmR
            cases List.mem_append.mp hmR with
            | inl hc =>
              dsimp only at hc
              by_cases hmr : 0 < A.maxRank
              . simp only [hmr, dite_true] at hc
                cases List.mem_map.mp hc with | intro idx0 hidx0 =>
                  have hsb := hins.2.2.2
                  rw [<- hidx0.2] at hsrcV hsb hins
                  dsimp only [nndRoot] at hsrcV hsb hins
                  have hidxEq : idx0.val = idx.val := by omega
                  have hcMid : cMid = Config.mk (M := N.M)
                      (nndRoot NS k A.maxRank (Fin.mk (idx0.val + 1) (Nat.succ_lt_succ idx0.isLt))) u a :=
                    config_ext hins.2.2.1 hsb.2.1 hsb.2.2
                  rw [hcMid] at hrest
                  have ih' := ih (Fin.mk (idx0.val + 1) (Nat.succ_lt_succ idx0.isLt)) u u' a a' hrest
                  refine And.intro ih'.1 (And.intro ih'.2.1 (fun idx' hle hmr' => ?_))
                  by_cases heq0 : idx'.val = idx0.val
                  . have hne := hsb.1; unfold evalTest at hne
                    have hhEq : Fin.mk (idx'.val / A.maxRank)
                        (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx'.isLt (Nat.mul_comm k A.maxRank))) =
                        Fin.mk (idx0.val / A.maxRank)
                        (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx0.isLt (Nat.mul_comm k A.maxRank))) :=
                      Fin.ext (by dsimp only; rw [heq0])
                    rw [hhEq, heq0]; exact hne
                  . exact ih'.2.2 idx' (by dsimp only; omega) hmr'
              . simp only [hmr, dite_false] at hc; cases hc
            | inr ht =>
              have hfin : idx.val = R /\ cMid = Config.mk (M := N.M) (nndAcc NS k A.maxRank) u a := by
                cases List.mem_cons.mp ht with
                | inl h1 =>
                  have hsb := hins.2.2.2; rw [h1] at hsrcV hsb hins
                  dsimp only [nndRoot] at hsrcV hsb hins
                  exact And.intro (by omega) (config_ext hins.2.2.1 hsb.2.1 hsb.2.2)
                | inr h2 =>
                  have h2' := List.mem_singleton.mp h2
                  have hsb := hins.2.2.2; rw [h2'] at hsrcV hsb hins
                  dsimp only [nndRoot] at hsrcV hsb hins
                  exact And.intro (by omega) (config_ext hins.2.2.1 hsb.2.1 hsb.2.2)
              rw [hfin.2] at hrest
              cases hrest with
              | zero _ =>
                exact And.intro rfl (And.intro rfl (fun idx' hle _ => by have := idx'.isLt; omega))
              | succ hstBad _ =>
                cases hstBad with | intro insB hinsB =>
                  exact False.elim (N.acc_noOutgoing (nndAcc NS k A.maxRank)
                    (by dsimp only [N, normalizeNDet, normalizeNDetRaw, nndAcc]; exact decide_eq_true rfl)
                    insB hinsB.1 hinsB.2.1.symm)
  constructor
  . intro hacc
    cases hacc with | intro cFinal hcF =>
      have hstAcc : cFinal.state = nndAcc NS k A.maxRank :=
        Fin.ext (of_decide_eq_true hcF.2.2.2.2)
      have hcFinalEq : cFinal = Config.mk (M := N.M) (nndAcc NS k A.maxRank) (rootTuple t k) [] :=
        config_ext hstAcc hcF.2.2.1 hcF.2.2.2.1
      rw [hcFinalEq] at hcF
      cases reachN_of_reach hcF.1 with | intro n hn =>
        suffices forall (n0 : Nat) (q : Fin NS) (u : Fin k -> Node t) (a : PebStack t S.M.numPebbles),
            ReachN N.M t n0 (Config.mk (nndOrig k A.maxRank q) u a)
              (Config.mk (nndAcc NS k A.maxRank) (rootTuple t k) []) ->
            Exists fun qAcc : Fin NS =>
              Reach S.M t (Config.mk q u a) (Config.mk qAcc (rootTuple t k) []) /\
              IsAcceptingConfig S.M t (Config.mk qAcc (rootTuple t k) []) by
          cases this n S.M.init (rootTuple t k) [] hn with | intro qAcc hqAcc =>
            exact Exists.intro (Config.mk qAcc (rootTuple t k) []) hqAcc
        intro n0; induction n0 with
        | zero =>
          intro q u a hr
          generalize hc1 : Config.mk (M := N.M) (nndOrig k A.maxRank q) u a = c1 at hr
          generalize hc2 : Config.mk (M := N.M) (nndAcc NS k A.maxRank) (rootTuple t k) [] = c2 at hr
          cases hr with
          | zero _ =>
            have hv := congrArg Fin.val (congrArg Config.state (hc1.trans hc2.symm))
            dsimp only [nndOrig, nndAcc] at hv; have := q.isLt; omega
        | succ n' ih =>
          intro q u a hr
          cases hr with | @succ _ _ cMid _ hst hrest =>
            cases hst with | intro ins hins =>
              have hsrc : ins.src = nndOrig k A.maxRank q := hins.2.1.symm
              have hsrcV := congrArg Fin.val hsrc; dsimp only [nndOrig] at hsrcV
              have hmN : Membership.mem (normalizeNDetInstrs hA hk S) ins := hins.1
              unfold normalizeNDetInstrs at hmN
              cases List.mem_append.mp hmN with
              | inl hmOG =>
                cases List.mem_append.mp hmOG with
                | inl hmO =>
                  cases List.mem_map.mp hmO with | intro o ho =>
                    have hsb := hins.2.2.2
                    rw [<- ho.2] at hsrcV hsb hins
                    have hqEq : o.src = q := Fin.ext hsrcV
                    have hcMid : cMid = Config.mk (M := N.M) (nndOrig k A.maxRank o.dst) cMid.heads cMid.stack :=
                      config_ext hins.2.2.1 rfl rfl
                    rw [hcMid] at hrest
                    have hstepOrig : Step S.M t (Config.mk q u a) (Config.mk o.dst cMid.heads cMid.stack) := by
                      refine Exists.intro o (And.intro ho.1 (And.intro hqEq.symm (And.intro rfl ?_)))
                      cases hl : o.lbl with
                      | op o' => rw [hl] at hsb; cases o' <;> exact hsb
                      | posTest _ => rw [hl] at hsb; exact hsb
                      | negTest _ => rw [hl] at hsb; exact hsb
                    cases ih o.dst cMid.heads cMid.stack hrest with | intro qAcc hqAcc =>
                      exact Exists.intro qAcc (And.intro (RTC.step hstepOrig hqAcc.1) hqAcc.2)
                | inr hmG =>
                  cases List.mem_flatMap.mp hmG with | intro q' hq' =>
                    have haccQ' : S.M.acc q' = true := (List.mem_filter.mp hq'.1).2
                    cases List.mem_map.mp hq'.2 with | intro sigma hsig =>
                      have hhaltSig : haltingAtRootOnLabel S.M q' sigma = true :=
                        (List.mem_filter.mp hsig.1).2
                      have hsb := hins.2.2.2
                      rw [<- hsig.2] at hsrcV hsb hins
                      have hqEq : q' = q := Fin.ext hsrcV
                      subst hqEq
                      have hcMid : cMid = Config.mk (M := N.M)
                          (nndRoot NS k A.maxRank (Fin.mk 0 (Nat.zero_lt_succ _))) u a :=
                        config_ext hins.2.2.1 hsb.2.1 hsb.2.2
                      rw [hcMid] at hrest
                      have hrb := hRootBwd n' (Fin.mk 0 (Nat.zero_lt_succ _)) u (rootTuple t k) a [] hrest
                      have huRoot : u = rootTuple t k := hrb.1.symm
                      have haNil : a = [] := hrb.2.1.symm
                      subst huRoot; subst haNil
                      have hlabSig : t.rootLabel = sigma := by
                        have hl : nodeLabel t (rootNode t) = sigma := hsb.1
                        have hrl : nodeLabel t (rootNode t) = t.rootLabel := by
                          unfold nodeLabel rootNode; cases t; rfl
                        exact hrl.symm.trans hl
                      rw [<- hlabSig] at hhaltSig
                      exact Exists.intro q' (And.intro (RTC.refl _)
                        (And.intro ((isHalting_at_root_iff S.M t q').mpr hhaltSig)
                          (And.intro rfl (And.intro rfl haccQ'))))
              | inr hmR =>
                unfold nndRootInstrs at hmR
                cases List.mem_append.mp hmR with
                | inl hc =>
                  dsimp only at hc
                  by_cases hmr : 0 < A.maxRank
                  . simp only [hmr, dite_true] at hc
                    cases List.mem_map.mp hc with | intro idx hi =>
                      rw [<- hi.2] at hsrcV; dsimp only [nndRoot] at hsrcV; have := q.isLt; omega
                  . simp only [hmr, dite_false] at hc; cases hc
                | inr ht =>
                  cases List.mem_cons.mp ht with
                  | inl h1 => rw [h1] at hsrcV; dsimp only [nndRoot] at hsrcV; have := q.isLt; omega
                  | inr h2 =>
                    rw [List.mem_singleton.mp h2] at hsrcV; dsimp only [nndRoot] at hsrcV; have := q.isLt; omega
  . intro hacc
    cases hacc with | intro cFinal hcF =>
      cases cFinal with | mk cq ch cst =>
        have hhEq : ch = rootTuple t k := hcF.2.2.1
        have hstEq : cst = [] := hcF.2.2.2.1
        subst hhEq; subst hstEq
        have hSim : forall c1 c2 : Config S.M t, Reach S.M t c1 c2 ->
            Reach N.M t (Config.mk (nndOrig k A.maxRank c1.state) c1.heads c1.stack)
              (Config.mk (nndOrig k A.maxRank c2.state) c2.heads c2.stack) := fun c1 c2 hr =>
          RTC.map (fun c : Config S.M t => Config.mk (M := N.M) (nndOrig k A.maxRank c.state) c.heads c.stack)
            (fun ca cb hst => by
              cases hst with | intro ins hins =>
                refine Exists.intro (PebInstr.mk (nndOrig k A.maxRank ins.src) ins.lbl (nndOrig k A.maxRank ins.dst))
                  (And.intro (List.mem_append_left _ (List.mem_append_left _
                    (List.mem_map.mpr (Exists.intro ins (And.intro hins.1 rfl)))))
                    (And.intro (congrArg (nndOrig k A.maxRank) hins.2.1)
                      (And.intro (congrArg (nndOrig k A.maxRank) hins.2.2.1) ?_)))
                have hsb := hins.2.2.2
                cases hl : ins.lbl with
                | op o => rw [hl] at hsb; cases o <;> exact hsb
                | posTest _ => rw [hl] at hsb; exact hsb
                | negTest _ => rw [hl] at hsb; exact hsb) hr
        have hhaltB : haltingAtRootOnLabel S.M cq t.rootLabel = true :=
          (isHalting_at_root_iff S.M t cq).mp hcF.2.1
        have hGuardMem : Membership.mem N.M.instrs
            (PebInstr.mk (nndOrig k A.maxRank cq) (.posTest (.lab (Fin.mk 0 hk) t.rootLabel))
              (nndRoot NS k A.maxRank (Fin.mk 0 (Nat.zero_lt_succ _)))) :=
          List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr (Exists.intro cq (And.intro
            (List.mem_filter.mpr (And.intro (List.mem_finRange cq) hcF.2.2.2.2))
            (List.mem_map.mpr (Exists.intro t.rootLabel (And.intro
              (List.mem_filter.mpr (And.intro (List.mem_finRange t.rootLabel) hhaltB)) rfl)))))))
        have hGuardStep : Step N.M t
            (Config.mk (nndOrig k A.maxRank cq) (rootTuple t k) [])
            (Config.mk (nndRoot NS k A.maxRank (Fin.mk 0 (Nat.zero_lt_succ _))) (rootTuple t k) []) :=
          Exists.intro _ (And.intro hGuardMem (And.intro rfl (And.intro rfl (And.intro
            (by unfold evalTest rootTuple nodeLabel rootNode; cases t; rfl) (And.intro rfl rfl)))))
        have hHaltAcc : IsHalting N.M t (Config.mk (nndAcc NS k A.maxRank) (rootTuple t k) []) :=
          fun c' hst => by
            cases hst with | intro ins hins =>
              exact N.acc_noOutgoing (nndAcc NS k A.maxRank)
                (by dsimp only [N, normalizeNDet, normalizeNDetRaw, nndAcc]; exact decide_eq_true rfl)
                ins hins.1 hins.2.1.symm
        exact Exists.intro (Config.mk (nndAcc NS k A.maxRank) (rootTuple t k) [])
          (And.intro (RTC.trans (hSim _ _ hcF.1) (RTC.step hGuardStep (hRootFwd R 0 (Nat.zero_le R) (Nat.sub_zero R))))
            (And.intro hHaltAcc (And.intro rfl (And.intro rfl
              (by dsimp only [N, normalizeNDet, normalizeNDetRaw, nndAcc]; exact decide_eq_true rfl)))))

/-- Positive companion to `naiveDeleteAccOutgoing_unsound`: guarded root-accept normalization
produces a full `StratifiedNPWA` (assumptions (1)-(3), zero outgoing instructions from accepting
states) that preserves acceptance of `c(a, a)` on `naiveDeleteCEAutomaton`. -/
theorem guardedNormalizeNDet_fixes_CE :
    let N := normalizeNDet (by decide : 0 < abcAlphabet.numSyms) (Nat.le_refl 1)
      (stratifyNPWA (by decide : 0 < abcAlphabet.numSyms) (Nat.le_refl 1) naiveDeleteCEAutomaton)
    (forall q, N.M.acc q = true -> forall ins, Membership.mem N.M.instrs ins -> Not (ins.src = q)) /\
    N.M.acc N.M.init = false /\
    Accepts N.M (treeC treeA treeA) := by
  let S := stratifyNPWA (by decide : 0 < abcAlphabet.numSyms) (Nat.le_refl 1) naiveDeleteCEAutomaton
  let N := normalizeNDet (by decide : 0 < abcAlphabet.numSyms) (Nat.le_refl 1) S
  refine And.intro N.acc_noOutgoing (And.intro N.init_not_acc ?_)
  rw [normalizeNDet_accepts_iff, stratifyNPWA_accepts_iff]
  exact naiveDeleteAccOutgoing_unsound.2.1

end PNP.EngelfrietH07StratificationCore
