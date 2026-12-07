/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.ModularBoundedArithCore
import PNP.AC0FregeTseitinCore

/-!
# General Constant-Depth `AC⁰[p]`-Frege Calculus, Soundness & Algebraic `MOD_p` Library

Formalizes constant-depth modular Frege (`AC⁰[p]`-Frege, extending Gentzen/Krajíček bounded-depth
`PK` with unbounded-fanin `MOD_{p,r}` gates and atomic Peano/modular counting rules) for arbitrary
modulus `p ≥ 2` (`0 < p`), proves unconditional `[propext, Quot.sound]` soundness
(`ac0ModPFrege_sound`), and constructs the linear/polynomial trace-based algebraic `MOD_p`
library (`modPSwapDeriv`, `modPLiftTrace`, `modPSwapAtDeriv`, `modPPushHeadDeriv`,
`modPPullHeadDeriv`, `modPPermTrace`, `modPAppendMergeDeriv`, `modPSumListDeriv`) used by
`PNP.ModularFregeTranslation` for `O(N³)` `Mod_p` Tseitin / Partition refutations and the
Paris–Wilkie `V⁰[p] → AC⁰[p]`-Frege translation.

Prior-art attribution:
- `cslib-frontier` (`Logics/Propositional/ParitySystem/Tseitin.lean`, `Logics/Propositional/Frege.lean`)
- `open-goat/pequalnp-proofs` (`Defs/ProofComplexityLin.lean`)
-/

namespace PNP.ModularFregeCore

open PNP.ModularBoundedArith
open PNP.AC0FregeTseitinCore
open PNP.PigeonholeTreeResolution
open PNP.BoundedDepthFregeAndInterpolation hiding Word

private abbrev Assignment (n : Nat) := Fin n → Bool

mutual
  private def decEqAC0ModP {p n : Nat} : (a b : AC0ModPCircuit p n) → Decidable (a = b)
    | .var i, .var j =>
        if h : i = j then isTrue (h ▸ rfl)
        else isFalse (fun e => h (AC0ModPCircuit.var.inj e))
    | .const a, .const b =>
        if h : a = b then isTrue (h ▸ rfl)
        else isFalse (fun e => h (AC0ModPCircuit.const.inj e))
    | .neg a, .neg b =>
        match decEqAC0ModP a b with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun e => h (AC0ModPCircuit.neg.inj e))
    | .bigOr xs, .bigOr ys =>
        match decEqAC0ModPList xs ys with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun e => h (AC0ModPCircuit.bigOr.inj e))
    | .bigAnd xs, .bigAnd ys =>
        match decEqAC0ModPList xs ys with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun e => h (AC0ModPCircuit.bigAnd.inj e))
    | .modPGate r₁ xs, .modPGate r₂ ys =>
        if hr : r₁ = r₂ then
          match decEqAC0ModPList xs ys with
          | isTrue hxs => isTrue (hr ▸ hxs ▸ rfl)
          | isFalse hxs => isFalse (fun e => hxs (AC0ModPCircuit.modPGate.inj e).2)
        else isFalse (fun e => hr (AC0ModPCircuit.modPGate.inj e).1)
    | .var _, .const _ => isFalse (fun e => by cases e)
    | .var _, .neg _ => isFalse (fun e => by cases e)
    | .var _, .bigOr _ => isFalse (fun e => by cases e)
    | .var _, .bigAnd _ => isFalse (fun e => by cases e)
    | .var _, .modPGate _ _ => isFalse (fun e => by cases e)
    | .const _, .var _ => isFalse (fun e => by cases e)
    | .const _, .neg _ => isFalse (fun e => by cases e)
    | .const _, .bigOr _ => isFalse (fun e => by cases e)
    | .const _, .bigAnd _ => isFalse (fun e => by cases e)
    | .const _, .modPGate _ _ => isFalse (fun e => by cases e)
    | .neg _, .var _ => isFalse (fun e => by cases e)
    | .neg _, .const _ => isFalse (fun e => by cases e)
    | .neg _, .bigOr _ => isFalse (fun e => by cases e)
    | .neg _, .bigAnd _ => isFalse (fun e => by cases e)
    | .neg _, .modPGate _ _ => isFalse (fun e => by cases e)
    | .bigOr _, .var _ => isFalse (fun e => by cases e)
    | .bigOr _, .const _ => isFalse (fun e => by cases e)
    | .bigOr _, .neg _ => isFalse (fun e => by cases e)
    | .bigOr _, .bigAnd _ => isFalse (fun e => by cases e)
    | .bigOr _, .modPGate _ _ => isFalse (fun e => by cases e)
    | .bigAnd _, .var _ => isFalse (fun e => by cases e)
    | .bigAnd _, .const _ => isFalse (fun e => by cases e)
    | .bigAnd _, .neg _ => isFalse (fun e => by cases e)
    | .bigAnd _, .bigOr _ => isFalse (fun e => by cases e)
    | .bigAnd _, .modPGate _ _ => isFalse (fun e => by cases e)
    | .modPGate _ _, .var _ => isFalse (fun e => by cases e)
    | .modPGate _ _, .const _ => isFalse (fun e => by cases e)
    | .modPGate _ _, .neg _ => isFalse (fun e => by cases e)
    | .modPGate _ _, .bigOr _ => isFalse (fun e => by cases e)
    | .modPGate _ _, .bigAnd _ => isFalse (fun e => by cases e)

  private def decEqAC0ModPList {p n : Nat} : (xs ys : List (AC0ModPCircuit p n)) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
        match decEqAC0ModP x y, decEqAC0ModPList xs ys with
        | isTrue hx, isTrue hxs => isTrue (hx ▸ hxs ▸ rfl)
        | isFalse hx, _ => isFalse (fun e => hx (List.cons.inj e).1)
        | _, isFalse hxs => isFalse (fun e => hxs (List.cons.inj e).2)
    | [], _ :: _ => isFalse (fun e => by cases e)
    | _ :: _, [] => isFalse (fun e => by cases e)
end

instance {p n : Nat} : DecidableEq (AC0ModPCircuit p n) := decEqAC0ModP

/-! ## Section 1: Constant-Depth `AC⁰[p]`-Frege Sequent Calculus & Soundness -/

/-- Propositional formulas with unbounded-fanin `∨`, `∧`, and `MOD_{p,r}` gates, reusing
`AC0ModPCircuit p n` directly so Paris–Wilkie `pwTranslateModP` circuits compose without coercion. -/
abbrev AC0ModPFormula (p n : Nat) := AC0ModPCircuit p n

/-- Implication `φ → ψ` encoded as depth-preserving `.bigOr [.neg φ, ψ]`. -/
def AC0ModPFormula.imp {p n : Nat} (φ ψ : AC0ModPFormula p n) : AC0ModPFormula p n :=
  .bigOr [.neg φ, ψ]

/-- Biconditional `φ ↔ ψ` encoded as `.bigAnd [φ.imp ψ, ψ.imp φ]`. -/
def AC0ModPFormula.iff {p n : Nat} (φ ψ : AC0ModPFormula p n) : AC0ModPFormula p n :=
  .bigAnd [φ.imp ψ, ψ.imp φ]

/-- Two-sided sequent `lhs ⇒ rhs` over `AC0ModPFormula p n`. -/
structure AC0ModPSequent (p n : Nat) where
  lhs : List (AC0ModPFormula p n)
  rhs : List (AC0ModPFormula p n)
  deriving DecidableEq

local notation "MF" => AC0ModPFormula
local notation "MS" => AC0ModPSequent
local notation "lsz" => AC0ModPCircuit.size.listSumSize
local notation "lmd" => AC0ModPCircuit.depth.listMaxDepth

private theorem ok_cons {α : Type} {P : α → Prop} {a : α} {xs : List α}
    (hxs : ∀ x ∈ xs, P x) (ha : P a) : ∀ x ∈ a :: xs, P x := fun _ h => by
  rcases List.mem_cons.mp h with rfl | h1; exact ha; exact hxs _ h1

private theorem ok_1 {p n d B : Nat} {a : AC0ModPFormula p n} (ha : a.depth ≤ d ∧ a.size ≤ B) :
    ∀ x ∈ ([a] : List (AC0ModPFormula p n)), x.depth ≤ d ∧ x.size ≤ B := fun _ h => by
  rw [List.mem_singleton.mp h]; exact ha

private theorem ok_2 {p n d B : Nat} {a b : AC0ModPFormula p n}
    (ha : a.depth ≤ d ∧ a.size ≤ B) (hb : b.depth ≤ d ∧ b.size ≤ B) :
    ∀ x ∈ ([a, b] : List (AC0ModPFormula p n)), x.depth ≤ d ∧ x.size ≤ B :=
  ok_cons (ok_1 hb) ha

private theorem ok_3 {p n d B : Nat} {a b c : AC0ModPFormula p n}
    (ha : a.depth ≤ d ∧ a.size ≤ B) (hb : b.depth ≤ d ∧ b.size ≤ B)
    (hc : c.depth ≤ d ∧ c.size ≤ B) :
    ∀ x ∈ ([a, b, c] : List (AC0ModPFormula p n)), x.depth ≤ d ∧ x.size ≤ B :=
  ok_cons (ok_2 hb hc) ha

private theorem mem_swap_cons {α : Type} {a b : α} {xs : List α} :
    ∀ z ∈ a :: b :: xs, z ∈ b :: a :: xs := fun _ hz => by
  rcases List.mem_cons.mp hz with rfl | h1
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)

/-- Boolean evaluation of `S = (lhs ⇒ rhs)`: true iff some LHS formula is false or some RHS
formula is true. -/
def AC0ModPSequent.eval {p n : Nat} (a : Assignment n) (S : AC0ModPSequent p n) : Bool :=
  (!S.lhs.all (fun φ => φ.eval a)) || S.rhs.any (fun φ => φ.eval a)

/-- Maximum gate depth across all formulas in `S`. -/
def AC0ModPSequent.depth {p n : Nat} (S : AC0ModPSequent p n) : Nat :=
  max (AC0ModPCircuit.depth.listMaxDepth S.lhs) (AC0ModPCircuit.depth.listMaxDepth S.rhs)

/-- Total symbol size of a sequent `S`, `1 + ∑ |φ|` over both sides. -/
def AC0ModPSequent.size {p n : Nat} (S : AC0ModPSequent p n) : Nat :=
  AC0ModPCircuit.size.listSumSize S.lhs + AC0ModPCircuit.size.listSumSize S.rhs + 1

/-- Translate a CNF literal into an `AC0ModPFormula`. -/
def litToAC0ModP {p n : Nat} (l : Lit n) : AC0ModPFormula p n :=
  if l.sign then .var l.var else .neg (.var l.var)

/-- Translate a CNF clause into an unbounded-fanin disjunction `.bigOr`. -/
def clauseToAC0ModP {p n : Nat} (c : Clause n) : AC0ModPFormula p n :=
  .bigOr (c.map litToAC0ModP)

/-- Evaluating `litToAC0ModP` agrees with `Lit.eval`. -/
theorem litToAC0ModP_eval {p n : Nat} (l : Lit n) (a : Assignment n) :
    (litToAC0ModP (p := p) l).eval a = l.eval a := by
  dsimp only [litToAC0ModP, Lit.eval]
  cases h : l.sign with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, AC0ModPCircuit.eval]
      cases a l.var <;> rfl
  | true =>
      simp only [↓reduceIte, AC0ModPCircuit.eval]
      cases a l.var <;> rfl

/-- Evaluating `clauseToAC0ModP` agrees with `Clause.eval`. -/
theorem clauseToAC0ModP_eval {p n : Nat} (c : Clause n) (a : Assignment n) :
    (clauseToAC0ModP (p := p) c).eval a = c.eval a := by
  dsimp only [clauseToAC0ModP, AC0ModPCircuit.eval]
  rw [AC0ModPCircuit.evalListAny_eq]
  induction c with
  | nil => simp [Clause.eval]
  | cons l ls ih =>
      simp only [List.map_cons, List.any_cons, litToAC0ModP_eval, Clause.eval_cons]
      rw [ih]

/-- Depth of `litToAC0ModP` is `0`. -/
theorem litToAC0ModP_depth {p n : Nat} (l : Lit n) : (litToAC0ModP (p := p) l).depth = 0 := by
  dsimp only [litToAC0ModP]
  cases l.sign <;> rfl

/-- Depth of `clauseToAC0ModP` is at most `1`. -/
theorem clauseToAC0ModP_depth_le {p n : Nat} (c : Clause n) :
    (clauseToAC0ModP (p := p) c).depth ≤ 1 := by
  dsimp only [clauseToAC0ModP, AC0ModPCircuit.depth]
  have hmax : AC0ModPCircuit.depth.listMaxDepth (c.map (litToAC0ModP (p := p))) ≤ 0 :=
    AC0ModPCircuit.listMaxDepth_le 0 _ (fun φ hφ => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ
      exact Nat.le_of_eq (litToAC0ModP_depth l))
  omega

/-- Size of `litToAC0ModP` is at most `2`. -/
theorem litToAC0ModP_size_le {p n : Nat} (l : Lit n) : (litToAC0ModP (p := p) l).size ≤ 2 := by
  dsimp only [litToAC0ModP]
  cases l.sign
  · simp [AC0ModPCircuit.size]
  · simp [AC0ModPCircuit.size]

/-- Size of `clauseToAC0ModP` is at most `2 * c.length + 1`. -/
theorem clauseToAC0ModP_size_le {p n : Nat} (c : Clause n) :
    (clauseToAC0ModP (p := p) c).size ≤ 2 * c.length + 1 := by
  dsimp only [clauseToAC0ModP, AC0ModPCircuit.size]
  have hsum := AC0ModPCircuit.listSumSize_le 2 (c.map (litToAC0ModP (p := p))) (fun φ hφ => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ
    exact litToAC0ModP_size_le l)
  rw [List.length_map] at hsum
  omega

/-- Previous residue `(r - 1) mod p` in `Fin p`. -/
def prevMod {p : Nat} (hp : 0 < p) (r : Fin p) : Fin p :=
  ⟨(r.val + p - 1) % p, Nat.mod_lt _ hp⟩

/-- Next residue `(r + 1) mod p` in `Fin p`. -/
def nextMod {p : Nat} (hp : 0 < p) (r : Fin p) : Fin p :=
  ⟨(r.val + 1) % p, Nat.mod_lt _ hp⟩

/-- Modular addition `r₁ + r₂` in `Fin p`. -/
def addMod {p : Nat} (hp : 0 < p) (r₁ r₂ : Fin p) : Fin p :=
  ⟨(r₁.val + r₂.val) % p, Nat.mod_lt _ hp⟩

/-- `nextMod` and `prevMod` satisfy `(k + 1) % p = r.val ↔ k % p = (prevMod hp r).val`. -/
theorem mod_succ_eq_iff_mod_eq_prevMod {p : Nat} (hp : 0 < p) (r : Fin p) (k : Nat) :
    (k + 1) % p = r.val ↔ k % p = (prevMod hp r).val := by
  dsimp only [prevMod]
  constructor
  · intro hk
    have h1 : (k + p) % p = k % p := Nat.add_mod_right k p
    have hkp : k + p = (k + 1) + (p - 1) := by omega
    rw [← h1, hkp, Nat.add_mod, hk, Nat.mod_eq_of_lt (Nat.sub_lt hp Nat.zero_lt_one)]
    have hrp : r.val + (p - 1) = r.val + p - 1 := by omega
    rw [hrp]
  · intro hk
    have hadd : (k + 1) % p = ((k % p) + 1) % p := (Nat.mod_add_mod k p 1).symm
    rw [hadd, hk, Nat.mod_add_mod]
    have hrp : r.val + p - 1 + 1 = r.val + p := by omega
    rw [hrp, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]

/-- Adding `p` copies of `prevMod` returns to `r`. -/
theorem prevMod_iterate_p {p : Nat} (hp : 0 < p) (r : Fin p) :
    Nat.iterate (prevMod hp) p r = r := by
  have hgen : ∀ m : Nat, (Nat.iterate (prevMod hp) m r).val = (r.val + m * (p - 1)) % p := by
    intro m
    induction m with
    | zero =>
        simp only [Function.iterate_zero, id_eq, Nat.zero_mul, Nat.add_zero]
        exact (Nat.mod_eq_of_lt r.isLt).symm
    | succ m ih =>
        rw [Function.iterate_succ', Function.comp_apply]
        dsimp only [prevMod]
        rw [ih]
        have hlt : (r.val + m * (p - 1)) % p < p := Nat.mod_lt _ hp
        have heq_in : (r.val + m * (p - 1)) % p + p - 1 = (r.val + m * (p - 1)) % p + (p - 1) := by omega
        rw [heq_in, Nat.mod_add_mod]
        have hstep : r.val + m * (p - 1) + (p - 1) = r.val + (m + 1) * (p - 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [hstep]
  apply Fin.ext
  rw [hgen p]
  have hmul : r.val + p * (p - 1) = r.val + (p - 1) * p := by rw [Nat.mul_comm]
  rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]

/-- Single derivation step in constant-depth `AC⁰[p]`-Frege (`PK` + atomic `MOD_p` axioms). -/
inductive AC0ModPFregeStep (p n : Nat) where
  | hyp (c : Clause n)
  | ax (φ : AC0ModPFormula p n)
  | constFalseL
  | constTrueR
  | struct (idx : Nat) (lhs rhs : List (AC0ModPFormula p n))
  | cut (i j : Nat) (φ : AC0ModPFormula p n) (lhs rhs : List (AC0ModPFormula p n))
  | negL (i : Nat) (φ : AC0ModPFormula p n) (lhs rhs : List (AC0ModPFormula p n))
  | negR (i : Nat) (φ : AC0ModPFormula p n) (lhs rhs : List (AC0ModPFormula p n))
  | andL (i k : Nat) (fs lhs rhs : List (AC0ModPFormula p n))
  | andR (ks : List Nat) (fs lhs rhs : List (AC0ModPFormula p n))
  | orL (ks : List Nat) (fs lhs rhs : List (AC0ModPFormula p n))
  | orR (i k : Nat) (fs lhs rhs : List (AC0ModPFormula p n))
  | modPEmptyTrue
  | modPEmptyFalse (r : Fin p)
  | modPStepTrueIn (r : Fin p) (f : AC0ModPFormula p n) (fs : List (AC0ModPFormula p n))
  | modPStepTrueOut (r : Fin p) (f : AC0ModPFormula p n) (fs : List (AC0ModPFormula p n))
  | modPStepFalseIn (r : Fin p) (f : AC0ModPFormula p n) (fs : List (AC0ModPFormula p n))
  | modPStepFalseOut (r : Fin p) (f : AC0ModPFormula p n) (fs : List (AC0ModPFormula p n))
  | modPUnique (r₁ r₂ : Fin p) (fs : List (AC0ModPFormula p n))
  | modPExhaust (fs : List (AC0ModPFormula p n))
  deriving DecidableEq

/-- Shift all prior-step references inside an `AC0ModPFregeStep` by `off`. -/
def AC0ModPFregeStep.shift {p n : Nat} (off : Nat) :
    AC0ModPFregeStep p n → AC0ModPFregeStep p n
  | .struct idx l r => .struct (idx + off) l r
  | .cut i j φ l r => .cut (i + off) (j + off) φ l r
  | .negL i φ l r => .negL (i + off) φ l r
  | .negR i φ l r => .negR (i + off) φ l r
  | .andL i k fs l r => .andL (i + off) k fs l r
  | .andR ks fs l r => .andR (ks.map (· + off)) fs l r
  | .orL ks fs l r => .orL (ks.map (· + off)) fs l r
  | .orR i k fs l r => .orR (i + off) k fs l r
  | s => s

/-- Target sequent produced by an `AC0ModPFregeStep p n`. -/
def AC0ModPFregeStep.sequent {p n : Nat} (hp : 0 < p) :
    AC0ModPFregeStep p n → AC0ModPSequent p n
  | .hyp c => ⟨[], [clauseToAC0ModP c]⟩
  | .ax φ => ⟨[φ], [φ]⟩
  | .constFalseL => ⟨[.const false], []⟩
  | .constTrueR => ⟨[], [.const true]⟩
  | .struct _ l r => ⟨l, r⟩
  | .cut _ _ _ l r => ⟨l, r⟩
  | .negL _ φ l r => ⟨.neg φ :: l, r⟩
  | .negR _ φ l r => ⟨l, .neg φ :: r⟩
  | .andL _ _ fs l r => ⟨.bigAnd fs :: l, r⟩
  | .andR _ fs l r => ⟨l, .bigAnd fs :: r⟩
  | .orL _ fs l r => ⟨.bigOr fs :: l, r⟩
  | .orR _ _ fs l r => ⟨l, .bigOr fs :: r⟩
  | .modPEmptyTrue => ⟨[], [.modPGate ⟨0, hp⟩ []]⟩
  | .modPEmptyFalse r => ⟨[.modPGate r []], []⟩
  | .modPStepTrueIn r f fs => ⟨[f, .modPGate (prevMod hp r) fs], [.modPGate r (f :: fs)]⟩
  | .modPStepTrueOut r f fs => ⟨[f, .modPGate r (f :: fs)], [.modPGate (prevMod hp r) fs]⟩
  | .modPStepFalseIn r f fs => ⟨[.modPGate r fs], [f, .modPGate r (f :: fs)]⟩
  | .modPStepFalseOut r f fs => ⟨[.modPGate r (f :: fs)], [f, .modPGate r fs]⟩
  | .modPUnique r₁ r₂ fs => ⟨[.modPGate r₁ fs, .modPGate r₂ fs], []⟩
  | .modPExhaust fs => ⟨[], (List.finRange p).map (fun r => .modPGate r fs)⟩

/-- Safe list lookup helper avoiding parenthesized bracket-index ambiguity. -/
def ac0ModPGet {α : Type} (l : List α) (i : Nat) : Option α := l[i]?

/-- Shifting step references leaves the derived `sequent` unchanged. -/
theorem AC0ModPFregeStep.sequent_shift {p n : Nat} (_hp : 0 < p) (off : Nat)
    (s : AC0ModPFregeStep p n) : (s.shift off).sequent _hp = s.sequent _hp := by
  cases s <;> rfl

/-- Step-validity checker for `AC0ModPFregeStep p n` against CNF hypotheses `cnf` and derived
sequent trace `prev`. -/
def AC0ModPFregeStep.isValid {p n : Nat} (_hp : 0 < p) (cnf : CNF n)
    (prev : List (AC0ModPSequent p n)) : AC0ModPFregeStep p n → Bool
  | .hyp c => decide (c ∈ cnf)
  | .ax _ => true
  | .constFalseL => true
  | .constTrueR => true
  | .struct idx l r =>
      match ac0ModPGet prev idx with
      | some S => decide (∀ φ ∈ S.lhs, φ ∈ l) && decide (∀ ψ ∈ S.rhs, ψ ∈ r)
      | none => false
  | .cut i j φ l r =>
      match ac0ModPGet prev i, ac0ModPGet prev j with
      | some S1, some S2 =>
          decide (S1.rhs = φ :: r) && decide (S2.lhs = φ :: l) &&
          decide (S1.lhs = l) && decide (S2.rhs = r)
      | _, _ => false
  | .negL i φ l r => decide (ac0ModPGet prev i = some ⟨l, φ :: r⟩)
  | .negR i φ l r => decide (ac0ModPGet prev i = some ⟨φ :: l, r⟩)
  | .andL i k fs l r =>
      decide (k < fs.length) && decide (ac0ModPGet prev i = some ⟨fs.getD k (.const true) :: l, r⟩)
  | .andR ks fs l r =>
      decide (ks.length = fs.length) &&
      (ks.zip fs).all (fun p => decide (ac0ModPGet prev p.1 = some ⟨l, p.2 :: r⟩))
  | .orL ks fs l r =>
      decide (ks.length = fs.length) &&
      (ks.zip fs).all (fun p => decide (ac0ModPGet prev p.1 = some ⟨p.2 :: l, r⟩))
  | .orR i k fs l r =>
      decide (k < fs.length) && decide (ac0ModPGet prev i = some ⟨l, fs.getD k (.const false) :: r⟩)
  | .modPEmptyTrue => true
  | .modPEmptyFalse r => decide (r.val ≠ 0)
  | .modPStepTrueIn _ _ _ => true
  | .modPStepTrueOut _ _ _ => true
  | .modPStepFalseIn _ _ _ => true
  | .modPStepFalseOut _ _ _ => true
  | .modPUnique r₁ r₂ _ => decide (r₁ ≠ r₂)
  | .modPExhaust _ => true

/-- Execute a list of `AC0ModPFregeStep`s, accumulating all derived sequents. -/
def ac0ModPRun {p n : Nat} (hp : 0 < p) (prev : List (AC0ModPSequent p n)) :
    List (AC0ModPFregeStep p n) → List (AC0ModPSequent p n)
  | [] => prev
  | s :: ss => ac0ModPRun hp (prev ++ [s.sequent hp]) ss

/-- Sequential validity checker for a list of `AC0ModPFregeStep`s. -/
def ac0ModPStepsValid {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (prev : List (AC0ModPSequent p n)) : List (AC0ModPFregeStep p n) → Bool
  | [] => true
  | s :: ss => s.isValid hp cnf prev && ac0ModPStepsValid hp cnf (prev ++ [s.sequent hp]) ss

/-- Length of `ac0ModPRun hp prev ss`. -/
theorem ac0ModPRun_length {p n : Nat} (hp : 0 < p) (prev : List (AC0ModPSequent p n))
    (ss : List (AC0ModPFregeStep p n)) :
    (ac0ModPRun hp prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [ac0ModPRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- `ac0ModPRun` distributes over step-list append. -/
theorem ac0ModPRun_append {p n : Nat} (hp : 0 < p) (prev : List (AC0ModPSequent p n))
    (s1 s2 : List (AC0ModPFregeStep p n)) :
    ac0ModPRun hp prev (s1 ++ s2) = ac0ModPRun hp (ac0ModPRun hp prev s1) s2 := by
  induction s1 generalizing prev with
  | nil => rfl
  | cons s ss ih => exact ih (prev ++ [s.sequent hp])

/-- Appending steps leaves previously derived trace entries intact. -/
theorem ac0ModPRun_getElem?_append {p n : Nat} (hp : 0 < p) (prev : List (AC0ModPSequent p n))
    (ss : List (AC0ModPFregeStep p n)) (i : Nat) (hi : i < prev.length) :
    ac0ModPGet (ac0ModPRun hp prev ss) i = prev[i]? := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [ac0ModPRun]
      rw [ih (prev ++ [s.sequent hp]) (by rw [List.length_append]; omega),
        List.getElem?_append_left hi]

/-- Running shifted steps `ss.map (.shift pfx.length)` after `pfx` preserves `isValid` and
appends the exact same trace. -/
theorem ac0ModPRun_shift_append {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (pfx ext : List (AC0ModPSequent p n)) (ss : List (AC0ModPFregeStep p n))
    (hval : ac0ModPStepsValid hp cnf ext ss = true) :
    ac0ModPRun hp (pfx ++ ext) (ss.map (AC0ModPFregeStep.shift pfx.length)) =
      pfx ++ ac0ModPRun hp ext ss ∧
    ac0ModPStepsValid hp cnf (pfx ++ ext) (ss.map (AC0ModPFregeStep.shift pfx.length)) = true := by
  induction ss generalizing ext with
  | nil => exact ⟨rfl, rfl⟩
  | cons s ss ih =>
      simp only [ac0ModPStepsValid, Bool.and_eq_true] at hval
      rw [List.map_cons, ac0ModPRun, ac0ModPStepsValid, AC0ModPFregeStep.sequent_shift]
      have hlookup : ∀ j : Nat, ac0ModPGet (pfx ++ ext) (j + pfx.length) = ac0ModPGet ext j := fun j => by
        dsimp only [ac0ModPGet]
        rw [List.getElem?_append_right (Nat.le_add_left pfx.length j), Nat.add_sub_cancel]
      have hstep : (s.shift pfx.length).isValid hp cnf (pfx ++ ext) = s.isValid hp cnf ext := by
        cases s with
        | hyp _ | ax _ | constFalseL | constTrueR | modPEmptyTrue | modPEmptyFalse _
        | modPStepTrueIn _ _ _ | modPStepTrueOut _ _ _ | modPStepFalseIn _ _ _
        | modPStepFalseOut _ _ _ | modPUnique _ _ _ | modPExhaust _ => rfl
        | struct idx l r =>
            dsimp only [AC0ModPFregeStep.shift, AC0ModPFregeStep.isValid]
            rw [hlookup]
        | cut i j φ l r =>
            dsimp only [AC0ModPFregeStep.shift, AC0ModPFregeStep.isValid]
            rw [hlookup, hlookup]
        | negL i φ l r =>
            dsimp only [AC0ModPFregeStep.shift, AC0ModPFregeStep.isValid]
            rw [hlookup]
        | negR i φ l r =>
            dsimp only [AC0ModPFregeStep.shift, AC0ModPFregeStep.isValid]
            rw [hlookup]
        | andL i k fs l r =>
            dsimp only [AC0ModPFregeStep.shift, AC0ModPFregeStep.isValid]
            rw [hlookup]
        | orR i k fs l r =>
            dsimp only [AC0ModPFregeStep.shift, AC0ModPFregeStep.isValid]
            rw [hlookup]
        | andR ks fs l r =>
            dsimp only [AC0ModPFregeStep.shift, AC0ModPFregeStep.isValid]
            rw [List.length_map]
            have hall : (List.zip (List.map (· + pfx.length) ks) fs).all
                  (fun q => decide (ac0ModPGet (pfx ++ ext) q.1 = some ⟨l, q.2 :: r⟩)) =
                (ks.zip fs).all (fun q => decide (ac0ModPGet ext q.1 = some ⟨l, q.2 :: r⟩)) := by
              clear hval
              induction ks generalizing fs with
              | nil => simp
              | cons k ks ihk =>
                  cases fs with
                  | nil => simp
                  | cons f fs =>
                      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, hlookup]
                      rw [ihk fs]
            rw [hall]
        | orL ks fs l r =>
            dsimp only [AC0ModPFregeStep.shift, AC0ModPFregeStep.isValid]
            rw [List.length_map]
            have hall : (List.zip (List.map (· + pfx.length) ks) fs).all
                  (fun q => decide (ac0ModPGet (pfx ++ ext) q.1 = some ⟨q.2 :: l, r⟩)) =
                (ks.zip fs).all (fun q => decide (ac0ModPGet ext q.1 = some ⟨q.2 :: l, r⟩)) := by
              clear hval
              induction ks generalizing fs with
              | nil => simp
              | cons k ks ihk =>
                  cases fs with
                  | nil => simp
                  | cons f fs =>
                      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, hlookup]
                      rw [ihk fs]
            rw [hall]
      have happ : pfx ++ ext ++ [s.sequent hp] = pfx ++ (ext ++ [s.sequent hp]) :=
        List.append_assoc pfx ext [s.sequent hp]
      rw [happ, hstep, hval.1, Bool.true_and]
      exact ih (ext ++ [s.sequent hp]) hval.2

private theorem zip_mem_of_getElem {α : Type} (ks : List Nat) (fs : List α)
    (hlen : ks.length = fs.length) {i : Nat} (hi : i < fs.length) :
    (ks[i]'(hlen.symm ▸ hi), fs[i]) ∈ ks.zip fs := by
  have hzlen : i < (ks.zip fs).length := by rw [List.length_zip, hlen, Nat.min_self]; exact hi
  let zp := ks.zip fs
  have hgz : zp[i] = (ks[i]'(hlen.symm ▸ hi), fs[i]) := List.getElem_zip
  rw [← hgz]
  exact List.getElem_mem hzlen

private theorem eval_modPGate_eq {p n : Nat} {r : Fin p} {fs : List (MF p n)} {a : Assignment n} :
    (AC0ModPCircuit.modPGate r fs).eval a = decide (fs.countP (fun c => c.eval a) % p = r.val) := by
  dsimp only [AC0ModPCircuit.eval]; rw [AC0ModPCircuit.evalListCount_eq]

/-- Soundness of a single valid `AC0ModPFregeStep` (`[propext, Quot.sound]`, zero `Classical.choice`). -/
theorem AC0ModPFregeStep.sound {p n : Nat} (hp : 0 < p) {cnf : CNF n}
    {prev : List (AC0ModPSequent p n)} {s : AC0ModPFregeStep p n}
    (hs : s.isValid hp cnf prev = true) {a : Assignment n} (ha : cnf.eval a = true)
    (hprev : ∀ S ∈ prev, S.eval a = true) : (s.sequent hp).eval a = true := by
  have heval_iff : ∀ S : AC0ModPSequent p n, S.eval a = true ↔
      ((∀ φ ∈ S.lhs, φ.eval a = true) → ∃ ψ ∈ S.rhs, ψ.eval a = true) := by
    intro S
    dsimp only [AC0ModPSequent.eval]
    constructor
    · intro hS hL
      cases h1 : S.lhs.all (fun φ => φ.eval a) with
      | false =>
          rw [List.all_eq_false] at h1
          obtain ⟨φ, hφm, hφf⟩ := h1
          exact False.elim (hφf (hL φ hφm))
      | true =>
          rw [h1] at hS
          simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at hS
          exact hS
    · intro himp
      cases h1 : S.lhs.all (fun φ => φ.eval a) with
      | false => simp
      | true =>
          simp only [Bool.not_true, Bool.false_or, List.any_eq_true]
          exact himp (fun φ hφ => List.all_eq_true.mp h1 φ hφ)
  rw [heval_iff]
  cases s with
  | hyp c =>
      intro _
      have hc : c ∈ cnf := of_decide_eq_true hs
      refine ⟨clauseToAC0ModP c, List.mem_singleton_self _, ?_⟩
      rw [clauseToAC0ModP_eval]
      exact (CNF.eval_eq_true_iff cnf a).mp ha c hc
  | ax φ =>
      intro hL
      exact ⟨φ, List.mem_singleton_self _, hL φ (List.mem_singleton_self _)⟩
  | constFalseL =>
      intro hL
      have h := hL (.const false) (List.mem_singleton_self _)
      cases h
  | constTrueR =>
      intro _
      exact ⟨.const true, List.mem_singleton_self _, rfl⟩
  | struct idx l r =>
      dsimp only [AC0ModPFregeStep.isValid, AC0ModPFregeStep.sequent] at hs ⊢
      rcases hidx : ac0ModPGet prev idx with _ | S
      · rw [hidx] at hs; cases hs
      · rw [hidx] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        have hidx_get : prev[idx]? = some S := hidx
        have hS := (heval_iff S).mp (hprev S (List.mem_of_getElem? hidx_get))
        intro hL
        obtain ⟨ψ, hψS, hψt⟩ := hS (fun φ hφ => hL φ (hs.1 φ hφ))
        exact ⟨ψ, hs.2 ψ hψS, hψt⟩
  | cut i j φ l r =>
      dsimp only [AC0ModPFregeStep.isValid, AC0ModPFregeStep.sequent] at hs ⊢
      rcases hi : ac0ModPGet prev i with _ | S1
      · rw [hi] at hs; cases hs
      · rcases hj : ac0ModPGet prev j with _ | S2
        · rw [hi, hj] at hs; cases hs
        · rw [hi, hj] at hs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨⟨⟨hr1, hl2⟩, hl1⟩, hr2⟩ := hs
          have hi_get : prev[i]? = some S1 := hi
          have hj_get : prev[j]? = some S2 := hj
          have h1 := (heval_iff S1).mp (hprev S1 (List.mem_of_getElem? hi_get))
          have h2 := (heval_iff S2).mp (hprev S2 (List.mem_of_getElem? hj_get))
          rw [hr1, hl1] at h1
          rw [hl2, hr2] at h2
          intro hL
          obtain ⟨ψ, hψ, hψt⟩ := h1 hL
          rcases List.mem_cons.mp hψ with rfl | hψr
          · exact h2 (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hxl
              · exact hψt
              · exact hL x hxl)
          · exact ⟨ψ, hψr, hψt⟩
  | negL i φ l r =>
      dsimp only [AC0ModPFregeStep.isValid, AC0ModPFregeStep.sequent] at hs ⊢
      have hi : prev[i]? = some ⟨l, φ :: r⟩ := of_decide_eq_true hs
      have hS := (heval_iff ⟨l, φ :: r⟩).mp (hprev _ (List.mem_of_getElem? hi))
      intro hL
      have hφ_neg : (AC0ModPCircuit.neg φ).eval a = true := hL _ (List.mem_cons_self ..)
      have hφf : φ.eval a = false := by
        dsimp only [AC0ModPCircuit.eval] at hφ_neg
        cases hf : φ.eval a with
        | false => rfl
        | true => rw [hf] at hφ_neg; cases hφ_neg
      obtain ⟨ψ, hψ, hψt⟩ := hS (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      rcases List.mem_cons.mp hψ with rfl | hψr
      · rw [hφf] at hψt; cases hψt
      · exact ⟨ψ, hψr, hψt⟩
  | negR i φ l r =>
      dsimp only [AC0ModPFregeStep.isValid, AC0ModPFregeStep.sequent] at hs ⊢
      have hi : prev[i]? = some ⟨φ :: l, r⟩ := of_decide_eq_true hs
      have hS := (heval_iff ⟨φ :: l, r⟩).mp (hprev _ (List.mem_of_getElem? hi))
      intro hL
      cases hφ : φ.eval a with
      | false =>
          refine ⟨.neg φ, List.mem_cons_self .., ?_⟩
          dsimp only [AC0ModPCircuit.eval]; rw [hφ]; rfl
      | true =>
          obtain ⟨ψ, hψr, hψt⟩ := hS (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hxl
            · exact hφ
            · exact hL x hxl)
          exact ⟨ψ, List.mem_cons_of_mem _ hψr, hψt⟩
  | andL i k fs l r =>
      dsimp only [AC0ModPFregeStep.isValid, AC0ModPFregeStep.sequent] at hs ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      have hS := (heval_iff _).mp (hprev _ (List.mem_of_getElem? hs.2))
      intro hL
      have hand : (AC0ModPCircuit.bigAnd fs).eval a = true := hL _ (List.mem_cons_self ..)
      dsimp only [AC0ModPCircuit.eval] at hand
      rw [AC0ModPCircuit.evalListAll_eq, List.all_eq_true] at hand
      have hmem : fs.getD k (.const true) ∈ fs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.1, Option.getD_some]
        exact List.getElem_mem hs.1
      exact hS (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxl
        · exact hand _ hmem
        · exact hL x (List.mem_cons_of_mem _ hxl))
  | andR ks fs l r =>
      dsimp only [AC0ModPFregeStep.isValid, AC0ModPFregeStep.sequent] at hs ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
      intro hL
      cases hfa : fs.all (fun f => f.eval a) with
      | true =>
          refine ⟨.bigAnd fs, List.mem_cons_self .., ?_⟩
          dsimp only [AC0ModPCircuit.eval]
          rw [AC0ModPCircuit.evalListAll_eq, hfa]
      | false =>
          obtain ⟨f, hf_mem, hf2⟩ := List.all_eq_false.mp hfa
          have hf_false : f.eval a = false := by
            cases hfe : f.eval a with
            | false => rfl
            | true => exact False.elim (hf2 hfe)
          obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hf_mem
          have hkf : (ks[i]'(hs.1.symm ▸ hi_lt), f) ∈ ks.zip fs :=
            hi_eq ▸ zip_mem_of_getElem ks fs hs.1 hi_lt
          have hpk : prev[(ks[i]'(hs.1.symm ▸ hi_lt), f).1]? =
              some ⟨l, (ks[i]'(hs.1.symm ▸ hi_lt), f).2 :: r⟩ := hs.2 _ hkf
          have hS := (heval_iff _).mp (hprev _ (List.mem_of_getElem? hpk))
          obtain ⟨ψ, hψ, hψt⟩ := hS hL
          rcases List.mem_cons.mp hψ with rfl | hψr
          · rw [hf_false] at hψt; cases hψt
          · exact ⟨ψ, List.mem_cons_of_mem _ hψr, hψt⟩
  | orL ks fs l r =>
      dsimp only [AC0ModPFregeStep.isValid, AC0ModPFregeStep.sequent] at hs ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
      intro hL
      have hor : (AC0ModPCircuit.bigOr fs).eval a = true := hL _ (List.mem_cons_self ..)
      dsimp only [AC0ModPCircuit.eval] at hor
      rw [AC0ModPCircuit.evalListAny_eq, List.any_eq_true] at hor
      obtain ⟨f, hf_mem, hf_true⟩ := hor
      obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hf_mem
      have hkf : (ks[i]'(hs.1.symm ▸ hi_lt), f) ∈ ks.zip fs :=
        hi_eq ▸ zip_mem_of_getElem ks fs hs.1 hi_lt
      have hpk : prev[(ks[i]'(hs.1.symm ▸ hi_lt), f).1]? =
          some ⟨(ks[i]'(hs.1.symm ▸ hi_lt), f).2 :: l, r⟩ := hs.2 _ hkf
      have hS := (heval_iff _).mp (hprev _ (List.mem_of_getElem? hpk))
      exact hS (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxl
        · exact hf_true
        · exact hL x (List.mem_cons_of_mem _ hxl))
  | orR i k fs l r =>
      dsimp only [AC0ModPFregeStep.isValid, AC0ModPFregeStep.sequent] at hs ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      have hS := (heval_iff _).mp (hprev _ (List.mem_of_getElem? hs.2))
      intro hL
      obtain ⟨ψ, hψ, hψt⟩ := hS hL
      rcases List.mem_cons.mp hψ with hhead | hψr
      · have hmem : fs.getD k (.const false) ∈ fs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs.1, Option.getD_some]
          exact List.getElem_mem hs.1
        refine ⟨.bigOr fs, List.mem_cons_self .., ?_⟩
        dsimp only [AC0ModPCircuit.eval]
        rw [AC0ModPCircuit.evalListAny_eq, List.any_eq_true]
        exact ⟨_, hmem, hhead ▸ hψt⟩
      · exact ⟨ψ, List.mem_cons_of_mem _ hψr, hψt⟩
  | modPEmptyTrue =>
      intro _
      refine ⟨.modPGate ⟨0, hp⟩ [], List.mem_singleton_self _, ?_⟩
      rw [eval_modPGate_eq]; simp [Nat.zero_mod]
  | modPEmptyFalse r =>
      intro hL
      have hne : r.val ≠ 0 := of_decide_eq_true hs
      have hev := hL (.modPGate r []) (List.mem_singleton_self _)
      rw [eval_modPGate_eq, List.countP_nil, Nat.zero_mod] at hev
      exact False.elim (hne (of_decide_eq_true hev).symm)
  | modPStepTrueIn r f fs =>
      intro hL
      have hf := hL f (List.mem_cons_self ..)
      have hm := hL (.modPGate (prevMod hp r) fs) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      rw [eval_modPGate_eq, decide_eq_true_eq] at hm
      refine ⟨.modPGate r (f :: fs), List.mem_singleton_self _, ?_⟩
      rw [eval_modPGate_eq, List.countP_cons, hf, decide_eq_true_eq]
      exact (mod_succ_eq_iff_mod_eq_prevMod hp r _).mpr hm
  | modPStepTrueOut r f fs =>
      intro hL
      have hf := hL f (List.mem_cons_self ..)
      have hm := hL (.modPGate r (f :: fs)) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      rw [eval_modPGate_eq, List.countP_cons, hf, decide_eq_true_eq] at hm
      refine ⟨.modPGate (prevMod hp r) fs, List.mem_singleton_self _, ?_⟩
      rw [eval_modPGate_eq, decide_eq_true_eq]
      exact (mod_succ_eq_iff_mod_eq_prevMod hp r _).mp hm
  | modPStepFalseIn r f fs =>
      intro hL
      have hm := hL (.modPGate r fs) (List.mem_singleton_self _)
      rw [eval_modPGate_eq, decide_eq_true_eq] at hm
      cases hf : f.eval a with
      | true => exact ⟨f, List.mem_cons_self .., hf⟩
      | false =>
          refine ⟨.modPGate r (f :: fs), List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
          rw [eval_modPGate_eq, List.countP_cons, hf]
          simpa [Nat.add_zero, decide_eq_true_eq] using hm
  | modPStepFalseOut r f fs =>
      intro hL
      have hm := hL (.modPGate r (f :: fs)) (List.mem_singleton_self _)
      rw [eval_modPGate_eq, List.countP_cons, decide_eq_true_eq] at hm
      cases hf : f.eval a with
      | true => exact ⟨f, List.mem_cons_self .., hf⟩
      | false =>
          simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hm
          refine ⟨.modPGate r fs, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
          rw [eval_modPGate_eq, decide_eq_true_eq]
          exact hm
  | modPUnique r₁ r₂ fs =>
      intro hL
      have hne : r₁ ≠ r₂ := of_decide_eq_true hs
      have h1 := hL (.modPGate r₁ fs) (List.mem_cons_self ..)
      have h2 := hL (.modPGate r₂ fs) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      rw [eval_modPGate_eq, decide_eq_true_eq] at h1 h2
      exact False.elim (hne (Fin.ext (h1.symm.trans h2)))
  | modPExhaust fs =>
      intro _
      let rem : Fin p := ⟨(fs.countP (fun c => c.eval a)) % p, Nat.mod_lt _ hp⟩
      refine ⟨.modPGate rem fs, List.mem_map.mpr ⟨rem, List.mem_finRange rem, rfl⟩, ?_⟩
      rw [eval_modPGate_eq, decide_eq_true_eq]

private theorem ac0ModPStepsValid_sound_inv {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (ss : List (AC0ModPFregeStep p n)) :
    ∀ (prev : List (AC0ModPSequent p n)) (a : Assignment n),
      cnf.eval a = true →
      ac0ModPStepsValid hp cnf prev ss = true →
      (∀ S ∈ prev, S.eval a = true) →
      ∀ S ∈ ac0ModPRun hp prev ss, S.eval a = true := by
  induction ss with
  | nil =>
      intro prev a _ _ hprev S hS
      exact hprev S hS
  | cons s ss ih =>
      intro prev a ha hval hprev S hS
      simp only [ac0ModPStepsValid, Bool.and_eq_true] at hval
      apply ih (prev ++ [s.sequent hp]) a ha hval.2
      · intro T hT
        rcases List.mem_append.mp hT with hTprev | hTnew
        · exact hprev T hTprev
        · rw [List.mem_singleton.mp hTnew]
          exact AC0ModPFregeStep.sound hp hval.1 ha hprev
      · exact hS

/-- Constant-depth `AC⁰[p]`-Frege derivation of `target` from `cnf` at maximum formula depth `d`. -/
structure AC0ModPFregeDerivation (p : Nat) (hp : 0 < p) {n : Nat} (cnf : CNF n) (d : Nat)
    (target : AC0ModPSequent p n) where
  steps : List (AC0ModPFregeStep p n)
  valid : ac0ModPStepsValid hp cnf [] steps = true
  nonempty : steps ≠ []
  last_eq : (ac0ModPRun hp [] steps).getD (steps.length - 1) ⟨[], []⟩ = target
  depth_le : (ac0ModPRun hp [] steps).foldl (fun acc S => max acc S.depth) 0 ≤ d

private abbrev MD (p : Nat) (hp : 0 < p) {n : Nat} (cnf : CNF n) (d : Nat) (S : MS p n) :=
  AC0ModPFregeDerivation p hp cnf d S

/-- Total symbol size of an `AC0ModPFregeDerivation`. -/
def AC0ModPFregeDerivation.symbolSize {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {target : AC0ModPSequent p n} (π : AC0ModPFregeDerivation p hp cnf d target) : Nat :=
  (ac0ModPRun hp [] π.steps).foldl (fun acc S => acc + S.size) 0 + 1

/-- Step count of an `AC0ModPFregeDerivation`. -/
def AC0ModPFregeDerivation.stepCount {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {target : AC0ModPSequent p n} (π : AC0ModPFregeDerivation p hp cnf d target) : Nat :=
  π.steps.length

/-- Concrete constant-depth `AC⁰[p]`-Frege refutation of `cnf` deriving the empty sequent `⟨[], []⟩`. -/
abbrev AC0ModPFregeRefutation (p : Nat) (hp : 0 < p) {n : Nat} (cnf : CNF n) (d : Nat) :=
  AC0ModPFregeDerivation p hp cnf d ⟨[], []⟩

/-- **Unconditional Soundness of Constant-Depth `AC⁰[p]`-Frege (`[propext, Quot.sound]`):**
every derivation `AC0ModPFregeDerivation p hp cnf d target` certifies `cnf.eval a = true → target.eval a = true`. -/
theorem ac0ModPFrege_sound {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {target : AC0ModPSequent p n} (π : AC0ModPFregeDerivation p hp cnf d target) :
    ∀ a : Assignment n, cnf.eval a = true → target.eval a = true := by
  intro a ha
  have hall := ac0ModPStepsValid_sound_inv hp cnf π.steps [] a ha π.valid (fun _ h => by cases h)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (ac0ModPRun hp [] π.steps).length := by
    rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hmem : (ac0ModPRun hp [] π.steps).getD (π.steps.length - 1) ⟨[], []⟩ ∈
      ac0ModPRun hp [] π.steps := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hev := hall _ hmem
  rwa [π.last_eq] at hev

/-- Every `AC0ModPFregeRefutation p hp cnf d` certifies `cnf.Unsatisfiable`. -/
theorem ac0ModPFrege_refutation_sound {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    (π : AC0ModPFregeRefutation p hp cnf d) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have h := ac0ModPFrege_sound π a ha
      cases h

/-- Depth-`d` `AC⁰[p]`-Frege packaged as a `CNFProofSystem`. -/
def ac0ModPFregeSystem (p d : Nat) (hp : 0 < p) : CNFProofSystem where
  Proof := fun cnf => AC0ModPFregeRefutation p hp cnf d
  size := fun π => π.symbolSize
  sound := fun π => ac0ModPFrege_refutation_sound π

/-! ### Trace Composition, Index Shifting, and Derived `MOD_p` Rules -/

/-- Append equation for `foldl max`. -/
theorem foldl_max_append {α : Type} (f : α → Nat) (l₁ l₂ : List α) (init : Nat) :
    (l₁ ++ l₂).foldl (fun acc x => max acc (f x)) init =
      l₂.foldl (fun acc x => max acc (f x)) (l₁.foldl (fun acc x => max acc (f x)) init) :=
  List.foldl_append

/-- Monotonicity of `foldl max` in its initial accumulator. -/
theorem foldl_max_mono_init {α : Type} (f : α → Nat) (l : List α) (a b : Nat) (h : a ≤ b) :
    l.foldl (fun acc x => max acc (f x)) a ≤ l.foldl (fun acc x => max acc (f x)) b := by
  induction l generalizing a b with
  | nil => exact h
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact ih (max a (f x)) (max b (f x)) (Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)

/-- Upper bound on `foldl max` from initial bound and element bounds. -/
theorem foldl_max_le_bound {α : Type} (f : α → Nat) (l : List α) (init B : Nat)
    (hi : init ≤ B) (hl : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc x => max acc (f x)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hi, hl x (List.mem_cons_self ..)⟩)
        (fun y hy => hl y (List.mem_cons_of_mem _ hy))

/-- Decompose `foldl max` with nonzero `init` into `max init (foldl max ... 0)`. -/
theorem foldl_max_eq_max_zero {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => max acc (f x)) init = max init (l.foldl (fun acc x => max acc (f x)) 0) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih (max init (f x)), ih (max 0 (f x))]
      omega

/-- Decompose `foldl (+)` with nonzero `init` into `init + foldl (+) ... 0`. -/
theorem foldl_sum_add_init {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f x), ih (f x)]
      omega

/-- Exact `last_eq` for a non-empty step list appended at the end. -/
theorem ac0ModPRun_getD_last {p n : Nat} (hp : 0 < p) (s : AC0ModPFregeStep p n)
    (ss : List (AC0ModPFregeStep p n)) :
    (ac0ModPRun hp [] (ss ++ [s])).getD ((ss ++ [s]).length - 1) ⟨[], []⟩ = s.sequent hp := by
  rw [ac0ModPRun_append, ac0ModPRun, ac0ModPRun, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [ac0ModPRun_length, List.length_nil, Nat.zero_add,
      List.length_append, List.length_singleton]; omega),
    ac0ModPRun_length, List.length_nil, Nat.zero_add, List.length_append, List.length_singleton,
    Nat.add_sub_cancel, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Look up the final sequent of a valid derivation in its own trace at `steps.length - 1`. -/
theorem AC0ModPFregeDerivation.getElem?_last {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n}
    {d : Nat} {target : AC0ModPSequent p n} (D : AC0ModPFregeDerivation p hp cnf d target) :
    ac0ModPGet (ac0ModPRun hp [] D.steps) (D.steps.length - 1) = some target := by
  have hpos : 0 < D.steps.length := List.length_pos_of_ne_nil D.nonempty
  have hlt : D.steps.length - 1 < (ac0ModPRun hp [] D.steps).length := by
    rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hget : (ac0ModPRun hp [] D.steps).getD (D.steps.length - 1) ⟨[], []⟩ = target := D.last_eq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hget
  dsimp only [ac0ModPGet]
  rw [List.getElem?_eq_getElem hlt, hget]

/-- Construct a single-step `AC0ModPFregeDerivation`. -/
def AC0ModPFregeDerivation.ofStep {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n)
    (s : AC0ModPFregeStep p n) (hs : s.isValid hp cnf [] = true) :
    AC0ModPFregeDerivation p hp cnf (s.sequent hp).depth (s.sequent hp) where
  steps := [s]
  valid := by simp [ac0ModPStepsValid, hs]
  nonempty := by simp
  last_eq := by simp [ac0ModPRun]
  depth_le := by simp [ac0ModPRun]

/-- Symbol size bound for `ofStep`. -/
theorem AC0ModPFregeDerivation.ofStep_symbolSize {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n)
    (s : AC0ModPFregeStep p n) (hs : s.isValid hp cnf [] = true) :
    (AC0ModPFregeDerivation.ofStep hp cnf s hs).symbolSize = (s.sequent hp).size + 1 := by
  simp [symbolSize, ofStep, ac0ModPRun]

/-- Append one valid step onto an existing derivation `D`, computing the shifted step with
`D.steps.length - 1` pointing to `D`'s target sequent. -/
def AC0ModPFregeDerivation.extend1 {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {S : AC0ModPSequent p n} (D : AC0ModPFregeDerivation p hp cnf d S)
    (fstep : Nat → AC0ModPFregeStep p n)
    (hval : (fstep (D.steps.length - 1)).isValid hp cnf (ac0ModPRun hp [] D.steps) = true) :
    AC0ModPFregeDerivation p hp cnf (max d ((fstep (D.steps.length - 1)).sequent hp).depth)
      ((fstep (D.steps.length - 1)).sequent hp) where
  steps := D.steps ++ [fstep (D.steps.length - 1)]
  valid := by
    have haux : ∀ (prev : List (AC0ModPSequent p n)) (ss : List (AC0ModPFregeStep p n))
        (t : AC0ModPFregeStep p n),
        ac0ModPStepsValid hp cnf prev ss = true →
        t.isValid hp cnf (ac0ModPRun hp prev ss) = true →
        ac0ModPStepsValid hp cnf prev (ss ++ [t]) = true := by
      intro prev ss t hv ht
      induction ss generalizing prev with
      | nil => simpa [ac0ModPStepsValid, ac0ModPRun] using ht
      | cons x xs ih =>
          simp only [List.cons_append, ac0ModPStepsValid, Bool.and_eq_true] at hv ⊢
          exact ⟨hv.1, ih (prev ++ [x.sequent hp]) hv.2 ht⟩
    exact haux [] D.steps (fstep (D.steps.length - 1)) D.valid hval
  nonempty := by simp
  last_eq := ac0ModPRun_getD_last hp _ D.steps
  depth_le := by
    rw [ac0ModPRun_append, ac0ModPRun, ac0ModPRun]
    rw [foldl_max_append, List.foldl_cons, List.foldl_nil]
    have hd := D.depth_le
    omega

/-- Symbol size equation for `extend1`. -/
theorem AC0ModPFregeDerivation.extend1_symbolSize {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n}
    {d : Nat} {S : AC0ModPSequent p n} (D : AC0ModPFregeDerivation p hp cnf d S)
    (fstep : Nat → AC0ModPFregeStep p n)
    (hval : (fstep (D.steps.length - 1)).isValid hp cnf (ac0ModPRun hp [] D.steps) = true) :
    (D.extend1 fstep hval).symbolSize =
      D.symbolSize + ((fstep (D.steps.length - 1)).sequent hp).size := by
  dsimp only [symbolSize, extend1]
  rw [ac0ModPRun_append, ac0ModPRun, ac0ModPRun, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  omega

/-- Combine two independent derivations `D₁, D₂` and append one combining step referencing their
endpoints (`i₁ = D₁.steps.length - 1`, `i₂ = D₁.steps.length + D₂.steps.length - 1`). -/
def AC0ModPFregeDerivation.extend2 {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n}
    {d₁ d₂ : Nat} {S₁ S₂ : AC0ModPSequent p n}
    (D₁ : AC0ModPFregeDerivation p hp cnf d₁ S₁)
    (D₂ : AC0ModPFregeDerivation p hp cnf d₂ S₂)
    (fstep : Nat → Nat → AC0ModPFregeStep p n)
    (hval : ∀ (prev : List (AC0ModPSequent p n)) (i₁ i₂ : Nat),
      prev[i₁]? = some S₁ → prev[i₂]? = some S₂ →
      (fstep i₁ i₂).isValid hp cnf prev = true) :
    AC0ModPFregeDerivation p hp cnf
      (max (max d₁ d₂)
        ((fstep (D₁.steps.length - 1) (D₁.steps.length + (D₂.steps.length - 1))).sequent hp).depth)
      ((fstep (D₁.steps.length - 1) (D₁.steps.length + (D₂.steps.length - 1))).sequent hp) :=
  let s_shift := D₂.steps.map (AC0ModPFregeStep.shift D₁.steps.length)
  let s_comb := fstep (D₁.steps.length - 1) (D₁.steps.length + (D₂.steps.length - 1))
  let combined_steps := D₁.steps ++ s_shift
  have htr : ac0ModPRun hp [] combined_steps = ac0ModPRun hp [] D₁.steps ++ ac0ModPRun hp [] D₂.steps := by
    dsimp only [combined_steps, s_shift]
    rw [ac0ModPRun_append]
    have hlen : (ac0ModPRun hp [] D₁.steps).length = D₁.steps.length := by
      rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]
    rw [← hlen]
    have hsh := (ac0ModPRun_shift_append hp cnf (ac0ModPRun hp [] D₁.steps) [] D₂.steps D₂.valid).1
    simpa only [List.append_nil] using hsh
  have hcomb_val : ac0ModPStepsValid hp cnf [] combined_steps = true := by
    have haux : ∀ (prev : List (AC0ModPSequent p n)) (a b : List (AC0ModPFregeStep p n)),
        ac0ModPStepsValid hp cnf prev a = true →
        ac0ModPStepsValid hp cnf (ac0ModPRun hp prev a) b = true →
        ac0ModPStepsValid hp cnf prev (a ++ b) = true := by
      intro prev a b ha hb
      induction a generalizing prev with
      | nil => simpa [ac0ModPRun] using hb
      | cons x xs ih =>
          simp only [List.cons_append, ac0ModPStepsValid, Bool.and_eq_true] at ha ⊢
          exact ⟨ha.1, ih (prev ++ [x.sequent hp]) ha.2 hb⟩
    apply haux [] D₁.steps s_shift D₁.valid
    have hlen : (ac0ModPRun hp [] D₁.steps).length = D₁.steps.length := by
      rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]
    dsimp only [s_shift]
    rw [← hlen]
    have hsh := (ac0ModPRun_shift_append hp cnf (ac0ModPRun hp [] D₁.steps) [] D₂.steps D₂.valid).2
    simpa only [List.append_nil] using hsh
  have hi1 : ac0ModPGet (ac0ModPRun hp [] combined_steps) (D₁.steps.length - 1) = some S₁ := by
    rw [htr]
    have hpos1 : 0 < D₁.steps.length := List.length_pos_of_ne_nil D₁.nonempty
    have hlt1 : D₁.steps.length - 1 < (ac0ModPRun hp [] D₁.steps).length := by
      rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos1 Nat.one_pos
    dsimp only [ac0ModPGet]
    rw [List.getElem?_append_left hlt1]
    exact D₁.getElem?_last
  have hi2 : ac0ModPGet (ac0ModPRun hp [] combined_steps)
      (D₁.steps.length + (D₂.steps.length - 1)) = some S₂ := by
    rw [htr]
    have hlen : (ac0ModPRun hp [] D₁.steps).length = D₁.steps.length := by
      rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]
    dsimp only [ac0ModPGet]
    rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
    exact D₂.getElem?_last
  { steps := combined_steps ++ [s_comb]
    valid := by
      have haux : ∀ (prev : List (AC0ModPSequent p n)) (a : List (AC0ModPFregeStep p n))
          (t : AC0ModPFregeStep p n),
          ac0ModPStepsValid hp cnf prev a = true →
          t.isValid hp cnf (ac0ModPRun hp prev a) = true →
          ac0ModPStepsValid hp cnf prev (a ++ [t]) = true := by
        intro prev a t ha ht
        induction a generalizing prev with
        | nil => simpa [ac0ModPStepsValid, ac0ModPRun] using ht
        | cons x xs ih =>
            simp only [List.cons_append, ac0ModPStepsValid, Bool.and_eq_true] at ha ⊢
            exact ⟨ha.1, ih (prev ++ [x.sequent hp]) ha.2 ht⟩
      exact haux [] combined_steps s_comb hcomb_val (hval _ _ _ hi1 hi2)
    nonempty := by simp
    last_eq := ac0ModPRun_getD_last hp s_comb combined_steps
    depth_le := by
      rw [ac0ModPRun_append, ac0ModPRun, ac0ModPRun, htr, foldl_max_append, foldl_max_append,
        List.foldl_cons, List.foldl_nil, foldl_max_eq_max_zero (fun S => S.depth) (ac0ModPRun hp [] D₂.steps)]
      have h1 := D₁.depth_le
      have h2 := D₂.depth_le
      dsimp only [s_comb]
      omega }

/-- Additive symbol-size bound for `extend2`. -/
theorem AC0ModPFregeDerivation.extend2_symbolSize {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n}
    {d₁ d₂ : Nat} {S₁ S₂ : AC0ModPSequent p n}
    (D₁ : AC0ModPFregeDerivation p hp cnf d₁ S₁)
    (D₂ : AC0ModPFregeDerivation p hp cnf d₂ S₂)
    (fstep : Nat → Nat → AC0ModPFregeStep p n)
    (hval : ∀ (prev : List (AC0ModPSequent p n)) (i₁ i₂ : Nat),
      prev[i₁]? = some S₁ → prev[i₂]? = some S₂ →
      (fstep i₁ i₂).isValid hp cnf prev = true) :
    (D₁.extend2 D₂ fstep hval).symbolSize ≤
      D₁.symbolSize + D₂.symbolSize +
        ((fstep (D₁.steps.length - 1) (D₁.steps.length + (D₂.steps.length - 1))).sequent hp).size := by
  dsimp only [symbolSize, extend2]
  have htr : ac0ModPRun hp [] (D₁.steps ++ D₂.steps.map (AC0ModPFregeStep.shift D₁.steps.length)) =
      ac0ModPRun hp [] D₁.steps ++ ac0ModPRun hp [] D₂.steps := by
    rw [ac0ModPRun_append]
    have hlen : (ac0ModPRun hp [] D₁.steps).length = D₁.steps.length := by
      rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]
    rw [← hlen]
    have hsh := (ac0ModPRun_shift_append hp cnf (ac0ModPRun hp [] D₁.steps) [] D₂.steps D₂.valid).1
    simpa only [List.append_nil] using hsh
  rw [ac0ModPRun_append, ac0ModPRun, ac0ModPRun, htr, List.foldl_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil,
    foldl_sum_add_init (fun S => S.size) (ac0ModPRun hp [] D₂.steps)]
  omega

/-- Weaken the depth bound on any `AC0ModPFregeDerivation`. -/
def AC0ModPFregeDerivation.weakenDepth {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n}
    {d d' : Nat} {S : AC0ModPSequent p n}
    (D : AC0ModPFregeDerivation p hp cnf d S) (hd : d ≤ d') :
    AC0ModPFregeDerivation p hp cnf d' S where
  steps := D.steps
  valid := D.valid
  nonempty := D.nonempty
  last_eq := D.last_eq
  depth_le := Nat.le_trans D.depth_le hd

/-- Depth weakening preserves `symbolSize`. -/
theorem AC0ModPFregeDerivation.weakenDepth_symbolSize {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n}
    {d d' : Nat} {S : AC0ModPSequent p n}
    (D : AC0ModPFregeDerivation p hp cnf d S) (hd : d ≤ d') :
    (D.weakenDepth hd).symbolSize = D.symbolSize :=
  rfl

/-- Combine two derivations `D₁` (`Γ ⇒ φ :: Δ`) and `D₂` (`φ :: Γ ⇒ Δ`) via `cut`. -/
def AC0ModPFregeDerivation.cutDeriv {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n}
    {d₁ d₂ : Nat} {φ : AC0ModPFormula p n} {Γ Δ : List (AC0ModPFormula p n)}
    (D₁ : AC0ModPFregeDerivation p hp cnf d₁ ⟨Γ, φ :: Δ⟩)
    (D₂ : AC0ModPFregeDerivation p hp cnf d₂ ⟨φ :: Γ, Δ⟩) :
    AC0ModPFregeDerivation p hp cnf (max (max d₁ d₂) (AC0ModPSequent.mk Γ Δ).depth) ⟨Γ, Δ⟩ :=
  D₁.extend2 D₂ (fun i j => .cut i j φ Γ Δ) (fun _ _ _ hi hj => by
    dsimp only [AC0ModPFregeStep.isValid, ac0ModPGet]
    rw [hi, hj]
    simp)

/-- Size bound for `cutDeriv`. -/
theorem AC0ModPFregeDerivation.cutDeriv_symbolSize {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n}
    {d₁ d₂ : Nat} {φ : AC0ModPFormula p n} {Γ Δ : List (AC0ModPFormula p n)}
    (D₁ : AC0ModPFregeDerivation p hp cnf d₁ ⟨Γ, φ :: Δ⟩)
    (D₂ : AC0ModPFregeDerivation p hp cnf d₂ ⟨φ :: Γ, Δ⟩) :
    (D₁.cutDeriv D₂).symbolSize ≤
      D₁.symbolSize + D₂.symbolSize + (AC0ModPSequent.mk Γ Δ).size :=
  D₁.extend2_symbolSize D₂ _ _

/-- Structural weakening / permutation / contraction step `struct`. -/
def AC0ModPFregeDerivation.structDeriv {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n}
    {d : Nat} {Γ₁ Δ₁ : List (AC0ModPFormula p n)}
    (D : AC0ModPFregeDerivation p hp cnf d ⟨Γ₁, Δ₁⟩)
    (Γ₂ Δ₂ : List (AC0ModPFormula p n))
    (hL : ∀ φ ∈ Γ₁, φ ∈ Γ₂) (hR : ∀ ψ ∈ Δ₁, ψ ∈ Δ₂) :
    AC0ModPFregeDerivation p hp cnf (max d (AC0ModPSequent.mk Γ₂ Δ₂).depth) ⟨Γ₂, Δ₂⟩ :=
  D.extend1 (fun i => .struct i Γ₂ Δ₂) (by
    rw [AC0ModPFregeStep.isValid, D.getElem?_last]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hL, hR⟩)

/-- Size bound for `structDeriv`. -/
theorem AC0ModPFregeDerivation.structDeriv_symbolSize {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n}
    {d : Nat} {Γ₁ Δ₁ : List (AC0ModPFormula p n)}
    (D : AC0ModPFregeDerivation p hp cnf d ⟨Γ₁, Δ₁⟩)
    (Γ₂ Δ₂ : List (AC0ModPFormula p n))
    (hL : ∀ φ ∈ Γ₁, φ ∈ Γ₂) (hR : ∀ ψ ∈ Δ₁, ψ ∈ Δ₂) :
    (D.structDeriv Γ₂ Δ₂ hL hR).symbolSize =
      D.symbolSize + (AC0ModPSequent.mk Γ₂ Δ₂).size :=
  D.extend1_symbolSize _ _

/-- Axiom `φ ⇒ φ` as a 1-step derivation. -/
def AC0ModPFregeDerivation.axDeriv {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n)
    (φ : AC0ModPFormula p n) :
    AC0ModPFregeDerivation p hp cnf φ.depth ⟨[φ], [φ]⟩ :=
  (AC0ModPFregeDerivation.ofStep hp cnf (.ax φ) rfl).weakenDepth (by
    dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth]
    omega)

/-- Exact symbol size of `axDeriv`: `2 * φ.size + 1` (plus `1` for `symbolSize = foldl + 1`, wait `2 * φ.size + 2`). -/
theorem AC0ModPFregeDerivation.axDeriv_symbolSize {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n)
    (φ : AC0ModPFormula p n) :
    (AC0ModPFregeDerivation.axDeriv hp cnf φ).symbolSize = 2 * φ.size + 2 := by
  dsimp only [symbolSize, axDeriv, weakenDepth, ofStep, ac0ModPRun, List.nil_append, List.foldl,
    AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
  omega

/-- `constFalseL`: `.const false ⇒` as a 1-step derivation of depth `0`. -/
def AC0ModPFregeDerivation.constFalseLDeriv {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n) :
    AC0ModPFregeDerivation p hp cnf 0 ⟨[.const false], []⟩ :=
  AC0ModPFregeDerivation.ofStep hp cnf .constFalseL rfl

/-- `constTrueR`: `⇒ .const true` as a 1-step derivation of depth `0`. -/
def AC0ModPFregeDerivation.constTrueRDeriv {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n) :
    AC0ModPFregeDerivation p hp cnf 0 ⟨[], [.const true]⟩ :=
  AC0ModPFregeDerivation.ofStep hp cnf .constTrueR rfl

/-- Indexed derivation item bundling a target sequent with its constant-depth derivation. -/
abbrev DerivItem (p : Nat) (hp : 0 < p) {n : Nat} (cnf : CNF n) (d : Nat) :=
  Σ S : AC0ModPSequent p n, AC0ModPFregeDerivation p hp cnf d S

private theorem mem_zip_map_add {α : Type} (off : Nat) :
    ∀ (l₁ : List Nat) (l₂ : List α) (q : Nat × α),
      q ∈ (l₁.map (· + off)).zip l₂ → ∃ a ∈ l₁.zip l₂, q = (a.1 + off, a.2)
  | [], _, _, hq => by cases hq
  | _ :: _, [], _, hq => by cases hq
  | r :: rs, y :: ys, q, hq => by
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
      rcases hq with rfl | htl
      · exact ⟨(r, y), List.mem_cons_self .., rfl⟩
      · obtain ⟨a, ha, rfl⟩ := mem_zip_map_add off rs ys q htl
        exact ⟨a, List.mem_cons_of_mem _ ha, rfl⟩

private theorem ac0ModPStepsValid_append_list_aux {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (prev : List (AC0ModPSequent p n)) (a b : List (AC0ModPFregeStep p n))
    (ha : ac0ModPStepsValid hp cnf prev a = true)
    (hb : ac0ModPStepsValid hp cnf (ac0ModPRun hp prev a) b = true) :
    ac0ModPStepsValid hp cnf prev (a ++ b) = true := by
  induction a generalizing prev with
  | nil => simpa [ac0ModPRun] using hb
  | cons x xs ih =>
      simp only [List.cons_append, ac0ModPStepsValid, Bool.and_eq_true] at ha ⊢
      exact ⟨ha.1, ih (prev ++ [x.sequent hp]) ha.2 hb⟩

/-- Concatenate a list of `DerivItem`s into a single valid trace, returning each item's
endpoint step index with an exact additive symbol-size bound and unchanged depth `≤ d`. -/
def combineDerivItems {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n) (d : Nat) :
    (items : List (DerivItem p hp cnf d)) →
      { res : List Nat × List (AC0ModPFregeStep p n) //
        res.1.length = items.length ∧
        ac0ModPStepsValid hp cnf [] res.2 = true ∧
        (ac0ModPRun hp [] res.2).foldl (fun acc T => max acc T.depth) 0 ≤ d ∧
        (∀ q ∈ res.1.zip items, ac0ModPGet (ac0ModPRun hp [] res.2) q.1 = some q.2.1) ∧
        (ac0ModPRun hp [] res.2).foldl (fun acc T => acc + T.size) 0 ≤
          (items.map (fun it => it.2.symbolSize)).sum }
  | [] =>
      ⟨([], []), rfl, rfl, Nat.zero_le d, (fun _ h => by cases h), Nat.le_refl 0⟩
  | it :: rest =>
      let ⟨⟨ridxs, rsteps⟩, hlen, hval, hdep, hget, hsum⟩ :=
        combineDerivItems hp cnf d rest
      let off := it.2.steps.length
      let steps := it.2.steps ++ rsteps.map (AC0ModPFregeStep.shift off)
      let idxs := (off - 1) :: ridxs.map (· + off)
      have hrun_it_len : (ac0ModPRun hp [] it.2.steps).length = off := by
        rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]
      have hsh := ac0ModPRun_shift_append hp cnf (ac0ModPRun hp [] it.2.steps) [] rsteps hval
      have htr : ac0ModPRun hp [] steps = ac0ModPRun hp [] it.2.steps ++ ac0ModPRun hp [] rsteps := by
        dsimp only [steps]
        rw [ac0ModPRun_append, ← hrun_it_len]
        simpa only [List.append_nil] using hsh.1
      have hcomb_val : ac0ModPStepsValid hp cnf [] steps = true := by
        apply ac0ModPStepsValid_append_list_aux hp cnf [] it.2.steps
          (rsteps.map (AC0ModPFregeStep.shift off)) it.2.valid
        rw [← hrun_it_len]
        simpa only [List.append_nil] using hsh.2
      have hcomb_dep : (ac0ModPRun hp [] steps).foldl (fun acc T => max acc T.depth) 0 ≤ d := by
        rw [htr, foldl_max_append,
          foldl_max_eq_max_zero (fun T => T.depth) (ac0ModPRun hp [] rsteps)]
        exact Nat.max_le.mpr ⟨it.2.depth_le, hdep⟩
      have hcomb_get : ∀ q ∈ idxs.zip (it :: rest),
          ac0ModPGet (ac0ModPRun hp [] steps) q.1 = some q.2.1 := by
        intro q hq
        rw [htr]
        dsimp only [idxs] at hq
        rw [List.zip_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq_rest
        · have hpos : 0 < off := List.length_pos_of_ne_nil it.2.nonempty
          have hlt : off - 1 < (ac0ModPRun hp [] it.2.steps).length := by
            rw [hrun_it_len]; exact Nat.sub_lt hpos Nat.one_pos
          dsimp only [ac0ModPGet]
          rw [List.getElem?_append_left hlt]
          exact it.2.getElem?_last
        · obtain ⟨⟨k, y⟩, hky, rfl⟩ := mem_zip_map_add off ridxs rest q hq_rest
          dsimp only [ac0ModPGet]
          rw [List.getElem?_append_right (by rw [hrun_it_len]; omega), hrun_it_len,
            Nat.add_sub_cancel]
          exact hget (k, y) hky
      have hcomb_sum : (ac0ModPRun hp [] steps).foldl (fun acc T => acc + T.size) 0 ≤
          (List.map (fun x => x.2.symbolSize) (it :: rest)).sum := by
        rw [htr, List.foldl_append, foldl_sum_add_init (fun T => T.size) (ac0ModPRun hp [] rsteps)]
        have hsym_it : (ac0ModPRun hp [] it.2.steps).foldl (fun acc T => acc + T.size) 0 + 1 =
            it.2.symbolSize := rfl
        dsimp only at hsum
        simp only [List.map_cons, List.sum_cons]
        omega
      ⟨(idxs, steps), by dsimp only [idxs]; simp [hlen], hcomb_val, hcomb_dep, hcomb_get, hcomb_sum⟩

/-- Finish a combined multi-premise trace with a single final step `s_comb`. -/
def finishMultiStep {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n) (d : Nat)
    (items : List (DerivItem p hp cnf d))
    (fstep : List Nat → AC0ModPFregeStep p n)
    (htarget : AC0ModPSequent p n)
    (hseq : ∀ idxs : List Nat, (fstep idxs).sequent hp = htarget)
    (hval : ∀ (idxs : List Nat) (steps : List (AC0ModPFregeStep p n)),
      idxs.length = items.length →
      (∀ q ∈ idxs.zip items, ac0ModPGet (ac0ModPRun hp [] steps) q.1 = some q.2.1) →
      (fstep idxs).isValid hp cnf (ac0ModPRun hp [] steps) = true) :
    { D : AC0ModPFregeDerivation p hp cnf (max d htarget.depth) htarget //
      D.symbolSize ≤ (items.map (fun it => it.2.symbolSize)).sum + htarget.size + 1 } :=
  let ⟨⟨idxs, steps⟩, hlen, hsteps_val, hdep, hget, hsum⟩ :=
    combineDerivItems hp cnf d items
  let s_comb := fstep idxs
  have hs_val : s_comb.isValid hp cnf (ac0ModPRun hp [] steps) = true := hval idxs steps hlen hget
  let D : AC0ModPFregeDerivation p hp cnf (max d htarget.depth) htarget :=
    { steps := steps ++ [s_comb]
      valid := by
        apply ac0ModPStepsValid_append_list_aux hp cnf [] steps [s_comb] hsteps_val
        simpa [ac0ModPStepsValid] using hs_val
      nonempty := by simp
      last_eq := by rw [ac0ModPRun_getD_last hp s_comb steps, hseq idxs]
      depth_le := by
        rw [ac0ModPRun_append, ac0ModPRun, ac0ModPRun, foldl_max_append, List.foldl_cons,
          List.foldl_nil, hseq idxs]
        exact Nat.max_le.mpr ⟨Nat.le_trans hdep (Nat.le_max_left _ _), Nat.le_max_right _ _⟩ }
  have hsz : D.symbolSize ≤ (items.map (fun it => it.2.symbolSize)).sum + htarget.size + 1 := by
    dsimp only [AC0ModPFregeDerivation.symbolSize] at hsum
    dsimp only [AC0ModPFregeDerivation.symbolSize, D]
    rw [ac0ModPRun_append, ac0ModPRun, ac0ModPRun, List.foldl_append, List.foldl_cons,
      List.foldl_nil, hseq idxs]
    omega
  ⟨D, hsz⟩

/-- Convert a list `l` and a bounded derivation map over `x ∈ l` into `DerivItem`s. -/
def buildDerivItems {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n) (d : Nat)
    {α : Type} (l : List α) (S : α → AC0ModPSequent p n) (M : Nat)
    (f : ∀ x ∈ l, { D : AC0ModPFregeDerivation p hp cnf d (S x) // D.symbolSize ≤ M }) :
    { items : List (DerivItem p hp cnf d) //
      items.map Sigma.fst = l.map S ∧
      (items.map (fun it => it.2.symbolSize)).sum ≤ l.length * M } :=
  match l with
  | [] => ⟨[], rfl, Nat.zero_le _⟩
  | x :: xs =>
      let ⟨D, hD⟩ := f x (List.mem_cons_self ..)
      let ⟨rest, hmap, hsum⟩ :=
        buildDerivItems hp cnf d xs S M (fun y hy => f y (List.mem_cons_of_mem _ hy))
      ⟨⟨S x, D⟩ :: rest, by simp [hmap], by
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega⟩

private theorem zip_map_fst_mem {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    (mkSeq : AC0ModPFormula p n → AC0ModPSequent p n)
    (q : Nat × AC0ModPFormula p n) :
    ∀ (l₁ : List Nat) (l₂ : List (AC0ModPFormula p n)) (its : List (DerivItem p hp cnf d)),
      its.map Sigma.fst = l₂.map mkSeq → q ∈ l₁.zip l₂ →
      ∃ it ∈ its, (q.1, it) ∈ l₁.zip its ∧ it.1 = mkSeq q.2
  | [], _, _, _, hqm => by cases hqm
  | _ :: _, [], _, _, hqm => by cases hqm
  | _ :: ks, _ :: fs₀, [], hm, _ => by simp at hm
  | _ :: ks, _ :: fs₀, it0 :: its0, hm, hqm => by
      simp only [List.map_cons, List.cons.injEq] at hm
      simp only [List.zip_cons_cons, List.mem_cons] at hqm
      rcases hqm with rfl | htl
      · exact ⟨it0, List.mem_cons_self .., List.mem_cons_self .., hm.1⟩
      · obtain ⟨it', hit', hzip', heq'⟩ := zip_map_fst_mem mkSeq q ks fs₀ its0 hm.2 htl
        exact ⟨it', List.mem_cons_of_mem _ hit', List.mem_cons_of_mem _ hzip', heq'⟩

/-- Right conjunction introduction (`andR`) over `fs`. -/
def andRDeriv {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n) (d : Nat)
    (fs Γ Δ : List (AC0ModPFormula p n)) (M : Nat)
    (f : ∀ φ ∈ fs, { D : AC0ModPFregeDerivation p hp cnf d ⟨Γ, φ :: Δ⟩ // D.symbolSize ≤ M }) :
    { D : AC0ModPFregeDerivation p hp cnf (max d (AC0ModPSequent.mk Γ (.bigAnd fs :: Δ)).depth)
        ⟨Γ, .bigAnd fs :: Δ⟩ //
      D.symbolSize ≤ fs.length * M + (AC0ModPSequent.mk Γ (.bigAnd fs :: Δ)).size + 1 } :=
  let ⟨items, hmap, hsum⟩ :=
    buildDerivItems hp cnf d fs (fun φ => ⟨Γ, φ :: Δ⟩) M f
  let ⟨D, hD⟩ :=
    finishMultiStep hp cnf d items (fun idxs => .andR idxs fs Γ Δ) ⟨Γ, .bigAnd fs :: Δ⟩
      (fun _ => rfl) (fun idxs steps _ hget => by
        dsimp only [AC0ModPFregeStep.isValid]
        have hlen_fs : idxs.length = fs.length := by
          have : items.length = fs.length := by simpa using congrArg List.length hmap
          omega
        rw [decide_eq_true hlen_fs, Bool.true_and, List.all_eq_true]
        intro q hq
        obtain ⟨it, _, hzip_it, heq_it⟩ :=
          zip_map_fst_mem (fun φ => ⟨Γ, φ :: Δ⟩) q idxs fs items hmap hq
        rw [decide_eq_true_eq, hget (q.1, it) hzip_it, heq_it])
  ⟨D, by omega⟩

/-- Left disjunction introduction (`orL`) over `fs`. -/
def orLDeriv {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n) (d : Nat)
    (fs Γ Δ : List (AC0ModPFormula p n)) (M : Nat)
    (f : ∀ φ ∈ fs, { D : AC0ModPFregeDerivation p hp cnf d ⟨φ :: Γ, Δ⟩ // D.symbolSize ≤ M }) :
    { D : AC0ModPFregeDerivation p hp cnf (max d (AC0ModPSequent.mk (.bigOr fs :: Γ) Δ).depth)
        ⟨.bigOr fs :: Γ, Δ⟩ //
      D.symbolSize ≤ fs.length * M + (AC0ModPSequent.mk (.bigOr fs :: Γ) Δ).size + 1 } :=
  let ⟨items, hmap, hsum⟩ :=
    buildDerivItems hp cnf d fs (fun φ => ⟨φ :: Γ, Δ⟩) M f
  let ⟨D, hD⟩ :=
    finishMultiStep hp cnf d items (fun idxs => .orL idxs fs Γ Δ) ⟨.bigOr fs :: Γ, Δ⟩
      (fun _ => rfl) (fun idxs steps _ hget => by
        dsimp only [AC0ModPFregeStep.isValid]
        have hlen_fs : idxs.length = fs.length := by
          have : items.length = fs.length := by simpa using congrArg List.length hmap
          omega
        rw [decide_eq_true hlen_fs, Bool.true_and, List.all_eq_true]
        intro q hq
        obtain ⟨it, _, hzip_it, heq_it⟩ :=
          zip_map_fst_mem (fun φ => ⟨φ :: Γ, Δ⟩) q idxs fs items hmap hq
        rw [decide_eq_true_eq, hget (q.1, it) hzip_it, heq_it])
  ⟨D, by omega⟩

/-- Left conjunction introduction (`andL`). -/
def andLDeriv {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {k : Nat} {fs Γ Δ : List (AC0ModPFormula p n)} (hk : k < fs.length)
    (D : AC0ModPFregeDerivation p hp cnf d ⟨fs.getD k (.const true) :: Γ, Δ⟩) :
    AC0ModPFregeDerivation p hp cnf (max d (AC0ModPSequent.mk (.bigAnd fs :: Γ) Δ).depth)
      ⟨.bigAnd fs :: Γ, Δ⟩ :=
  D.extend1 (fun i => .andL i k fs Γ Δ) (by
    dsimp only [AC0ModPFregeStep.isValid]
    rw [decide_eq_true hk, D.getElem?_last]
    simp)

/-- Exact symbol size of `andLDeriv`. -/
theorem andLDeriv_symbolSize {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {k : Nat} {fs Γ Δ : List (AC0ModPFormula p n)} (hk : k < fs.length)
    (D : AC0ModPFregeDerivation p hp cnf d ⟨fs.getD k (.const true) :: Γ, Δ⟩) :
    (andLDeriv hk D).symbolSize =
      D.symbolSize + (AC0ModPSequent.mk (.bigAnd fs :: Γ) Δ).size :=
  D.extend1_symbolSize _ _

/-- Right disjunction introduction (`orR`). -/
def orRDeriv {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {k : Nat} {fs Γ Δ : List (AC0ModPFormula p n)} (hk : k < fs.length)
    (D : AC0ModPFregeDerivation p hp cnf d ⟨Γ, fs.getD k (.const false) :: Δ⟩) :
    AC0ModPFregeDerivation p hp cnf (max d (AC0ModPSequent.mk Γ (.bigOr fs :: Δ)).depth)
      ⟨Γ, .bigOr fs :: Δ⟩ :=
  D.extend1 (fun i => .orR i k fs Γ Δ) (by
    dsimp only [AC0ModPFregeStep.isValid]
    rw [decide_eq_true hk, D.getElem?_last]
    simp)

/-- Left negation introduction (`negL`). -/
def negLDeriv {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {φ : AC0ModPFormula p n} {Γ Δ : List (AC0ModPFormula p n)}
    (D : AC0ModPFregeDerivation p hp cnf d ⟨Γ, φ :: Δ⟩) :
    AC0ModPFregeDerivation p hp cnf (max d (AC0ModPSequent.mk (.neg φ :: Γ) Δ).depth)
      ⟨.neg φ :: Γ, Δ⟩ :=
  D.extend1 (fun i => .negL i φ Γ Δ) (by
    dsimp only [AC0ModPFregeStep.isValid]
    rw [D.getElem?_last]
    simp)

/-- Right negation introduction (`negR`). -/
def negRDeriv {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {φ : AC0ModPFormula p n} {Γ Δ : List (AC0ModPFormula p n)}
    (D : AC0ModPFregeDerivation p hp cnf d ⟨φ :: Γ, Δ⟩) :
    AC0ModPFregeDerivation p hp cnf (max d (AC0ModPSequent.mk Γ (.neg φ :: Δ)).depth)
      ⟨Γ, .neg φ :: Δ⟩ :=
  D.extend1 (fun i => .negR i φ Γ Δ) (by
    dsimp only [AC0ModPFregeStep.isValid]
    rw [D.getElem?_last]
    simp)

/-- Exact formula size of implication `φ.imp ψ`. -/
theorem imp_size {p n : Nat} (φ ψ : AC0ModPFormula p n) :
    (φ.imp ψ).size = φ.size + ψ.size + 2 := by
  dsimp only [AC0ModPFormula.imp, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
  omega

/-- Exact formula size of biconditional `φ.iff ψ`. -/
theorem iff_size {p n : Nat} (φ ψ : AC0ModPFormula p n) :
    (φ.iff ψ).size = 2 * φ.size + 2 * ψ.size + 5 := by
  have h1 := imp_size φ ψ
  have h2 := imp_size ψ φ
  dsimp only [AC0ModPFormula.iff, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
  omega

/-- Sequent size decomposition on left cons. -/
theorem seq_size_cons_lhs {p n : Nat} (a : AC0ModPFormula p n)
    (Γ Δ : List (AC0ModPFormula p n)) :
    (AC0ModPSequent.mk (a :: Γ) Δ).size = a.size + (AC0ModPSequent.mk Γ Δ).size := by
  dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
  omega

/-- Sequent size decomposition on right cons. -/
theorem seq_size_cons_rhs {p n : Nat} (b : AC0ModPFormula p n)
    (Γ Δ : List (AC0ModPFormula p n)) :
    (AC0ModPSequent.mk Γ (b :: Δ)).size = b.size + (AC0ModPSequent.mk Γ Δ).size := by
  dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
  omega

private theorem imp_depth_left {p n : Nat} (φ ψ : AC0ModPFormula p n) :
    (AC0ModPCircuit.neg φ).depth ≤ (φ.imp ψ).depth := by
  have h1 := AC0ModPCircuit.depth_le_listMaxDepth (c := .neg φ) (cs := [.neg φ, ψ])
    (List.mem_cons_self ..)
  have hneg_eq : (AC0ModPCircuit.neg φ).depth = φ.depth := rfl
  dsimp only [AC0ModPFormula.imp, AC0ModPCircuit.depth] at h1 ⊢
  omega

private theorem imp_depth_right {p n : Nat} (φ ψ : AC0ModPFormula p n) :
    ψ.depth ≤ (φ.imp ψ).depth := by
  dsimp only [AC0ModPFormula.imp, AC0ModPCircuit.depth]
  have h1 := AC0ModPCircuit.depth_le_listMaxDepth (c := ψ) (cs := [.neg φ, ψ])
    (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  omega

private theorem iff_imp_depth_left {p n : Nat} (φ ψ : AC0ModPFormula p n) :
    (φ.imp ψ).depth ≤ (φ.iff ψ).depth := by
  have h1 := AC0ModPCircuit.depth_le_listMaxDepth (c := φ.imp ψ) (cs := [φ.imp ψ, ψ.imp φ])
    (List.mem_cons_self ..)
  dsimp only [AC0ModPFormula.iff, AC0ModPCircuit.depth]
  omega

private theorem iff_imp_depth_right {p n : Nat} (φ ψ : AC0ModPFormula p n) :
    (ψ.imp φ).depth ≤ (φ.iff ψ).depth := by
  have h1 := AC0ModPCircuit.depth_le_listMaxDepth (c := ψ.imp φ) (cs := [φ.imp ψ, ψ.imp φ])
    (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  dsimp only [AC0ModPFormula.iff, AC0ModPCircuit.depth]
  omega

private theorem impR_arith {d0 d1s d2s d3s d4s d5s sT sφ sψ sΓΔ sImp : Nat}
    (hs1 : d1s = d0 + (sφ + 1 + sψ + sΓΔ))
    (hs2 : d2s = d1s + (sImp + sψ + sΓΔ))
    (hs3 : d3s = d2s + (sψ + sT))
    (hs4 : d4s = d3s + (sImp + sT))
    (hs5 : d5s = d4s + sT)
    (himp : sImp = sφ + sψ + 2)
    (hsT : sT = sImp + sΓΔ) :
    d5s ≤ d0 + 6 * sT + 12 * (sφ + sψ + 10) := by
  omega

private theorem impL_arith {dDor d1 d2 d1' d2' dneg sT sφ sψ sImp sΓΔ : Nat}
    (hDor : dDor ≤ d1' + d2' + sT + 1)
    (hd1' : d1' = dneg) (hdneg : dneg = d1 + (sφ + 1 + sΓΔ)) (hd2' : d2' = d2)
    (himp : sImp = sφ + sψ + 2) (hsT : sT = sImp + sΓΔ) :
    dDor ≤ d1 + d2 + 3 * sT + 2 * (sφ + 4) := by
  omega

private theorem twoItem_orL_valid {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (f1 f2 : AC0ModPFormula p n) (Γ Δ : List (AC0ModPFormula p n))
    (d1 : AC0ModPFregeDerivation p hp cnf d ⟨f1 :: Γ, Δ⟩)
    (d2 : AC0ModPFregeDerivation p hp cnf d ⟨f2 :: Γ, Δ⟩)
    (idxs : List Nat) (steps : List (AC0ModPFregeStep p n))
    (hlen : idxs.length = ([⟨⟨f1 :: Γ, Δ⟩, d1⟩, ⟨⟨f2 :: Γ, Δ⟩, d2⟩] :
      List (DerivItem p hp cnf d)).length)
    (hget : ∀ q ∈ idxs.zip ([⟨⟨f1 :: Γ, Δ⟩, d1⟩, ⟨⟨f2 :: Γ, Δ⟩, d2⟩] :
      List (DerivItem p hp cnf d)),
      ac0ModPGet (ac0ModPRun hp [] steps) q.1 = some q.2.1) :
    (AC0ModPFregeStep.orL idxs [f1, f2] Γ Δ).isValid hp cnf (ac0ModPRun hp [] steps) = true := by
  dsimp only [AC0ModPFregeStep.isValid]
  rcases idxs with _ | ⟨i1, _ | ⟨i2, rest⟩⟩
  · cases hlen
  · cases hlen
  · cases rest with
    | cons _ _ => cases hlen
    | nil =>
        have h1 := hget (i1, ⟨⟨f1 :: Γ, Δ⟩, d1⟩) (List.mem_cons_self ..)
        have h2 := hget (i2, ⟨⟨f2 :: Γ, Δ⟩, d2⟩) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        dsimp only at h1 h2
        simp only [List.length_cons, List.length_nil, decide_true, Bool.true_and,
          List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h1, h2⟩

private theorem twoItem_andR_valid {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (f1 f2 : AC0ModPFormula p n) (Γ Δ : List (AC0ModPFormula p n))
    (d1 : AC0ModPFregeDerivation p hp cnf d ⟨Γ, f1 :: Δ⟩)
    (d2 : AC0ModPFregeDerivation p hp cnf d ⟨Γ, f2 :: Δ⟩)
    (idxs : List Nat) (steps : List (AC0ModPFregeStep p n))
    (hlen : idxs.length = ([⟨⟨Γ, f1 :: Δ⟩, d1⟩, ⟨⟨Γ, f2 :: Δ⟩, d2⟩] :
      List (DerivItem p hp cnf d)).length)
    (hget : ∀ q ∈ idxs.zip ([⟨⟨Γ, f1 :: Δ⟩, d1⟩, ⟨⟨Γ, f2 :: Δ⟩, d2⟩] :
      List (DerivItem p hp cnf d)),
      ac0ModPGet (ac0ModPRun hp [] steps) q.1 = some q.2.1) :
    (AC0ModPFregeStep.andR idxs [f1, f2] Γ Δ).isValid hp cnf (ac0ModPRun hp [] steps) = true := by
  dsimp only [AC0ModPFregeStep.isValid]
  rcases idxs with _ | ⟨i1, _ | ⟨i2, rest⟩⟩
  · cases hlen
  · cases hlen
  · cases rest with
    | cons _ _ => cases hlen
    | nil =>
        have h1 := hget (i1, ⟨⟨Γ, f1 :: Δ⟩, d1⟩) (List.mem_cons_self ..)
        have h2 := hget (i2, ⟨⟨Γ, f2 :: Δ⟩, d2⟩) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        dsimp only at h1 h2
        simp only [List.length_cons, List.length_nil, decide_true, Bool.true_and,
          List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h1, h2⟩

/-- Right implication introduction `Γ ⇒ (φ.imp ψ) :: Δ` from `φ :: Γ ⇒ ψ :: Δ`. -/
def impRDeriv {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {φ ψ : AC0ModPFormula p n} {Γ Δ : List (AC0ModPFormula p n)}
    (D : AC0ModPFregeDerivation p hp cnf d ⟨φ :: Γ, ψ :: Δ⟩) :
    { D' : AC0ModPFregeDerivation p hp cnf
        (max d (AC0ModPSequent.mk Γ (φ.imp ψ :: Δ)).depth) ⟨Γ, φ.imp ψ :: Δ⟩ //
      D'.symbolSize ≤ D.symbolSize + 6 * (AC0ModPSequent.mk Γ (φ.imp ψ :: Δ)).size +
        12 * (φ.size + ψ.size + 10) } := by
  have hψ_le := imp_depth_right φ ψ
  have hd_le : ∀ {r : List (AC0ModPFormula p n)},
      (∀ y ∈ r, y ∈ (φ.imp ψ :: ψ :: Δ)) →
      (AC0ModPSequent.mk Γ r).depth ≤ (AC0ModPSequent.mk Γ (φ.imp ψ :: Δ)).depth := by
    intro r hr
    dsimp only [AC0ModPSequent.depth]
    have hrd := AC0ModPCircuit.listMaxDepth_le
      (AC0ModPCircuit.depth.listMaxDepth (φ.imp ψ :: Δ)) r (fun y hy => by
        rcases List.mem_cons.mp (hr y hy) with rfl | h1
        · exact AC0ModPCircuit.depth_le_listMaxDepth (List.mem_cons_self ..)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact Nat.le_trans hψ_le (AC0ModPCircuit.depth_le_listMaxDepth (List.mem_cons_self ..))
          · exact AC0ModPCircuit.depth_le_listMaxDepth (List.mem_cons_of_mem _ h2))
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hrd (Nat.le_max_right _ _)⟩
  obtain ⟨d1, hs1⟩ : { d1 : MD p hp cnf _ ⟨Γ, .neg φ :: ψ :: Δ⟩ //
      d1.symbolSize = D.symbolSize + (AC0ModPSequent.mk Γ (.neg φ :: ψ :: Δ)).size } :=
    ⟨negRDeriv D, D.extend1_symbolSize _ _⟩
  obtain ⟨d2, hs2⟩ : { d2 : MD p hp cnf _ ⟨Γ, .bigOr [.neg φ, ψ] :: ψ :: Δ⟩ //
      d2.symbolSize = d1.symbolSize + (AC0ModPSequent.mk Γ (.bigOr [.neg φ, ψ] :: ψ :: Δ)).size } :=
    ⟨orRDeriv (k := 0) (fs := [.neg φ, ψ]) (by decide : 0 < 2) d1, d1.extend1_symbolSize _ _⟩
  have hswapR : ∀ y ∈ (ψ :: φ.imp ψ :: Δ), y ∈ (φ.imp ψ :: ψ :: Δ) := mem_swap_cons
  obtain ⟨d3, hs3⟩ : { d3 : MD p hp cnf _ ⟨Γ, ψ :: φ.imp ψ :: Δ⟩ //
      d3.symbolSize = d2.symbolSize + (AC0ModPSequent.mk Γ (ψ :: φ.imp ψ :: Δ)).size } :=
    ⟨d2.structDeriv Γ (ψ :: φ.imp ψ :: Δ) (fun _ h => h) mem_swap_cons,
      d2.structDeriv_symbolSize _ _ _ _⟩
  obtain ⟨d4, hs4⟩ : { d4 : MD p hp cnf _ ⟨Γ, .bigOr [.neg φ, ψ] :: φ.imp ψ :: Δ⟩ //
      d4.symbolSize = d3.symbolSize + (AC0ModPSequent.mk Γ (.bigOr [.neg φ, ψ] :: φ.imp ψ :: Δ)).size } :=
    ⟨orRDeriv (k := 1) (fs := [.neg φ, ψ]) (by decide : 1 < 2) d3, d3.extend1_symbolSize _ _⟩
  obtain ⟨d5, hs5⟩ : { d5 : MD p hp cnf _ ⟨Γ, φ.imp ψ :: Δ⟩ //
      d5.symbolSize = d4.symbolSize + (AC0ModPSequent.mk Γ (φ.imp ψ :: Δ)).size } :=
    ⟨d4.structDeriv Γ (φ.imp ψ :: Δ) (fun _ h => h) (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy1; exact List.mem_cons_self ..; exact hy1),
     d4.structDeriv_symbolSize _ _ _ _⟩
  have hd1 : (AC0ModPSequent.mk Γ (.neg φ :: ψ :: Δ)).depth ≤ (AC0ModPSequent.mk Γ (φ.imp ψ :: Δ)).depth := by
    dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth]
    have hneg_le := imp_depth_left φ ψ
    have himp_d : (φ.imp ψ).depth ≤ lmd (φ.imp ψ :: Δ) :=
      AC0ModPCircuit.depth_le_listMaxDepth (List.mem_cons_self ..)
    have hΔ_d : lmd Δ ≤ lmd (φ.imp ψ :: Δ) := by dsimp only [AC0ModPCircuit.depth.listMaxDepth]; omega
    have hneg_eq : (AC0ModPCircuit.neg φ).depth = φ.depth := rfl
    omega
  have hd2 : (AC0ModPSequent.mk Γ (.bigOr [.neg φ, ψ] :: ψ :: Δ)).depth ≤ (AC0ModPSequent.mk Γ (φ.imp ψ :: Δ)).depth :=
    hd_le (r := φ.imp ψ :: ψ :: Δ) (fun _ h => h)
  have hd3 := hd_le (r := ψ :: φ.imp ψ :: Δ) hswapR
  have hd4 : (AC0ModPSequent.mk Γ (.bigOr [.neg φ, ψ] :: φ.imp ψ :: Δ)).depth ≤
      (AC0ModPSequent.mk Γ (φ.imp ψ :: Δ)).depth :=
    hd_le (r := φ.imp ψ :: φ.imp ψ :: Δ) (fun _ h => by
      rcases List.mem_cons.mp h with rfl | h1; exact List.mem_cons_self ..
      rcases List.mem_cons.mp h1 with rfl | h2; exact List.mem_cons_self ..
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))
  have hneg_s : (AC0ModPCircuit.neg φ).size = φ.size + 1 := Nat.add_comm 1 φ.size
  have hsz1 : (AC0ModPSequent.mk Γ (.neg φ :: ψ :: Δ)).size = φ.size + 1 + ψ.size + (AC0ModPSequent.mk Γ Δ).size := by
    rw [seq_size_cons_rhs, seq_size_cons_rhs, hneg_s]; omega
  have hsz2 : (AC0ModPSequent.mk Γ (.bigOr [.neg φ, ψ] :: ψ :: Δ)).size =
      (φ.imp ψ).size + ψ.size + (AC0ModPSequent.mk Γ Δ).size := by
    change (AC0ModPSequent.mk Γ (φ.imp ψ :: ψ :: Δ)).size = _; rw [seq_size_cons_rhs, seq_size_cons_rhs]; omega
  have hsz3 : (AC0ModPSequent.mk Γ (ψ :: φ.imp ψ :: Δ)).size = ψ.size + (AC0ModPSequent.mk Γ (φ.imp ψ :: Δ)).size :=
    seq_size_cons_rhs _ _ _
  have hsz4 : (AC0ModPSequent.mk Γ (.bigOr [.neg φ, ψ] :: φ.imp ψ :: Δ)).size =
      (φ.imp ψ).size + (AC0ModPSequent.mk Γ (φ.imp ψ :: Δ)).size := seq_size_cons_rhs _ _ _
  exact ⟨d5.weakenDepth (by omega),
    impR_arith (hs1.trans (congrArg (D.symbolSize + ·) hsz1))
      (hs2.trans (congrArg (d1.symbolSize + ·) hsz2))
      (hs3.trans (congrArg (d2.symbolSize + ·) hsz3))
      (hs4.trans (congrArg (d3.symbolSize + ·) hsz4))
      hs5 (imp_size φ ψ) (seq_size_cons_rhs (φ.imp ψ) Γ Δ)⟩

/-- Left implication introduction `(φ.imp ψ) :: Γ ⇒ Δ` from `Γ ⇒ φ :: Δ` and `ψ :: Γ ⇒ Δ`. -/
def impLDeriv {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n) (d : Nat)
    (φ ψ : AC0ModPFormula p n) (Γ Δ : List (AC0ModPFormula p n))
    (D₁ : AC0ModPFregeDerivation p hp cnf d ⟨Γ, φ :: Δ⟩)
    (D₂ : AC0ModPFregeDerivation p hp cnf d ⟨ψ :: Γ, Δ⟩) :
    { D' : AC0ModPFregeDerivation p hp cnf
        (max d (AC0ModPSequent.mk (φ.imp ψ :: Γ) Δ).depth) ⟨φ.imp ψ :: Γ, Δ⟩ //
      D'.symbolSize ≤ D₁.symbolSize + D₂.symbolSize +
        3 * (AC0ModPSequent.mk (φ.imp ψ :: Γ) Δ).size + 2 * (φ.size + 4) } := by
  let dneg := negLDeriv D₁
  have hdn_dep : (AC0ModPSequent.mk (.neg φ :: Γ) Δ).depth ≤
      (AC0ModPSequent.mk (φ.imp ψ :: Γ) Δ).depth := by
    dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth]
    have hle := imp_depth_left φ ψ
    have hneg_eq : (AC0ModPCircuit.neg φ).depth = φ.depth := rfl
    omega
  let d1' := dneg.weakenDepth (by omega : max d (AC0ModPSequent.mk (.neg φ :: Γ) Δ).depth ≤
      max d (AC0ModPSequent.mk (φ.imp ψ :: Γ) Δ).depth)
  have hd2_dep : (AC0ModPSequent.mk (ψ :: Γ) Δ).depth ≤
      (AC0ModPSequent.mk (φ.imp ψ :: Γ) Δ).depth := by
    dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth]
    have hle := imp_depth_right φ ψ
    omega
  let d2' := D₂.weakenDepth (by omega : d ≤ max d (AC0ModPSequent.mk (φ.imp ψ :: Γ) Δ).depth)
  let d_top := max d (AC0ModPSequent.mk (φ.imp ψ :: Γ) Δ).depth
  let items : List (DerivItem p hp cnf d_top) := [⟨_, d1'⟩, ⟨_, d2'⟩]
  obtain ⟨Dor, hDor⟩ := finishMultiStep hp cnf d_top items
    (fun idxs => .orL idxs [.neg φ, ψ] Γ Δ) (AC0ModPSequent.mk (.bigOr [.neg φ, ψ] :: Γ) Δ)
    (fun _ => rfl) (twoItem_orL_valid hp cnf d_top (.neg φ) ψ Γ Δ d1' d2')
  have hDor' : Dor.symbolSize ≤ d1'.symbolSize + d2'.symbolSize +
      (AC0ModPSequent.mk (φ.imp ψ :: Γ) Δ).size + 1 := by
    change Dor.symbolSize ≤ (List.map (fun it => it.2.symbolSize) items).sum +
        (AC0ModPSequent.mk (φ.imp ψ :: Γ) Δ).size + 1 at hDor
    simpa only [items, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero] using hDor
  have hdneg : dneg.symbolSize = D₁.symbolSize + (AC0ModPSequent.mk (.neg φ :: Γ) Δ).size :=
    D₁.extend1_symbolSize _ _
  have hneg_s : (AC0ModPCircuit.neg φ).size = φ.size + 1 := Nat.add_comm 1 φ.size
  have hsz1 : (AC0ModPSequent.mk (.neg φ :: Γ) Δ).size =
      φ.size + 1 + (AC0ModPSequent.mk Γ Δ).size := by
    rw [seq_size_cons_lhs, hneg_s]
  rw [hsz1] at hdneg
  have hDor_sz := impL_arith hDor' rfl hdneg rfl
    (imp_size φ ψ) (seq_size_cons_lhs (φ.imp ψ) Γ Δ)
  have hfin_dep : max (max d (AC0ModPSequent.mk (φ.imp ψ :: Γ) Δ).depth)
      (AC0ModPSequent.mk (.bigOr [.neg φ, ψ] :: Γ) Δ).depth ≤
      max d (AC0ModPSequent.mk (φ.imp ψ :: Γ) Δ).depth := by
    change max (max d (AC0ModPSequent.mk (φ.imp ψ :: Γ) Δ).depth)
      (AC0ModPSequent.mk (φ.imp ψ :: Γ) Δ).depth ≤
      max d (AC0ModPSequent.mk (φ.imp ψ :: Γ) Δ).depth
    omega
  exact ⟨Dor.weakenDepth hfin_dep, hDor_sz⟩

/-- Derive `Γ ⇒ Δ` from `D : .const false ∈ Γ` via `constFalseL` + `struct`. -/
def emitFromConstFalse {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n)
    (Γ Δ : List (AC0ModPFormula p n)) (hmem : .const false ∈ Γ) :
    { D : AC0ModPFregeDerivation p hp cnf (AC0ModPSequent.mk Γ Δ).depth ⟨Γ, Δ⟩ //
      D.symbolSize ≤ (AC0ModPSequent.mk Γ Δ).size + 4 } := by
  let d0 := AC0ModPFregeDerivation.constFalseLDeriv hp cnf
  let d1 := d0.structDeriv Γ Δ (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hmem)
    (fun _ h => by cases h)
  have hd1_sz : d1.symbolSize ≤ (AC0ModPSequent.mk Γ Δ).size + 4 := by
    dsimp only [d1]
    rw [d0.structDeriv_symbolSize]
    have h0 : d0.symbolSize = 3 := by
      dsimp only [AC0ModPFregeDerivation.symbolSize, d0, AC0ModPFregeDerivation.constFalseLDeriv,
        AC0ModPFregeDerivation.ofStep, ac0ModPRun, List.nil_append, List.foldl,
        AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
        AC0ModPCircuit.size]
    omega
  have hd_le : max 0 (AC0ModPSequent.mk Γ Δ).depth ≤ (AC0ModPSequent.mk Γ Δ).depth := by omega
  exact ⟨d1.weakenDepth hd_le, hd1_sz⟩

/-- Derive `Γ ⇒ Δ` from `D : .const true ∈ Δ` via `constTrueR` + `struct`. -/
def emitFromConstTrue {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n)
    (Γ Δ : List (AC0ModPFormula p n)) (hmem : .const true ∈ Δ) :
    { D : AC0ModPFregeDerivation p hp cnf (AC0ModPSequent.mk Γ Δ).depth ⟨Γ, Δ⟩ //
      D.symbolSize ≤ (AC0ModPSequent.mk Γ Δ).size + 4 } := by
  let d0 := AC0ModPFregeDerivation.constTrueRDeriv hp cnf
  let d1 := d0.structDeriv Γ Δ (fun _ h => by cases h)
    (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hmem)
  have hd1_sz : d1.symbolSize ≤ (AC0ModPSequent.mk Γ Δ).size + 4 := by
    dsimp only [d1]
    rw [d0.structDeriv_symbolSize]
    have h0 : d0.symbolSize = 3 := by
      dsimp only [AC0ModPFregeDerivation.symbolSize, d0, AC0ModPFregeDerivation.constTrueRDeriv,
        AC0ModPFregeDerivation.ofStep, ac0ModPRun, List.nil_append, List.foldl,
        AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
        AC0ModPCircuit.size]
    omega
  have hd_le : max 0 (AC0ModPSequent.mk Γ Δ).depth ≤ (AC0ModPSequent.mk Γ Δ).depth := by omega
  exact ⟨d1.weakenDepth hd_le, hd1_sz⟩

/-- Depth bound for left operand of implication `φ.imp ψ`. -/
theorem depth_le_imp_left {p n : Nat} (φ ψ : AC0ModPFormula p n) :
    φ.depth ≤ (φ.imp ψ).depth := by
  have h1 := AC0ModPCircuit.depth_le_listMaxDepth (c := .neg φ) (cs := [.neg φ, ψ])
    (List.mem_cons_self ..)
  dsimp only [AC0ModPFormula.imp, AC0ModPCircuit.depth] at h1 ⊢
  have hneg : (AC0ModPCircuit.neg φ).depth = φ.depth := rfl
  omega

/-- Depth bound for right operand of implication `φ.imp ψ`. -/
theorem depth_le_imp_right {p n : Nat} (φ ψ : AC0ModPFormula p n) :
    ψ.depth ≤ (φ.imp ψ).depth := by
  have h1 := AC0ModPCircuit.depth_le_listMaxDepth (c := ψ) (cs := [.neg φ, ψ])
    (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  dsimp only [AC0ModPFormula.imp, AC0ModPCircuit.depth] at h1 ⊢
  omega

/-- Depth bound for left operand of biconditional `φ.iff ψ`. -/
theorem depth_le_iff_left {p n : Nat} (φ ψ : AC0ModPFormula p n) :
    φ.depth ≤ (φ.iff ψ).depth := by
  have h1 := AC0ModPCircuit.depth_le_listMaxDepth (c := φ.imp ψ) (cs := [φ.imp ψ, ψ.imp φ])
    (List.mem_cons_self ..)
  have h2 := depth_le_imp_left φ ψ
  dsimp only [AC0ModPFormula.iff, AC0ModPCircuit.depth] at h1 ⊢
  omega

/-- Depth bound for right operand of biconditional `φ.iff ψ`. -/
theorem depth_le_iff_right {p n : Nat} (φ ψ : AC0ModPFormula p n) :
    ψ.depth ≤ (φ.iff ψ).depth := by
  have h1 := AC0ModPCircuit.depth_le_listMaxDepth (c := φ.imp ψ) (cs := [φ.imp ψ, ψ.imp φ])
    (List.mem_cons_self ..)
  have h2 := depth_le_imp_right φ ψ
  dsimp only [AC0ModPFormula.iff, AC0ModPCircuit.depth] at h1 ⊢
  omega

/-- Bound sequent depth from pointwise formula depth bounds. -/
theorem seq_depth_le_of_all {p n : Nat} {Γ Δ : List (AC0ModPFormula p n)} {D : Nat}
    (hL : ∀ x ∈ Γ, x.depth ≤ D) (hR : ∀ y ∈ Δ, y.depth ≤ D) :
    (AC0ModPSequent.mk Γ Δ).depth ≤ D :=
  Nat.max_le.mpr ⟨AC0ModPCircuit.listMaxDepth_le D Γ hL, AC0ModPCircuit.listMaxDepth_le D Δ hR⟩

private theorem iff_mp_arith_bound {dFin_sz dimp_sz dφ_sz dψ_sz ax1 ax2 w1 w2
    s_iff s_imp s_φ s_ψ s_base s_t s_i s_1 s_2 : Nat}
    (hFin : dFin_sz = dimp_sz + s_t)
    (hdimp : dimp_sz ≤ w1 + w2 + 3 * s_i + 2 * (s_φ + 4))
    (hw1 : w1 = dφ_sz) (hw2 : w2 = dψ_sz)
    (hdφ : dφ_sz = ax1 + s_1) (hdψ : dψ_sz = ax2 + s_2)
    (hax1 : ax1 = 2 * s_φ + 2) (hax2 : ax2 = 2 * s_ψ + 2)
    (himp : s_imp = s_φ + s_ψ + 2)
    (hiff : s_iff = 2 * s_φ + 2 * s_ψ + 5)
    (hst : s_t = s_iff + s_φ + s_ψ + s_base)
    (hsi : s_i = s_imp + s_φ + s_ψ + s_base)
    (hs1 : s_1 = s_φ + s_φ + s_ψ + s_base)
    (hs2 : s_2 = s_ψ + s_φ + s_ψ + s_base) :
    dFin_sz ≤ 10 * s_t + 40 := by
  omega

private theorem seq_size_2_1 {p n : Nat} (a b c : MF p n) (Γ Δ : List (MF p n)) :
    (AC0ModPSequent.mk (a :: b :: Γ) (c :: Δ)).size = a.size + b.size + c.size + (AC0ModPSequent.mk Γ Δ).size := by
  rw [seq_size_cons_lhs, seq_size_cons_lhs, seq_size_cons_rhs]; omega

private theorem seq_size_1_2 {p n : Nat} (a b c : MF p n) (Γ Δ : List (MF p n)) :
    (AC0ModPSequent.mk (a :: Γ) (b :: c :: Δ)).size = a.size + b.size + c.size + (AC0ModPSequent.mk Γ Δ).size := by
  rw [seq_size_cons_lhs, seq_size_cons_rhs, seq_size_cons_rhs]; omega

/-- Transport a derivation along a sequent equality preserving symbol size. -/
def substDerivSeq {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {S₁ S₂ : AC0ModPSequent p n} (h : S₁ = S₂) (D : AC0ModPFregeDerivation p hp cnf d S₁) :
    AC0ModPFregeDerivation p hp cnf d S₂ :=
  h ▸ D

/-- `substDerivSeq` preserves `symbolSize`. -/
theorem substDerivSeq_symbolSize {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {S₁ S₂ : AC0ModPSequent p n} (h : S₁ = S₂) (D : AC0ModPFregeDerivation p hp cnf d S₁) :
    (substDerivSeq h D).symbolSize = D.symbolSize := by
  cases h; rfl

private def iffModusPonensCore {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n)
    (k : Nat) (hk : k < 2) (φ ψ A B : MF p n) (Γ Δ : List (MF p n))
    (hget : ([φ.imp ψ, ψ.imp φ] : List (MF p n)).getD k (.const true) = A.imp B)
    (himp_d : (A.imp B).depth ≤ (φ.iff ψ).depth)
    (hiff_s : (φ.iff ψ).size = 2 * A.size + 2 * B.size + 5) :
    { D : AC0ModPFregeDerivation p hp cnf (AC0ModPSequent.mk (φ.iff ψ :: A :: Γ) (B :: Δ)).depth
        ⟨φ.iff ψ :: A :: Γ, B :: Δ⟩ //
      D.symbolSize ≤ 10 * (AC0ModPSequent.mk (φ.iff ψ :: A :: Γ) (B :: Δ)).size + 40 } := by
  let Dtar := (AC0ModPSequent.mk (φ.iff ψ :: A :: Γ) (B :: Δ)).depth
  have hA_d : A.depth ≤ Dtar := Nat.le_trans
    (AC0ModPCircuit.depth_le_listMaxDepth (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (Nat.le_max_left _ _)
  have hB_d : B.depth ≤ Dtar := Nat.le_trans
    (AC0ModPCircuit.depth_le_listMaxDepth (List.mem_cons_self ..)) (Nat.le_max_right _ _)
  have hΓ_d : ∀ x ∈ Γ, x.depth ≤ Dtar := fun x hx => Nat.le_trans
    (AC0ModPCircuit.depth_le_listMaxDepth (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
    (Nat.le_max_left _ _)
  have hΔ_d : ∀ y ∈ Δ, y.depth ≤ Dtar := fun y hy => Nat.le_trans
    (AC0ModPCircuit.depth_le_listMaxDepth (List.mem_cons_of_mem _ hy)) (Nat.le_max_right _ _)
  have himp_dt : (A.imp B).depth ≤ Dtar := Nat.le_trans himp_d (Nat.le_trans
    (AC0ModPCircuit.depth_le_listMaxDepth (List.mem_cons_self ..)) (Nat.le_max_left _ _))
  obtain ⟨dA, hdA_sz⟩ : { D : MD p hp cnf _ ⟨A :: Γ, A :: B :: Δ⟩ //
      D.symbolSize = (AC0ModPFregeDerivation.axDeriv hp cnf A).symbolSize +
        (AC0ModPSequent.mk (A :: Γ) (A :: B :: Δ)).size } :=
    ⟨(AC0ModPFregeDerivation.axDeriv hp cnf A).structDeriv (A :: Γ) (A :: B :: Δ)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self ..)
      (fun y hy => by rw [List.mem_singleton.mp hy]; exact List.mem_cons_self ..),
     (AC0ModPFregeDerivation.axDeriv hp cnf A).structDeriv_symbolSize _ _ _ _⟩
  obtain ⟨dB, hdB_sz⟩ : { D : MD p hp cnf _ ⟨B :: A :: Γ, B :: Δ⟩ //
      D.symbolSize = (AC0ModPFregeDerivation.axDeriv hp cnf B).symbolSize +
        (AC0ModPSequent.mk (B :: A :: Γ) (B :: Δ)).size } :=
    ⟨(AC0ModPFregeDerivation.axDeriv hp cnf B).structDeriv (B :: A :: Γ) (B :: Δ)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self ..)
      (fun y hy => by rw [List.mem_singleton.mp hy]; exact List.mem_cons_self ..),
     (AC0ModPFregeDerivation.axDeriv hp cnf B).structDeriv_symbolSize _ _ _ _⟩
  have hd1 : max A.depth (AC0ModPSequent.mk (A :: Γ) (A :: B :: Δ)).depth ≤ Dtar :=
    Nat.max_le.mpr ⟨hA_d, seq_depth_le_of_all
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hA_d; exact hΓ_d x hx')
      (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'; exact hA_d
        rcases List.mem_cons.mp hy' with rfl | hy''; exact hB_d; exact hΔ_d y hy'')⟩
  have hd2 : max B.depth (AC0ModPSequent.mk (B :: A :: Γ) (B :: Δ)).depth ≤ Dtar :=
    Nat.max_le.mpr ⟨hB_d, seq_depth_le_of_all
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact hB_d
        rcases List.mem_cons.mp hx' with rfl | hx''; exact hA_d; exact hΓ_d x hx'')
      (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact hB_d; exact hΔ_d y hy')⟩
  obtain ⟨dimp, hdimp⟩ := impLDeriv hp cnf Dtar A B (A :: Γ) (B :: Δ)
    (dA.weakenDepth hd1) (dB.weakenDepth hd2)
  have hd_imp_seq : (AC0ModPSequent.mk ((A.imp B) :: A :: Γ) (B :: Δ)).depth ≤ Dtar :=
    seq_depth_le_of_all (ok_cons (ok_cons hΓ_d hA_d) himp_dt) (ok_cons hΔ_d hB_d)
  let dimpW := dimp.weakenDepth (Nat.max_le.mpr ⟨Nat.le_refl Dtar, hd_imp_seq⟩)
  let dimp' : AC0ModPFregeDerivation p hp cnf Dtar
      ⟨([φ.imp ψ, ψ.imp φ] : List (MF p n)).getD k (.const true) :: A :: Γ, B :: Δ⟩ :=
    substDerivSeq (congrArg (fun x => AC0ModPSequent.mk (x :: A :: Γ) (B :: Δ)) hget.symm) dimpW
  let dFin := andLDeriv (k := k) (fs := [φ.imp ψ, ψ.imp φ]) hk dimp'
  have hd_fin_seq : (AC0ModPSequent.mk (φ.iff ψ :: A :: Γ) (B :: Δ)).depth ≤ Dtar := Nat.le_refl Dtar
  let dFinW := dFin.weakenDepth (Nat.max_le.mpr ⟨Nat.le_refl Dtar, hd_fin_seq⟩)
  have hdFin_bound : dFinW.symbolSize ≤ 10 * (AC0ModPSequent.mk (φ.iff ψ :: A :: Γ) (B :: Δ)).size + 40 := by
    have hRes_sz : dFinW.symbolSize = dFin.symbolSize := AC0ModPFregeDerivation.weakenDepth_symbolSize dFin _
    have hdFin_sz : dFin.symbolSize = dimp.symbolSize + (AC0ModPSequent.mk (φ.iff ψ :: A :: Γ) (B :: Δ)).size := by
      rw [andLDeriv_symbolSize hk dimp', substDerivSeq_symbolSize]; rfl
    exact iff_mp_arith_bound (hRes_sz.trans hdFin_sz) hdimp
      (AC0ModPFregeDerivation.weakenDepth_symbolSize dA hd1)
      (AC0ModPFregeDerivation.weakenDepth_symbolSize dB hd2)
      hdA_sz hdB_sz
      (AC0ModPFregeDerivation.axDeriv_symbolSize hp cnf A)
      (AC0ModPFregeDerivation.axDeriv_symbolSize hp cnf B)
      (imp_size A B) hiff_s
      (seq_size_2_1 (φ.iff ψ) A B Γ Δ) (seq_size_2_1 (A.imp B) A B Γ Δ)
      (seq_size_1_2 A A B Γ Δ) (seq_size_2_1 B A B Γ Δ)
  exact ⟨dFinW, hdFin_bound⟩

/-- Derive `φ.iff ψ :: φ :: Γ ⇒ ψ :: Δ` (`iff` left-to-right modus ponens). -/
def iffModusPonensLR {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n)
    (φ ψ : AC0ModPFormula p n) (Γ Δ : List (AC0ModPFormula p n)) :
    { D : AC0ModPFregeDerivation p hp cnf
        (AC0ModPSequent.mk (φ.iff ψ :: φ :: Γ) (ψ :: Δ)).depth
        ⟨φ.iff ψ :: φ :: Γ, ψ :: Δ⟩ //
      D.symbolSize ≤ 10 * (AC0ModPSequent.mk (φ.iff ψ :: φ :: Γ) (ψ :: Δ)).size + 40 } :=
  iffModusPonensCore hp cnf 0 (by decide : 0 < 2) φ ψ φ ψ Γ Δ rfl
    (iff_imp_depth_left φ ψ) (iff_size φ ψ)

/-- Derive `φ.iff ψ :: ψ :: Γ ⇒ φ :: Δ` (`iff` right-to-left modus ponens). -/
def iffModusPonensRL {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n)
    (φ ψ : AC0ModPFormula p n) (Γ Δ : List (AC0ModPFormula p n)) :
    { D : AC0ModPFregeDerivation p hp cnf
        (AC0ModPSequent.mk (φ.iff ψ :: ψ :: Γ) (φ :: Δ)).depth
        ⟨φ.iff ψ :: ψ :: Γ, φ :: Δ⟩ //
      D.symbolSize ≤ 10 * (AC0ModPSequent.mk (φ.iff ψ :: ψ :: Γ) (φ :: Δ)).size + 40 } :=
  iffModusPonensCore hp cnf 1 (by decide : 1 < 2) φ ψ ψ φ Γ Δ rfl
    (iff_imp_depth_right φ ψ) (by rw [iff_size φ ψ]; omega)

private theorem iffIntro_arith {dFin d1 d2 di1 di2 s1 s2 sT sφ sψ sΓΔ : Nat}
    (hFin : dFin ≤ di1 + di2 + sT + 1)
    (hi1 : di1 ≤ d1 + 6 * s1 + 12 * (sφ + sψ + 10))
    (hi2 : di2 ≤ d2 + 6 * s2 + 12 * (sψ + sφ + 10))
    (himp1 : s1 = (sφ + sψ + 2) + sΓΔ) (himp2 : s2 = (sψ + sφ + 2) + sΓΔ)
    (hiff : sT = (2 * sφ + 2 * sψ + 5) + sΓΔ) :
    dFin ≤ d1 + d2 + 25 * sT + 240 := by
  omega

/-- Derive `Γ ⇒ (φ.iff ψ) :: Δ` from `φ :: Γ ⇒ ψ :: Δ` and `ψ :: Γ ⇒ φ :: Δ`. -/
def iffIntroDeriv {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n) (d : Nat)
    (φ ψ : AC0ModPFormula p n) (Γ Δ : List (AC0ModPFormula p n))
    (D₁ : AC0ModPFregeDerivation p hp cnf d ⟨φ :: Γ, ψ :: Δ⟩)
    (D₂ : AC0ModPFregeDerivation p hp cnf d ⟨ψ :: Γ, φ :: Δ⟩) :
    { D' : AC0ModPFregeDerivation p hp cnf
        (max d (AC0ModPSequent.mk Γ (φ.iff ψ :: Δ)).depth) ⟨Γ, φ.iff ψ :: Δ⟩ //
      D'.symbolSize ≤ D₁.symbolSize + D₂.symbolSize +
        25 * (AC0ModPSequent.mk Γ (φ.iff ψ :: Δ)).size + 240 } := by
  obtain ⟨di1, hi1⟩ := impRDeriv D₁
  obtain ⟨di2, hi2⟩ := impRDeriv D₂
  let d_top := max d (AC0ModPSequent.mk Γ (φ.iff ψ :: Δ)).depth
  have hiff_d : (φ.iff ψ).depth ≤ d_top := Nat.le_trans
    (AC0ModPCircuit.depth_le_listMaxDepth (c := φ.iff ψ) (cs := φ.iff ψ :: Δ) (List.mem_cons_self ..))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have himp1_d := iff_imp_depth_left φ ψ
  have himp2_d := iff_imp_depth_right φ ψ
  have hΓ_d : ∀ x ∈ Γ, x.depth ≤ d_top := fun x hx => Nat.le_trans
    (AC0ModPCircuit.depth_le_listMaxDepth (c := x) (cs := Γ) hx)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hΔ_d : ∀ y ∈ Δ, y.depth ≤ d_top := fun y hy => Nat.le_trans
    (AC0ModPCircuit.depth_le_listMaxDepth (c := y) (cs := φ.iff ψ :: Δ) (List.mem_cons_of_mem _ hy))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hle1 : (AC0ModPSequent.mk Γ (φ.imp ψ :: Δ)).depth ≤ d_top :=
    seq_depth_le_of_all hΓ_d (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Nat.le_trans himp1_d hiff_d
      · exact hΔ_d y hy')
  have hle2 : (AC0ModPSequent.mk Γ (ψ.imp φ :: Δ)).depth ≤ d_top :=
    seq_depth_le_of_all hΓ_d (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Nat.le_trans himp2_d hiff_d
      · exact hΔ_d y hy')
  let di1' := di1.weakenDepth (Nat.max_le.mpr ⟨Nat.le_max_left _ _, hle1⟩)
  let di2' := di2.weakenDepth (Nat.max_le.mpr ⟨Nat.le_max_left _ _, hle2⟩)
  let items : List (DerivItem p hp cnf d_top) := [⟨_, di1'⟩, ⟨_, di2'⟩]
  obtain ⟨dFin, hdFin⟩ := finishMultiStep hp cnf d_top items
    (fun idxs => .andR idxs [φ.imp ψ, ψ.imp φ] Γ Δ) (AC0ModPSequent.mk Γ (φ.iff ψ :: Δ))
    (fun _ => rfl) (twoItem_andR_valid hp cnf d_top (φ.imp ψ) (ψ.imp φ) Γ Δ di1' di2')
  have hdFin' : dFin.symbolSize ≤ di1.symbolSize + di2.symbolSize +
      (AC0ModPSequent.mk Γ (φ.iff ψ :: Δ)).size + 1 := by
    change dFin.symbolSize ≤ (List.map (fun it => it.2.symbolSize) items).sum +
        (AC0ModPSequent.mk Γ (φ.iff ψ :: Δ)).size + 1 at hdFin
    simp only [items, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero] at hdFin
    have h1w : di1'.symbolSize = di1.symbolSize := rfl
    have h2w : di2'.symbolSize = di2.symbolSize := rfl
    rwa [h1w, h2w] at hdFin
  exact ⟨dFin.weakenDepth (Nat.max_le.mpr ⟨Nat.le_refl d_top, Nat.le_max_right _ _⟩),
    iffIntro_arith hdFin' hi1 hi2
      ((seq_size_cons_rhs (φ.imp ψ) Γ Δ).trans (congrArg (· + _) (imp_size φ ψ)))
      ((seq_size_cons_rhs (ψ.imp φ) Γ Δ).trans (congrArg (· + _) (imp_size ψ φ)))
      ((seq_size_cons_rhs (φ.iff ψ) Γ Δ).trans (congrArg (· + _) (iff_size φ ψ)))⟩

private theorem clauseExtract_neg_arith {d_w d_st d_neg d_ax sNeg sΓΔ : Nat}
    (hw : d_w = d_st) (hst : d_st = d_neg + (2 + sΓΔ))
    (hneg : d_neg = d_ax + sNeg) (hax : d_ax = 4) (hs2 : sNeg = 4) :
    d_w ≤ sΓΔ + 12 := by
  omega

private theorem clauseExtract_pos_arith {d_w d_st d_ax sΓΔ : Nat}
    (hw : d_w = d_st) (hst : d_st = d_ax + (1 + sΓΔ)) (hax : d_ax = 4) :
    d_w ≤ sΓΔ + 12 := by
  omega

private def clauseExtractItem {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n)
    (Γ Δ : List (MF p n)) (l : Lit n)
    (hm : (l.sign = true → AC0ModPCircuit.var l.var ∈ Δ) ∧
      (l.sign = false → AC0ModPCircuit.var l.var ∈ Γ)) :
    { D : MD p hp cnf (max 1 (AC0ModPSequent.mk Γ Δ).depth) ⟨litToAC0ModP l :: Γ, Δ⟩ //
      D.symbolSize ≤ (AC0ModPSequent.mk Γ Δ).size + 12 } := by
  cases hsign : l.sign
  · have hmem : AC0ModPCircuit.var (p := p) l.var ∈ Γ := hm.2 hsign
    obtain ⟨d_ax, hax⟩ : { d_ax : MD p hp cnf _ ⟨[.var l.var], [.var l.var]⟩ // d_ax.symbolSize = 4 } :=
      ⟨AC0ModPFregeDerivation.axDeriv hp cnf (.var l.var),
       by rw [AC0ModPFregeDerivation.axDeriv_symbolSize]; dsimp only [AC0ModPCircuit.size]⟩
    obtain ⟨d_neg, hdneg⟩ : { d_neg : MD p hp cnf _ ⟨[.neg (.var l.var), .var l.var], []⟩ //
        d_neg.symbolSize = d_ax.symbolSize + (AC0ModPSequent.mk [.neg (.var l.var), .var l.var] []).size } :=
      ⟨negLDeriv d_ax, d_ax.extend1_symbolSize _ _⟩
    obtain ⟨d_st, hdst⟩ : { d_st : MD p hp cnf _ ⟨.neg (.var l.var) :: Γ, Δ⟩ //
        d_st.symbolSize = d_neg.symbolSize + (AC0ModPSequent.mk (.neg (.var l.var) :: Γ) Δ).size } :=
      ⟨d_neg.structDeriv (.neg (.var l.var) :: Γ) Δ
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_self ..
          · rw [List.mem_singleton.mp hx1]; exact List.mem_cons_of_mem _ hmem)
        (fun _ h => by cases h),
       d_neg.structDeriv_symbolSize _ _ _ _⟩
    have hd_eq : max (max (AC0ModPCircuit.var (p := p) l.var).depth
        (AC0ModPSequent.mk (p := p) [.neg (.var (p := p) l.var), .var (p := p) l.var] []).depth)
        (AC0ModPSequent.mk (.neg (.var l.var) :: Γ) Δ).depth ≤ max 1 (AC0ModPSequent.mk Γ Δ).depth := by
      dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]; omega
    have hlt_eq : litToAC0ModP (p := p) l = .neg (.var l.var) := by simp [litToAC0ModP, hsign]
    let d_fin := substDerivSeq (congrArg (fun x => AC0ModPSequent.mk (x :: Γ) Δ) hlt_eq.symm)
      (d_st.weakenDepth hd_eq)
    have hs1 : (AC0ModPSequent.mk (.neg (.var (p := p) l.var) :: Γ) Δ).size = 2 + (AC0ModPSequent.mk Γ Δ).size := by
      rw [seq_size_cons_lhs]; rfl
    have hs2 : (AC0ModPSequent.mk [.neg (.var (p := p) l.var), .var l.var] []).size = 4 := by
      dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
    exact ⟨d_fin, (substDerivSeq_symbolSize _ _).symm ▸
      clauseExtract_neg_arith rfl (hdst.trans (congrArg (d_neg.symbolSize + ·) hs1)) hdneg hax hs2⟩
  · have hmem : AC0ModPCircuit.var (p := p) l.var ∈ Δ := hm.1 hsign
    obtain ⟨d_ax, hax⟩ : { d_ax : MD p hp cnf _ ⟨[.var l.var], [.var l.var]⟩ // d_ax.symbolSize = 4 } :=
      ⟨AC0ModPFregeDerivation.axDeriv hp cnf (.var l.var),
       by rw [AC0ModPFregeDerivation.axDeriv_symbolSize]; dsimp only [AC0ModPCircuit.size]⟩
    obtain ⟨d_st, hdst⟩ : { d_st : MD p hp cnf _ ⟨.var l.var :: Γ, Δ⟩ //
        d_st.symbolSize = d_ax.symbolSize + (AC0ModPSequent.mk (.var l.var :: Γ) Δ).size } :=
      ⟨d_ax.structDeriv (.var l.var :: Γ) Δ
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self ..)
        (fun y hy => by rw [List.mem_singleton.mp hy]; exact hmem),
       d_ax.structDeriv_symbolSize _ _ _ _⟩
    have hd_eq : max (AC0ModPCircuit.var (p := p) l.var).depth (AC0ModPSequent.mk (.var l.var :: Γ) Δ).depth ≤
        max 1 (AC0ModPSequent.mk Γ Δ).depth := by
      dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]; omega
    have hlt_eq : litToAC0ModP (p := p) l = .var l.var := by simp [litToAC0ModP, hsign]
    let d_fin := substDerivSeq (congrArg (fun x => AC0ModPSequent.mk (x :: Γ) Δ) hlt_eq.symm)
      (d_st.weakenDepth hd_eq)
    have hs1 : (AC0ModPSequent.mk (.var (p := p) l.var :: Γ) Δ).size = 1 + (AC0ModPSequent.mk Γ Δ).size := by
      rw [seq_size_cons_lhs]; rfl
    exact ⟨d_fin, (substDerivSeq_symbolSize _ _).symm ▸
      clauseExtract_pos_arith rfl (hdst.trans (congrArg (d_ax.symbolSize + ·) hs1)) hax⟩

private theorem clauseExtract_arith {dcut dhyp_ctx d_or dhyp sΓΔ sCl len : Nat}
    (hcut : dcut ≤ dhyp_ctx + d_or + sΓΔ)
    (hdhyp_ctx : dhyp_ctx = dhyp + (sCl + sΓΔ))
    (hdhyp : dhyp = sCl + 2)
    (hd_or : d_or ≤ len * (sΓΔ + 12) + (sCl + sΓΔ) + 1)
    (hsCl : sCl ≤ 2 * len + 1) :
    dcut ≤ (len + 3) * (2 * len + sΓΔ + 20) := by
  have h1 : len * (sΓΔ + 12) ≤ len * (2 * len + sΓΔ + 20) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- Extract any CNF clause `c ∈ cnf` into `⟨Γ, Δ⟩` whenever every positive literal in `c` has
its variable in `Δ` and every negative literal in `c` has its variable in `Γ`. -/
def clauseExtractDeriv {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n) (d : Nat)
    (c : Clause n) (hc : c ∈ cnf) (Γ Δ : List (AC0ModPFormula p n))
    (hmatch : ∀ l ∈ c,
      (l.sign = true → AC0ModPCircuit.var l.var ∈ Δ) ∧
      (l.sign = false → AC0ModPCircuit.var l.var ∈ Γ))
    (hdep : max 1 (AC0ModPSequent.mk Γ Δ).depth ≤ d) :
    { D : AC0ModPFregeDerivation p hp cnf d ⟨Γ, Δ⟩ //
      D.symbolSize ≤ (c.length + 3) * (2 * c.length + (AC0ModPSequent.mk Γ Δ).size + 20) } := by
  obtain ⟨d_hyp, hdhyp⟩ : { d_hyp : MD p hp cnf _ ⟨[], [clauseToAC0ModP c]⟩ //
      d_hyp.symbolSize = (AC0ModPSequent.mk [] [clauseToAC0ModP (p := p) c]).size + 1 } :=
    ⟨AC0ModPFregeDerivation.ofStep hp cnf (.hyp c) (decide_eq_true hc),
     AC0ModPFregeDerivation.ofStep_symbolSize hp cnf (.hyp c) (decide_eq_true hc)⟩
  obtain ⟨d_hyp_ctx, hdhyp_ctx⟩ : { d_hyp_ctx : MD p hp cnf _ ⟨Γ, clauseToAC0ModP c :: Δ⟩ //
      d_hyp_ctx.symbolSize = d_hyp.symbolSize + (AC0ModPSequent.mk Γ (clauseToAC0ModP c :: Δ)).size } :=
    ⟨d_hyp.structDeriv Γ (clauseToAC0ModP c :: Δ) (fun _ h => by cases h)
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact List.mem_cons_self ..),
     d_hyp.structDeriv_symbolSize _ _ _ _⟩
  let M_lit := (AC0ModPSequent.mk Γ Δ).size + 12
  let lits := c.map (litToAC0ModP (p := p))
  have hlits_all : ∀ φ ∈ lits,
      { D : MD p hp cnf (max 1 (AC0ModPSequent.mk Γ Δ).depth) ⟨φ :: Γ, Δ⟩ // D.symbolSize ≤ M_lit } :=
    fun φ hφ => by
      let rec findLit : ∀ cs : List (Lit n),
          (∀ l ∈ cs, (l.sign = true → AC0ModPCircuit.var l.var ∈ Δ) ∧
            (l.sign = false → AC0ModPCircuit.var l.var ∈ Γ)) →
          φ ∈ cs.map (litToAC0ModP (p := p)) →
          { l : Lit n // l ∈ cs ∧ litToAC0ModP (p := p) l = φ }
        | [], _, h => False.elim (by cases h)
        | l :: ls, hm, h =>
            if heq : litToAC0ModP (p := p) l = φ then ⟨l, List.mem_cons_self .., heq⟩
            else
              let ⟨l', hl'1, hl'2⟩ := findLit ls (fun y hy => hm y (List.mem_cons_of_mem _ hy))
                (by rcases List.mem_map.mp h with ⟨y, hy, rfl⟩
                    rcases List.mem_cons.mp hy with rfl | hys
                    · exact False.elim (heq rfl)
                    · exact List.mem_map_of_mem hys)
              ⟨l', List.mem_cons_of_mem _ hl'1, hl'2⟩
      let ⟨l, hl_mem, hl_eq⟩ := findLit c hmatch hφ
      let ⟨D0, hD0⟩ := clauseExtractItem hp cnf Γ Δ l (hmatch l hl_mem)
      refine ⟨substDerivSeq (congrArg (fun x => AC0ModPSequent.mk (x :: Γ) Δ) hl_eq) D0, ?_⟩
      rw [substDerivSeq_symbolSize]; exact hD0
  obtain ⟨Dor, hDor⟩ := orLDeriv hp cnf (max 1 (AC0ModPSequent.mk Γ Δ).depth) lits Γ Δ M_lit hlits_all
  have hc1 := clauseToAC0ModP_depth_le (p := p) c
  let d_hyp' := d_hyp_ctx.weakenDepth (Nat.max_le.mpr
    ⟨seq_depth_le_of_all (fun _ h => by cases h)
      (fun y hy => by rw [List.mem_singleton.mp hy]; exact Nat.le_trans hc1 (Nat.le_max_left _ _)),
     seq_depth_le_of_all
      (fun _ hx => Nat.le_trans (AC0ModPCircuit.depth_le_listMaxDepth hx)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      (fun _ hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_trans hc1 (Nat.le_max_left _ _)
        · exact Nat.le_trans (AC0ModPCircuit.depth_le_listMaxDepth hy')
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))⟩)
  let d_or' := Dor.weakenDepth (by
    change max (max 1 (AC0ModPSequent.mk Γ Δ).depth) (AC0ModPSequent.mk (clauseToAC0ModP c :: Γ) Δ).depth ≤
      max 1 (AC0ModPSequent.mk Γ Δ).depth
    dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth]; omega)
  let dcut := d_hyp'.cutDeriv d_or'
  have hs_empty : (AC0ModPSequent.mk [] [clauseToAC0ModP (p := p) c]).size =
      (clauseToAC0ModP (p := p) c).size + 1 := by
    dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]; omega
  have hDor' : Dor.symbolSize ≤ c.length * ((AC0ModPSequent.mk Γ Δ).size + 12) +
      ((clauseToAC0ModP (p := p) c).size + (AC0ModPSequent.mk Γ Δ).size) + 1 := by
    have hf_eq : (AC0ModPSequent.mk (.bigOr lits :: Γ) Δ).size =
        (clauseToAC0ModP (p := p) c).size + (AC0ModPSequent.mk Γ Δ).size :=
      seq_size_cons_lhs (clauseToAC0ModP c) Γ Δ
    have hlits_len : lits.length = c.length := List.length_map _
    rwa [hlits_len, hf_eq] at hDor
  exact ⟨dcut.weakenDepth (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hdep, hdep⟩,
      Nat.le_trans (Nat.le_max_right 1 _) hdep⟩),
    clauseExtract_arith (d_hyp'.cutDeriv_symbolSize d_or')
      (hdhyp_ctx.trans (congrArg (d_hyp.symbolSize + ·) (seq_size_cons_rhs _ _ _)))
      (hdhyp.trans (congrArg (· + 1) hs_empty)) hDor' (clauseToAC0ModP_size_le (p := p) c)⟩

/-! ## Section 2: Derived `MOD_p` Rules & Polynomial `O(N³)` Modular Refutations -/

/-- Shared trace state storing one index per residue `r : Fin p` in a single trace. -/
structure ModPAllResiduesTrace (p n : Nat) (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (lhsCtx : Fin p → List (AC0ModPFormula p n))
    (rhsCtx : Fin p → List (AC0ModPFormula p n)) where
  steps : List (AC0ModPFregeStep p n)
  idxs : Fin p → Nat
  valid : ac0ModPStepsValid hp cnf [] steps = true
  depth_le : (ac0ModPRun hp [] steps).foldl (fun acc S => max acc S.depth) 0 ≤ d
  get_eq : ∀ r : Fin p, ac0ModPGet (ac0ModPRun hp [] steps) (idxs r) = some ⟨lhsCtx r, rhsCtx r⟩

/-- Extract a single residue derivation from a `ModPAllResiduesTrace` by appending one `struct` step. -/
def ModPAllResiduesTrace.toDeriv {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    {lhsCtx rhsCtx : Fin p → List (AC0ModPFormula p n)}
    (T : ModPAllResiduesTrace p n hp cnf d lhsCtx rhsCtx) (r : Fin p) :
    { D : AC0ModPFregeDerivation p hp cnf
        (max d (AC0ModPSequent.mk (lhsCtx r) (rhsCtx r)).depth) ⟨lhsCtx r, rhsCtx r⟩ //
      D.symbolSize ≤ (ac0ModPRun hp [] T.steps).foldl (fun acc S => acc + S.size) 0 +
        (AC0ModPSequent.mk (lhsCtx r) (rhsCtx r)).size + 1 } :=
  let s := AC0ModPFregeStep.struct (T.idxs r) (lhsCtx r) (rhsCtx r)
  have hs_val : s.isValid hp cnf (ac0ModPRun hp [] T.steps) = true := by
    dsimp only [s, AC0ModPFregeStep.isValid]
    change (match ac0ModPGet (ac0ModPRun hp [] T.steps) (T.idxs r) with
      | some S => decide (∀ φ ∈ S.lhs, φ ∈ lhsCtx r) && decide (∀ ψ ∈ S.rhs, ψ ∈ rhsCtx r)
      | none => false) = true
    rw [T.get_eq r]
    simp
  let D : AC0ModPFregeDerivation p hp cnf
      (max d (AC0ModPSequent.mk (lhsCtx r) (rhsCtx r)).depth) ⟨lhsCtx r, rhsCtx r⟩ :=
    { steps := T.steps ++ [s]
      valid := by
        have haux : ∀ (prev : List (AC0ModPSequent p n)) (a : List (AC0ModPFregeStep p n))
            (t : AC0ModPFregeStep p n),
            ac0ModPStepsValid hp cnf prev a = true →
            t.isValid hp cnf (ac0ModPRun hp prev a) = true →
            ac0ModPStepsValid hp cnf prev (a ++ [t]) = true := by
          intro prev a t ha ht
          induction a generalizing prev with
          | nil => simpa [ac0ModPStepsValid, ac0ModPRun] using ht
          | cons x xs ih =>
              simp only [List.cons_append, ac0ModPStepsValid, Bool.and_eq_true] at ha ⊢
              exact ⟨ha.1, ih (prev ++ [x.sequent hp]) ha.2 ht⟩
        exact haux [] T.steps s T.valid hs_val
      nonempty := by simp
      last_eq := ac0ModPRun_getD_last hp s T.steps
      depth_le := by
        rw [ac0ModPRun_append, ac0ModPRun, ac0ModPRun, foldl_max_append, List.foldl_cons,
          List.foldl_nil]
        exact Nat.max_le.mpr ⟨Nat.le_trans T.depth_le (Nat.le_max_left _ _), Nat.le_max_right _ _⟩ }
  ⟨D, by
    dsimp only [AC0ModPFregeDerivation.symbolSize, D]
    rw [ac0ModPRun_append, ac0ModPRun, ac0ModPRun, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    dsimp only [s, AC0ModPFregeStep.sequent]
    omega⟩

/-- Mutable-style purely functional trace state for linear-cost multi-step `MOD_p` constructions. -/
structure AC0ModPTraceState (p n : Nat) (hp : 0 < p) (cnf : CNF n) (d : Nat) where
  steps : List (AC0ModPFregeStep p n)
  valid : ac0ModPStepsValid hp cnf [] steps = true
  depth_le : (ac0ModPRun hp [] steps).foldl (fun acc S => max acc S.depth) 0 ≤ d

private abbrev MTS (p n : Nat) (hp : 0 < p) (cnf : CNF n) (d : Nat) :=
  AC0ModPTraceState p n hp cnf d

/-- Total sequent symbol size accumulated so far in an `AC0ModPTraceState`. -/
def AC0ModPTraceState.sumSize {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    (st : AC0ModPTraceState p n hp cnf d) : Nat :=
  (ac0ModPRun hp [] st.steps).foldl (fun acc S => acc + S.size) 0

/-- Empty `AC0ModPTraceState`. -/
def AC0ModPTraceState.empty {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat) :
    AC0ModPTraceState p n hp cnf d where
  steps := []
  valid := rfl
  depth_le := Nat.zero_le d

/-- Append a single validated step onto `ac0ModPStepsValid`. -/
theorem ac0ModPStepsValid_append_step {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (prev : List (AC0ModPSequent p n)) (ss : List (AC0ModPFregeStep p n))
    (t : AC0ModPFregeStep p n)
    (hss : ac0ModPStepsValid hp cnf prev ss = true)
    (ht : t.isValid hp cnf (ac0ModPRun hp prev ss) = true) :
    ac0ModPStepsValid hp cnf prev (ss ++ [t]) = true := by
  induction ss generalizing prev with
  | nil => simpa [ac0ModPStepsValid, ac0ModPRun] using ht
  | cons x xs ih =>
      simp only [List.cons_append, ac0ModPStepsValid, Bool.and_eq_true] at hss ⊢
      exact ⟨hss.1, ih (prev ++ [x.sequent hp]) hss.2 ht⟩

/-- Append a validated step list onto `ac0ModPStepsValid`. -/
theorem ac0ModPStepsValid_append_list {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (prev : List (AC0ModPSequent p n)) (a b : List (AC0ModPFregeStep p n))
    (ha : ac0ModPStepsValid hp cnf prev a = true)
    (hb : ac0ModPStepsValid hp cnf (ac0ModPRun hp prev a) b = true) :
    ac0ModPStepsValid hp cnf prev (a ++ b) = true := by
  induction a generalizing prev with
  | nil => simpa [ac0ModPRun] using hb
  | cons x xs ih =>
      simp only [List.cons_append, ac0ModPStepsValid, Bool.and_eq_true] at ha ⊢
      exact ⟨ha.1, ih (prev ++ [x.sequent hp]) ha.2 hb⟩

/-- Push one validated step onto `st`, returning the new state, step index, monotonicity, lookup,
and exact additive size equation. -/
def AC0ModPTraceState.push {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    (st : AC0ModPTraceState p n hp cnf d) (s : AC0ModPFregeStep p n)
    (hs_val : s.isValid hp cnf (ac0ModPRun hp [] st.steps) = true)
    (hs_dep : (s.sequent hp).depth ≤ d) :
    { r : AC0ModPTraceState p n hp cnf d × Nat //
      r.2 = st.steps.length ∧
      ac0ModPGet (ac0ModPRun hp [] r.1.steps) r.2 = some (s.sequent hp) ∧
      r.1.sumSize = st.sumSize + (s.sequent hp).size ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] r.1.steps) i = some S } :=
  let st' : AC0ModPTraceState p n hp cnf d :=
    { steps := st.steps ++ [s]
      valid := ac0ModPStepsValid_append_step hp cnf [] st.steps s st.valid hs_val
      depth_le := by
        rw [ac0ModPRun_append, ac0ModPRun, ac0ModPRun, foldl_max_append, List.foldl_cons,
          List.foldl_nil]
        exact Nat.max_le.mpr ⟨st.depth_le, hs_dep⟩ }
  ⟨(st', st.steps.length), rfl, by
    dsimp only [st', ac0ModPGet]
    rw [ac0ModPRun_append, ac0ModPRun, ac0ModPRun,
      List.getElem?_append_right (by rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]),
      ac0ModPRun_length, List.length_nil, Nat.zero_add, Nat.sub_self, List.getElem?_cons_zero],
    by
      dsimp only [sumSize, st']
      rw [ac0ModPRun_append, ac0ModPRun, ac0ModPRun, List.foldl_append, List.foldl_cons,
        List.foldl_nil],
    fun i S hi => by
      dsimp only [st', ac0ModPGet] at hi ⊢
      rw [ac0ModPRun_append, ac0ModPRun, ac0ModPRun]
      have hlen : i < (ac0ModPRun hp [] st.steps).length := by
        by_contra hge
        have hnone := List.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [hi] at hnone
        cases hnone
      rw [List.getElem?_append_left hlen]
      exact hi⟩

/-- Append an existing `AC0ModPFregeDerivation` onto `st` by shifting its step indices. -/
def AC0ModPTraceState.appendDeriv {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    (st : AC0ModPTraceState p n hp cnf d) {S : AC0ModPSequent p n}
    (D : AC0ModPFregeDerivation p hp cnf d S) :
    { r : AC0ModPTraceState p n hp cnf d × Nat //
      ac0ModPGet (ac0ModPRun hp [] r.1.steps) r.2 = some S ∧
      r.1.sumSize ≤ st.sumSize + D.symbolSize ∧
      ∀ i T, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some T →
        ac0ModPGet (ac0ModPRun hp [] r.1.steps) i = some T } :=
  let off := st.steps.length
  have hrun_len : (ac0ModPRun hp [] st.steps).length = off := by
    rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]
  have hsh := ac0ModPRun_shift_append hp cnf (ac0ModPRun hp [] st.steps) [] D.steps D.valid
  let st' : AC0ModPTraceState p n hp cnf d :=
    { steps := st.steps ++ D.steps.map (AC0ModPFregeStep.shift off)
      valid := by
        apply ac0ModPStepsValid_append_list hp cnf [] st.steps _ st.valid
        rw [← hrun_len]
        simpa only [List.append_nil] using hsh.2
      depth_le := by
        rw [ac0ModPRun_append, ← hrun_len]
        have h1 : ac0ModPRun hp (ac0ModPRun hp [] st.steps)
            (D.steps.map (AC0ModPFregeStep.shift (ac0ModPRun hp [] st.steps).length)) =
            ac0ModPRun hp [] st.steps ++ ac0ModPRun hp [] D.steps := by
          simpa only [List.append_nil] using hsh.1
        rw [h1, foldl_max_append, foldl_max_eq_max_zero (fun T => T.depth) (ac0ModPRun hp [] D.steps)]
        exact Nat.max_le.mpr ⟨st.depth_le, D.depth_le⟩ }
  have htr : ac0ModPRun hp [] st'.steps = ac0ModPRun hp [] st.steps ++ ac0ModPRun hp [] D.steps := by
    dsimp only [st']
    rw [ac0ModPRun_append, ← hrun_len]
    simpa only [List.append_nil] using hsh.1
  ⟨(st', off + (D.steps.length - 1)), by
    dsimp only [ac0ModPGet]
    rw [htr, List.getElem?_append_right (by rw [hrun_len]; omega), hrun_len, Nat.add_sub_cancel_left]
    exact D.getElem?_last,
    by
      dsimp only [sumSize, AC0ModPFregeDerivation.symbolSize] at *
      rw [htr, List.foldl_append, foldl_sum_add_init (fun T => T.size) (ac0ModPRun hp [] D.steps)]
      omega,
    fun i T hi => by
      have hlen : i < (ac0ModPRun hp [] st.steps).length := by
        by_contra hge
        have hnone := List.getElem?_eq_none (Nat.le_of_not_lt hge)
        dsimp only [ac0ModPGet] at hi
        rw [hi] at hnone
        cases hnone
      dsimp only [ac0ModPGet]
      rw [htr, List.getElem?_append_left hlen]
      exact hi⟩

/-- Helper combining two existing trace indices via `struct` + `struct` + `cut` onto `st`. -/
def AC0ModPTraceState.pushCutWithCtx {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    (st : AC0ModPTraceState p n hp cnf d)
    (i1 i2 : Nat) (l1 r1 l2 r2 : List (AC0ModPFormula p n))
    (cutF : AC0ModPFormula p n) (Γ Δ : List (AC0ModPFormula p n))
    (hi1 : ac0ModPGet (ac0ModPRun hp [] st.steps) i1 = some ⟨l1, r1⟩)
    (hi2 : ac0ModPGet (ac0ModPRun hp [] st.steps) i2 = some ⟨l2, r2⟩)
    (hs1_L : ∀ x ∈ l1, x ∈ Γ) (hs1_R : ∀ y ∈ r1, y ∈ cutF :: Δ)
    (hs2_L : ∀ x ∈ l2, x ∈ cutF :: Γ) (hs2_R : ∀ y ∈ r2, y ∈ Δ)
    (hd1 : (AC0ModPSequent.mk Γ (cutF :: Δ)).depth ≤ d)
    (hd2 : (AC0ModPSequent.mk (cutF :: Γ) Δ).depth ≤ d)
    (hd3 : (AC0ModPSequent.mk Γ Δ).depth ≤ d) :
    { r : AC0ModPTraceState p n hp cnf d × Nat //
      ac0ModPGet (ac0ModPRun hp [] r.1.steps) r.2 = some ⟨Γ, Δ⟩ ∧
      r.1.sumSize ≤ st.sumSize +
        3 * (cutF.size + (AC0ModPSequent.mk Γ Δ).size + 4) ∧
      ∀ k T, ac0ModPGet (ac0ModPRun hp [] st.steps) k = some T →
        ac0ModPGet (ac0ModPRun hp [] r.1.steps) k = some T } :=
  let rA := st.push (.struct i1 Γ (cutF :: Δ)) (by
    dsimp only [AC0ModPFregeStep.isValid]
    change (match ac0ModPGet (ac0ModPRun hp [] st.steps) i1 with
      | some S => decide (∀ φ ∈ S.lhs, φ ∈ Γ) && decide (∀ ψ ∈ S.rhs, ψ ∈ cutF :: Δ)
      | none => false) = true
    rw [hi1]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hs1_L, hs1_R⟩) hd1
  let hi2' := rA.2.2.2.2 i2 ⟨l2, r2⟩ hi2
  let rB := rA.1.1.push (.struct i2 (cutF :: Γ) Δ) (by
    dsimp only [AC0ModPFregeStep.isValid]
    change (match ac0ModPGet (ac0ModPRun hp [] rA.1.1.steps) i2 with
      | some S => decide (∀ φ ∈ S.lhs, φ ∈ cutF :: Γ) && decide (∀ ψ ∈ S.rhs, ψ ∈ Δ)
      | none => false) = true
    rw [hi2']
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hs2_L, hs2_R⟩) hd2
  let hiA' := rB.2.2.2.2 rA.1.2 ⟨Γ, cutF :: Δ⟩ rA.2.2.1
  let rC := rB.1.1.push (.cut rA.1.2 rB.1.2 cutF Γ Δ) (by
    dsimp only [AC0ModPFregeStep.isValid]
    change (match ac0ModPGet (ac0ModPRun hp [] rB.1.1.steps) rA.1.2,
        ac0ModPGet (ac0ModPRun hp [] rB.1.1.steps) rB.1.2 with
      | some S1, some S2 =>
          decide (S1.rhs = cutF :: Δ) && decide (S2.lhs = cutF :: Γ) &&
          decide (S1.lhs = Γ) && decide (S2.rhs = Δ)
      | _, _ => false) = true
    have hB := rB.2.2.1
    dsimp only [AC0ModPFregeStep.sequent] at hiA' hB
    rw [hiA', hB]
    simp) hd3
  ⟨rC.1, rC.2.2.1, by
    have hsumC := rC.2.2.2.1
    have hsumB := rB.2.2.2.1
    have hsumA := rA.2.2.2.1
    dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize] at *
    omega,
    fun k T hk => rC.2.2.2.2 k T (rB.2.2.2.2 k T (rA.2.2.2.2 k T hk))⟩

private theorem seq_size_le_of_all_B {p n : Nat} (B : Nat) (L R : List (MF p n))
    (hL : ∀ x ∈ L, x.size ≤ B) (hR : ∀ y ∈ R, y.size ≤ B) :
    (AC0ModPSequent.mk L R).size ≤ (L.length + R.length) * B + 1 := by
  have h1 := AC0ModPCircuit.listSumSize_le B L hL
  have h2 := AC0ModPCircuit.listSumSize_le B R hR
  dsimp only [AC0ModPSequent.size]
  rw [Nat.add_mul]
  omega

private theorem modPStep_seq_size_le {p n : Nat} (hp : 0 < p) (B : Nat) (_hB : 4 ≤ B)
    (s : AC0ModPFregeStep p n) (L R : List (MF p n))
    (hL : ∀ x ∈ (s.sequent hp).lhs, x ∈ L) (hR : ∀ y ∈ (s.sequent hp).rhs, y ∈ R)
    (hL_ok : ∀ x ∈ L, x.size ≤ B) (hR_ok : ∀ y ∈ R, y.size ≤ B)
    (hstep_len : (s.sequent hp).lhs.length + (s.sequent hp).rhs.length ≤ 3) :
    (s.sequent hp).size ≤ 3 * B + 1 := by
  have hs := seq_size_le_of_all_B B (s.sequent hp).lhs (s.sequent hp).rhs
    (fun x hx => hL_ok x (hL x hx)) (fun y hy => hR_ok y (hR y hy))
  have hmul : ((s.sequent hp).lhs.length + (s.sequent hp).rhs.length) * B ≤ 3 * B :=
    Nat.mul_le_mul_right B hstep_len
  change (AC0ModPSequent.mk (s.sequent hp).lhs (s.sequent hp).rhs).size ≤ 3 * B + 1
  omega

private def swapStepStruct {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d_lim B : Nat) (hB : 4 ≤ B)
    (s : AC0ModPFregeStep p n) (hs_val : s.isValid hp cnf [] = true)
    (hs_len : (s.sequent hp).lhs.length + (s.sequent hp).rhs.length ≤ 3)
    (L R : List (MF p n)) (hLR_len : L.length + R.length ≤ 7)
    (hL : ∀ x ∈ (s.sequent hp).lhs, x ∈ L) (hR : ∀ y ∈ (s.sequent hp).rhs, y ∈ R)
    (hL_ok : ∀ x ∈ L, x.depth ≤ d_lim ∧ x.size ≤ B)
    (hR_ok : ∀ y ∈ R, y.depth ≤ d_lim ∧ y.size ≤ B) :
    { D : MD p hp cnf d_lim ⟨L, R⟩ // D.symbolSize ≤ 11 * B } := by
  let d0 := AC0ModPFregeDerivation.ofStep hp cnf s hs_val
  let d1 := d0.structDeriv L R hL hR
  have hs_dep : (s.sequent hp).depth ≤ d_lim := Nat.max_le.mpr
    ⟨AC0ModPCircuit.listMaxDepth_le d_lim _ (fun x hx => (hL_ok x (hL x hx)).1),
     AC0ModPCircuit.listMaxDepth_le d_lim _ (fun y hy => (hR_ok y (hR y hy)).1)⟩
  have ht_dep : (AC0ModPSequent.mk L R).depth ≤ d_lim := Nat.max_le.mpr
    ⟨AC0ModPCircuit.listMaxDepth_le d_lim _ (fun x hx => (hL_ok x hx).1),
     AC0ModPCircuit.listMaxDepth_le d_lim _ (fun y hy => (hR_ok y hy).1)⟩
  have h1 : d1.symbolSize = d0.symbolSize + (AC0ModPSequent.mk L R).size :=
    d0.structDeriv_symbolSize L R hL hR
  have h0 : d0.symbolSize = (s.sequent hp).size + 1 :=
    AC0ModPFregeDerivation.ofStep_symbolSize hp cnf s hs_val
  have hss := modPStep_seq_size_le hp B hB s L R hL hR
    (fun x hx => (hL_ok x hx).2) (fun y hy => (hR_ok y hy).2) hs_len
  have hts0 := seq_size_le_of_all_B B L R
    (fun x hx => (hL_ok x hx).2) (fun y hy => (hR_ok y hy).2)
  have hmul : (L.length + R.length) * B ≤ 7 * B := Nat.mul_le_mul_right B hLR_len
  have hw : (d1.weakenDepth (Nat.max_le.mpr ⟨hs_dep, ht_dep⟩)).symbolSize = d1.symbolSize := rfl
  exact ⟨d1.weakenDepth (Nat.max_le.mpr ⟨hs_dep, ht_dep⟩), by omega⟩

private def swapCutD {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d_lim : Nat}
    {Γ Δ : List (MF p n)} {φ : MF p n}
    (D₁ : MD p hp cnf d_lim ⟨Γ, φ :: Δ⟩) (D₂ : MD p hp cnf d_lim ⟨φ :: Γ, Δ⟩)
    (hL_dep : ∀ x ∈ Γ, x.depth ≤ d_lim) (hR_dep : ∀ y ∈ Δ, y.depth ≤ d_lim) :
    { D : MD p hp cnf d_lim ⟨Γ, Δ⟩ //
      D.symbolSize ≤ D₁.symbolSize + D₂.symbolSize + (AC0ModPSequent.mk Γ Δ).size } :=
  have ht_dep : (AC0ModPSequent.mk Γ Δ).depth ≤ d_lim := Nat.max_le.mpr
    ⟨AC0ModPCircuit.listMaxDepth_le d_lim _ hL_dep, AC0ModPCircuit.listMaxDepth_le d_lim _ hR_dep⟩
  ⟨(D₁.cutDeriv D₂).weakenDepth (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_refl _⟩, ht_dep⟩),
   D₁.cutDeriv_symbolSize D₂⟩

private def swapCase4 {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d_lim B : Nat) (hB : 4 ≤ B)
    {Γ : List (MF p n)} {m1 m2 m3 : MF p n} {Δ : List (MF p n)}
    (s0 s1 s2 s3 : AC0ModPFregeStep p n)
    (hv0 : s0.isValid hp cnf [] = true) (hv1 : s1.isValid hp cnf [] = true)
    (hv2 : s2.isValid hp cnf [] = true) (hv3 : s3.isValid hp cnf [] = true)
    (hl0 : (s0.sequent hp).lhs.length + (s0.sequent hp).rhs.length ≤ 3)
    (hl1 : (s1.sequent hp).lhs.length + (s1.sequent hp).rhs.length ≤ 3)
    (hl2 : (s2.sequent hp).lhs.length + (s2.sequent hp).rhs.length ≤ 3)
    (hl3 : (s3.sequent hp).lhs.length + (s3.sequent hp).rhs.length ≤ 3)
    (hΓΔ_len : Γ.length + Δ.length ≤ 4)
    (h0L : ∀ x ∈ (s0.sequent hp).lhs, x ∈ Γ)
    (h0R : ∀ y ∈ (s0.sequent hp).rhs, y ∈ m1 :: m2 :: m3 :: Δ)
    (h1L : ∀ x ∈ (s1.sequent hp).lhs, x ∈ m1 :: Γ)
    (h1R : ∀ y ∈ (s1.sequent hp).rhs, y ∈ m2 :: m3 :: Δ)
    (h2L : ∀ x ∈ (s2.sequent hp).lhs, x ∈ m2 :: Γ)
    (h2R : ∀ y ∈ (s2.sequent hp).rhs, y ∈ m3 :: Δ)
    (h3L : ∀ x ∈ (s3.sequent hp).lhs, x ∈ m3 :: Γ)
    (h3R : ∀ y ∈ (s3.sequent hp).rhs, y ∈ Δ)
    (hΓ : ∀ x ∈ Γ, x.depth ≤ d_lim ∧ x.size ≤ B)
    (hΔ : ∀ y ∈ Δ, y.depth ≤ d_lim ∧ y.size ≤ B)
    (hm1 : m1.depth ≤ d_lim ∧ m1.size ≤ B)
    (hm2 : m2.depth ≤ d_lim ∧ m2.size ≤ B)
    (hm3 : m3.depth ≤ d_lim ∧ m3.size ≤ B) :
    { D : MD p hp cnf d_lim ⟨Γ, Δ⟩ // D.symbolSize ≤ 65 * B } := by
  have hL1 := ok_cons hΓ hm1
  have hL2 := ok_cons hΓ hm2
  have hL3 := ok_cons hΓ hm3
  have hR3 := ok_cons hΔ hm3
  have hR2 := ok_cons hR3 hm2
  have hR1 := ok_cons hR2 hm1
  obtain ⟨d0, hd0⟩ := swapStepStruct hp cnf d_lim B hB s0 hv0 hl0 Γ (m1 :: m2 :: m3 :: Δ)
    (by simp only [List.length_cons]; omega) h0L h0R hΓ hR1
  obtain ⟨d1, hd1⟩ := swapStepStruct hp cnf d_lim B hB s1 hv1 hl1 (m1 :: Γ) (m2 :: m3 :: Δ)
    (by simp only [List.length_cons]; omega) h1L h1R hL1 hR2
  obtain ⟨c01, hc01⟩ := swapCutD d0 d1 (fun x hx => (hΓ x hx).1) (fun y hy => (hR2 y hy).1)
  obtain ⟨d2, hd2⟩ := swapStepStruct hp cnf d_lim B hB s2 hv2 hl2 (m2 :: Γ) (m3 :: Δ)
    (by simp only [List.length_cons]; omega) h2L h2R hL2 hR3
  obtain ⟨c012, hc012⟩ := swapCutD c01 d2 (fun x hx => (hΓ x hx).1) (fun y hy => (hR3 y hy).1)
  obtain ⟨d3, hd3⟩ := swapStepStruct hp cnf d_lim B hB s3 hv3 hl3 (m3 :: Γ) Δ
    (by simp only [List.length_cons]; omega) h3L h3R hL3 hΔ
  obtain ⟨cFin, hcFin⟩ := swapCutD c012 d3 (fun x hx => (hΓ x hx).1) (fun y hy => (hΔ y hy).1)
  have hs_2 := seq_size_le_of_all_B B Γ (m2 :: m3 :: Δ) (fun _ h => (hΓ _ h).2) (fun _ h => (hR2 _ h).2)
  have hs_3 := seq_size_le_of_all_B B Γ (m3 :: Δ) (fun _ h => (hΓ _ h).2) (fun _ h => (hR3 _ h).2)
  have hs_f := seq_size_le_of_all_B B Γ Δ (fun _ h => (hΓ _ h).2) (fun _ h => (hΔ _ h).2)
  have hm_2 : (Γ.length + (m2 :: m3 :: Δ).length) * B ≤ 6 * B :=
    Nat.mul_le_mul_right B (by simp only [List.length_cons]; omega)
  have hm_3 : (Γ.length + (m3 :: Δ).length) * B ≤ 6 * B :=
    Nat.mul_le_mul_right B (by simp only [List.length_cons]; omega)
  have hm_f : (Γ.length + Δ.length) * B ≤ 6 * B :=
    Nat.mul_le_mul_right B (by omega)
  exact ⟨cFin, by omega⟩

/-- Adjacent swap derivation `modPGate r (a :: b :: rest) ⇒ modPGate r (b :: a :: rest)` in
constant `O(1)` (`≤ 26`) steps. -/
def modPSwapDeriv {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n) (r : Fin p)
    (a b : AC0ModPFormula p n) (rest : List (AC0ModPFormula p n)) :
    { D : AC0ModPFregeDerivation p hp cnf
        (1 + max (max a.depth b.depth) (AC0ModPCircuit.depth.listMaxDepth rest))
        ⟨[.modPGate r (a :: b :: rest)], [.modPGate r (b :: a :: rest)]⟩ //
      D.symbolSize ≤ 300 * (a.size + b.size + AC0ModPCircuit.size.listSumSize rest + 4) } := by
  let ab := a :: b :: rest
  let ba := b :: a :: rest
  let d_lim := 1 + max (max a.depth b.depth) (lmd rest)
  let B := a.size + b.size + lsz rest + 4
  have hB4 : 4 ≤ B := by dsimp only [B]; omega
  have hok_a : a.depth ≤ d_lim ∧ a.size ≤ B := by dsimp only [d_lim, B]; omega
  have hok_b : b.depth ≤ d_lim ∧ b.size ≤ B := by dsimp only [d_lim, B]; omega
  have hok_gate : ∀ (r' : Fin p) (fs : List (MF p n)), (∀ x ∈ fs, x = a ∨ x = b ∨ x ∈ rest) →
      lsz fs ≤ a.size + b.size + lsz rest →
      (AC0ModPCircuit.modPGate r' fs).depth ≤ d_lim ∧ (AC0ModPCircuit.modPGate r' fs).size ≤ B :=
    fun r' fs hfs hsz => by
      have hd := AC0ModPCircuit.listMaxDepth_le (max (max a.depth b.depth) (lmd rest)) fs
        (fun x hx => by
          rcases hfs x hx with rfl | rfl | hr
          · omega
          · omega
          · exact Nat.le_trans (AC0ModPCircuit.depth_le_listMaxDepth hr) (Nat.le_max_right _ _))
      dsimp only [d_lim, B, AC0ModPCircuit.depth, AC0ModPCircuit.size]
      constructor <;> omega
  let r1 := prevMod hp r
  let r2 := prevMod hp r1
  let ga : MF p n := AC0ModPCircuit.modPGate r ab
  let gb : MF p n := AC0ModPCircuit.modPGate r ba
  let g1b : MF p n := AC0ModPCircuit.modPGate r1 (b :: rest)
  let g2 : MF p n := AC0ModPCircuit.modPGate r2 rest
  let g1a : MF p n := AC0ModPCircuit.modPGate r1 (a :: rest)
  let g1_b : MF p n := AC0ModPCircuit.modPGate r (b :: rest)
  let g1_rest : MF p n := AC0ModPCircuit.modPGate r1 rest
  let g_rest : MF p n := AC0ModPCircuit.modPGate r rest
  let g1_a : MF p n := AC0ModPCircuit.modPGate r (a :: rest)
  have hok_ab := hok_gate r ab (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h1; exact Or.inl rfl
      rcases List.mem_cons.mp h1 with rfl | h2; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr h2))
    (by dsimp only [ab, AC0ModPCircuit.size.listSumSize]; omega)
  have hok_ba := hok_gate r ba (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h1; exact Or.inr (Or.inl rfl)
      rcases List.mem_cons.mp h1 with rfl | h2; exact Or.inl rfl; exact Or.inr (Or.inr h2))
    (by dsimp only [ba, AC0ModPCircuit.size.listSumSize]; omega)
  have hok_br : ∀ r', (AC0ModPCircuit.modPGate r' (b :: rest)).depth ≤ d_lim ∧
      (AC0ModPCircuit.modPGate r' (b :: rest)).size ≤ B := fun r' => hok_gate r' (b :: rest)
    (fun x hx => by rcases List.mem_cons.mp hx with rfl | h1; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr h1))
    (by dsimp only [AC0ModPCircuit.size.listSumSize]; omega)
  have hok_ar : ∀ r', (AC0ModPCircuit.modPGate r' (a :: rest)).depth ≤ d_lim ∧
      (AC0ModPCircuit.modPGate r' (a :: rest)).size ≤ B := fun r' => hok_gate r' (a :: rest)
    (fun x hx => by rcases List.mem_cons.mp hx with rfl | h1; exact Or.inl rfl; exact Or.inr (Or.inr h1))
    (by dsimp only [AC0ModPCircuit.size.listSumSize]; omega)
  have hok_r : ∀ r', (AC0ModPCircuit.modPGate r' rest).depth ≤ d_lim ∧
      (AC0ModPCircuit.modPGate r' rest).size ≤ B := fun r' => hok_gate r' rest
    (fun _ hx => Or.inr (Or.inr hx)) (Nat.le_add_left ..)
  have hok_L_TT := ok_3 hok_b hok_a hok_ab
  have hok_L_TF := ok_2 hok_a hok_ab
  have hok_L_FT := ok_2 hok_b hok_ab
  have hok_L_FF := ok_1 hok_ab
  have hok_R_gb := ok_1 hok_ba
  have hok_R_bgb := ok_2 hok_b hok_ba
  have hok_R_agb := ok_2 hok_a hok_ba
  have hok_R_bagb := ok_3 hok_b hok_a hok_ba
  obtain ⟨dTT, hdTT⟩ := swapCase4 hp cnf d_lim B hB4
    (.modPStepTrueOut r a (b :: rest)) (.modPStepTrueOut r1 b rest)
    (.modPStepTrueIn r1 a rest) (.modPStepTrueIn r b (a :: rest))
    rfl rfl rfl rfl (Nat.le_refl 3) (Nat.le_refl 3) (Nat.le_refl 3) (Nat.le_refl 3) (by dsimp; omega)
    (by simp [AC0ModPFregeStep.sequent, ab]) (by simp [AC0ModPFregeStep.sequent, r1])
    (by simp [AC0ModPFregeStep.sequent]) (by simp [AC0ModPFregeStep.sequent, r2])
    (by simp [AC0ModPFregeStep.sequent, r2]) (by simp [AC0ModPFregeStep.sequent])
    (by simp [AC0ModPFregeStep.sequent, r1]) (by simp [AC0ModPFregeStep.sequent, ba])
    hok_L_TT hok_R_gb (hok_br r1) (hok_r r2) (hok_ar r1)
  obtain ⟨dTF, hdTF⟩ := swapCase4 hp cnf d_lim B hB4
    (.modPStepTrueOut r a (b :: rest)) (.modPStepFalseOut r1 b rest)
    (.modPStepTrueIn r a rest) (.modPStepFalseIn r b (a :: rest))
    rfl rfl rfl rfl (Nat.le_refl 3) (Nat.le_refl 3) (Nat.le_refl 3) (Nat.le_refl 3) (by dsimp; omega)
    (by simp [AC0ModPFregeStep.sequent, ab]) (by simp [AC0ModPFregeStep.sequent, r1])
    (by simp [AC0ModPFregeStep.sequent]) (by simp [AC0ModPFregeStep.sequent])
    (by simp [AC0ModPFregeStep.sequent, r1]) (by simp [AC0ModPFregeStep.sequent])
    (by simp [AC0ModPFregeStep.sequent]) (by simp [AC0ModPFregeStep.sequent, ba])
    hok_L_TF hok_R_bgb (hok_br r1) (hok_r r1) (hok_ar r)
  obtain ⟨dT, hdT⟩ := swapCutD dTF dTT (fun x hx => (hok_L_TF x hx).1) (fun y hy => (hok_R_gb y hy).1)
  obtain ⟨dFT, hdFT⟩ := swapCase4 hp cnf d_lim B hB4
    (.modPStepFalseOut r a (b :: rest)) (.modPStepTrueOut r b rest)
    (.modPStepFalseIn r1 a rest) (.modPStepTrueIn r b (a :: rest))
    rfl rfl rfl rfl (Nat.le_refl 3) (Nat.le_refl 3) (Nat.le_refl 3) (Nat.le_refl 3) (by dsimp; omega)
    (by simp [AC0ModPFregeStep.sequent, ab]) (by simp [AC0ModPFregeStep.sequent])
    (by simp [AC0ModPFregeStep.sequent]) (by simp [AC0ModPFregeStep.sequent, r1])
    (by simp [AC0ModPFregeStep.sequent]) (by simp [AC0ModPFregeStep.sequent])
    (by simp [AC0ModPFregeStep.sequent, r1]) (by simp [AC0ModPFregeStep.sequent, ba])
    hok_L_FT hok_R_agb (hok_br r) (hok_r r1) (hok_ar r1)
  obtain ⟨dFF, hdFF⟩ := swapCase4 hp cnf d_lim B hB4
    (.modPStepFalseOut r a (b :: rest)) (.modPStepFalseOut r b rest)
    (.modPStepFalseIn r a rest) (.modPStepFalseIn r b (a :: rest))
    rfl rfl rfl rfl (Nat.le_refl 3) (Nat.le_refl 3) (Nat.le_refl 3) (Nat.le_refl 3) (by dsimp; omega)
    (by simp [AC0ModPFregeStep.sequent, ab]) (by simp [AC0ModPFregeStep.sequent])
    (by simp [AC0ModPFregeStep.sequent]) (by simp [AC0ModPFregeStep.sequent])
    (by simp [AC0ModPFregeStep.sequent]) (by simp [AC0ModPFregeStep.sequent])
    (by simp [AC0ModPFregeStep.sequent]) (by simp [AC0ModPFregeStep.sequent, ba])
    hok_L_FF hok_R_bagb (hok_br r) (hok_r r) (hok_ar r)
  obtain ⟨dF, hdF⟩ := swapCutD dFF dFT (fun x hx => (hok_L_FF x hx).1) (fun y hy => (hok_R_agb y hy).1)
  obtain ⟨dFin, hdFin⟩ := swapCutD dF dT (fun x hx => (hok_L_FF x hx).1) (fun y hy => (hok_R_gb y hy).1)
  have hs_dT := seq_size_le_of_all_B B [a, ga] [gb] (fun x hx => (hok_L_TF x hx).2) (fun y hy => (hok_R_gb y hy).2)
  have hs_dF := seq_size_le_of_all_B B [ga] [a, gb] (fun x hx => (hok_L_FF x hx).2) (fun y hy => (hok_R_agb y hy).2)
  have hs_fin := seq_size_le_of_all_B B [ga] [gb] (fun x hx => (hok_L_FF x hx).2) (fun y hy => (hok_R_gb y hy).2)
  dsimp only [ga, gb, List.length_cons, List.length_nil] at hs_dT hs_dF hs_fin
  exact ⟨dFin, by omega⟩

/-- View a `ModPAllResiduesTrace` as an `AC0ModPTraceState`. -/
def ModPAllResiduesTrace.toTraceState {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    {lhsCtx rhsCtx : Fin p → List (AC0ModPFormula p n)}
    (T : ModPAllResiduesTrace p n hp cnf d lhsCtx rhsCtx) :
    AC0ModPTraceState p n hp cnf d where
  steps := T.steps
  valid := T.valid
  depth_le := T.depth_le

/-- Exact `sumSize` equation for `ModPAllResiduesTrace.toTraceState`. -/
theorem ModPAllResiduesTrace.toTraceState_sumSize {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    {lhsCtx rhsCtx : Fin p → List (AC0ModPFormula p n)}
    (T : ModPAllResiduesTrace p n hp cnf d lhsCtx rhsCtx) :
    T.toTraceState.sumSize = (ac0ModPRun hp [] T.steps).foldl (fun acc S => acc + S.size) 0 :=
  rfl

/-- Extract an `AC0ModPFregeDerivation` from a trace state index `idx` pointing to `⟨L, R⟩`. -/
def AC0ModPTraceState.toDerivation {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    (st : AC0ModPTraceState p n hp cnf d) (idx : Nat)
    {L R : List (AC0ModPFormula p n)}
    (hget : ac0ModPGet (ac0ModPRun hp [] st.steps) idx = some ⟨L, R⟩)
    (hd : (AC0ModPSequent.mk L R).depth ≤ d) :
    { D : AC0ModPFregeDerivation p hp cnf d ⟨L, R⟩ //
      D.symbolSize ≤ st.sumSize + (AC0ModPSequent.mk L R).size + 1 } :=
  let r := st.push (.struct idx L R) (by
    dsimp only [AC0ModPFregeStep.isValid]
    change (match ac0ModPGet (ac0ModPRun hp [] st.steps) idx with
      | some S => decide (∀ φ ∈ S.lhs, φ ∈ L) && decide (∀ ψ ∈ S.rhs, ψ ∈ R)
      | none => false) = true
    rw [hget]
    simp) hd
  let s := AC0ModPFregeStep.struct idx L R
  have hs_val : s.isValid hp cnf (ac0ModPRun hp [] st.steps) = true := by
    dsimp only [s, AC0ModPFregeStep.isValid]
    change (match ac0ModPGet (ac0ModPRun hp [] st.steps) idx with
      | some S => decide (∀ φ ∈ S.lhs, φ ∈ L) && decide (∀ ψ ∈ S.rhs, ψ ∈ R)
      | none => false) = true
    rw [hget]
    simp
  let D : AC0ModPFregeDerivation p hp cnf d ⟨L, R⟩ :=
    { steps := st.steps ++ [s]
      valid := ac0ModPStepsValid_append_step hp cnf [] st.steps s st.valid hs_val
      nonempty := by simp
      last_eq := ac0ModPRun_getD_last hp s st.steps
      depth_le := by
        rw [ac0ModPRun_append, ac0ModPRun, ac0ModPRun, foldl_max_append, List.foldl_cons,
          List.foldl_nil]
        exact Nat.max_le.mpr ⟨st.depth_le, hd⟩ }
  ⟨D, by
    dsimp only [AC0ModPFregeDerivation.symbolSize, D, AC0ModPTraceState.sumSize]
    rw [ac0ModPRun_append, ac0ModPRun, ac0ModPRun, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    dsimp only [s, AC0ModPFregeStep.sequent]
    omega⟩

private def buildFinLoop {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    {lhs rhs : Fin p → List (AC0ModPFormula p n)} (B : Nat)
    (st₀ : AC0ModPTraceState p n hp cnf d)
    (stepFn : ∀ (r : Fin p) (st : AC0ModPTraceState p n hp cnf d),
      (∀ i S, ac0ModPGet (ac0ModPRun hp [] st₀.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) →
      { out : AC0ModPTraceState p n hp cnf d × Nat //
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 = some ⟨lhs r, rhs r⟩ ∧
        out.1.sumSize ≤ st.sumSize + B ∧
        ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
          ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S }) :
    ∀ (rem : List (Fin p)) (st : AC0ModPTraceState p n hp cnf d) (idxs : Fin p → Nat),
      (∀ r ∉ rem, ac0ModPGet (ac0ModPRun hp [] st.steps) (idxs r) = some ⟨lhs r, rhs r⟩) →
      (∀ i S, ac0ModPGet (ac0ModPRun hp [] st₀.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) →
      { res : AC0ModPTraceState p n hp cnf d × (Fin p → Nat) //
        res.1.sumSize ≤ st.sumSize + rem.length * B ∧
        (∀ r ∉ ([] : List (Fin p)),
          ac0ModPGet (ac0ModPRun hp [] res.1.steps) (res.2 r) = some ⟨lhs r, rhs r⟩) ∧
        ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
          ac0ModPGet (ac0ModPRun hp [] res.1.steps) i = some S }
  | [], st, idxs, hprev, _ =>
      ⟨(st, idxs), by simp, fun r hr => hprev r hr, fun _ _ h => h⟩
  | r₀ :: rest, st, idxs, hprev, hmono =>
      let ⟨res₁, hget₀, hsz₁, hmono₁⟩ := stepFn r₀ st hmono
      let idxs₁ : Fin p → Nat := fun r => if r = r₀ then res₁.2 else idxs r
      have hprev₁ : ∀ r ∉ rest,
          ac0ModPGet (ac0ModPRun hp [] res₁.1.steps) (idxs₁ r) = some ⟨lhs r, rhs r⟩ := by
        intro r hr
        dsimp only [idxs₁]
        by_cases heq : r = r₀
        · subst heq
          simp only [↓reduceIte]
          exact hget₀
        · simp only [heq, ↓reduceIte]
          have hnot : r ∉ r₀ :: rest := by
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hm
            · exact heq rfl
            · exact hr hm
          exact hmono₁ _ _ (hprev r hnot)
      have hmono0₁ : ∀ i S, ac0ModPGet (ac0ModPRun hp [] st₀.steps) i = some S →
          ac0ModPGet (ac0ModPRun hp [] res₁.1.steps) i = some S :=
        fun i S hi => hmono₁ i S (hmono i S hi)
      let ⟨res₂, hsz₂, hget₂, hmono₂⟩ :=
        buildFinLoop B st₀ stepFn rest res₁.1 idxs₁ hprev₁ hmono0₁
      ⟨res₂,
        by
          dsimp only [List.length_cons] at *
          have hmul : (rest.length + 1) * B = B + rest.length * B := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          omega,
        hget₂,
        fun i S hi => hmono₂ i S (hmono₁ i S hi)⟩

/-- Build a `ModPAllResiduesTrace` starting from `st₀` by iterating `stepFn` over `Fin p`. -/
def buildFinPTrace {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    {lhs rhs : Fin p → List (AC0ModPFormula p n)} (B : Nat)
    (st₀ : AC0ModPTraceState p n hp cnf d)
    (stepFn : ∀ (r : Fin p) (st : AC0ModPTraceState p n hp cnf d),
      (∀ i S, ac0ModPGet (ac0ModPRun hp [] st₀.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) →
      { out : AC0ModPTraceState p n hp cnf d × Nat //
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 = some ⟨lhs r, rhs r⟩ ∧
        out.1.sumSize ≤ st.sumSize + B ∧
        ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
          ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S }) :
    { T : ModPAllResiduesTrace p n hp cnf d lhs rhs //
      T.toTraceState.sumSize ≤ st₀.sumSize + p * B ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st₀.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] T.steps) i = some S } :=
  let ⟨⟨stF, idxsF⟩, hszF, hgetF, hmonoF⟩ :=
    buildFinLoop B st₀ stepFn (List.finRange p) st₀ (fun _ => 0)
      (fun r hr => False.elim (hr (List.mem_finRange r))) (fun _ _ h => h)
  let T : ModPAllResiduesTrace p n hp cnf d lhs rhs :=
    { steps := stF.steps
      idxs := idxsF
      valid := stF.valid
      depth_le := stF.depth_le
      get_eq := fun r => hgetF r (fun h => by cases h) }
  ⟨T, by
    rw [List.length_finRange] at hszF
    exact hszF,
    hmonoF⟩

/-- Previous residue modulo `p` respects left addition. -/
theorem prevMod_add_left {p : Nat} (hp : 0 < p) (r₁ r₂ : Fin p) :
    prevMod hp (r₁ + r₂) = prevMod hp r₁ + r₂ := by
  apply Fin.ext
  change ((r₁ + r₂).val + p - 1) % p = ((prevMod hp r₁).val + r₂.val) % p
  have hval : (r₁ + r₂).val = (r₁.val + r₂.val) % p := rfl
  have hp1 : (r₁ + r₂).val + p - 1 = (r₁.val + r₂.val) % p + (p - 1) := by
    rw [hval]
    omega
  have hp2 : (prevMod hp r₁).val = (r₁.val + (p - 1)) % p := by
    dsimp only [prevMod]
    have heq : r₁.val + p - 1 = r₁.val + (p - 1) := by omega
    rw [heq]
  rw [hp1, hp2, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1
  omega

/-- Zero residue is a left additive identity on `Fin p`. -/
theorem zero_add_fin {p : Nat} (hp : 0 < p) (r : Fin p) : (⟨0, hp⟩ : Fin p) + r = r := by
  apply Fin.ext
  change (0 + r.val) % p = r.val
  rw [Nat.zero_add, Nat.mod_eq_of_lt r.isLt]

/-- Append distributes over `listSumSize`. -/
theorem listSumSize_append {p n : Nat} (l₁ l₂ : List (AC0ModPFormula p n)) :
    AC0ModPCircuit.size.listSumSize (l₁ ++ l₂) =
      AC0ModPCircuit.size.listSumSize l₁ + AC0ModPCircuit.size.listSumSize l₂ := by
  induction l₁ with
  | nil =>
      rw [List.nil_append]
      change AC0ModPCircuit.size.listSumSize l₂ = 0 + AC0ModPCircuit.size.listSumSize l₂
      omega
  | cons x xs ih =>
      dsimp only [List.cons_append, AC0ModPCircuit.size.listSumSize]
      omega

/-- Append commutes with `max` over `listMaxDepth`. -/
theorem listMaxDepth_append {p n : Nat} (l₁ l₂ : List (AC0ModPFormula p n)) :
    AC0ModPCircuit.depth.listMaxDepth (l₁ ++ l₂) =
      max (AC0ModPCircuit.depth.listMaxDepth l₁) (AC0ModPCircuit.depth.listMaxDepth l₂) := by
  induction l₁ with
  | nil =>
      change AC0ModPCircuit.depth.listMaxDepth l₂ =
        max 0 (AC0ModPCircuit.depth.listMaxDepth l₂)
      omega
  | cons x xs ih =>
      dsimp only [List.cons_append, AC0ModPCircuit.depth.listMaxDepth]
      rw [ih]
      omega

/-- A `modPGate` has depth `≤ d` when `1 + b ≤ d` and every child has depth `≤ b`. -/
theorem modPGate_depth_le_of_all {p n : Nat} (r : Fin p)
    (xs : List (AC0ModPFormula p n)) {b d : Nat}
    (hxs : ∀ x ∈ xs, x.depth ≤ b) (hd : 1 + b ≤ d) :
    (AC0ModPCircuit.modPGate r xs).depth ≤ d := by
  dsimp only [AC0ModPCircuit.depth]
  have hm := AC0ModPCircuit.listMaxDepth_le b xs hxs
  omega

private theorem seq_depth_11 {p n d : Nat} {a b : AC0ModPFormula p n}
    (ha : a.depth ≤ d) (hb : b.depth ≤ d) :
    (AC0ModPSequent.mk [a] [b]).depth ≤ d :=
  seq_depth_le_of_all (fun _ hx => by rw [List.mem_singleton.mp hx]; exact ha)
    (fun _ hy => by rw [List.mem_singleton.mp hy]; exact hb)

private theorem seq_depth_21 {p n d : Nat} {a b c : AC0ModPFormula p n}
    (ha : a.depth ≤ d) (hb : b.depth ≤ d) (hc : c.depth ≤ d) :
    (AC0ModPSequent.mk [a, b] [c]).depth ≤ d :=
  seq_depth_le_of_all
    (fun _ hx => by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact ha
      · rw [List.mem_singleton.mp hx1]; exact hb)
    (fun _ hy => by rw [List.mem_singleton.mp hy]; exact hc)

private theorem seq_depth_12 {p n d : Nat} {a b c : AC0ModPFormula p n}
    (ha : a.depth ≤ d) (hb : b.depth ≤ d) (hc : c.depth ≤ d) :
    (AC0ModPSequent.mk [a] [b, c]).depth ≤ d :=
  seq_depth_le_of_all (fun _ hx => by rw [List.mem_singleton.mp hx]; exact ha)
    (fun _ hy => by
      rcases List.mem_cons.mp hy with rfl | hy1
      · exact hb
      · rw [List.mem_singleton.mp hy1]; exact hc)

private theorem seq_depth_31 {p n d : Nat} {a b c e : AC0ModPFormula p n}
    (ha : a.depth ≤ d) (hb : b.depth ≤ d) (hc : c.depth ≤ d) (he : e.depth ≤ d) :
    (AC0ModPSequent.mk [a, b, c] [e]).depth ≤ d :=
  seq_depth_le_of_all
    (fun _ hx => by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact ha
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact hb
        · rw [List.mem_singleton.mp hx2]; exact hc)
    (fun _ hy => by rw [List.mem_singleton.mp hy]; exact he)

private theorem seq_depth_13 {p n d : Nat} {a b c e : AC0ModPFormula p n}
    (ha : a.depth ≤ d) (hb : b.depth ≤ d) (hc : c.depth ≤ d) (he : e.depth ≤ d) :
    (AC0ModPSequent.mk [a] [b, c, e]).depth ≤ d :=
  seq_depth_le_of_all (fun _ hx => by rw [List.mem_singleton.mp hx]; exact ha)
    (fun _ hy => by
      rcases List.mem_cons.mp hy with rfl | hy1
      · exact hb
      · rcases List.mem_cons.mp hy1 with rfl | hy2
        · exact hc
        · rw [List.mem_singleton.mp hy2]; exact he)

private theorem seq_depth_22 {p n d : Nat} {a b c e : AC0ModPFormula p n}
    (ha : a.depth ≤ d) (hb : b.depth ≤ d) (hc : c.depth ≤ d) (he : e.depth ≤ d) :
    (AC0ModPSequent.mk [a, b] [c, e]).depth ≤ d :=
  seq_depth_le_of_all
    (fun _ hx => by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact ha
      · rw [List.mem_singleton.mp hx1]; exact hb)
    (fun _ hy => by
      rcases List.mem_cons.mp hy with rfl | hy1
      · exact hc
      · rw [List.mem_singleton.mp hy1]; exact he)

private theorem mem_sg_head {α : Type} {x : α} {ys : List α} : ∀ z ∈ ([x] : List α), z ∈ x :: ys :=
  fun _ hz => by rw [List.mem_singleton.mp hz]; exact List.mem_cons_self ..

private theorem mem_sg_second {α : Type} {x y : α} : ∀ z ∈ ([x] : List α), z ∈ [y, x] :=
  fun _ hz => by rw [List.mem_singleton.mp hz]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

private theorem mem_pair_swap {α : Type} {x y : α} {zs : List α} :
    ∀ z ∈ ([x, y] : List α), z ∈ y :: x :: zs :=
  fun _ hz => by
    rcases List.mem_cons.mp hz with rfl | hz1
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · rw [List.mem_singleton.mp hz1]; exact List.mem_cons_self ..

private theorem modPLift_step_arith
    {st0 s1 c1 s2 cT s3 c2 s4 cF cFin sf slhs srhs sg1x sg1y sgx sgy B : Nat}
    (hs1 : s1 = st0 + (sf + (slhs + 0) + (sg1x + 0) + 1))
    (hc1 : c1 ≤ s1 + 3 * (sg1x + (sf + (slhs + 0) + (sg1y + 0) + 1) + 4))
    (hs2 : s2 = c1 + (sf + (sg1y + 0) + (srhs + 0) + 1))
    (hcT : cT ≤ s2 + 3 * (sg1y + (sf + (slhs + 0) + (srhs + 0) + 1) + 4))
    (hs3 : s3 = cT + (slhs + 0 + (sf + (sgx + 0)) + 1))
    (hc2 : c2 ≤ s3 + 3 * (sgx + (slhs + 0 + (sf + (sgy + 0)) + 1) + 4))
    (hs4 : s4 = c2 + (sgy + 0 + (sf + (srhs + 0)) + 1))
    (hcF : cF ≤ s4 + 3 * (sgy + (slhs + 0 + (sf + (srhs + 0)) + 1) + 4))
    (hcFin : cFin ≤ cF + 3 * (sf + (slhs + 0 + (srhs + 0) + 1) + 4))
    (hf : sf ≤ B) (hg1 : sg1x ≤ B) (hg2 : sg1y ≤ B) (hg3 : sgx ≤ B) (hg4 : sgy ≤ B)
    (hg5 : slhs ≤ B) (hg6 : srhs ≤ B) (hB : 8 ≤ B) :
    cFin ≤ st0 + 120 * B := by
  omega

private theorem modPGate_depth_le {p n d : Nat} (r : Fin p) (fs : List (MF p n))
    (h : 1 + lmd fs ≤ d) : (AC0ModPCircuit.modPGate r fs).depth ≤ d := by
  dsimp only [AC0ModPCircuit.depth]; omega

private theorem modPGate_size_le {p n B : Nat} (r : Fin p) (fs : List (MF p n))
    (h : 1 + lsz fs ≤ B) : (AC0ModPCircuit.modPGate r fs).size ≤ B := by
  dsimp only [AC0ModPCircuit.size]; omega

private def modPLiftStep {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    {xs ys : List (MF p n)}
    (T : ModPAllResiduesTrace p n hp cnf d
      (fun r => [.modPGate r xs]) (fun r => [.modPGate r ys]))
    (f : MF p n) (hd : 1 + max f.depth (max (lmd xs) (lmd ys)) ≤ d)
    (r : Fin p) (st : MTS p n hp cnf d)
    (hmono : ∀ i S, ac0ModPGet (ac0ModPRun hp [] T.toTraceState.steps) i = some S →
      ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) :
    { out : MTS p n hp cnf d × Nat //
      ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
        some ⟨[.modPGate r (f :: xs)], [.modPGate r (f :: ys)]⟩ ∧
      out.1.sumSize ≤ st.sumSize + 120 * (f.size + lsz xs + lsz ys + 8) ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } := by
  let B := f.size + lsz xs + lsz ys + 8
  have hB : 8 ≤ B := by dsimp only [B]; omega
  have hf_d : f.depth ≤ d := by omega
  have hg_fxs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (f :: xs)).depth ≤ d := fun r' =>
    modPGate_depth_le r' (f :: xs) (by dsimp only [AC0ModPCircuit.depth.listMaxDepth]; omega)
  have hg_fys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (f :: ys)).depth ≤ d := fun r' =>
    modPGate_depth_le r' (f :: ys) (by dsimp only [AC0ModPCircuit.depth.listMaxDepth]; omega)
  have hg_xs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' xs).depth ≤ d := fun r' =>
    modPGate_depth_le r' xs (by omega)
  have hg_ys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' ys).depth ≤ d := fun r' =>
    modPGate_depth_le r' ys (by omega)
  have hbf : f.size ≤ B := by dsimp only [B]; omega
  have hg_fxs_s : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (f :: xs)).size ≤ B := fun r' =>
    modPGate_size_le r' (f :: xs) (by dsimp only [B, AC0ModPCircuit.size.listSumSize]; omega)
  have hg_fys_s : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (f :: ys)).size ≤ B := fun r' =>
    modPGate_size_le r' (f :: ys) (by dsimp only [B, AC0ModPCircuit.size.listSumSize]; omega)
  have hg_xs_s : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' xs).size ≤ B := fun r' =>
    modPGate_size_le r' xs (by dsimp only [B]; omega)
  have hg_ys_s : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' ys).size ≤ B := fun r' =>
    modPGate_size_le r' ys (by dsimp only [B]; omega)
  let r1 := prevMod hp r
  let lhs_r := AC0ModPCircuit.modPGate r (f :: xs)
  let rhs_r := AC0ModPCircuit.modPGate r (f :: ys)
  let g1x := AC0ModPCircuit.modPGate r1 xs
  let g1y := AC0ModPCircuit.modPGate r1 ys
  let gx := AC0ModPCircuit.modPGate r xs
  let gy := AC0ModPCircuit.modPGate r ys
  obtain ⟨⟨st1, i_s1⟩, _, hget_s1, hsz_s1, hm_s1⟩ := st.push (.modPStepTrueOut r f xs) rfl
    (seq_depth_21 hf_d (hg_fxs_d r) (hg_xs_d r1))
  have hT1 : ac0ModPGet (ac0ModPRun hp [] st1.steps) (T.idxs r1) = some ⟨[g1x], [g1y]⟩ :=
    hm_s1 _ _ (hmono _ _ (T.get_eq r1))
  obtain ⟨⟨st2, i_c1⟩, hget_c1, hsz_c1, hm_c1⟩ := st1.pushCutWithCtx i_s1 (T.idxs r1)
    [f, lhs_r] [g1x] [g1x] [g1y] g1x [f, lhs_r] [g1y] hget_s1 hT1
    (fun _ h => h) mem_sg_head mem_sg_head (fun _ h => h)
    (seq_depth_22 hf_d (hg_fxs_d r) (hg_xs_d r1) (hg_ys_d r1))
    (seq_depth_31 (hg_xs_d r1) hf_d (hg_fxs_d r) (hg_ys_d r1))
    (seq_depth_21 hf_d (hg_fxs_d r) (hg_ys_d r1))
  obtain ⟨⟨st3, i_s2⟩, _, hget_s2, hsz_s2, hm_s2⟩ := st2.push (.modPStepTrueIn r f ys) rfl
    (seq_depth_21 hf_d (hg_ys_d r1) (hg_fys_d r))
  have hc1' := hm_s2 i_c1 ⟨[f, lhs_r], [g1y]⟩ hget_c1
  obtain ⟨⟨st4, i_cT⟩, hget_cT, hsz_cT, hm_cT⟩ := st3.pushCutWithCtx i_c1 i_s2
    [f, lhs_r] [g1y] [f, g1y] [rhs_r] g1y [f, lhs_r] [rhs_r] hc1' hget_s2
    (fun _ h => h) mem_sg_head mem_pair_swap (fun _ h => h)
    (seq_depth_22 hf_d (hg_fxs_d r) (hg_ys_d r1) (hg_fys_d r))
    (seq_depth_31 (hg_ys_d r1) hf_d (hg_fxs_d r) (hg_fys_d r))
    (seq_depth_21 hf_d (hg_fxs_d r) (hg_fys_d r))
  obtain ⟨⟨st5, i_s3⟩, _, hget_s3, hsz_s3, hm_s3⟩ := st4.push (.modPStepFalseOut r f xs) rfl
    (seq_depth_12 (hg_fxs_d r) hf_d (hg_xs_d r))
  have hT0 : ac0ModPGet (ac0ModPRun hp [] st5.steps) (T.idxs r) = some ⟨[gx], [gy]⟩ :=
    hm_s3 _ _ (hm_cT _ _ (hm_s2 _ _ (hm_c1 _ _ (hm_s1 _ _ (hmono _ _ (T.get_eq r))))))
  obtain ⟨⟨st6, i_c2⟩, hget_c2, hsz_c2, hm_c2⟩ := st5.pushCutWithCtx i_s3 (T.idxs r)
    [lhs_r] [f, gx] [gx] [gy] gx [lhs_r] [f, gy] hget_s3 hT0
    (fun _ h => h) mem_pair_swap mem_sg_head mem_sg_second
    (seq_depth_13 (hg_fxs_d r) (hg_xs_d r) hf_d (hg_ys_d r))
    (seq_depth_22 (hg_xs_d r) (hg_fxs_d r) hf_d (hg_ys_d r))
    (seq_depth_12 (hg_fxs_d r) hf_d (hg_ys_d r))
  obtain ⟨⟨st7, i_s4⟩, _, hget_s4, hsz_s4, hm_s4⟩ := st6.push (.modPStepFalseIn r f ys) rfl
    (seq_depth_12 (hg_ys_d r) hf_d (hg_fys_d r))
  have hc2' := hm_s4 i_c2 ⟨[lhs_r], [f, gy]⟩ hget_c2
  obtain ⟨⟨st8, i_cF⟩, hget_cF, hsz_cF, hm_cF⟩ := st7.pushCutWithCtx i_c2 i_s4
    [lhs_r] [f, gy] [gy] [f, rhs_r] gy [lhs_r] [f, rhs_r] hc2' hget_s4
    (fun _ h => h) mem_pair_swap mem_sg_head (fun _ h => h)
    (seq_depth_13 (hg_fxs_d r) (hg_ys_d r) hf_d (hg_fys_d r))
    (seq_depth_22 (hg_ys_d r) (hg_fxs_d r) hf_d (hg_fys_d r))
    (seq_depth_12 (hg_fxs_d r) hf_d (hg_fys_d r))
  have hcT' := hm_cF _ _ (hm_s4 _ _ (hm_c2 _ _ (hm_s3 _ _ hget_cT)))
  obtain ⟨⟨st9, i_cFin⟩, hget_cFin, hsz_cFin, hm_cFin⟩ := st8.pushCutWithCtx i_cF i_cT
    [lhs_r] [f, rhs_r] [f, lhs_r] [rhs_r] f [lhs_r] [rhs_r] hget_cF hcT'
    (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (seq_depth_12 (hg_fxs_d r) hf_d (hg_fys_d r))
    (seq_depth_21 hf_d (hg_fxs_d r) (hg_fys_d r))
    (seq_depth_11 (hg_fxs_d r) (hg_fys_d r))
  dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
    at hsz_s1 hsz_c1 hsz_s2 hsz_cT hsz_s3 hsz_c2 hsz_s4 hsz_cF hsz_cFin
  have hsum_bd := modPLift_step_arith hsz_s1 hsz_c1 hsz_s2 hsz_cT hsz_s3 hsz_c2 hsz_s4 hsz_cF hsz_cFin
    hbf (hg_xs_s r1) (hg_ys_s r1) (hg_xs_s r) (hg_ys_s r) (hg_fxs_s r) (hg_fys_s r) hB
  exact ⟨(st9, i_cFin), hget_cFin, hsum_bd, fun i S hi =>
    hm_cFin _ _ (hm_cF _ _ (hm_s4 _ _ (hm_c2 _ _ (hm_s3 _ _
      (hm_cT _ _ (hm_s2 _ _ (hm_c1 _ _ (hm_s1 _ _ hi))))))))⟩

/-- Lift a `ModPAllResiduesTrace` equivalence `xs ⇒ ys` by prepending `f` on all `p` residues. -/
def modPLiftTrace {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    {xs ys : List (AC0ModPFormula p n)}
    (T : ModPAllResiduesTrace p n hp cnf d
      (fun r => [.modPGate r xs]) (fun r => [.modPGate r ys]))
    (f : AC0ModPFormula p n)
    (hd : 1 + max f.depth (max (AC0ModPCircuit.depth.listMaxDepth xs)
      (AC0ModPCircuit.depth.listMaxDepth ys)) ≤ d) :
    { T' : ModPAllResiduesTrace p n hp cnf d
        (fun r => [.modPGate r (f :: xs)]) (fun r => [.modPGate r (f :: ys)]) //
      T'.toTraceState.sumSize ≤ T.toTraceState.sumSize +
        120 * p * (f.size + AC0ModPCircuit.size.listSumSize xs +
          AC0ModPCircuit.size.listSumSize ys + 8) } := by
  let B := f.size + lsz xs + lsz ys + 8
  obtain ⟨T', hsz', _⟩ := buildFinPTrace hp cnf d (120 * B) T.toTraceState (modPLiftStep T f hd)
  have hmul : p * (120 * B) = 120 * p * B := by rw [← Nat.mul_assoc, Nat.mul_comm p 120]
  exact ⟨T', by rw [hmul] at hsz'; exact hsz'⟩

/-- Swap trace for all `p` residues simultaneously: `a :: b :: sfx ⇒ b :: a :: sfx`. -/
def modPSwapAllTrace {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (a b : AC0ModPFormula p n) (sfx : List (AC0ModPFormula p n))
    (hd : 1 + max (max a.depth b.depth) (AC0ModPCircuit.depth.listMaxDepth sfx) ≤ d) :
    { T : ModPAllResiduesTrace p n hp cnf d
        (fun r => [.modPGate r (a :: b :: sfx)]) (fun r => [.modPGate r (b :: a :: sfx)]) //
      T.toTraceState.sumSize ≤
        310 * p * (a.size + b.size + AC0ModPCircuit.size.listSumSize sfx + 4) } :=
  let B := a.size + b.size + AC0ModPCircuit.size.listSumSize sfx + 4
  let stepFn (r : Fin p) (st : AC0ModPTraceState p n hp cnf d)
      (_ : ∀ i S, ac0ModPGet (ac0ModPRun hp []
          (AC0ModPTraceState.empty hp cnf d).steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) :
      { out : AC0ModPTraceState p n hp cnf d × Nat //
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
          some ⟨[.modPGate r (a :: b :: sfx)], [.modPGate r (b :: a :: sfx)]⟩ ∧
        out.1.sumSize ≤ st.sumSize + 310 * B ∧
        ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
          ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
    let ⟨D, hD⟩ := modPSwapDeriv hp cnf r a b sfx
    let ⟨out, hout⟩ := st.appendDeriv (D.weakenDepth hd)
    ⟨out, hout.1, by
      have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize D hd
      have hs := hout.2.1
      omega,
      hout.2.2⟩
  let ⟨T, hsz, _⟩ :=
    buildFinPTrace hp cnf d (310 * B) (AC0ModPTraceState.empty hp cnf d) stepFn
  ⟨T, by
    have he : (AC0ModPTraceState.empty hp cnf d).sumSize = 0 := rfl
    have hmul : p * (310 * B) = 310 * p * B := by
      rw [← Nat.mul_assoc, Nat.mul_comm p 310]
    rw [he, Nat.zero_add, hmul] at hsz
    exact hsz⟩

private theorem modPPushHead_step_arith {st0 s1 cFin dsw sga sgm sgb B : Nat}
    (hs1 : s1 ≤ st0 + dsw)
    (hcFin : cFin ≤ s1 + 3 * (sgm + (sga + sgb + 1) + 4))
    (hdsw : dsw ≤ 300 * B) (hga : sga ≤ B) (hgm : sgm ≤ B) (hgb : sgb ≤ B) (hB : 8 ≤ B) :
    cFin ≤ st0 + 330 * B := by
  omega

private theorem modPPushHead_cons_arith {p : Nat}
    (T_fin_sz T_lift_sz T_rest_sz len B : Nat) (B1 B2 : Nat)
    (hT_fin : T_fin_sz ≤ T_lift_sz + p * (330 * B))
    (hT_lift : T_lift_sz ≤ T_rest_sz + 120 * p * B2)
    (hT_rest : T_rest_sz ≤ 600 * p * (len + 1) * B1)
    (hB1 : B1 ≤ B) (hB2 : B2 ≤ 2 * B) :
    T_fin_sz ≤ 600 * p * (len + 1 + 1) * B := by
  have hm_lift : 120 * p * B2 ≤ 240 * p * B := by
    have h1 := Nat.mul_le_mul_left (120 * p) hB2
    have h2 : 120 * p * (2 * B) = 240 * p * B := by ac_rfl
    omega
  have hm_rest := Nat.mul_le_mul_left (600 * p * (len + 1)) hB1
  have hp_sw : p * (330 * B) = 330 * p * B := by rw [← Nat.mul_assoc, Nat.mul_comm p 330]
  have ha1 : 600 * p * (len + 1) * B = 600 * (len + 1) * (p * B) := by ac_rfl
  have ha2 : 240 * p * B = 240 * (p * B) := by ac_rfl
  have ha3 : 330 * p * B = 330 * (p * B) := by ac_rfl
  have ha4 : 600 * p * (len + 1 + 1) * B = 600 * (len + 2) * (p * B) := by ac_rfl
  have hcoeff : 600 * (len + 1) + (240 + 330) ≤ 600 * (len + 2) := by omega
  have h_mul := Nat.mul_le_mul_right (p * B) hcoeff
  rw [Nat.add_mul, Nat.add_mul, ← ha1, ← ha2, ← ha3, ← ha4] at h_mul
  omega

private theorem modPGate_depth_append_le {p n d : Nat} {r : Fin p}
    {pfx sfx : List (MF p n)}
    (h1 : 1 + max (lmd pfx) (lmd sfx) ≤ d) :
    (AC0ModPCircuit.modPGate r (pfx ++ sfx)).depth ≤ d := by
  dsimp only [AC0ModPCircuit.depth]
  rw [listMaxDepth_append]
  omega

private theorem modPGate_size_append_le {p n B : Nat} {r : Fin p}
    {pfx sfx : List (MF p n)}
    (h1 : 1 + lsz pfx + lsz sfx ≤ B) :
    (AC0ModPCircuit.modPGate r (pfx ++ sfx)).size ≤ B := by
  dsimp only [AC0ModPCircuit.size]
  rw [listSumSize_append]
  omega

private def modPPushHeadConsStep {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (a b : MF p n) (rest sfx : List (MF p n))
    (T_lift : ModPAllResiduesTrace p n hp cnf d
      (fun r => [.modPGate r (b :: a :: rest ++ sfx)])
      (fun r => [.modPGate r ((b :: rest) ++ a :: sfx)]))
    (hd : 1 + max a.depth (max (lmd (b :: rest)) (lmd sfx)) ≤ d)
    (r : Fin p) (st : MTS p n hp cnf d)
    (hmono : ∀ i S, ac0ModPGet (ac0ModPRun hp [] T_lift.toTraceState.steps) i = some S →
      ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) :
    { out : MTS p n hp cnf d × Nat //
      ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
        some ⟨[.modPGate r (a :: (b :: rest) ++ sfx)],
              [.modPGate r ((b :: rest) ++ a :: sfx)]⟩ ∧
      out.1.sumSize ≤ st.sumSize + 330 * (a.size + lsz (b :: rest) + lsz sfx + 8) ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } := by
  let B := a.size + lsz (b :: rest) + lsz sfx + 8
  have hd_sw : 1 + max (max a.depth b.depth) (lmd (rest ++ sfx)) ≤ d := by
    rw [listMaxDepth_append]; dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd; omega
  have hga_d : (AC0ModPCircuit.modPGate r (a :: (b :: rest) ++ sfx)).depth ≤ d :=
    modPGate_depth_append_le (pfx := a :: b :: rest) (sfx := sfx)
      (by dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd ⊢; omega)
  have hgm_d : (AC0ModPCircuit.modPGate r (b :: a :: rest ++ sfx)).depth ≤ d :=
    modPGate_depth_append_le (pfx := b :: a :: rest) (sfx := sfx)
      (by dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd ⊢; omega)
  have hgb_d : (AC0ModPCircuit.modPGate r ((b :: rest) ++ a :: sfx)).depth ≤ d :=
    modPGate_depth_append_le (pfx := b :: rest) (sfx := a :: sfx)
      (by dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd ⊢; omega)
  obtain ⟨D_sw, hD_sw⟩ := modPSwapDeriv hp cnf r a b (rest ++ sfx)
  obtain ⟨⟨st_sw, idx_sw⟩, hget_sw, hsz_sw, hm_sw⟩ := st.appendDeriv (D_sw.weakenDepth hd_sw)
  have hlift_get : ac0ModPGet (ac0ModPRun hp [] st_sw.steps) (T_lift.idxs r) =
      some ⟨[.modPGate r (b :: a :: rest ++ sfx)],
            [.modPGate r ((b :: rest) ++ a :: sfx)]⟩ :=
    hm_sw _ _ (hmono _ _ (T_lift.get_eq r))
  let ga := AC0ModPCircuit.modPGate r (a :: (b :: rest) ++ sfx)
  let gm := AC0ModPCircuit.modPGate r (b :: a :: rest ++ sfx)
  let gb := AC0ModPCircuit.modPGate r ((b :: rest) ++ a :: sfx)
  obtain ⟨⟨st_fin, idx_fin⟩, hget_fin, hsz_fin, hm_fin⟩ := st_sw.pushCutWithCtx idx_sw (T_lift.idxs r)
    [ga] [gm] [gm] [gb] gm [ga] [gb] hget_sw hlift_get
    (fun _ h => h) mem_sg_head mem_sg_head (fun _ h => h)
    (seq_depth_12 hga_d hgm_d hgb_d) (seq_depth_21 hgm_d hga_d hgb_d) (seq_depth_11 hga_d hgb_d)
  have hD_sw_B : D_sw.symbolSize ≤ 300 * B := by
    rw [listSumSize_append] at hD_sw
    dsimp only [B, AC0ModPCircuit.size.listSumSize] at hD_sw ⊢; omega
  have hga_s : ga.size ≤ B := modPGate_size_append_le (pfx := a :: b :: rest) (sfx := sfx)
    (by dsimp only [B, AC0ModPCircuit.size.listSumSize]; omega)
  have hgm_s : gm.size ≤ B := modPGate_size_append_le (pfx := b :: a :: rest) (sfx := sfx)
    (by dsimp only [B, AC0ModPCircuit.size.listSumSize]; omega)
  have hgb_s : gb.size ≤ B := modPGate_size_append_le (pfx := b :: rest) (sfx := a :: sfx)
    (by dsimp only [B, AC0ModPCircuit.size.listSumSize]; omega)
  have hB8 : 8 ≤ B := by dsimp only [B]; omega
  dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize] at hsz_fin
  have hsum_step := modPPushHead_step_arith hsz_sw hsz_fin hD_sw_B hga_s hgm_s hgb_s hB8
  exact ⟨(st_fin, idx_fin), hget_fin, hsum_step, fun i S hi => hm_fin _ _ (hm_sw _ _ hi)⟩

/-- Push-head trace across all `p` residues: `a :: pfx ++ sfx ⇒ pfx ++ a :: sfx`. -/
def modPPushHeadAllTrace {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (a : AC0ModPFormula p n) :
    ∀ (pfx sfx : List (AC0ModPFormula p n)),
      1 + max a.depth (max (AC0ModPCircuit.depth.listMaxDepth pfx)
        (AC0ModPCircuit.depth.listMaxDepth sfx)) ≤ d →
      { T : ModPAllResiduesTrace p n hp cnf d
          (fun r => [.modPGate r (a :: pfx ++ sfx)])
          (fun r => [.modPGate r (pfx ++ a :: sfx)]) //
        T.toTraceState.sumSize ≤
          600 * p * (pfx.length + 1) * (a.size + AC0ModPCircuit.size.listSumSize pfx +
            AC0ModPCircuit.size.listSumSize sfx + 8) }
  | [], sfx, hd => by
      let B := a.size + lsz sfx + 8
      let ⟨T, hsz, _⟩ := buildFinPTrace hp cnf d (600 * B) (AC0ModPTraceState.empty hp cnf d)
        (fun r st _ =>
          let g := AC0ModPCircuit.modPGate r (a :: sfx)
          have hgd : g.depth ≤ d := by
            dsimp only [g, AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth] at hd ⊢; omega
          let ⟨out, hout⟩ :=
            st.appendDeriv ((AC0ModPFregeDerivation.axDeriv hp cnf g).weakenDepth hgd)
          ⟨out, hout.1, by
            have hax := AC0ModPFregeDerivation.axDeriv_symbolSize hp cnf g
            have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize
              (AC0ModPFregeDerivation.axDeriv hp cnf g) hgd
            have hgs : g.size ≤ B := by
              dsimp only [g, B, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]; omega
            have hs := hout.2.1
            omega,
            hout.2.2⟩)
      exact ⟨T, by
        have he : (AC0ModPTraceState.empty hp cnf d).sumSize = 0 := rfl
        have hsum0 : lsz ([] : List (MF p n)) = 0 := rfl
        simp only [List.length_nil, Nat.zero_add, Nat.add_zero, Nat.mul_one, hsum0, he]
          at hsz ⊢
        have hmul : p * (600 * B) = 600 * p * B := by rw [← Nat.mul_assoc, Nat.mul_comm p 600]
        rw [← hmul]
        exact hsz⟩
  | b :: rest, sfx, hd => by
      have hd_sub : 1 + max a.depth (max (lmd rest) (lmd sfx)) ≤ d := by
        dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd; omega
      let ⟨T_rest, hT_rest⟩ := modPPushHeadAllTrace hp cnf d a rest sfx hd_sub
      have hd_lift : 1 + max b.depth (max (lmd (a :: rest ++ sfx)) (lmd (rest ++ a :: sfx))) ≤ d := by
        rw [listMaxDepth_append, listMaxDepth_append]
        dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd ⊢; omega
      let ⟨T_lift, hT_lift⟩ := modPLiftTrace T_rest b hd_lift
      let B := a.size + lsz (b :: rest) + lsz sfx + 8
      let ⟨T_fin, hT_fin, _⟩ := buildFinPTrace hp cnf d (330 * B) T_lift.toTraceState
        (modPPushHeadConsStep hp cnf d a b rest sfx T_lift hd)
      have hB1 : a.size + lsz rest + lsz sfx + 8 ≤ B := by
        dsimp only [B, AC0ModPCircuit.size.listSumSize]; omega
      have hB2 : b.size + lsz (a :: rest ++ sfx) + lsz (rest ++ a :: sfx) + 8 ≤ 2 * B := by
        dsimp only [B, AC0ModPCircuit.size.listSumSize]
        rw [listSumSize_append, listSumSize_append]
        dsimp only [AC0ModPCircuit.size.listSumSize]; omega
      exact ⟨T_fin, modPPushHead_cons_arith T_fin.toTraceState.sumSize T_lift.toTraceState.sumSize
        T_rest.toTraceState.sumSize rest.length B _ _ hT_fin hT_lift hT_rest hB1 hB2⟩

end PNP.ModularFregeCore




