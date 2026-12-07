/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.HeytingRefutationLattice
import PNP.HeytingFPBinaryBridge
import PNP.PolyTimeTransducerBridge
import PNP.OgiwaraWatanabePeqNPTheorem

/-!
# Fortnow (1987) Core: Finite-Coin Interactive Proofs, PZK Simulators, and Pairwise-Independent Hashing

This module lays the concrete complexity-theoretic and probabilistic foundation for Lance Fortnow,
*"The complexity of perfect zero-knowledge"*, *Proceedings of the 19th Annual ACM Symposium on
Theory of Computing (STOC '87)*, pp. 204–209 (1987, `doi:10.1145/28395.28418`).

## Contents

1. **Syntactic Polynomials, Certified `CorePolyTimeFn` Combinators, and Finite-Coin Bijections:**
   - `PolyExpr` with evaluation, composition, exponentiation, and `pairWord` length tracking.
   - Certified polynomial-time word combinators (`core_polyExpr_unary`, `core_notBool`,
     `core_andBool`, `core_orBool`, `core_xorBool`, `core_revWord`, `core_xorWords`,
     `core_sliceChunk`, `core_innerProdGF2`, `core_evalAffineHashWord`) grounded directly in
     `CorePolyTimeFn`, which is provably equivalent to physical clocked `BinaryMachine` polynomial
     time (`InBM_P`).
   - Exact finite bijections `wordOfFin`/`finOfWord` (`Fin (2 ^ r) ≃ {w : Word // w.length = r}`),
     `vecOfFin`/`finOfVec` (`Fin (2 ^ m) ≃ (Fin m → Bool)`), `splitFin`/`joinFin`, and `xorFin`.
2. **Concrete Complexity Classes (`PClass`, `InNP`, `InBPP`, `InAM`, `InCoAM`, `InSigma2`, `InPi2`, `InPH`):**
   - Exact rational acceptance probability `acceptFrac R x r : ℚ` with algebraic laws.
   - Concrete complexity classes grounded directly on `PClass` / `CorePolyTimeFn` / physical
     `InBM_P`, plus standard base inclusions (`P ⊆ NP ⊆ AM`, `P ⊆ BPP`, `co-NP ⊆ co-AM`).
3. **Finite-Coin Interactive Proofs (`InIP2`, `k`-Round `RoundVerifier`/`RoundProver`, and `InPZK`):**
   - `IP2Verifier` and `InIP2`: 1-round (2-message) private-coin interactive proofs.
   - `RoundVerifier k`, `RoundProver V`, exact transcript generation `realTranscript`, exact
     rational probability `realProb P V x r τ`, exact acceptance probability `acceptProb P V x`,
     and proof that `realProb` sums to `1`.
   - `PZKSimulator V` and `InPZK_k` / `InPZK`: polynomial-time simulator `S(x, ρ)` outputting
     `none` (`⊥`, abort probability `≤ 1/2`) or `some (r, τ)` whose exact conditional distribution
     over `(r, τ)` equals `realProb P V x r τ` on every YES-instance `x ∈ L`.
4. **Carter–Wegman 2-Universal / Pairwise-Independent Affine Hashing over `GF(2)`:**
   - Concrete `AffineHashKey m ℓ` (`h_{A, b}(x) = A x ⊕ b`), exact uniformity (`1 / 2^ℓ`), exact
     pairwise independence (`1 / 2^(2 * ℓ)`), exact Chebyshev/Paley–Zygmund second-moment lower
     bound (`Pr[∃ x ∈ S, h(x) = y] ≥ |S| / (2^ℓ + |S|)`), union-bound upper bound (`|S| / 2^ℓ`),
     the Goldwasser–Sipser `|S| ≥ K` vs `|S| ≤ K / 4` constant-gap theorem (`≥ 1/2` vs `≤ 1/4`),
     preimage-uniqueness isolation (`≥ 1 - (|S| - 1) / 2^ℓ`), and pigeonhole guessing upper bound
     (`≤ 2^ℓ / |S|`).
5. **Independent-Trial Tail Bounds and `AM` Calculus:**
   - Exact rational exponential-moment tail bound `indep_bernoulli_tail` for independent uniform
     trials, certified parallel threshold counting `core_parCountGe`, promise amplification
     `am_amplify_promise` / `am_amplify` (`(2/3, 1/3)` to `(1 - 2^{-B}, 2^{-B})`), and closure of
     `InAM` / `InCoAM` under polynomial-time many-one reductions (`am_pullback`, `coam_pullback`).
-/

set_option autoImplicit false

namespace PNP.Fortnow87PZKSimulatorCore

open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord isPairWord pairWord_length
  unpairWord_pairWord fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le
  isPairWord_pairWord pairWord_inj)
open PNP.HeytingFPBinaryBridge (CorePolyWitness CorePolyTimeFn core_id core_const core_consBit
  core_headBit core_tailW core_isNil core_fst core_snd core_comp core_consBit_of core_tailW_of
  core_isNil_of core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
  core_unaryLenMul core_polyBudget)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_corePolyTimeFn_singleton inBM_P_iff_clockedInBM_P)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length unaryWord_inj
  core_loopN_bounded dropUnaryW dropUnaryW_eq core_dropUnaryW takeUnaryW takeUnaryW_eq
  core_takeUnaryW unaryLeW unaryLeW_eq core_unaryLeW)

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-- Boolean decision language on binary words. -/
abbrev Lang := Word → Bool

/-- A complexity class of Boolean languages. -/
abbrev CompClass := Lang → Prop

/-! ## Section 1: Syntactic Polynomials and Certified `CorePolyTimeFn` Word Combinators -/

/-- Syntactic univariate polynomials over `Nat` with non-negative coefficients. -/
inductive PolyExpr : Type where
  -- Constant polynomial `k`.
  | const (k : Nat) : PolyExpr
  -- Input-length variable `n`.
  | var : PolyExpr
  -- Sum of two polynomials `p + q`.
  | add (p q : PolyExpr) : PolyExpr
  -- Product of two polynomials `p * q`.
  | mul (p q : PolyExpr) : PolyExpr
  deriving Repr, DecidableEq

/-- Evaluates a syntactic polynomial `PolyExpr` at `n : Nat`. -/
def PolyExpr.eval : PolyExpr → Nat → Nat
  | .const k, _ => k
  | .var, n => n
  | .add p q, n => p.eval n + q.eval n
  | .mul p q, n => p.eval n * q.eval n

/-- Composes two syntactic polynomials `(p.comp q).eval n = p.eval (q.eval n)`. -/
def PolyExpr.comp : PolyExpr → PolyExpr → PolyExpr
  | .const k, _ => .const k
  | .var, q => q
  | .add p₁ p₂, q => .add (p₁.comp q) (p₂.comp q)
  | .mul p₁ p₂, q => .mul (p₁.comp q) (p₂.comp q)

/-- Exact evaluation law for `PolyExpr.comp`. -/
@[simp]
theorem PolyExpr.eval_comp (p q : PolyExpr) (n : Nat) :
    (p.comp q).eval n = p.eval (q.eval n) := by
  induction p with
  | const k => rfl
  | var => rfl
  | add p₁ p₂ ih₁ ih₂ => simp [PolyExpr.comp, PolyExpr.eval, ih₁, ih₂]
  | mul p₁ p₂ ih₁ ih₂ => simp [PolyExpr.comp, PolyExpr.eval, ih₁, ih₂]

/-- Raises a syntactic polynomial to a constant `Nat` power `d`. -/
def PolyExpr.pow (p : PolyExpr) : Nat → PolyExpr
  | 0 => .const 1
  | d + 1 => .mul (p.pow d) p

/-- Exact evaluation law for `PolyExpr.pow`. -/
@[simp]
theorem PolyExpr.eval_pow (p : PolyExpr) (d n : Nat) :
    (p.pow d).eval n = (p.eval n) ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [PolyExpr.pow, PolyExpr.eval, ih, Nat.pow_succ]

/-- Exact polynomial expression for `(pairWord x y).length` when `y.length = m.eval x.length`. -/
def PolyExpr.pairLen (m : PolyExpr) : PolyExpr :=
  .add (.add (.mul (.const 2) .var) m) (.const 1)

/-- Evaluation of `PolyExpr.pairLen m` matches `pairWord_length`. -/
@[simp]
theorem PolyExpr.eval_pairLen (m : PolyExpr) (n : Nat) :
    (PolyExpr.pairLen m).eval n = 2 * n + m.eval n + 1 := by
  simp [PolyExpr.pairLen, PolyExpr.eval]

/-- Every `PolyExpr` is monotone in `n : Nat`. -/
theorem PolyExpr.eval_mono (p : PolyExpr) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p with
  | const k => exact Nat.le_refl k
  | var => exact h
  | add p₁ p₂ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂
  | mul p₁ p₂ ih₁ ih₂ => exact Nat.mul_le_mul ih₁ ih₂

/-- Converts any `CorePolyTimeFn` output to its unary length encoding `unaryWord (f x).length`. -/
theorem core_toUnaryLen {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => unaryWord (f x).length) := by
  have h := core_unaryLenMul hf (core_const [true])
  exact h.of_eq fun x => by
    simp only [unaryWord, List.length_singleton, Nat.mul_one]

/-- Every syntactic polynomial `p : PolyExpr` has `fun x => unaryWord (p.eval x.length)` in
`CorePolyTimeFn`. -/
theorem core_polyExpr_unary (p : PolyExpr) :
    CorePolyTimeFn (fun x : Word => unaryWord (p.eval x.length)) := by
  induction p with
  | const k => exact core_const (unaryWord k)
  | var => exact core_toUnaryLen core_id
  | add p₁ p₂ ih₁ ih₂ =>
      exact (core_append ih₁ ih₂).of_eq fun x => by
        simp only [PolyExpr.eval, unaryWord, List.replicate_add]
  | mul p₁ p₂ ih₁ ih₂ =>
      exact (core_unaryLenMul ih₁ ih₂).of_eq fun x => by
        simp only [PolyExpr.eval, unaryWord, List.length_replicate]

/-- Boolean negation in `CorePolyTimeFn` on singleton Boolean words. -/
theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x])) :
    CorePolyTimeFn (fun x => [!p x]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean conjunction in `CorePolyTimeFn` on singleton Boolean words. -/
theorem core_andBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean disjunction in `CorePolyTimeFn` on singleton Boolean words. -/
theorem core_orBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x || q x]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean exclusive-or in `CorePolyTimeFn` on singleton Boolean words. -/
theorem core_xorBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [xor (p x) (q x)]) :=
  (core_iteBool hp (core_notBool hq) hq).of_eq fun x => by
    cases p x <;> cases q x <;> rfl

/-- Boolean head bit defaulting to `false` on empty words, in `CorePolyTimeFn`. -/
theorem core_headDefFalse {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).headD false]) :=
  (core_iteBool (core_isNil_of hf) (core_const [false]) (core_comp core_headBit hf)).of_eq fun x => by
    cases f x <;> rfl

private theorem repeat_succ_left {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (repeat_succ_left f n x)

private def revStep (st : Word) : Word :=
  let rem := fstWord st
  let acc := sndWord st
  if rem.isEmpty then st else pairWord rem.tail (rem.headD false :: acc)

private theorem repeat_revStep : ∀ (n : Nat) (rem acc : Word),
    rem.length = n →
    Nat.repeat revStep n (pairWord rem acc) = pairWord [] (rem.reverseAux acc)
  | 0, [], acc, _ => rfl
  | 0, _ :: _, _, h => by simp at h
  | _ + 1, [], _, h => by simp at h
  | n + 1, b :: bs, acc, h => by
      have hstep : revStep (pairWord (b :: bs) acc) = pairWord bs (b :: acc) := by
        simp [revStep, fstWord_pairWord, sndWord_pairWord]
      rw [repeat_succ_left, hstep]
      exact repeat_revStep n bs (b :: acc) (Nat.succ.inj h)

/-- Reverses a word in `CorePolyTimeFn`. -/
theorem core_revWord {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).reverse) := by
  rcases hf with ⟨wf⟩
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hacc := core_snd_of hst
  have hcons := core_iteBool (core_headDefFalse hrem)
    (core_consBit_of hacc true) (core_consBit_of hacc false)
  have hstep : CorePolyTimeFn (fun p => revStep (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst (core_pair (core_tailW_of hrem) hcons)).of_eq fun p => by
      simp only [revStep]
      cases h : (fstWord (fstWord (sndWord p))).isEmpty with
      | true => rfl
      | false => cases (fstWord (fstWord (sndWord p))).headD false <;> rfl
  have hloop := @core_loopN_bounded f (fun u => pairWord (f u) []) (fun st _ => revStep st)
    ⟨wf⟩ (core_pair ⟨wf⟩ (core_const [])) hstep
    (fun u st => ∃ rem acc, st = pairWord rem acc ∧ rem.length + acc.length = (f u).length)
    (2 * wf.coeff + 1) wf.deg
    (fun u => ⟨f u, [], rfl, by simp⟩)
    (fun u st hinv => by
      rcases hinv with ⟨rem, acc, rfl, hlen⟩
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.pow_pos (Nat.succ_pos u.length)
      have hf_le := wf.len_le u
      have hbd : (pairWord rem acc).length ≤ (2 * wf.coeff + 1) * (u.length + 1) ^ wf.deg := by
        rw [pairWord_length]
        have h1' : 2 * rem.length + acc.length ≤ 2 * (wf.coeff * (u.length + 1) ^ wf.deg) := by omega
        calc
          2 * rem.length + acc.length + 1
              ≤ 2 * (wf.coeff * (u.length + 1) ^ wf.deg) + 1 := by omega
          _ ≤ 2 * wf.coeff * (u.length + 1) ^ wf.deg + (u.length + 1) ^ wf.deg := by
              rw [Nat.mul_assoc]; omega
          _ = (2 * wf.coeff + 1) * (u.length + 1) ^ wf.deg := by ring
      refine ⟨hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], acc, by simp [revStep, fstWord_pairWord], hlen⟩
      | cons b bs =>
          refine ⟨bs, b :: acc, by simp [revStep, fstWord_pairWord, sndWord_pairWord], ?_⟩
          simp only [List.length_cons] at hlen ⊢; omega)
  exact (core_snd_of hloop).of_eq fun u => by
    rw [repeat_revStep (f u).length (f u) [] rfl, sndWord_pairWord]
    rfl

/-- Coordinatewise XOR of two Boolean words (truncated to the shorter length). -/
def xorWords (a b : Word) : Word :=
  List.zipWith xor a b

/-- Exact length of `xorWords a b`. -/
@[simp]
theorem xorWords_length (a b : Word) : (xorWords a b).length = min a.length b.length := by
  simp [xorWords]

/-- Coordinatewise XOR is commutative. -/
theorem xorWords_comm (a b : Word) : xorWords a b = xorWords b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys =>
          simp only [xorWords, List.zipWith_cons_cons, Bool.xor_comm]
          congr 1; exact ih ys

/-- Coordinatewise XOR is self-inverse on equal-length words. -/
theorem xorWords_self_cancel {a b : Word} (h : a.length = b.length) :
    xorWords (xorWords a b) b = a := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
      cases b with
      | nil => simp at h
      | cons y ys =>
          simp only [xorWords, List.zipWith_cons_cons, Bool.xor_assoc, Bool.xor_self,
            Bool.xor_false]
          congr 1; exact ih (Nat.succ.inj h)

private def xorStep (st : Word) : Word :=
  let ab := fstWord st
  let a := fstWord ab
  let b := sndWord ab
  let acc := sndWord st
  if a.isEmpty || b.isEmpty then st
  else pairWord (pairWord a.tail b.tail) (xor (a.headD false) (b.headD false) :: acc)

private theorem repeat_xorStep : ∀ (n : Nat) (a b acc : Word),
    a.length ≤ n →
    Nat.repeat xorStep n (pairWord (pairWord a b) acc) =
      pairWord (pairWord (a.drop (min a.length b.length)) (b.drop (min a.length b.length)))
        ((xorWords a b).reverseAux acc)
  | 0, a, b, acc, ha => by
      have ha' : a = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ha)
      subst ha'; rfl
  | n + 1, a, b, acc, ha => by
      cases a with
      | nil =>
          have hstep : xorStep (pairWord (pairWord [] b) acc) = pairWord (pairWord [] b) acc := by
            simp [xorStep, fstWord_pairWord, sndWord_pairWord]
          rw [repeat_succ_left, hstep]
          exact repeat_xorStep n [] b acc (Nat.zero_le n)
      | cons x xs =>
          cases b with
          | nil =>
              have hstep : xorStep (pairWord (pairWord (x :: xs) []) acc) =
                  pairWord (pairWord (x :: xs) []) acc := by
                simp [xorStep, fstWord_pairWord, sndWord_pairWord]
              rw [repeat_succ_left, hstep]
              have hdrop : Nat.repeat xorStep n (pairWord (pairWord (x :: xs) []) acc) =
                  pairWord (pairWord (x :: xs) []) acc := by
                clear ha
                induction n with
                | zero => rfl
                | succ m ih => rw [repeat_succ_left, hstep, ih]
              simpa [xorWords] using hdrop
          | cons y ys =>
              have hstep : xorStep (pairWord (pairWord (x :: xs) (y :: ys)) acc) =
                  pairWord (pairWord xs ys) (xor x y :: acc) := by
                simp [xorStep, fstWord_pairWord, sndWord_pairWord]
              rw [repeat_succ_left, hstep]
              have hxs : xs.length ≤ n := by simp only [List.length_cons] at ha; omega
              have ih := repeat_xorStep n xs ys (xor x y :: acc) hxs
              simpa [xorWords, List.zipWith_cons_cons, Nat.succ_min_succ] using ih

/-- Coordinatewise XOR of two `CorePolyTimeFn` words is in `CorePolyTimeFn`. -/
theorem core_xorWords {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => xorWords (f x) (g x)) := by
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  have hst := core_fst_of core_snd
  have hab := core_fst_of hst
  have ha := core_fst_of hab
  have hb := core_snd_of hab
  have hacc := core_snd_of hst
  have hdone := core_orBool (core_isNil_of ha) (core_isNil_of hb)
  have hbit := core_xorBool (core_headDefFalse ha) (core_headDefFalse hb)
  have hcons := core_iteBool hbit (core_consBit_of hacc true) (core_consBit_of hacc false)
  have hstep : CorePolyTimeFn (fun p => xorStep (fstWord (sndWord p))) :=
    (core_iteBool hdone hst
      (core_pair (core_pair (core_tailW_of ha) (core_tailW_of hb)) hcons)).of_eq fun p => by
        simp only [xorStep]
        cases h : ((fstWord (fstWord (fstWord (sndWord p)))).isEmpty ||
            (sndWord (fstWord (fstWord (sndWord p)))).isEmpty) with
        | true => rfl
        | false =>
            cases xor ((fstWord (fstWord (fstWord (sndWord p)))).headD false)
              ((sndWord (fstWord (fstWord (sndWord p)))).headD false) <;> rfl
  let D := max wf.deg wg.deg
  let C := 5 * wf.coeff + 2 * wg.coeff + 3
  have hloop := @core_loopN_bounded f
    (fun u => pairWord (pairWord (f u) (g u)) []) (fun st _ => xorStep st)
    ⟨wf⟩ (core_pair (core_pair ⟨wf⟩ ⟨wg⟩) (core_const [])) hstep
    (fun u st => ∃ a b acc, st = pairWord (pairWord a b) acc ∧
      a.length + acc.length ≤ (f u).length ∧ b.length ≤ (g u).length)
    C D
    (fun u => ⟨f u, g u, [], rfl, by simp, le_rfl⟩)
    (fun u st hinv => by
      rcases hinv with ⟨a, b, acc, rfl, ha_le, hb_le⟩
      have hpos : 1 ≤ u.length + 1 := Nat.succ_pos u.length
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hpos
      have hfD : (f u).length ≤ wf.coeff * (u.length + 1) ^ D :=
        le_trans (wf.len_le u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hpos (Nat.le_max_left _ _)))
      have hgD : (g u).length ≤ wg.coeff * (u.length + 1) ^ D :=
        le_trans (wg.len_le u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hpos (Nat.le_max_right _ _)))
      have hbd : (pairWord (pairWord a b) acc).length ≤ C * (u.length + 1) ^ D := by
        rw [pairWord_length, pairWord_length]
        have hsum : 4 * a.length + 2 * b.length + acc.length + 3 ≤
            5 * (f u).length + 2 * (g u).length + 3 := by omega
        calc
          2 * (2 * a.length + b.length + 1) + acc.length + 1
              = 4 * a.length + 2 * b.length + acc.length + 3 := by ring
          _ ≤ 5 * (f u).length + 2 * (g u).length + 3 := hsum
          _ ≤ 5 * (wf.coeff * (u.length + 1) ^ D) + 2 * (wg.coeff * (u.length + 1) ^ D) +
                3 * (u.length + 1) ^ D := by
              have h5 := Nat.mul_le_mul_left 5 hfD
              have h2 := Nat.mul_le_mul_left 2 hgD
              omega
          _ = C * (u.length + 1) ^ D := by simp only [C]; ring
      refine ⟨hbd, ?_⟩
      cases a with
      | nil => exact ⟨[], b, acc, by simp [xorStep, fstWord_pairWord], ha_le, hb_le⟩
      | cons x xs =>
          cases b with
          | nil =>
              exact ⟨x :: xs, [], acc, by simp [xorStep, fstWord_pairWord, sndWord_pairWord],
                ha_le, hb_le⟩
          | cons y ys =>
              refine ⟨xs, ys, xor x y :: acc,
                by simp [xorStep, fstWord_pairWord, sndWord_pairWord], ?_, ?_⟩
              · simp only [List.length_cons] at ha_le ⊢; omega
              · simp only [List.length_cons] at hb_le ⊢; omega)
  exact (core_revWord (core_snd_of hloop)).of_eq fun u => by
    rw [repeat_xorStep (f u).length (f u) (g u) [] le_rfl, sndWord_pairWord]
    simp

/-- Slices a contiguous chunk of length `len` starting at offset `off` from `w`. -/
def sliceChunk (w : Word) (off len : Nat) : Word :=
  (w.drop off).take len

/-- Certified `CorePolyTimeFn` slicing of a word by unary offset and length functions. -/
theorem core_sliceChunk {fw foff flen : Word → Word}
    (hfw : CorePolyTimeFn fw) (hfoff : CorePolyTimeFn foff) (hflen : CorePolyTimeFn flen) :
    CorePolyTimeFn (fun x => sliceChunk (fw x) (foff x).length (flen x).length) :=
  (core_takeUnaryW hflen (core_dropUnaryW hfoff hfw)).of_eq fun x => by
    simp [sliceChunk, takeUnaryW_eq, dropUnaryW_eq]

/-- Bitwise inner product over `GF(2)` of two Boolean words (XOR of pairwise ANDs). -/
def innerProdGF2 : Word → Word → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => xor (a && b) (innerProdGF2 as bs)

private def ipStep (st : Word) : Word :=
  let ab := fstWord st
  let a := fstWord ab
  let b := sndWord ab
  let acc := sndWord st
  if a.isEmpty || b.isEmpty then st
  else pairWord (pairWord a.tail b.tail)
    [xor (a.headD false && b.headD false) (acc.headD false)]

private theorem repeat_ipStep : ∀ (n : Nat) (a b : Word) (acc : Bool),
    a.length ≤ n →
    sndWord (Nat.repeat ipStep n (pairWord (pairWord a b) [acc])) =
      [xor (innerProdGF2 a b) acc]
  | 0, a, b, acc, ha => by
      have ha' : a = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ha)
      subst ha'
      simp [innerProdGF2, Nat.repeat, sndWord_pairWord]
  | n + 1, a, b, acc, ha => by
      cases a with
      | nil =>
          have hstep : ipStep (pairWord (pairWord [] b) [acc]) =
              pairWord (pairWord [] b) [acc] := by
            simp [ipStep, fstWord_pairWord, sndWord_pairWord]
          rw [repeat_succ_left, hstep]
          exact repeat_ipStep n [] b acc (Nat.zero_le n)
      | cons x xs =>
          cases b with
          | nil =>
              have hstep : ipStep (pairWord (pairWord (x :: xs) []) [acc]) =
                  pairWord (pairWord (x :: xs) []) [acc] := by
                simp [ipStep, fstWord_pairWord, sndWord_pairWord]
              rw [repeat_succ_left, hstep]
              have hfix : ∀ m, Nat.repeat ipStep m (pairWord (pairWord (x :: xs) []) [acc]) =
                  pairWord (pairWord (x :: xs) []) [acc] := by
                intro m
                induction m with
                | zero => rfl
                | succ k ih => rw [repeat_succ_left, hstep, ih]
              rw [hfix n, sndWord_pairWord]
              simp [innerProdGF2]
          | cons y ys =>
              have hstep : ipStep (pairWord (pairWord (x :: xs) (y :: ys)) [acc]) =
                  pairWord (pairWord xs ys) [xor (x && y) acc] := by
                simp [ipStep, fstWord_pairWord, sndWord_pairWord]
              rw [repeat_succ_left, hstep]
              have hxs : xs.length ≤ n := by simp only [List.length_cons] at ha; omega
              rw [repeat_ipStep n xs ys (xor (x && y) acc) hxs]
              simp only [innerProdGF2]
              cases (x && y) <;> cases innerProdGF2 xs ys <;> cases acc <;> rfl

/-- Bitwise `GF(2)` inner product of two `CorePolyTimeFn` words is in `CorePolyTimeFn`. -/
theorem core_innerProdGF2 {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [innerProdGF2 (f x) (g x)]) := by
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  have hst := core_fst_of core_snd
  have hab := core_fst_of hst
  have ha := core_fst_of hab
  have hb := core_snd_of hab
  have hacc := core_snd_of hst
  have hdone := core_orBool (core_isNil_of ha) (core_isNil_of hb)
  have hnew := core_xorBool (core_andBool (core_headDefFalse ha) (core_headDefFalse hb))
    (core_headDefFalse hacc)
  have hstep : CorePolyTimeFn (fun p => ipStep (fstWord (sndWord p))) :=
    (core_iteBool hdone hst
      (core_pair (core_pair (core_tailW_of ha) (core_tailW_of hb)) hnew)).of_eq fun p => by
        rfl
  let D := max wf.deg wg.deg
  let C := 4 * wf.coeff + 2 * wg.coeff + 4
  have hloop := @core_loopN_bounded f
    (fun u => pairWord (pairWord (f u) (g u)) [false]) (fun st _ => ipStep st)
    ⟨wf⟩ (core_pair (core_pair ⟨wf⟩ ⟨wg⟩) (core_const [false])) hstep
    (fun u st => ∃ a b acc, st = pairWord (pairWord a b) [acc] ∧
      a.length ≤ (f u).length ∧ b.length ≤ (g u).length)
    C D
    (fun u => ⟨f u, g u, false, rfl, le_rfl, le_rfl⟩)
    (fun u st hinv => by
      rcases hinv with ⟨a, b, acc, rfl, ha_le, hb_le⟩
      have hpos : 1 ≤ u.length + 1 := Nat.succ_pos u.length
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hpos
      have hfD : (f u).length ≤ wf.coeff * (u.length + 1) ^ D :=
        le_trans (wf.len_le u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hpos (Nat.le_max_left _ _)))
      have hgD : (g u).length ≤ wg.coeff * (u.length + 1) ^ D :=
        le_trans (wg.len_le u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hpos (Nat.le_max_right _ _)))
      have hbd : (pairWord (pairWord a b) [acc]).length ≤ C * (u.length + 1) ^ D := by
        rw [pairWord_length, pairWord_length]
        simp only [List.length_singleton]
        calc
          2 * (2 * a.length + b.length + 1) + 1 + 1
              = 4 * a.length + 2 * b.length + 4 := by ring
          _ ≤ 4 * (wf.coeff * (u.length + 1) ^ D) + 2 * (wg.coeff * (u.length + 1) ^ D) +
                4 * (u.length + 1) ^ D := by
              have h4 := Nat.mul_le_mul_left 4 (le_trans ha_le hfD)
              have h2 := Nat.mul_le_mul_left 2 (le_trans hb_le hgD)
              omega
          _ = C * (u.length + 1) ^ D := by simp only [C]; ring
      refine ⟨hbd, ?_⟩
      cases a with
      | nil => exact ⟨[], b, acc, by simp [ipStep, fstWord_pairWord], ha_le, hb_le⟩
      | cons x xs =>
          cases b with
          | nil =>
              exact ⟨x :: xs, [], acc, by simp [ipStep, fstWord_pairWord, sndWord_pairWord],
                ha_le, hb_le⟩
          | cons y ys =>
              refine ⟨xs, ys, xor (x && y) acc,
                by simp [ipStep, fstWord_pairWord, sndWord_pairWord], ?_, ?_⟩
              · simp only [List.length_cons] at ha_le; omega
              · simp only [List.length_cons] at hb_le; omega)
  exact (core_snd_of hloop).of_eq fun u => by
    rw [repeat_ipStep (f u).length (f u) (g u) false le_rfl]
    simp

/-- Canonical bijection from `Fin (2 ^ r)` to length-`r` binary words (LSB-first). -/
def wordOfFin : (r : Nat) → Fin (2 ^ r) → Word
  | 0, _ => []
  | r + 1, i =>
      (i.val % 2 == 1) :: wordOfFin r ⟨i.val / 2, by
        have hi : i.val < 2 ^ r * 2 := by simpa [Nat.pow_succ] using i.isLt
        omega⟩

/-- `wordOfFin r i` always has exact length `r`. -/
@[simp]
theorem wordOfFin_length : ∀ (r : Nat) (i : Fin (2 ^ r)), (wordOfFin r i).length = r
  | 0, _ => rfl
  | r + 1, i => by simp [wordOfFin, wordOfFin_length r]

/-- Inverse bijection from length-`r` binary words to `Fin (2 ^ r)`. -/
def finOfWord : (r : Nat) → (w : Word) → w.length = r → Fin (2 ^ r)
  | 0, [], _ => ⟨0, by decide⟩
  | 0, _ :: _, h => absurd h (by simp)
  | r + 1, [], h => absurd h (by simp)
  | r + 1, b :: bs, h =>
      let tailFin := finOfWord r bs (Nat.succ.inj h)
      ⟨(if b then 1 else 0) + 2 * tailFin.val, by
        have ht : tailFin.val < 2 ^ r := tailFin.isLt
        have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
        cases b <;> simp <;> omega⟩

/-- Left inverse `finOfWord r (wordOfFin r i) = i`. -/
theorem finOfWord_wordOfFin : ∀ (r : Nat) (i : Fin (2 ^ r)),
    finOfWord r (wordOfFin r i) (wordOfFin_length r i) = i
  | 0, i => by
      apply Fin.ext
      have hi : i.val < 1 := i.isLt
      simp only [wordOfFin, finOfWord]
      omega
  | r + 1, i => by
      apply Fin.ext
      simp only [wordOfFin, finOfWord]
      have hi' : i.val < 2 ^ r * 2 := by simpa [Nat.pow_succ] using i.isLt
      have ih := congrArg Fin.val (finOfWord_wordOfFin r ⟨i.val / 2, by omega⟩)
      simp only [ih]
      have hmod : i.val % 2 = 0 ∨ i.val % 2 = 1 := Nat.mod_two_eq_zero_or_one i.val
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- Right inverse `wordOfFin r (finOfWord r w hw) = w`. -/
theorem wordOfFin_finOfWord : ∀ (r : Nat) (w : Word) (hw : w.length = r),
    wordOfFin r (finOfWord r w hw) = w
  | 0, [], _ => rfl
  | 0, _ :: _, h => absurd h (by simp)
  | r + 1, [], h => absurd h (by simp)
  | r + 1, b :: bs, h => by
      simp only [finOfWord, wordOfFin]
      have hb1 : (((if b then 1 else 0) + 2 * (finOfWord r bs (Nat.succ.inj h)).val) % 2 == 1) =
          b := by
        cases b <;> simp
      have hdiv : ((if b then 1 else 0) + 2 * (finOfWord r bs (Nat.succ.inj h)).val) / 2 =
          (finOfWord r bs (Nat.succ.inj h)).val := by
        cases b
        · simp
        · simp; omega
      rw [hb1]
      congr 1
      have hfin : (⟨((if b then 1 else 0) + 2 * (finOfWord r bs (Nat.succ.inj h)).val) / 2,
          by have ht : (finOfWord r bs (Nat.succ.inj h)).val < 2 ^ r :=
               (finOfWord r bs (Nat.succ.inj h)).isLt
             cases b
             · simp [ht]
             · simp; omega⟩ : Fin (2 ^ r)) = finOfWord r bs (Nat.succ.inj h) :=
        Fin.ext hdiv
      rw [hfin, wordOfFin_finOfWord r bs (Nat.succ.inj h)]

/-- `wordOfFin r` is injective. -/
theorem wordOfFin_injective (r : Nat) : Function.Injective (wordOfFin r) := by
  intro i j hij
  have := congrArg (fun p : {w : Word // w.length = r} => finOfWord r p.1 p.2)
    (Subtype.ext hij : (⟨wordOfFin r i, wordOfFin_length r i⟩ : {w : Word // w.length = r}) =
      ⟨wordOfFin r j, wordOfFin_length r j⟩)
  simpa [finOfWord_wordOfFin] using this

/-- Joins two coin indices `(i₁, i₂)` into `Fin (2 ^ (r₁ + r₂))` via word concatenation. -/
def joinFin (r₁ r₂ : Nat) (p : Fin (2 ^ r₁) × Fin (2 ^ r₂)) : Fin (2 ^ (r₁ + r₂)) :=
  finOfWord (r₁ + r₂) (wordOfFin r₁ p.1 ++ wordOfFin r₂ p.2) (by simp)

/-- Splits a coin index in `Fin (2 ^ (r₁ + r₂))` into `(Fin (2 ^ r₁), Fin (2 ^ r₂))`. -/
def splitFin (r₁ r₂ : Nat) (i : Fin (2 ^ (r₁ + r₂))) : Fin (2 ^ r₁) × Fin (2 ^ r₂) :=
  let w := wordOfFin (r₁ + r₂) i
  (finOfWord r₁ (w.take r₁) (by simp [w]),
   finOfWord r₂ (w.drop r₁) (by simp [w]))

/-- Concatenation identity for `joinFin`. -/
theorem wordOfFin_joinFin (r₁ r₂ : Nat) (i₁ : Fin (2 ^ r₁)) (i₂ : Fin (2 ^ r₂)) :
    wordOfFin (r₁ + r₂) (joinFin r₁ r₂ (i₁, i₂)) = wordOfFin r₁ i₁ ++ wordOfFin r₂ i₂ :=
  wordOfFin_finOfWord _ _ _

/-- `splitFin r₁ r₂` is left-inverse to `joinFin r₁ r₂`. -/
theorem splitFin_joinFin (r₁ r₂ : Nat) (p : Fin (2 ^ r₁) × Fin (2 ^ r₂)) :
    splitFin r₁ r₂ (joinFin r₁ r₂ p) = p := by
  rcases p with ⟨i₁, i₂⟩
  ext
  · simp only [splitFin, wordOfFin_joinFin]
    have h1 : (wordOfFin r₁ i₁ ++ wordOfFin r₂ i₂).take r₁ = wordOfFin r₁ i₁ :=
      List.take_left' (wordOfFin_length r₁ i₁)
    have hfin : finOfWord r₁ ((wordOfFin r₁ i₁ ++ wordOfFin r₂ i₂).take r₁)
        (by simp [wordOfFin_length]) = i₁ := by
      simpa [h1] using finOfWord_wordOfFin r₁ i₁
    exact congrArg Fin.val hfin
  · simp only [splitFin, wordOfFin_joinFin]
    have h2 : (wordOfFin r₁ i₁ ++ wordOfFin r₂ i₂).drop r₁ = wordOfFin r₂ i₂ :=
      List.drop_left' (wordOfFin_length r₁ i₁)
    have hfin : finOfWord r₂ ((wordOfFin r₁ i₁ ++ wordOfFin r₂ i₂).drop r₁)
        (by simp [wordOfFin_length]) = i₂ := by
      simpa [h2] using finOfWord_wordOfFin r₂ i₂
    exact congrArg Fin.val hfin

/-- `joinFin r₁ r₂` is left-inverse to `splitFin r₁ r₂`. -/
theorem joinFin_splitFin (r₁ r₂ : Nat) (i : Fin (2 ^ (r₁ + r₂))) :
    joinFin r₁ r₂ (splitFin r₁ r₂ i) = i := by
  apply wordOfFin_injective
  simp only [joinFin, splitFin, wordOfFin_finOfWord, List.take_append_drop]

/-- Equivalence `Fin (2 ^ r₁) × Fin (2 ^ r₂) ≃ Fin (2 ^ (r₁ + r₂))`. -/
def joinEquiv (r₁ r₂ : Nat) : Fin (2 ^ r₁) × Fin (2 ^ r₂) ≃ Fin (2 ^ (r₁ + r₂)) where
  toFun := joinFin r₁ r₂
  invFun := splitFin r₁ r₂
  left_inv := splitFin_joinFin r₁ r₂
  right_inv := joinFin_splitFin r₁ r₂

/-- Coordinatewise XOR on `Fin (2 ^ r)` induced by `xorWords`. -/
def xorFin (r : Nat) (i s : Fin (2 ^ r)) : Fin (2 ^ r) :=
  finOfWord r (xorWords (wordOfFin r i) (wordOfFin r s)) (by simp)

/-- `xorFin r · s` is an involution. -/
theorem xorFin_self (r : Nat) (i s : Fin (2 ^ r)) :
    xorFin r (xorFin r i s) s = i := by
  apply wordOfFin_injective
  simp only [xorFin, wordOfFin_finOfWord]
  exact xorWords_self_cancel (by simp)

/-- Canonical bijection from `Fin (2 ^ m)` to Boolean vectors `Fin m → Bool`. -/
def vecOfFin (m : Nat) (i : Fin (2 ^ m)) : Fin m → Bool :=
  fun j => (wordOfFin m i).get ⟨j.val, by simp [j.isLt]⟩

/-- Inverse bijection from Boolean vectors `Fin m → Bool` to `Fin (2 ^ m)`. -/
def finOfVec (m : Nat) (v : Fin m → Bool) : Fin (2 ^ m) :=
  finOfWord m (List.ofFn v) (List.length_ofFn)

/-- `vecOfFin m` and `finOfVec m` are inverse equivalences. -/
def finVecEquiv (m : Nat) : Fin (2 ^ m) ≃ (Fin m → Bool) where
  toFun := vecOfFin m
  invFun := finOfVec m
  left_inv i := by
    apply wordOfFin_injective
    simp only [finOfVec, wordOfFin_finOfWord]
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp [vecOfFin]
  right_inv v := by
    funext j
    simp only [vecOfFin, finOfVec, List.get_eq_getElem]
    generalize_proofs h1 pf
    revert pf
    rw [wordOfFin_finOfWord]
    intro pf
    simp

/-- `wordOfFin m (finOfVec m v) = List.ofFn v`. -/
theorem wordOfFin_finOfVec (m : Nat) (v : Fin m → Bool) :
    wordOfFin m (finOfVec m v) = List.ofFn v :=
  wordOfFin_finOfWord m (List.ofFn v) List.length_ofFn

/-! ## Section 2: Concrete Complexity Classes Grounded on `CorePolyTimeFn` / Physical `InBM_P` -/

/-- Concrete deterministic polynomial time `P` via certified `CorePolyTimeFn`. -/
def PClass (L : Lang) : Prop :=
  CorePolyTimeFn (fun x => [L x])

/-- `PClass` coincides with physical `SecondOrderBoundedArith.InBM_P`. -/
theorem pClass_iff_inBM_P (L : Lang) :
    PClass L ↔ PNP.SecondOrderBoundedArith.InBM_P L :=
  (inBM_P_iff_corePolyTimeFn_singleton L).symm

/-- `PClass` coincides with physical `ClockedAlternationCore.InBM_P`. -/
theorem pClass_iff_clockedInBM_P (L : Lang) :
    PClass L ↔ PNP.ClockedAlternationCore.InBM_P L :=
  (pClass_iff_inBM_P L).trans (inBM_P_iff_clockedInBM_P L)

/-- `PClass` is closed under complement. -/
theorem pClass_compl {L : Lang} (hL : PClass L) : PClass (fun x => !L x) :=
  core_notBool hL

/-- `PClass` is closed under `CorePolyTimeFn` pullback. -/
theorem pClass_pullback {L : Lang} {f : Word → Word}
    (hL : PClass L) (hf : CorePolyTimeFn f) : PClass (fun x => L (f x)) :=
  core_comp hL hf

/-- Exact rational acceptance fraction of a two-argument Boolean predicate `R x rW` over `Fin (2 ^ r)`. -/
def acceptFrac (R : Word → Word → Bool) (x : Word) (r : Nat) : ℚ :=
  ((Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true)).card : ℚ) /
    (2 ^ r : ℚ)

/-- `acceptFrac` is always non-negative. -/
theorem acceptFrac_nonneg (R : Word → Word → Bool) (x : Word) (r : Nat) :
    0 ≤ acceptFrac R x r := by
  unfold acceptFrac
  positivity

/-- `acceptFrac` is always at most `1`. -/
theorem acceptFrac_le_one (R : Word → Word → Bool) (x : Word) (r : Nat) :
    acceptFrac R x r ≤ 1 := by
  unfold acceptFrac
  have hcard : (Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true)).card ≤
      2 ^ r := by
    calc
      (Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true)).card
          ≤ (Finset.univ : Finset (Fin (2 ^ r))).card := Finset.card_filter_le _ _
      _ = 2 ^ r := by simp
  have hpos : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast hcard

/-- Exact complement law `acceptFrac (!R) = 1 - acceptFrac R`. -/
theorem acceptFrac_not (R : Word → Word → Bool) (x : Word) (r : Nat) :
    acceptFrac (fun u w => !R u w) x r = 1 - acceptFrac R x r := by
  unfold acceptFrac
  have hpos : (2 ^ r : ℚ) ≠ 0 := by positivity
  have hsum : (Finset.univ.filter (fun i : Fin (2 ^ r) => (!R x (wordOfFin r i)) = true)).card +
      (Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true)).card = 2 ^ r := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 ^ r))))
      (p := fun i => R x (wordOfFin r i) = true)
    have heq : Finset.univ.filter (fun i : Fin (2 ^ r) => (!R x (wordOfFin r i)) = true) =
        Finset.univ.filter (fun i : Fin (2 ^ r) => ¬(R x (wordOfFin r i) = true)) := by
      ext i; cases R x (wordOfFin r i) <;> simp
    rw [heq, Nat.add_comm]
    simpa using h
  have hsumQ : ((Finset.univ.filter (fun i : Fin (2 ^ r) => (!R x (wordOfFin r i)) = true)).card : ℚ) +
      ((Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true)).card : ℚ) =
      (2 ^ r : ℚ) := by
    exact_mod_cast hsum
  field_simp [hpos]
  linarith

/-- Pointwise implication yields monotonicity of `acceptFrac`. -/
theorem acceptFrac_mono {R₁ R₂ : Word → Word → Bool} {x : Word} {r : Nat}
    (h : ∀ w : Word, w.length = r → R₁ x w = true → R₂ x w = true) :
    acceptFrac R₁ x r ≤ acceptFrac R₂ x r := by
  unfold acceptFrac
  have hpos : (0 : ℚ) ≤ (2 ^ r : ℚ) := by positivity
  apply div_le_div_of_nonneg_right _ hpos
  have hsub : Finset.univ.filter (fun i : Fin (2 ^ r) => R₁ x (wordOfFin r i) = true) ⊆
      Finset.univ.filter (fun i : Fin (2 ^ r) => R₂ x (wordOfFin r i) = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h (wordOfFin r i) (wordOfFin_length r i) hi
  exact_mod_cast Finset.card_le_card hsub

/-- Coin-independent predicate has `acceptFrac = 1` on true and `0` on false. -/
theorem acceptFrac_independent {R : Word → Word → Bool} {x : Word} {r : Nat} {b : Bool}
    (h : ∀ w : Word, w.length = r → R x w = b) :
    acceptFrac R x r = if b = true then 1 else 0 := by
  unfold acceptFrac
  cases b with
  | true =>
      have hf : Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true) =
          Finset.univ := by
        ext i; simp [h _ (wordOfFin_length r i)]
      rw [hf]
      simp
  | false =>
      have hf : Finset.univ.filter (fun i : Fin (2 ^ r) => R x (wordOfFin r i) = true) = ∅ := by
        ext i; simp [h _ (wordOfFin_length r i)]
      rw [hf]
      simp

/-- Finite union bound for `acceptFrac` over `Fin m`. -/
theorem acceptFrac_union_bound {m r : Nat} (P : Fin m → Word → Bool) (x : Word) :
    acceptFrac (fun _ w => decide (∃ j : Fin m, P j w = true)) x r ≤
      ∑ j : Fin m, acceptFrac (fun _ w => P j w) x r := by
  unfold acceptFrac
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : Finset.univ.filter
      (fun i : Fin (2 ^ r) => decide (∃ j : Fin m, P j (wordOfFin r i) = true) = true) ⊆
      Finset.univ.biUnion (fun j : Fin m =>
        Finset.univ.filter (fun i : Fin (2 ^ r) => P j (wordOfFin r i) = true)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
    rcases hi with ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hj]⟩
  have hcard := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  exact_mod_cast hcard

/-- Concrete `NP`: polynomial-length existential witness verified in `PClass`. -/
def InNP (L : Lang) : Prop :=
  ∃ (m : PolyExpr) (V : Lang), PClass V ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length = m.eval x.length ∧ V (pairWord x w) = true

/-- Concrete `co-NP`: complement lies in `InNP`. -/
def InCoNP (L : Lang) : Prop :=
  InNP (fun x => !L x)

/-- Concrete `BPP`: polynomial-time randomized decider with completeness `≥ 2/3` and soundness
`≤ 1/3`. -/
def InBPP (L : Lang) : Prop :=
  ∃ (r : PolyExpr) (V : Lang), PClass V ∧
    ∀ x : Word,
      (L x = true → (2 : ℚ) / 3 ≤ acceptFrac (fun u c => V (pairWord u c)) x (r.eval x.length)) ∧
      (L x = false → acceptFrac (fun u c => V (pairWord u c)) x (r.eval x.length) ≤ (1 : ℚ) / 3)

/-- Concrete `AM` (`AM[2]`): Arthur sends random coins `c ∈ {0, 1}^{r(|x|)}`, Merlin replies with
witness `w ∈ {0, 1}^{m(|x|)}`, Arthur verifies `V(x, c, w)` in `PClass`. -/
def InAM (L : Lang) : Prop :=
  ∃ (r m : PolyExpr) (V : Lang), PClass V ∧
    ∀ x : Word,
      let R : Word → Word → Bool := fun u c =>
        decide (∃ i : Fin (2 ^ m.eval u.length),
          V (pairWord (pairWord u c) (wordOfFin (m.eval u.length) i)) = true)
      (L x = true → (2 : ℚ) / 3 ≤ acceptFrac R x (r.eval x.length)) ∧
      (L x = false → acceptFrac R x (r.eval x.length) ≤ (1 : ℚ) / 3)

/-- Concrete `co-AM`: complement language `fun x => !L x` lies in `InAM`. -/
def InCoAM (L : Lang) : Prop :=
  InAM (fun x => !L x)

/- Concrete polynomial hierarchy levels `InSigmaK k` (`Σ_k^P`) and `InPiK k` (`Π_k^P`) defined by
mutual recursion on alternation depth `k`. -/
mutual
  /-- Level `k` existential polynomial hierarchy `Σ_k^P`. -/
  def InSigmaK : Nat → CompClass
    | 0, L => PClass L
    | k + 1, L =>
        ∃ (m : PolyExpr) (B : Lang), InPiK k B ∧
          ∀ x : Word, L x = true ↔ ∃ w : Word, w.length = m.eval x.length ∧ B (pairWord x w) = true

  /-- Level `k` universal polynomial hierarchy `Π_k^P`. -/
  def InPiK : Nat → CompClass
    | 0, L => PClass L
    | k + 1, L =>
        ∃ (m : PolyExpr) (B : Lang), InSigmaK k B ∧
          ∀ x : Word, L x = true ↔ ∀ w : Word, w.length = m.eval x.length → B (pairWord x w) = true
end

/-- Concrete `Σ_2^P`. -/
abbrev InSigma2 : CompClass := InSigmaK 2

/-- Concrete `Π_2^P`. -/
abbrev InPi2 : CompClass := InPiK 2

/-- Concrete Polynomial Hierarchy `PH = ⋃_k Σ_k^P`. -/
def InPH (L : Lang) : Prop :=
  ∃ k : Nat, InSigmaK k L

/-- Polynomial-time (`CorePolyTimeFn`) many-one reduction `L₁ ≤_p L₂`. -/
def PolyManyOneReduces (L₁ L₂ : Lang) : Prop :=
  ∃ f : Word → Word, CorePolyTimeFn f ∧ ∀ x : Word, L₁ x = L₂ (f x)

/-- Concrete `NP`-completeness under `CorePolyTimeFn` many-one reductions. -/
def IsNPComplete (L : Lang) : Prop :=
  InNP L ∧ ∀ L' : Lang, InNP L' → PolyManyOneReduces L' L

/-- Exact equivalence `InSigmaK 1 L ↔ InNP L`. -/
theorem inSigmaK_one_iff_inNP (L : Lang) : InSigmaK 1 L ↔ InNP L := by
  rfl

/-- Exact duality: `InPiK k L ↔ InSigmaK k (fun x => !L x)`. -/
theorem inPiK_iff_compl_inSigmaK : ∀ (k : Nat) (L : Lang),
    InPiK k L ↔ InSigmaK k (fun x => !L x)
  | 0, L =>
      ⟨fun h => pClass_compl h, fun h => (pClass_compl h).of_eq fun x => by
        dsimp only; cases L x <;> rfl⟩
  | k + 1, L => by
      constructor
      · rintro ⟨m, B, hB, hspec⟩
        have hBn : InPiK k (fun u => !B u) := by
          have ih := (inPiK_iff_compl_inSigmaK k (fun u => !B u)).mpr
          have hBeq : (fun u => !(!B u)) = B := funext fun u => by cases B u <;> rfl
          rw [hBeq] at ih
          exact ih hB
        refine ⟨m, fun u => !B u, hBn, fun x => ?_⟩
        constructor
        · intro hLx
          have hfalse : L x = false := by cases h : L x <;> simp_all
          by_contra hall
          push Not at hall
          have htrue : L x = true := (hspec x).mpr fun w hw => by
            have hnw := hall w hw
            cases hB' : B (pairWord x w) <;> simp_all
          rw [htrue] at hfalse; cases hfalse
        · rintro ⟨w, hw, hBw⟩
          dsimp only at hBw
          have hnot : ¬(L x = true) := fun htrue => by
            have hb := (hspec x).mp htrue w hw
            rw [hb] at hBw; cases hBw
          cases h : L x <;> simp_all
      · rintro ⟨m, B, hB, hspec⟩
        have hBs : InSigmaK k (fun u => !B u) := (inPiK_iff_compl_inSigmaK k B).mp hB
        refine ⟨m, fun u => !B u, hBs, fun x => ?_⟩
        constructor
        · intro hLx w hw
          have hnot : ¬((!L x) = true) := by simp [hLx]
          have hnw : B (pairWord x w) ≠ true := fun hbt => hnot ((hspec x).mpr ⟨w, hw, hbt⟩)
          dsimp only
          cases hBw : B (pairWord x w) <;> simp_all
        · intro hall
          by_contra hnot
          have hfalse : L x = false := by cases h : L x <;> simp_all
          have hbang : (!L x) = true := by simp [hfalse]
          rcases (hspec x).mp hbang with ⟨w, hw, hBw⟩
          have hnw := hall w hw
          dsimp only at hnw
          rw [hBw] at hnw; cases hnw

/-- Exact duality `InSigma2 L ↔ InPi2 (fun x => !L x)`. -/
theorem inSigma2_iff_compl_inPi2 (L : Lang) :
    InSigma2 L ↔ InPi2 (fun x => !L x) := by
  have h := inPiK_iff_compl_inSigmaK 2 (fun x => !L x)
  have heq : (fun x => !(!L x)) = L := funext fun x => by cases L x <;> rfl
  rw [heq] at h
  exact h.symm

/-- Every `PClass` language lies in `InNP`. -/
theorem pClass_subset_inNP {L : Lang} (hL : PClass L) : InNP L := by
  refine ⟨.const 0, fun u => L (fstWord u), pClass_pullback hL core_fst, fun x => ?_⟩
  constructor
  · intro hLx; exact ⟨[], rfl, by simpa [fstWord_pairWord] using hLx⟩
  · rintro ⟨w, _, h⟩; simpa [fstWord_pairWord] using h

/-- Every `PClass` language lies in `InBPP`. -/
theorem pClass_subset_inBPP {L : Lang} (hL : PClass L) : InBPP L := by
  refine ⟨.const 0, fun u => L (fstWord u), pClass_pullback hL core_fst, fun x => ?_⟩
  have hind : ∀ b, L x = b →
      acceptFrac (fun u c => L (fstWord (pairWord u c))) x 0 = if b = true then 1 else 0 := by
    intro b hb
    exact acceptFrac_independent fun w _ => by simp [fstWord_pairWord, hb]
  constructor
  · intro ht; dsimp only [PolyExpr.eval]; rw [hind true ht]; norm_num
  · intro hf; dsimp only [PolyExpr.eval]; rw [hind false hf]; norm_num

/-- Every `InBPP` language lies in `InAM`. -/
theorem inBPP_subset_inAM {L : Lang} (hL : InBPP L) : InAM L := by
  rcases hL with ⟨r, V, hV, hspec⟩
  refine ⟨r, .const 0, fun u => V (fstWord u), pClass_pullback hV core_fst, fun x => ?_⟩
  have hpred : (fun u c => decide (∃ i : Fin (2 ^ (PolyExpr.const 0).eval u.length),
      V (fstWord (pairWord (pairWord u c) (wordOfFin ((PolyExpr.const 0).eval u.length) i))) =
        true)) = (fun u c => V (pairWord u c)) := by
    funext u c
    simp only [PolyExpr.eval, Nat.pow_zero, fstWord_pairWord]
    cases h : V (pairWord u c) with
    | true => simp
    | false => simp
  dsimp only
  rw [hpred]
  exact hspec x

/-- Every `InNP` language lies in `InAM`. -/
theorem inNP_subset_inAM {L : Lang} (hL : InNP L) : InAM L := by
  rcases hL with ⟨m, V, hV, hspec⟩
  refine ⟨.const 0, m, fun u => V (pairWord (fstWord (fstWord u)) (sndWord u)),
    pClass_pullback hV (core_pair (core_fst_of core_fst) core_snd), fun x => ?_⟩
  let R : Word → Word → Bool := fun u c =>
    decide (∃ i : Fin (2 ^ m.eval u.length),
      V (pairWord (fstWord (fstWord (pairWord (pairWord u c) (wordOfFin (m.eval u.length) i))))
        (sndWord (pairWord (pairWord u c) (wordOfFin (m.eval u.length) i)))) = true)
  have hconst : ∀ w : Word, w.length = 0 → R x w = L x := by
    intro w _
    simp only [R, fstWord_pairWord, sndWord_pairWord]
    cases hLx : L x with
    | true =>
        simp only [decide_eq_true_eq]
        rcases (hspec x).mp hLx with ⟨wit, hwlen, hVw⟩
        exact ⟨finOfWord (m.eval x.length) wit hwlen, by rw [wordOfFin_finOfWord]; exact hVw⟩
    | false =>
        simp only [decide_eq_false_iff_not]
        rintro ⟨i, hi⟩
        have ht := (hspec x).mpr ⟨wordOfFin (m.eval x.length) i, wordOfFin_length _ i, hi⟩
        rw [ht] at hLx; cases hLx
  dsimp only [PolyExpr.eval]
  constructor
  · intro ht
    have ha : acceptFrac R x 0 = 1 := by
      simpa using acceptFrac_independent (R := R) (x := x) (r := 0) (b := true)
        (fun w hw => by rw [hconst w hw, ht])
    change (2 : ℚ) / 3 ≤ acceptFrac R x 0
    rw [ha]; norm_num
  · intro hf
    have ha : acceptFrac R x 0 = 0 := by
      simpa using acceptFrac_independent (R := R) (x := x) (r := 0) (b := false)
        (fun w hw => by rw [hconst w hw, hf])
    change acceptFrac R x 0 ≤ (1 : ℚ) / 3
    rw [ha]; norm_num

/-! ## Section 3: Finite-Coin Interactive Proofs (`InIP2`, `k`-Round `IP`) and `InPZK` -/

/-- A 1-round (2-message) private-coin interactive proof verifier (`IP[2]`).
The verifier uses `coinLen(|x|)` private coins `r`, sends message `vMsg x r`, receives prover
reply `b` of length `msgLen(|x|)`, and decides `vAccept x r b`. -/
structure IP2Verifier where
  -- Polynomial number of verifier random coins `q = coinLen(|x|)`.
  coinLen : PolyExpr
  -- Polynomial length of the prover's reply `m = msgLen(|x|)`.
  msgLen : PolyExpr
  -- Verifier's first-round message function `vMsg x rW`.
  vMsg : Word → Word → Word
  -- Polynomial-time certification of `vMsg`.
  vMsg_poly : CorePolyTimeFn (fun u => vMsg (fstWord u) (sndWord u))
  -- Verifier's acceptance predicate `vAccept x rW bW`.
  vAccept : Word → Word → Word → Bool
  -- Polynomial-time certification of `vAccept`.
  vAccept_poly : CorePolyTimeFn (fun u =>
    [vAccept (fstWord (fstWord u)) (sndWord (fstWord u)) (sndWord u)])

/-- Exact acceptance probability of a deterministic 1-round prover `P : Word → Word → Fin (2 ^ m)`
against an `IP2Verifier` `V` on input `x`. -/
def ip2AcceptProb (V : IP2Verifier) (x : Word)
    (P : Word → Fin (2 ^ V.msgLen.eval x.length)) : ℚ :=
  let q := V.coinLen.eval x.length
  let m := V.msgLen.eval x.length
  ((Finset.univ.filter (fun r : Fin (2 ^ q) =>
    V.vAccept x (wordOfFin q r) (wordOfFin m (P (V.vMsg x (wordOfFin q r)))) = true)).card : ℚ) /
    (2 ^ q : ℚ)

/-- Concrete `IP[2]`: 1-round (2-message) private-coin interactive proofs with completeness `≥ 2/3`
and soundness `≤ 1/3` against all deterministic provers (equivalently all randomized provers). -/
def InIP2 (L : Lang) : Prop :=
  ∃ V : IP2Verifier,
    ∀ x : Word,
      (L x = true → ∃ P : Word → Fin (2 ^ V.msgLen.eval x.length),
        (2 : ℚ) / 3 ≤ ip2AcceptProb V x P) ∧
      (L x = false → ∀ P : Word → Fin (2 ^ V.msgLen.eval x.length),
        ip2AcceptProb V x P ≤ (1 : ℚ) / 3)

/-- Encodes a list of words into a single `Word` via nested `pairWord`. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => true :: pairWord w (encodeWordList ws)

/-- Decodes a list of words encoded by `encodeWordList` (bounded by `k` steps). -/
def decodeWordList : Nat → Word → Option (List Word)
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => none
  | _ + 1, false :: _ => none
  | k + 1, true :: rest =>
      if isPairWord rest then
        match decodeWordList k (sndWord rest) with
        | some ws => some (fstWord rest :: ws)
        | none => none
      else none

/-- Exact round-trip decoding for `encodeWordList`. -/
theorem decodeWordList_encodeWordList : ∀ (ws : List Word),
    decodeWordList ws.length (encodeWordList ws) = some ws
  | [] => rfl
  | w :: ws => by
      simp [encodeWordList, decodeWordList, isPairWord_pairWord, fstWord_pairWord,
        sndWord_pairWord, decodeWordList_encodeWordList ws]

/-- `encodeWordList` is injective. -/
theorem encodeWordList_injective : Function.Injective encodeWordList := by
  intro ws₁ ws₂ h
  induction ws₁ generalizing ws₂ with
  | nil =>
      cases ws₂ with
      | nil => rfl
      | cons _ _ => simp [encodeWordList] at h
  | cons w₁ rest₁ ih =>
      cases ws₂ with
      | nil => simp [encodeWordList] at h
      | cons w₂ rest₂ =>
          simp only [encodeWordList, List.cons.injEq, true_and] at h
          have hp := pairWord_inj.mp h
          rw [hp.1, ih hp.2]

/-- Encodes a `k`-round transcript `(aVec, bVec)` into a single `Word`. -/
def encodeTranscript {k m : Nat} (aVec : Fin k → Word) (bVec : Fin k → Fin (2 ^ m)) : Word :=
  pairWord (encodeWordList (List.ofFn aVec))
    (encodeWordList (List.ofFn (fun i => wordOfFin m (bVec i))))

/-- `encodeTranscript` is injective. -/
theorem encodeTranscript_injective {k m : Nat} :
    Function.Injective (fun t : (Fin k → Word) × (Fin k → Fin (2 ^ m)) =>
      encodeTranscript t.1 t.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hp := pairWord_inj.mp h
  have ha := List.ofFn_injective (encodeWordList_injective hp.1)
  have hbList := List.ofFn_injective (encodeWordList_injective hp.2)
  have hb : b₁ = b₂ := funext fun i => wordOfFin_injective m (congrFun hbList i)
  exact Prod.ext ha hb

/-- Encodes a `k`-round verifier view `(r, aVec, bVec)` into `Word`. -/
def encodeView {k q m : Nat} (r : Fin (2 ^ q)) (aVec : Fin k → Word)
    (bVec : Fin k → Fin (2 ^ m)) : Word :=
  true :: pairWord (wordOfFin q r) (encodeTranscript aVec bVec)

/-- Decodes a `k`-round verifier view from a raw `Word` (`[]` means abort `none`). -/
def decodeView (k q m : Nat) (w : Word) :
    Option (Fin (2 ^ q) × (Fin k → Word) × (Fin k → Fin (2 ^ m))) :=
  match w with
  | true :: rest =>
      if isPairWord rest then
        let rW := fstWord rest
        let tW := sndWord rest
        if hr : rW.length = q then
          if isPairWord tW then
            match decodeWordList k (fstWord tW), decodeWordList k (sndWord tW) with
            | some aL, some bL =>
                if ha : aL.length = k then
                  if hb : bL.length = k then
                    if hbl : ∀ i : Fin k, (bL.get ⟨i.val, by omega⟩).length = m then
                      some (finOfWord q rW hr,
                        fun i => aL.get ⟨i.val, by omega⟩,
                        fun i => finOfWord m (bL.get ⟨i.val, by omega⟩) (hbl i))
                    else none
                  else none
                else none
            | _, _ => none
          else none
        else none
      else none
  | _ => none

/-- Exact round-trip decoding for `encodeView`. -/
theorem decodeView_encodeView {k q m : Nat} (r : Fin (2 ^ q))
    (aVec : Fin k → Word) (bVec : Fin k → Fin (2 ^ m)) :
    decodeView k q m (encodeView r aVec bVec) = some (r, aVec, bVec) := by
  have haLen : (List.ofFn aVec).length = k := List.length_ofFn
  have hbLen : (List.ofFn (fun i => wordOfFin m (bVec i))).length = k := List.length_ofFn
  have haDec : decodeWordList k (encodeWordList (List.ofFn aVec)) = some (List.ofFn aVec) := by
    simpa [haLen] using decodeWordList_encodeWordList (List.ofFn aVec)
  have hbDec : decodeWordList k (encodeWordList (List.ofFn (fun i => wordOfFin m (bVec i)))) =
      some (List.ofFn (fun i => wordOfFin m (bVec i))) := by
    simpa [hbLen] using decodeWordList_encodeWordList (List.ofFn (fun i => wordOfFin m (bVec i)))
  simp only [encodeView, encodeTranscript, decodeView, isPairWord_pairWord, ↓reduceIte,
    fstWord_pairWord, sndWord_pairWord, wordOfFin_length, haDec, hbDec, haLen, hbLen,
    ↓reduceDIte, List.get_eq_getElem, List.getElem_ofFn, finOfWord_wordOfFin]
  simp

/-- A concrete finite-coin `k`-round interactive proof verifier.
In round `i < k`, given input `x`, verifier coins `r` of length `coinLen(|x|)`, and the encoded
list of prior prover replies `[b_0, ..., b_{i-1}]`, the verifier deterministically sends
`vMsg x rW (encodeWordList prevB)`. After `k` rounds, it accepts iff
`vAccept x rW (encodeWordList allB) = true`. -/
structure RoundVerifier (k : Nat) where
  -- Polynomial number of verifier random coins `q = coinLen(|x|)`.
  coinLen : PolyExpr
  -- Polynomial length of each prover message `m = msgLen(|x|)`.
  msgLen : PolyExpr
  -- Verifier message function `vMsg x rW prevBEnc`.
  vMsg : Word → Word → Word → Word
  -- Polynomial-time certification of `vMsg`.
  vMsg_poly : CorePolyTimeFn (fun u =>
    vMsg (fstWord (fstWord u)) (sndWord (fstWord u)) (sndWord u))
  -- Verifier acceptance predicate `vAccept x rW allBEnc`.
  vAccept : Word → Word → Word → Bool
  -- Polynomial-time certification of `vAccept`.
  vAccept_poly : CorePolyTimeFn (fun u =>
    [vAccept (fstWord (fstWord u)) (sndWord (fstWord u)) (sndWord u)])

/-- Prefix of prover message words before round `i : Fin k`. -/
def proverPrefixWords {k m : Nat} (bVec : Fin k → Fin (2 ^ m)) (i : Fin k) : List Word :=
  List.ofFn (fun j : Fin i.val => wordOfFin m (bVec ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))

/-- Full list of all `k` prover message words. -/
def allProverWords {k m : Nat} (bVec : Fin k → Fin (2 ^ m)) : List Word :=
  List.ofFn (fun j : Fin k => wordOfFin m (bVec j))

/-- Deterministic verifier messages produced by `V` on input `x`, coins `r`, and prover replies
`bVec`. -/
def realTranscript {k : Nat} (V : RoundVerifier k) (x : Word)
    (r : Fin (2 ^ V.coinLen.eval x.length))
    (bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)) : Fin k → Word :=
  fun i => V.vMsg x (wordOfFin (V.coinLen.eval x.length) r) (encodeWordList (proverPrefixWords bVec i))

/-- Verifier `V` with coins `r` is consistent with transcript `(aVec, bVec)`. -/
def verifierConsistent {k : Nat} (V : RoundVerifier k) (x : Word)
    (r : Fin (2 ^ V.coinLen.eval x.length))
    (aVec : Fin k → Word) (bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)) : Prop :=
  realTranscript V x r bVec = aVec

/-- Decidability of `verifierConsistent`. -/
instance {k : Nat} (V : RoundVerifier k) (x : Word)
    (r : Fin (2 ^ V.coinLen.eval x.length))
    (aVec : Fin k → Word) (bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)) :
    Decidable (verifierConsistent V x r aVec bVec) :=
  inferInstanceAs (Decidable (realTranscript V x r bVec = aVec))

/-- Verifier `V` with coins `r` accepts prover replies `bVec`. -/
def verifierAccepts {k : Nat} (V : RoundVerifier k) (x : Word)
    (r : Fin (2 ^ V.coinLen.eval x.length))
    (bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)) : Bool :=
  V.vAccept x (wordOfFin (V.coinLen.eval x.length) r) (encodeWordList (allProverWords bVec))

/-- Prefix list of `(a_j, b_j)` pairs prior to round `i : Fin k`. -/
def transcriptPrefix {k m : Nat} (aVec : Fin k → Word) (bVec : Fin k → Fin (2 ^ m))
    (i : Fin k) : List (Word × Word) :=
  List.ofFn (fun j : Fin i.val =>
    (aVec ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩,
     wordOfFin m (bVec ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)))

/-- A (possibly randomized) `k`-round prover strategy against `V`, specified by exact rational
conditional transition probabilities at each round `i : Fin k` given the conversation prefix
`[(a_0, b_0), ..., (a_{i-1}, b_{i-1})]` and the verifier's current message `a_i`. -/
structure RoundProver {k : Nat} (V : RoundVerifier k) where
  -- Conditional probability `prob x i hist a_i b_i : ℚ` of sending `b_i`.
  prob : (x : Word) → (i : Fin k) → List (Word × Word) → Word →
    Fin (2 ^ V.msgLen.eval x.length) → ℚ
  -- Transition probabilities are non-negative.
  prob_nonneg : ∀ x i hist a b, 0 ≤ prob x i hist a b
  -- Transition probabilities sum to `1` over all candidate replies `b`.
  prob_sum_one : ∀ x i hist a, ∑ b : Fin (2 ^ V.msgLen.eval x.length), prob x i hist a b = 1

/-- Product of prover transition probabilities along a `k`-round transcript `(aVec, bVec)`. -/
def proverPathProb {k : Nat} {V : RoundVerifier k} (P : RoundProver V) (x : Word)
    (aVec : Fin k → Word) (bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)) : ℚ :=
  ∏ i : Fin k, P.prob x i (transcriptPrefix aVec bVec i) (aVec i) (bVec i)

/-- `proverPathProb` is always non-negative. -/
theorem proverPathProb_nonneg {k : Nat} {V : RoundVerifier k} (P : RoundProver V) (x : Word)
    (aVec : Fin k → Word) (bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)) :
    0 ≤ proverPathProb P x aVec bVec :=
  Finset.prod_nonneg fun i _ => P.prob_nonneg x i _ _ _

/-- Exact rational joint probability of view `(r, aVec, bVec)` in the real interaction `(P, V)(x)`. -/
def realProb {k : Nat} {V : RoundVerifier k} (P : RoundProver V) (x : Word)
    (r : Fin (2 ^ V.coinLen.eval x.length))
    (aVec : Fin k → Word) (bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)) : ℚ :=
  if verifierConsistent V x r aVec bVec then
    proverPathProb P x aVec bVec / (2 ^ V.coinLen.eval x.length : ℚ)
  else 0

/-- `realProb` is always non-negative. -/
theorem realProb_nonneg {k : Nat} {V : RoundVerifier k} (P : RoundProver V) (x : Word)
    (r : Fin (2 ^ V.coinLen.eval x.length))
    (aVec : Fin k → Word) (bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)) :
    0 ≤ realProb P x r aVec bVec := by
  unfold realProb
  split_ifs
  · exact div_nonneg (proverPathProb_nonneg P x aVec bVec) (by positivity)
  · exact le_rfl

/-- Helper equivalence peeling off coordinate `0` of `Fin (d + 1) → α`. -/
private def piSuccEquiv {d : Nat} {α : Type*} : (α × (Fin d → α)) ≃ (Fin (d + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun j => f j.succ)
  left_inv := fun ⟨a, f⟩ => by ext <;> simp
  right_inv f := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp

/-- Helper: for any fixed verifier coin `r`, the prover path probabilities along
`realTranscript V x r bVec` sum to `1` over all `bVec : Fin k → Fin (2 ^ m)`. -/
theorem sum_proverPathProb_realTranscript {k : Nat} {V : RoundVerifier k}
    (P : RoundProver V) (x : Word) (r : Fin (2 ^ V.coinLen.eval x.length)) :
    ∑ bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length),
      proverPathProb P x (realTranscript V x r bVec) bVec = 1 := by
  let m := V.msgLen.eval x.length
  suffices h : ∀ (d : Nat) (hd : d ≤ k) (pref : Fin (k - d) → Fin (2 ^ m)),
      (∑ suf : Fin d → Fin (2 ^ m),
        let bVec : Fin k → Fin (2 ^ m) := fun i =>
          if hi : i.val < k - d then pref ⟨i.val, hi⟩
          else suf ⟨i.val - (k - d), by have hi' := i.isLt; omega⟩
        ∏ j : Fin d,
          let idx : Fin k := ⟨(k - d) + j.val, by have hj := j.isLt; omega⟩
          P.prob x idx (transcriptPrefix (realTranscript V x r bVec) bVec idx)
            (realTranscript V x r bVec idx) (bVec idx)) = 1 by
    have hk := h k le_rfl (fun i => Fin.elim0 ⟨i.val, by have hi := i.isLt; omega⟩)
    refine Eq.trans ?_ hk
    refine Finset.sum_congr rfl fun bVec _ => ?_
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Nat.sub_self, Nat.zero_add, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
  intro d
  induction d with
  | zero =>
      intro _ _
      simp
  | succ d ih =>
      intro hd pref
      let eqv : (Fin (2 ^ m) × (Fin d → Fin (2 ^ m))) ≃ (Fin (d + 1) → Fin (2 ^ m)) := piSuccEquiv
      rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      let idx0 : Fin k := ⟨k - (d + 1), by omega⟩
      let bOf (b0 : Fin (2 ^ m)) (rest : Fin d → Fin (2 ^ m)) : Fin k → Fin (2 ^ m) :=
        fun i =>
          if hi : i.val < k - (d + 1) then pref ⟨i.val, hi⟩
          else eqv (b0, rest) ⟨i.val - (k - (d + 1)), by omega⟩
      let pref' (b0 : Fin (2 ^ m)) : Fin (k - d) → Fin (2 ^ m) :=
        fun i => if hi : i.val < k - (d + 1) then pref ⟨i.val, hi⟩ else b0
      have hbOf_eq : ∀ b0 rest i,
          bOf b0 rest i =
            if hi : i.val < k - d then pref' b0 ⟨i.val, hi⟩
            else rest ⟨i.val - (k - d), by omega⟩ := by
        intro b0 rest i
        by_cases h1 : i.val < k - (d + 1)
        · have h2 : i.val < k - d := by omega
          simp [bOf, pref', h1, h2]
        · by_cases h2 : i.val < k - d
          · have heq : i.val - (k - (d + 1)) = 0 := by omega
            have h0 : (⟨i.val - (k - (d + 1)), by omega⟩ : Fin (d + 1)) = 0 := Fin.ext heq
            simp only [bOf, pref', h1, h2, ↓reduceDIte, h0, eqv, piSuccEquiv, Equiv.coe_fn_mk,
              Fin.cons_zero]
          · have hne : (⟨i.val - (k - (d + 1)), by omega⟩ : Fin (d + 1)) =
                Fin.succ ⟨i.val - (k - d), by omega⟩ := Fin.ext (by simp; omega)
            simp only [bOf, h1, h2, ↓reduceDIte, hne, eqv, piSuccEquiv, Equiv.coe_fn_mk,
              Fin.cons_succ]
      let refB : Fin k → Fin (2 ^ m) := fun i =>
        if hi : i.val < k - (d + 1) then pref ⟨i.val, hi⟩ else ⟨0, by positivity⟩
      have hpref_agree : ∀ b0 rest (j : Fin k), j.val < k - (d + 1) →
          bOf b0 rest j = refB j := by
        intro b0 rest j hj
        simp [bOf, refB, hj]
      have hrt_agree : ∀ b0 rest (j : Fin k), j.val ≤ k - (d + 1) →
          realTranscript V x r (bOf b0 rest) j = realTranscript V x r refB j := by
        intro b0 rest j hj
        simp only [realTranscript, proverPrefixWords]
        congr 2
        exact congrArg List.ofFn (funext fun u =>
          congrArg (wordOfFin m) (hpref_agree b0 rest _ (Nat.lt_of_lt_of_le u.isLt hj)))
      have htp_agree : ∀ b0 rest,
          transcriptPrefix (realTranscript V x r (bOf b0 rest)) (bOf b0 rest) idx0 =
          transcriptPrefix (realTranscript V x r refB) refB idx0 := by
        intro b0 rest
        simp only [transcriptPrefix]
        exact congrArg List.ofFn (funext fun u => by
          have hlt : u.val < k - (d + 1) := u.isLt
          exact Prod.ext (hrt_agree b0 rest _ (Nat.le_of_lt hlt))
            (congrArg (wordOfFin m) (hpref_agree b0 rest _ hlt)))
      have hterm : ∀ b0 rest,
          (∏ j : Fin (d + 1),
            let idx : Fin k := ⟨(k - (d + 1)) + j.val, by omega⟩
            P.prob x idx (transcriptPrefix (realTranscript V x r (bOf b0 rest)) (bOf b0 rest) idx)
              (realTranscript V x r (bOf b0 rest) idx) (bOf b0 rest idx)) =
          P.prob x idx0 (transcriptPrefix (realTranscript V x r refB) refB idx0)
            (realTranscript V x r refB idx0) b0 *
          (∏ j : Fin d,
            let idx : Fin k := ⟨(k - d) + j.val, by omega⟩
            let bVec' := fun i : Fin k =>
              if hi : i.val < k - d then pref' b0 ⟨i.val, hi⟩
              else rest ⟨i.val - (k - d), by omega⟩
            P.prob x idx (transcriptPrefix (realTranscript V x r bVec') bVec' idx)
              (realTranscript V x r bVec' idx) (bVec' idx)) := by
        intro b0 rest
        rw [Fin.prod_univ_succ]
        congr 1
        · have hidx0' : (⟨(k - (d + 1)) + (0 : Fin (d + 1)).val, by omega⟩ : Fin k) = idx0 :=
            Fin.ext (by simp [idx0])
          have hb0 : bOf b0 rest idx0 = b0 := by
            rw [hbOf_eq]
            have h1 : ¬(idx0.val < k - (d + 1)) := by simp [idx0]
            have h2 : idx0.val < k - d := by simp [idx0]; omega
            simp [pref', h1, h2]
          simp only [hidx0', htp_agree, hrt_agree b0 rest idx0 (by simp [idx0]), hb0]
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hbEq : bOf b0 rest = fun i : Fin k =>
              if hi : i.val < k - d then pref' b0 ⟨i.val, hi⟩
              else rest ⟨i.val - (k - d), by omega⟩ := funext (hbOf_eq b0 rest)
          have hidxS : (⟨(k - (d + 1)) + j.succ.val, by omega⟩ : Fin k) =
              ⟨(k - d) + j.val, by omega⟩ := Fin.ext (by simp; omega)
          simp only [hbEq, hidxS]
      simp_rw [show ∀ b0 rest,
          (∏ j : Fin (d + 1),
            let bVec : Fin k → Fin (2 ^ m) := fun i =>
              if hi : i.val < k - (d + 1) then pref ⟨i.val, hi⟩
              else eqv (b0, rest) ⟨i.val - (k - (d + 1)), by omega⟩
            let idx : Fin k := ⟨(k - (d + 1)) + j.val, by omega⟩
            P.prob x idx (transcriptPrefix (realTranscript V x r bVec) bVec idx)
              (realTranscript V x r bVec idx) (bVec idx)) =
          P.prob x idx0 (transcriptPrefix (realTranscript V x r refB) refB idx0)
            (realTranscript V x r refB idx0) b0 *
          (∏ j : Fin d,
            let bVec' : Fin k → Fin (2 ^ m) := fun i =>
              if hi : i.val < k - d then pref' b0 ⟨i.val, hi⟩
              else rest ⟨i.val - (k - d), by omega⟩
            let idx : Fin k := ⟨(k - d) + j.val, by omega⟩
            P.prob x idx (transcriptPrefix (realTranscript V x r bVec') bVec' idx)
              (realTranscript V x r bVec' idx) (bVec' idx)) from hterm]
      calc
        ∑ b0 : Fin (2 ^ m), ∑ rest : Fin d → Fin (2 ^ m),
            P.prob x idx0 (transcriptPrefix (realTranscript V x r refB) refB idx0)
              (realTranscript V x r refB idx0) b0 *
            (∏ j : Fin d,
              let bVec' : Fin k → Fin (2 ^ m) := fun i =>
                if hi : i.val < k - d then pref' b0 ⟨i.val, hi⟩
                else rest ⟨i.val - (k - d), by omega⟩
              let idx : Fin k := ⟨(k - d) + j.val, by omega⟩
              P.prob x idx (transcriptPrefix (realTranscript V x r bVec') bVec' idx)
                (realTranscript V x r bVec' idx) (bVec' idx))
            = ∑ b0 : Fin (2 ^ m),
                P.prob x idx0 (transcriptPrefix (realTranscript V x r refB) refB idx0)
                  (realTranscript V x r refB idx0) b0 * 1 := by
              refine Finset.sum_congr rfl fun b0 _ => ?_
              rw [← Finset.mul_sum, ih (by omega) (pref' b0)]
        _ = 1 := by
              simp only [mul_one]
              exact P.prob_sum_one x idx0 _ _

/-- Exact rational acceptance probability of `(P, V)` on input `x`. -/
def acceptProb {k : Nat} {V : RoundVerifier k} (P : RoundProver V) (x : Word) : ℚ :=
  let q := V.coinLen.eval x.length
  let m := V.msgLen.eval x.length
  ∑ r : Fin (2 ^ q), ∑ bVec : Fin k → Fin (2 ^ m),
    if verifierAccepts V x r bVec = true then
      realProb P x r (realTranscript V x r bVec) bVec
    else 0

/-- Total probability mass of `(P, V)(x)` over all `(r, bVec)` is exactly `1`. -/
theorem sum_realProb_eq_one {k : Nat} {V : RoundVerifier k}
    (P : RoundProver V) (x : Word) :
    ∑ r : Fin (2 ^ V.coinLen.eval x.length),
      ∑ bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length),
        realProb P x r (realTranscript V x r bVec) bVec = 1 := by
  calc
    ∑ r : Fin (2 ^ V.coinLen.eval x.length),
      ∑ bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length),
        realProb P x r (realTranscript V x r bVec) bVec
        = ∑ r : Fin (2 ^ V.coinLen.eval x.length),
            (∑ bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length),
              proverPathProb P x (realTranscript V x r bVec) bVec) /
              (2 ^ V.coinLen.eval x.length : ℚ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun bVec _ => ?_
          simp [realProb, verifierConsistent]
    _ = ∑ _r : Fin (2 ^ V.coinLen.eval x.length),
          (1 : ℚ) / (2 ^ V.coinLen.eval x.length : ℚ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sum_proverPathProb_realTranscript]
    _ = 1 := by
          simp [Finset.sum_const]

/-- `acceptProb P x` is non-negative. -/
theorem acceptProb_nonneg {k : Nat} {V : RoundVerifier k} (P : RoundProver V) (x : Word) :
    0 ≤ acceptProb P x := by
  unfold acceptProb
  refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun bVec _ => ?_
  split_ifs
  · exact realProb_nonneg P x r _ bVec
  · exact le_rfl

/-- `acceptProb P x` is at most `1`. -/
theorem acceptProb_le_one {k : Nat} {V : RoundVerifier k} (P : RoundProver V) (x : Word) :
    acceptProb P x ≤ 1 := by
  rw [← sum_realProb_eq_one P x]
  unfold acceptProb
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun bVec _ => ?_
  split_ifs
  · exact le_rfl
  · exact realProb_nonneg P x r _ bVec

/-- A polynomial-time Perfect Zero-Knowledge simulator for a `k`-round verifier `V`.
On input `x` and simulator coin tape `ρ ∈ {0, 1}^{simCoinLen(|x|)}`, `simRaw x rhoW` outputs
an encoded view `Option (r, aVec, bVec)` decoded by `decodeView`. -/
structure PZKSimulator {k : Nat} (V : RoundVerifier k) where
  -- Polynomial number of simulator random coins `s = simCoinLen(|x|)`.
  simCoinLen : PolyExpr
  -- Raw simulator output function `simRaw x rhoW`.
  simRaw : Word → Word → Word
  -- Polynomial-time certification of `simRaw`.
  simRaw_poly : CorePolyTimeFn (fun u => simRaw (fstWord u) (sndWord u))

/-- Decoded view output of simulator `S` on input `x` and coin index `ρ`. -/
def simOutput {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (ρ : Fin (2 ^ S.simCoinLen.eval x.length)) :
    Option (Fin (2 ^ V.coinLen.eval x.length) × (Fin k → Word) ×
      (Fin k → Fin (2 ^ V.msgLen.eval x.length))) :=
  decodeView k (V.coinLen.eval x.length) (V.msgLen.eval x.length)
    (S.simRaw x (wordOfFin (S.simCoinLen.eval x.length) ρ))

/-- Set of simulator coins on which `S(x, ρ)` does not abort (`≠ none`). -/
def nonAbortSet {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word) :
    Finset (Fin (2 ^ S.simCoinLen.eval x.length)) :=
  Finset.univ.filter (fun ρ => (simOutput S x ρ).isSome)

/-- Fraction of simulator coins on which `S(x, ρ)` does not abort. -/
def nonAbortFrac {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word) : ℚ :=
  ((nonAbortSet S x).card : ℚ) / (2 ^ S.simCoinLen.eval x.length : ℚ)

/-- Exact conditional rational probability that `S(x, ρ)` outputs `(r, aVec, bVec)` given
non-abort. -/
def simCondProb {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) (x : Word)
    (r : Fin (2 ^ V.coinLen.eval x.length))
    (aVec : Fin k → Word) (bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)) : ℚ :=
  ((Finset.univ.filter (fun ρ : Fin (2 ^ S.simCoinLen.eval x.length) =>
      simOutput S x ρ = some (r, aVec, bVec))).card : ℚ) /
    ((nonAbortSet S x).card : ℚ)

/-- Parameterized `k`-round Perfect Zero-Knowledge (`InPZK_k_params k c s L`) with completeness
`≥ c`, soundness `≤ s`, simulator abort probability `≤ 1/2`, and exact rational conditional view
distribution matching on every `x ∈ L`. -/
def InPZK_k_params (k : Nat) (c s : ℚ) (L : Lang) : Prop :=
  ∃ (V : RoundVerifier k) (P : RoundProver V) (S : PZKSimulator V),
    ∀ x : Word,
      (L x = true →
        c ≤ acceptProb P x ∧
        (1 : ℚ) / 2 ≤ nonAbortFrac S x ∧
        ∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P x r aVec bVec) ∧
      (L x = false → ∀ P' : RoundProver V, acceptProb P' x ≤ s)

/-- Standard `k`-round Perfect Zero-Knowledge (`completeness ≥ 2/3`, `soundness ≤ 1/3`). -/
def InPZK_k (k : Nat) (L : Lang) : Prop :=
  InPZK_k_params k ((2 : ℚ) / 3) ((1 : ℚ) / 3) L

/-- Constant-round Perfect Zero-Knowledge `InPZK`: `∃ k ≥ 1, InPZK_k k L`. -/
def InPZK (L : Lang) : Prop :=
  ∃ k : Nat, 1 ≤ k ∧ InPZK_k k L

/-! ## Section 4: Carter–Wegman 2-Universal / Pairwise-Independent Affine Hashing over `GF(2)` -/

/-- A Carter–Wegman affine hash key `(A, b)` mapping `Fin m → Bool` to `Fin ℓ → Bool` over `GF(2)`. -/
abbrev AffineHashKey (m ℓ : Nat) := (Fin ℓ → Fin m → Bool) × (Fin ℓ → Bool)

/-- Evaluates the `GF(2)` dot product of two Boolean vectors of length `m`. -/
def dotGF2 {m : Nat} (a x : Fin m → Bool) : Bool :=
  (List.finRange m).foldr (fun j acc => xor (a j && x j) acc) false

/-- Evaluates the affine hash function `h_{A, b}(x) = A x ⊕ b` over `GF(2)`. -/
def evalAffineHash {m ℓ : Nat} (key : AffineHashKey m ℓ) (x : Fin m → Bool) : Fin ℓ → Bool :=
  fun i => xor (dotGF2 (key.1 i) x) (key.2 i)

private theorem foldr_xor_congr {α : Type*} (f g : α → Bool) :
    ∀ (L : List α) (init : Bool), (∀ k ∈ L, f k = g k) →
      L.foldr (fun k acc => xor (f k) acc) init = L.foldr (fun k acc => xor (g k) acc) init
  | [], _, _ => rfl
  | a :: rest, init, h => by
      simp only [List.foldr_cons]
      rw [h a (List.mem_cons_self ..),
        foldr_xor_congr f g rest init (fun k hk => h k (List.mem_cons_of_mem a hk))]

/-- Updating a single coordinate `j₀` of `a` flips `dotGF2 a x` iff `x j₀ = true`. -/
private theorem dotGF2_update {m : Nat} (a x : Fin m → Bool) (j₀ : Fin m) (v : Bool) :
    dotGF2 (Function.update a j₀ v) x =
      xor (dotGF2 a x) (xor (a j₀ && x j₀) (v && x j₀)) := by
  unfold dotGF2
  have hnodup : (List.finRange m).Nodup := List.nodup_finRange m
  have hmem : j₀ ∈ List.finRange m := List.mem_finRange j₀
  generalize List.finRange m = L at hnodup hmem
  induction L with
  | nil => cases hmem
  | cons j rest ih =>
      simp only [List.nodup_cons, List.mem_cons] at hnodup hmem
      simp only [List.foldr_cons]
      rcases hmem with rfl | hrest
      · have hrest_eq : rest.foldr (fun k acc => xor (Function.update a j₀ v k && x k) acc) false =
            rest.foldr (fun k acc => xor (a k && x k) acc) false :=
          foldr_xor_congr _ _ rest false fun k hk => by
            have hne : k ≠ j₀ := fun h => hnodup.1 (h ▸ hk)
            simp [Function.update, hne]
        rw [hrest_eq, Function.update_self]
        cases (a j₀ && x j₀) <;> cases (v && x j₀) <;>
          cases (rest.foldr (fun k acc => xor (a k && x k) acc) false) <;> rfl
      · have hne : j ≠ j₀ := fun h => hnodup.1 (h ▸ hrest)
        rw [Function.update_of_ne hne, ih hnodup.2 hrest]
        cases (a j && x j) <;>
          cases (rest.foldr (fun k acc => xor (a k && x k) acc) false) <;>
          cases (xor (a j₀ && x j₀) (v && x j₀)) <;> rfl

/-- `dotGF2` is linear in its second argument (`dotGF2 a (x ⊕ y) = dotGF2 a x ⊕ dotGF2 a y`). -/
private theorem dotGF2_xor_right {m : Nat} (a x y : Fin m → Bool) :
    dotGF2 a (fun j => xor (x j) (y j)) = xor (dotGF2 a x) (dotGF2 a y) := by
  unfold dotGF2
  generalize List.finRange m = L
  induction L with
  | nil => rfl
  | cons j rest ih =>
      simp only [List.foldr_cons, ih]
      cases a j <;> cases x j <;> cases y j <;>
        cases (rest.foldr (fun k acc => xor (a k && x k) acc) false) <;>
        cases (rest.foldr (fun k acc => xor (a k && y k) acc) false) <;> rfl

/-- Exact cardinality of `AffineHashKey m ℓ`: `2 ^ (ℓ * m + ℓ)`. -/
theorem card_affineHashKey (m ℓ : Nat) :
    Fintype.card (AffineHashKey m ℓ) = 2 ^ (ℓ * m + ℓ) := by
  simp only [AffineHashKey, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm]

/-- Exact uniformity of the Carter–Wegman affine hash family: for every `x` and `y`,
the number of keys `(A, b)` with `h_{A, b}(x) = y` is `2 ^ (ℓ * m)`. -/
theorem affineHash_uniform_card {m ℓ : Nat} (x : Fin m → Bool) (y : Fin ℓ → Bool) :
    (Finset.univ.filter (fun key : AffineHashKey m ℓ => evalAffineHash key x = y)).card =
      2 ^ (ℓ * m) := by
  let f : (Fin ℓ → Fin m → Bool) → AffineHashKey m ℓ :=
    fun A => (A, fun i => xor (y i) (dotGF2 (A i) x))
  have hf_inj : Function.Injective f := fun A₁ A₂ h => congrArg Prod.fst h
  have himg : Finset.univ.filter (fun key : AffineHashKey m ℓ => evalAffineHash key x = y) =
      Finset.univ.image f := by
    ext ⟨A, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · intro h
      refine ⟨A, Prod.ext rfl ?_⟩
      funext i
      have hi := congrFun h i
      simp only [evalAffineHash] at hi
      dsimp only
      rw [← hi]
      cases dotGF2 (A i) x <;> cases b i <;> rfl
    · rintro ⟨A', h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      funext i
      simp only [evalAffineHash]
      cases dotGF2 (A' i) x <;> cases y i <;> rfl
  rw [himg, Finset.card_image_of_injective _ hf_inj]
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Fintype.card_fin]
  rw [← Nat.pow_mul, Nat.mul_comm]

/-- Exact rational uniformity probability: `Pr_{key}[h(x) = y] = 1 / 2^ℓ`. -/
theorem affineHash_uniform {m ℓ : Nat} (x : Fin m → Bool) (y : Fin ℓ → Bool) :
    ((Finset.univ.filter (fun key : AffineHashKey m ℓ => evalAffineHash key x = y)).card : ℚ) /
      (Fintype.card (AffineHashKey m ℓ) : ℚ) = (1 : ℚ) / (2 ^ ℓ : ℚ) := by
  rw [affineHash_uniform_card, card_affineHashKey]
  have h1 : (2 ^ (ℓ * m) : ℚ) ≠ 0 := by positivity
  have h2 : (2 ^ ℓ : ℚ) ≠ 0 := by positivity
  push_cast
  rw [pow_add]
  field_simp [h1, h2]

/-- Exact pairwise independence cardinality: for any `x₁ ≠ x₂` and any `y₁, y₂`,
the number of keys `(A, b)` with `h(x₁) = y₁` and `h(x₂) = y₂` is `2 ^ (ℓ * (m - 1))`
(and `2 ^ (ℓ * (m - 1)) * 2 ^ (2 * ℓ) = 2 ^ (ℓ * m + ℓ)`). -/
theorem affineHash_pairwise_independent_card {m ℓ : Nat} {x₁ x₂ : Fin m → Bool}
    (hne : x₁ ≠ x₂) (y₁ y₂ : Fin ℓ → Bool) :
    (Finset.univ.filter (fun key : AffineHashKey m ℓ =>
        evalAffineHash key x₁ = y₁ ∧ evalAffineHash key x₂ = y₂)).card * 2 ^ (2 * ℓ) =
      Fintype.card (AffineHashKey m ℓ) := by
  have hex : ∃ j₀ : Fin m, x₁ j₀ ≠ x₂ j₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨j₀, hj₀⟩
  let d : Fin m → Bool := fun j => xor (x₁ j) (x₂ j)
  have hdj₀ : d j₀ = true := by
    simp only [d]
    cases hx1 : x₁ j₀ <;> cases hx2 : x₂ j₀ <;> simp_all
  let mkA (A₀ : Fin ℓ → {j : Fin m // j ≠ j₀} → Bool) : Fin ℓ → Fin m → Bool :=
    fun i =>
      let baseRow : Fin m → Bool := fun j => if hj : j = j₀ then false else A₀ i ⟨j, hj⟩
      let targetCol : Bool := xor (xor (y₁ i) (y₂ i)) (dotGF2 baseRow d)
      Function.update baseRow j₀ targetCol
  let mkKey (A₀ : Fin ℓ → {j : Fin m // j ≠ j₀} → Bool) : AffineHashKey m ℓ :=
    let A := mkA A₀
    (A, fun i => xor (y₁ i) (dotGF2 (A i) x₁))
  have hmkKey_inj : Function.Injective mkKey := by
    intro A₁ A₂ h
    have hA := congrArg Prod.fst h
    funext i ⟨j, hj⟩
    have hij := congrFun (congrFun hA i) j
    dsimp only [mkKey, mkA] at hij
    rw [Function.update_of_ne hj, Function.update_of_ne hj] at hij
    simp only [hj, ↓reduceDIte] at hij
    exact hij
  have himg : Finset.univ.filter (fun key : AffineHashKey m ℓ =>
      evalAffineHash key x₁ = y₁ ∧ evalAffineHash key x₂ = y₂) = Finset.univ.image mkKey := by
    ext ⟨A, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      let A₀ : Fin ℓ → {j : Fin m // j ≠ j₀} → Bool := fun i j => A i j.1
      have hAeq : mkA A₀ = A := by
        funext i j
        by_cases hj : j = j₀
        · subst hj
          have hi1 := congrFun h1 i
          have hi2 := congrFun h2 i
          simp only [evalAffineHash] at hi1 hi2
          have hxor : dotGF2 (A i) d = xor (y₁ i) (y₂ i) := by
            rw [show d = fun k => xor (x₁ k) (x₂ k) from rfl, dotGF2_xor_right, ← hi1, ← hi2]
            cases dotGF2 (A i) x₁ <;> cases dotGF2 (A i) x₂ <;> cases b i <;> rfl
          let baseRow : Fin m → Bool := fun k => if hk : k = j then false else A i k
          have hbase_upd : Function.update baseRow j (A i j) = A i := by
            funext k
            by_cases hk : k = j
            · subst hk; simp
            · simp [baseRow, hk]
          have hdot := dotGF2_update baseRow d j (A i j)
          rw [hbase_upd, hxor] at hdot
          have hbase0 : baseRow j = false := by simp [baseRow]
          rw [hbase0, hdj₀] at hdot
          dsimp only [mkA, A₀]
          rw [Function.update_self]
          change xor (xor (y₁ i) (y₂ i)) (dotGF2 baseRow d) = A i j
          have hbool : ∀ u v w : Bool, w = xor u (xor (false && true) (v && true)) →
              xor w u = v := by decide
          exact hbool (dotGF2 baseRow d) (A i j) (xor (y₁ i) (y₂ i)) hdot
        · dsimp only [mkA, A₀]
          rw [Function.update_of_ne hj]
          simp only [hj, ↓reduceDIte]
      refine ⟨A₀, Prod.ext hAeq ?_⟩
      funext i
      dsimp only [mkKey]
      rw [hAeq]
      have hi1 := congrFun h1 i
      simp only [evalAffineHash] at hi1
      rw [← hi1]
      cases dotGF2 (A i) x₁ <;> cases b i <;> rfl
    · rintro ⟨A₀, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      constructor
      · funext i
        simp only [evalAffineHash]
        cases dotGF2 (mkA A₀ i) x₁ <;> cases y₁ i <;> rfl
      · funext i
        simp only [evalAffineHash]
        let baseRow : Fin m → Bool := fun k => if hk : k = j₀ then false else A₀ i ⟨k, hk⟩
        have hdot := dotGF2_update baseRow d j₀ (xor (xor (y₁ i) (y₂ i)) (dotGF2 baseRow d))
        have hbase0 : baseRow j₀ = false := by simp [baseRow]
        rw [hbase0, hdj₀] at hdot
        have hAd : dotGF2 (mkA A₀ i) d = xor (y₁ i) (y₂ i) := by
          change dotGF2 (Function.update baseRow j₀ (xor (xor (y₁ i) (y₂ i)) (dotGF2 baseRow d)))
            d = xor (y₁ i) (y₂ i)
          rw [hdot]
          cases dotGF2 baseRow d <;> cases xor (y₁ i) (y₂ i) <;> rfl
        have hlin : dotGF2 (mkA A₀ i) d = xor (dotGF2 (mkA A₀ i) x₁) (dotGF2 (mkA A₀ i) x₂) :=
          dotGF2_xor_right (mkA A₀ i) x₁ x₂
        rw [hlin] at hAd
        have hbool : ∀ u v a b : Bool, xor u v = xor a b → xor v (xor a u) = b := by decide
        exact hbool (dotGF2 (mkA A₀ i) x₁) (dotGF2 (mkA A₀ i) x₂) (y₁ i) (y₂ i) hAd
  rw [himg, Finset.card_image_of_injective _ hmkKey_inj, card_affineHashKey]
  have hcardSub : Fintype.card {j : Fin m // j ≠ j₀} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hmPos : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (fun h => by
    subst h; exact Fin.elim0 j₀))
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Fintype.card_fin, hcardSub]
  rw [← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  have hmul : (m - 1) * ℓ + 2 * ℓ = ℓ * (m - 1 + 1) + ℓ := by ring
  rw [hmul, Nat.sub_add_cancel hmPos]

/-- Exact rational pairwise independence: for `x₁ ≠ x₂`, `Pr[h(x₁) = y₁ ∧ h(x₂) = y₂] = 1 / 2^(2ℓ)`. -/
theorem affineHash_pairwise_independent {m ℓ : Nat} {x₁ x₂ : Fin m → Bool}
    (hne : x₁ ≠ x₂) (y₁ y₂ : Fin ℓ → Bool) :
    ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
        evalAffineHash key x₁ = y₁ ∧ evalAffineHash key x₂ = y₂)).card : ℚ) /
      (Fintype.card (AffineHashKey m ℓ) : ℚ) = (1 : ℚ) / (2 ^ (2 * ℓ) : ℚ) := by
  have hcard := affineHash_pairwise_independent_card hne y₁ y₂
  have hcardQ : ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
      evalAffineHash key x₁ = y₁ ∧ evalAffineHash key x₂ = y₂)).card : ℚ) * (2 ^ (2 * ℓ) : ℚ) =
      (Fintype.card (AffineHashKey m ℓ) : ℚ) := by
    exact_mod_cast hcard
  have hpos1 : (Fintype.card (AffineHashKey m ℓ) : ℚ) ≠ 0 := by
    rw [card_affineHashKey]; positivity
  have hpos2 : (2 ^ (2 * ℓ) : ℚ) ≠ 0 := by positivity
  field_simp [hpos1, hpos2]
  linarith

/-- Probability that a random affine hash key `key : AffineHashKey m ℓ` maps at least one element
of `S : Finset (Fin m → Bool)` to target `y : Fin ℓ → Bool`. -/
def affineHashHitProb {m ℓ : Nat} (S : Finset (Fin m → Bool)) (y : Fin ℓ → Bool) : ℚ :=
  ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
      ∃ x ∈ S, evalAffineHash key x = y)).card : ℚ) /
    (Fintype.card (AffineHashKey m ℓ) : ℚ)

/-- Exact union-bound upper bound: `affineHashHitProb S y ≤ |S| / 2^ℓ`. -/
theorem affineHash_hit_prob_upper {m ℓ : Nat} (S : Finset (Fin m → Bool)) (y : Fin ℓ → Bool) :
    affineHashHitProb S y ≤ (S.card : ℚ) / (2 ^ ℓ : ℚ) := by
  unfold affineHashHitProb
  have hsub : Finset.univ.filter (fun key : AffineHashKey m ℓ =>
      ∃ x ∈ S, evalAffineHash key x = y) ⊆
      S.biUnion (fun x => Finset.univ.filter (fun key : AffineHashKey m ℓ =>
        evalAffineHash key x = y)) := by
    intro key hkey
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkey
    rcases hkey with ⟨x, hx, hxy⟩
    exact Finset.mem_biUnion.mpr ⟨x, hx, by simp [hxy]⟩
  have hle : (Finset.univ.filter (fun key : AffineHashKey m ℓ =>
      ∃ x ∈ S, evalAffineHash key x = y)).card ≤
      ∑ x ∈ S, (Finset.univ.filter (fun key : AffineHashKey m ℓ =>
        evalAffineHash key x = y)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hleQ : ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
      ∃ x ∈ S, evalAffineHash key x = y)).card : ℚ) ≤
      ∑ x ∈ S, ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
        evalAffineHash key x = y)).card : ℚ) := by
    exact_mod_cast hle
  have hpos : (0 : ℚ) ≤ (Fintype.card (AffineHashKey m ℓ) : ℚ) := by positivity
  calc
    ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
        ∃ x ∈ S, evalAffineHash key x = y)).card : ℚ) /
        (Fintype.card (AffineHashKey m ℓ) : ℚ)
        ≤ (∑ x ∈ S, ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
            evalAffineHash key x = y)).card : ℚ)) /
            (Fintype.card (AffineHashKey m ℓ) : ℚ) :=
          div_le_div_of_nonneg_right hleQ hpos
    _ = ∑ x ∈ S, ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
          evalAffineHash key x = y)).card : ℚ) /
          (Fintype.card (AffineHashKey m ℓ) : ℚ) := Finset.sum_div ..
    _ = ∑ _x ∈ S, (1 : ℚ) / (2 ^ ℓ : ℚ) := by
          refine Finset.sum_congr rfl fun x _ => affineHash_uniform x y
    _ = (S.card : ℚ) / (2 ^ ℓ : ℚ) := by
          simp [Finset.sum_const, div_eq_mul_inv]

/-- Exact Chebyshev / Paley–Zygmund second-moment lower bound:
for any `S : Finset (Fin m → Bool)` and target `y : Fin ℓ → Bool`,
`affineHashHitProb S y ≥ |S| / (2^ℓ + |S|)`. -/
theorem affineHash_hit_prob_lower {m ℓ : Nat} (S : Finset (Fin m → Bool)) (y : Fin ℓ → Bool) :
    (S.card : ℚ) / ((2 ^ ℓ : ℚ) + (S.card : ℚ)) ≤ affineHashHitProb S y := by
  by_cases hS : S.card = 0
  · rw [hS]; simp only [Nat.cast_zero, zero_div, affineHashHitProb]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hSpos : (0 : ℚ) < (S.card : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hS
  let K : ℚ := (Fintype.card (AffineHashKey m ℓ) : ℚ)
  have hKpos : (0 : ℚ) < K := by simp only [K, card_affineHashKey]; positivity
  let hitSet : Finset (AffineHashKey m ℓ) :=
    Finset.univ.filter (fun key => ∃ x ∈ S, evalAffineHash key x = y)
  let Z : AffineHashKey m ℓ → ℚ := fun key =>
    ((S.filter (fun x => evalAffineHash key x = y)).card : ℚ)
  -- First moment: `∑ key, Z key = |S| * K / 2^ℓ`.
  have hE1 : (∑ key : AffineHashKey m ℓ, Z key) / K = (S.card : ℚ) / (2 ^ ℓ : ℚ) := by
    have hsum : ∑ key : AffineHashKey m ℓ, Z key =
        ∑ x ∈ S, ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
          evalAffineHash key x = y)).card : ℚ) := by
      simp only [Z, Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
    rw [hsum, Finset.sum_div]
    calc
      ∑ x ∈ S, ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
          evalAffineHash key x = y)).card : ℚ) / K
          = ∑ _x ∈ S, (1 : ℚ) / (2 ^ ℓ : ℚ) :=
            Finset.sum_congr rfl fun x _ => affineHash_uniform x y
      _ = (S.card : ℚ) / (2 ^ ℓ : ℚ) := by simp [Finset.sum_const, div_eq_mul_inv]
  -- Second moment: `∑ key, (Z key)^2 / K = |S| / 2^ℓ + |S|(|S|-1) / 2^(2ℓ)`.
  have hE2 : (∑ key : AffineHashKey m ℓ, (Z key) ^ 2) / K ≤
      (S.card : ℚ) / (2 ^ ℓ : ℚ) + (S.card : ℚ) ^ 2 / (2 ^ (2 * ℓ) : ℚ) := by
    have hsq : ∀ key : AffineHashKey m ℓ,
        (Z key) ^ 2 = ∑ x₁ ∈ S, ∑ x₂ ∈ S,
          if evalAffineHash key x₁ = y ∧ evalAffineHash key x₂ = y then (1 : ℚ) else 0 := by
      intro key
      simp only [Z, Finset.card_filter, Nat.cast_sum, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
      by_cases h1 : evalAffineHash key x₁ = y <;> by_cases h2 : evalAffineHash key x₂ = y <;>
        simp [h1, h2]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := S)]
    rw [Finset.sum_div]
    have hinner : ∀ x₁ ∈ S,
        (∑ x₂ ∈ S, ∑ key : AffineHashKey m ℓ,
          if evalAffineHash key x₁ = y ∧ evalAffineHash key x₂ = y then (1 : ℚ) else 0) / K ≤
        (1 : ℚ) / (2 ^ ℓ : ℚ) + (S.card : ℚ) / (2 ^ (2 * ℓ) : ℚ) := by
      intro x₁ hx₁
      rw [Finset.sum_div]
      calc
        ∑ x₂ ∈ S, (∑ key : AffineHashKey m ℓ,
            if evalAffineHash key x₁ = y ∧ evalAffineHash key x₂ = y then (1 : ℚ) else 0) / K
            = (∑ key : AffineHashKey m ℓ,
                if evalAffineHash key x₁ = y ∧ evalAffineHash key x₁ = y then (1 : ℚ) else 0) / K +
              ∑ x₂ ∈ S.erase x₁, (∑ key : AffineHashKey m ℓ,
                if evalAffineHash key x₁ = y ∧ evalAffineHash key x₂ = y then (1 : ℚ) else 0) / K := by
              rw [← Finset.add_sum_erase S _ hx₁]
        _ = (1 : ℚ) / (2 ^ ℓ : ℚ) +
            ∑ _x₂ ∈ S.erase x₁, (1 : ℚ) / (2 ^ (2 * ℓ) : ℚ) := by
              congr 1
              · have h1 : (∑ key : AffineHashKey m ℓ,
                    if evalAffineHash key x₁ = y ∧ evalAffineHash key x₁ = y then (1 : ℚ) else 0) =
                    ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
                      evalAffineHash key x₁ = y)).card : ℚ) := by
                  rw [Finset.card_filter, Nat.cast_sum]
                  refine Finset.sum_congr rfl fun key _ => by simp
                rw [h1]
                exact affineHash_uniform x₁ y
              · refine Finset.sum_congr rfl fun x₂ hx₂ => ?_
                have hne : x₁ ≠ x₂ := (Finset.ne_of_mem_erase hx₂).symm
                have h2 : (∑ key : AffineHashKey m ℓ,
                    if evalAffineHash key x₁ = y ∧ evalAffineHash key x₂ = y then (1 : ℚ) else 0) =
                    ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
                      evalAffineHash key x₁ = y ∧ evalAffineHash key x₂ = y)).card : ℚ) := by
                  rw [Finset.card_filter, Nat.cast_sum]
                  refine Finset.sum_congr rfl fun key _ => by simp
                rw [h2]
                exact affineHash_pairwise_independent hne y y
        _ ≤ (1 : ℚ) / (2 ^ ℓ : ℚ) + (S.card : ℚ) / (2 ^ (2 * ℓ) : ℚ) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              have hcard_le : ((S.erase x₁).card : ℚ) ≤ (S.card : ℚ) := by
                exact_mod_cast Finset.card_erase_le
              have hpos : (0 : ℚ) ≤ (1 : ℚ) / (2 ^ (2 * ℓ) : ℚ) := by positivity
              have hmul := mul_le_mul_of_nonneg_right hcard_le hpos
              linarith [show (S.card : ℚ) * ((1 : ℚ) / (2 ^ (2 * ℓ) : ℚ)) =
                (S.card : ℚ) / (2 ^ (2 * ℓ) : ℚ) by ring]
    calc
      ∑ x₁ ∈ S, (∑ x₂ ∈ S, ∑ key : AffineHashKey m ℓ,
          if evalAffineHash key x₁ = y ∧ evalAffineHash key x₂ = y then (1 : ℚ) else 0) / K
          ≤ ∑ _x₁ ∈ S, ((1 : ℚ) / (2 ^ ℓ : ℚ) + (S.card : ℚ) / (2 ^ (2 * ℓ) : ℚ)) :=
            Finset.sum_le_sum hinner
      _ = (S.card : ℚ) / (2 ^ ℓ : ℚ) + (S.card : ℚ) ^ 2 / (2 ^ (2 * ℓ) : ℚ) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
  -- Cauchy–Schwarz on `hitSet`: `(∑_{hitSet} Z)^2 ≤ |hitSet| * (∑_{hitSet} Z^2)`.
  have hZ_zero : ∀ key : AffineHashKey m ℓ, key ∉ hitSet → Z key = 0 := by
    intro key hnot
    simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hnot
    have hempty : S.filter (fun x => evalAffineHash key x = y) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact hnot x
    simp [Z, hempty]
  have hsum1_eq : ∑ key ∈ hitSet, Z key = ∑ key : AffineHashKey m ℓ, Z key := by
    refine Finset.sum_subset (Finset.subset_univ _) fun key _ hnot => hZ_zero key hnot
  have hsum2_eq : ∑ key ∈ hitSet, (Z key) ^ 2 = ∑ key : AffineHashKey m ℓ, (Z key) ^ 2 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun key _ hnot => by simp [hZ_zero key hnot]
  have hcs : (∑ key ∈ hitSet, Z key) ^ 2 ≤ (hitSet.card : ℚ) * ∑ key ∈ hitSet, (Z key) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq hitSet (fun _ => (1 : ℚ)) Z
    simpa [Finset.sum_const] using h
  rw [hsum1_eq, hsum2_eq] at hcs
  -- Divide Cauchy–Schwarz by `K^2` and combine with `hE1`, `hE2`.
  have hprob_eq : affineHashHitProb S y = (hitSet.card : ℚ) / K := rfl
  rw [hprob_eq]
  have hMpos : (0 : ℚ) < (2 ^ ℓ : ℚ) := by positivity
  have h2pow : (2 ^ (2 * ℓ) : ℚ) = (2 ^ ℓ : ℚ) ^ 2 := by
    rw [two_mul, pow_add, sq]
  have hcs_div : ((∑ key : AffineHashKey m ℓ, Z key) / K) ^ 2 ≤
      ((hitSet.card : ℚ) / K) * ((∑ key : AffineHashKey m ℓ, (Z key) ^ 2) / K) := by
    have hK2 : (0 : ℚ) < K ^ 2 := by positivity
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs (le_of_lt hK2)
  rw [hE1] at hcs_div
  have hp_nonneg : 0 ≤ (hitSet.card : ℚ) / K := by positivity
  have hbound : ((S.card : ℚ) / (2 ^ ℓ : ℚ)) ^ 2 ≤
      ((hitSet.card : ℚ) / K) *
        ((S.card : ℚ) / (2 ^ ℓ : ℚ) + (S.card : ℚ) ^ 2 / (2 ^ (2 * ℓ) : ℚ)) :=
    le_trans hcs_div (mul_le_mul_of_nonneg_left hE2 hp_nonneg)
  rw [h2pow] at hbound
  have hdenom : (0 : ℚ) < (2 ^ ℓ : ℚ) + (S.card : ℚ) := by linarith
  have hfac : (S.card : ℚ) / (2 ^ ℓ : ℚ) + (S.card : ℚ) ^ 2 / (2 ^ ℓ : ℚ) ^ 2 =
      ((S.card : ℚ) / (2 ^ ℓ : ℚ) ^ 2) * ((2 ^ ℓ : ℚ) + (S.card : ℚ)) := by
    field_simp [ne_of_gt hMpos]
  rw [hfac] at hbound
  have hpos_fac : (0 : ℚ) < (S.card : ℚ) / (2 ^ ℓ : ℚ) ^ 2 := by positivity
  rw [div_le_iff₀ hdenom]
  have hbound' : ((S.card : ℚ) / (2 ^ ℓ : ℚ) ^ 2) * (S.card : ℚ) ≤
      ((S.card : ℚ) / (2 ^ ℓ : ℚ) ^ 2) * (((hitSet.card : ℚ) / K) * ((2 ^ ℓ : ℚ) + (S.card : ℚ))) := by
    calc
      ((S.card : ℚ) / (2 ^ ℓ : ℚ) ^ 2) * (S.card : ℚ)
          = ((S.card : ℚ) / (2 ^ ℓ : ℚ)) ^ 2 := by ring
      _ ≤ ((hitSet.card : ℚ) / K) *
            (((S.card : ℚ) / (2 ^ ℓ : ℚ) ^ 2) * ((2 ^ ℓ : ℚ) + (S.card : ℚ))) := hbound
      _ = ((S.card : ℚ) / (2 ^ ℓ : ℚ) ^ 2) *
            (((hitSet.card : ℚ) / K) * ((2 ^ ℓ : ℚ) + (S.card : ℚ))) := by ring
  exact le_of_mul_le_mul_left hbound' hpos_fac

/-- **Goldwasser–Sipser Approximate Set-Size Gap Lemma:**
For any `S ⊆ {0, 1}^m` and target `y ∈ {0, 1}^ℓ`:
1. If `|S| ≥ 2^ℓ`, then `Pr_h[∃ x ∈ S, h(x) = y] ≥ 1/2`.
2. If `4 * |S| ≤ 2^ℓ`, then `Pr_h[∃ x ∈ S, h(x) = y] ≤ 1/4`. -/
theorem affineHash_set_size_gap {m ℓ : Nat} (S : Finset (Fin m → Bool)) (y : Fin ℓ → Bool) :
    (2 ^ ℓ ≤ S.card → (1 : ℚ) / 2 ≤ affineHashHitProb S y) ∧
    (4 * S.card ≤ 2 ^ ℓ → affineHashHitProb S y ≤ (1 : ℚ) / 4) := by
  constructor
  · intro hge
    have hgeQ : (2 ^ ℓ : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hge
    have hlow := affineHash_hit_prob_lower S y
    have hpos : (0 : ℚ) < (2 ^ ℓ : ℚ) + (S.card : ℚ) := by positivity
    have hhalf : (1 : ℚ) / 2 ≤ (S.card : ℚ) / ((2 ^ ℓ : ℚ) + (S.card : ℚ)) := by
      rw [div_le_div_iff₀ (by norm_num) hpos]
      linarith
    exact le_trans hhalf hlow
  · intro hle
    have hleQ : 4 * (S.card : ℚ) ≤ (2 ^ ℓ : ℚ) := by exact_mod_cast hle
    have hup := affineHash_hit_prob_upper S y
    have hpos : (0 : ℚ) < (2 ^ ℓ : ℚ) := by positivity
    have hq : (S.card : ℚ) / (2 ^ ℓ : ℚ) ≤ (1 : ℚ) / 4 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]
      linarith
    exact le_trans hup hq

/-- **Preimage-Uniqueness Isolation Lemma:**
For any `S ⊆ {0, 1}^m` and any `u ∈ S`, the probability that a random affine hash key isolates `u`
(i.e. `∀ u' ∈ S, u' ≠ u → h(u') ≠ h(u)`) is at least `1 - (|S| - 1) / 2^ℓ`. -/
theorem affineHash_unique_preimage_lower {m ℓ : Nat} (S : Finset (Fin m → Bool))
    {u : Fin m → Bool} (hu : u ∈ S) :
    1 - (((S.erase u).card : ℚ) / (2 ^ ℓ : ℚ)) ≤
      ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
          ∀ u' ∈ S, u' ≠ u → evalAffineHash key u' ≠ evalAffineHash key u)).card : ℚ) /
        (Fintype.card (AffineHashKey m ℓ) : ℚ) := by
  let K : ℚ := (Fintype.card (AffineHashKey m ℓ) : ℚ)
  have hKpos : (0 : ℚ) < K := by simp only [K, card_affineHashKey]; positivity
  -- Complement set: keys where some `u' ∈ S.erase u` collides with `u`.
  let collSet := Finset.univ.filter (fun key : AffineHashKey m ℓ =>
    ∃ u' ∈ S.erase u, evalAffineHash key u' = evalAffineHash key u)
  let isoSet := Finset.univ.filter (fun key : AffineHashKey m ℓ =>
    ∀ u' ∈ S, u' ≠ u → evalAffineHash key u' ≠ evalAffineHash key u)
  have hpart : isoSet.card + collSet.card = Fintype.card (AffineHashKey m ℓ) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (AffineHashKey m ℓ)))
      (p := fun key => ∀ u' ∈ S, u' ≠ u → evalAffineHash key u' ≠ evalAffineHash key u)
    have hce : collSet = Finset.univ.filter (fun key : AffineHashKey m ℓ =>
        ¬(∀ u' ∈ S, u' ≠ u → evalAffineHash key u' ≠ evalAffineHash key u)) := by
      ext key
      simp only [collSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        not_forall, not_not]
      constructor
      · rintro ⟨u', ⟨hne, hu'⟩, heq⟩; exact ⟨u', hu', hne, heq⟩
      · rintro ⟨u', hu', hne, heq⟩; exact ⟨u', ⟨hne, hu'⟩, heq⟩
    rw [hce]
    simpa [isoSet] using h
  -- For each `u' ≠ u`, `Pr[h(u') = h(u)] = 1 / 2^ℓ` (because `h(u') ⊕ h(u) = A(u' ⊕ u)` is uniform!).
  have hcoll_pair : ∀ u' ∈ S.erase u,
      ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
          evalAffineHash key u' = evalAffineHash key u)).card : ℚ) / K = (1 : ℚ) / (2 ^ ℓ : ℚ) := by
    intro u' hu'
    have hne : u' ≠ u := Finset.ne_of_mem_erase hu'
    have hsum : (Finset.univ.filter (fun key : AffineHashKey m ℓ =>
        evalAffineHash key u' = evalAffineHash key u)).card =
        ∑ y : Fin ℓ → Bool, (Finset.univ.filter (fun key : AffineHashKey m ℓ =>
          evalAffineHash key u' = y ∧ evalAffineHash key u = y)).card := by
      have hdisj : Finset.univ.filter (fun key : AffineHashKey m ℓ =>
          evalAffineHash key u' = evalAffineHash key u) =
          Finset.univ.biUnion (fun y : Fin ℓ → Bool =>
            Finset.univ.filter (fun key : AffineHashKey m ℓ =>
              evalAffineHash key u' = y ∧ evalAffineHash key u = y)) := by
        ext key
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro heq; exact ⟨evalAffineHash key u, heq, rfl⟩
        · rintro ⟨y, h1, h2⟩; rw [h1, h2]
      rw [hdisj, Finset.card_biUnion]
      intro y₁ _ y₂ _ hy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro key hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      exact hy (hk1.2.symm.trans hk2.2)
    rw [hsum, Nat.cast_sum, Finset.sum_div]
    calc
      ∑ y : Fin ℓ → Bool, ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
          evalAffineHash key u' = y ∧ evalAffineHash key u = y)).card : ℚ) / K
          = ∑ _y : Fin ℓ → Bool, (1 : ℚ) / (2 ^ (2 * ℓ) : ℚ) :=
            Finset.sum_congr rfl fun y _ => affineHash_pairwise_independent hne y y
      _ = (2 ^ ℓ : ℚ) * ((1 : ℚ) / (2 ^ (2 * ℓ) : ℚ)) := by
            simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool]
      _ = (1 : ℚ) / (2 ^ ℓ : ℚ) := by
            have hpos : (2 ^ ℓ : ℚ) ≠ 0 := by positivity
            rw [two_mul, pow_add]
            field_simp [hpos]
  -- Union bound on `collSet`.
  have hsub : collSet ⊆ (S.erase u).biUnion (fun u' =>
      Finset.univ.filter (fun key : AffineHashKey m ℓ =>
        evalAffineHash key u' = evalAffineHash key u)) := by
    intro key hkey
    simp only [collSet, Finset.mem_filter, Finset.mem_univ, true_and] at hkey
    rcases hkey with ⟨u', hu', heq⟩
    exact Finset.mem_biUnion.mpr ⟨u', hu', by simp [heq]⟩
  have hcoll_le : (collSet.card : ℚ) / K ≤ ((S.erase u).card : ℚ) / (2 ^ ℓ : ℚ) := by
    have hc : (collSet.card : ℚ) ≤ ∑ u' ∈ S.erase u,
        ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
          evalAffineHash key u' = evalAffineHash key u)).card : ℚ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    calc
      (collSet.card : ℚ) / K
          ≤ (∑ u' ∈ S.erase u, ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
              evalAffineHash key u' = evalAffineHash key u)).card : ℚ)) / K :=
            div_le_div_of_nonneg_right hc (le_of_lt hKpos)
      _ = ∑ u' ∈ S.erase u, ((Finset.univ.filter (fun key : AffineHashKey m ℓ =>
            evalAffineHash key u' = evalAffineHash key u)).card : ℚ) / K := Finset.sum_div ..
      _ = ∑ _u' ∈ S.erase u, (1 : ℚ) / (2 ^ ℓ : ℚ) := Finset.sum_congr rfl hcoll_pair
      _ = ((S.erase u).card : ℚ) / (2 ^ ℓ : ℚ) := by simp [Finset.sum_const, div_eq_mul_inv]
  have hpartQ : (isoSet.card : ℚ) / K + (collSet.card : ℚ) / K = 1 := by
    rw [← add_div]
    have hnum : (isoSet.card : ℚ) + (collSet.card : ℚ) = K := by
      simp only [K]; exact_mod_cast hpart
    rw [hnum, div_self (ne_of_gt hKpos)]
  have _ := hu
  linarith

/-- **Pigeonhole Guessing Upper Bound:**
For ANY finite set `S`, ANY map `h : α → Fin ℓ → Bool`, and ANY guesser `G : (Fin ℓ → Bool) → α`,
at most `2 ^ ℓ` elements `u ∈ S` satisfy `G (h u) = u`. -/
theorem pigeonhole_guess_upper {α : Type*} [DecidableEq α] (S : Finset α)
    {ℓ : Nat} (h : α → Fin ℓ → Bool) (G : (Fin ℓ → Bool) → α) :
    (S.filter (fun u => G (h u) = u)).card ≤ 2 ^ ℓ := by
  have hsub : S.filter (fun u => G (h u) = u) ⊆ Finset.univ.image G := by
    intro u hu
    simp only [Finset.mem_filter] at hu
    exact Finset.mem_image.mpr ⟨h u, Finset.mem_univ _, hu.2⟩
  calc
    (S.filter (fun u => G (h u) = u)).card ≤ (Finset.univ.image G).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin ℓ → Bool)).card := Finset.card_image_le
    _ = 2 ^ ℓ := by simp [Fintype.card_pi, Fintype.card_bool]

/-- Word-level evaluation of an affine hash key on length-`ℓ * (m + 1)` key word `kW` and
length-`m` input word `xW`, producing a length-`ℓ` output word. -/
def evalAffineHashWord (m ℓ : Nat) (kW xW : Word) : Word :=
  List.ofFn (fun i : Fin ℓ =>
    let rowW := sliceChunk kW (i.val * m) m
    let bi := (kW.drop (ℓ * m + i.val)).headD false
    xor (innerProdGF2 rowW xW) bi)

/-- Exact length of `evalAffineHashWord m ℓ kW xW`. -/
@[simp]
theorem evalAffineHashWord_length (m ℓ : Nat) (kW xW : Word) :
    (evalAffineHashWord m ℓ kW xW).length = ℓ := by
  simp [evalAffineHashWord]

/-- Canonical bijection between `Fin (2 ^ (ℓ * (m + 1)))` and `AffineHashKey m ℓ` matching
`evalAffineHashWord`. -/
def affineKeyOfFin (m ℓ : Nat) (idx : Fin (2 ^ (ℓ * (m + 1)))) : AffineHashKey m ℓ :=
  let w := wordOfFin (ℓ * (m + 1)) idx
  (fun i j => (w.drop (i.val * m + j.val)).headD false,
   fun i => (w.drop (ℓ * m + i.val)).headD false)

/-- Inverse encoding of an `AffineHashKey m ℓ` into a word of length `ℓ * (m + 1)`. -/
def wordOfAffineKey {m ℓ : Nat} (key : AffineHashKey m ℓ) : Word :=
  (List.finRange ℓ).flatMap (fun i => List.ofFn (key.1 i)) ++ List.ofFn key.2

/-- Exact length of `wordOfAffineKey`. -/
theorem wordOfAffineKey_length {m ℓ : Nat} (key : AffineHashKey m ℓ) :
    (wordOfAffineKey key).length = ℓ * (m + 1) := by
  simp only [wordOfAffineKey, List.length_append, List.length_flatMap, List.length_ofFn]
  have hmap : (List.finRange ℓ).map (fun _ : Fin ℓ => m) = List.replicate ℓ m := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]
  ring

/-- `finOfAffineKey` encodes `AffineHashKey m ℓ` into `Fin (2 ^ (ℓ * (m + 1)))`. -/
def finOfAffineKey {m ℓ : Nat} (key : AffineHashKey m ℓ) : Fin (2 ^ (ℓ * (m + 1))) :=
  finOfWord (ℓ * (m + 1)) (wordOfAffineKey key) (wordOfAffineKey_length key)

private theorem flatMap_ofFn_length {m ℓ : Nat} (A : Fin ℓ → Fin m → Bool) :
    ((List.finRange ℓ).flatMap (fun r => List.ofFn (A r))).length = ℓ * m := by
  rw [List.length_flatMap]
  have hmap : (List.finRange ℓ).map (fun r : Fin ℓ => (List.ofFn (A r)).length) =
      List.replicate ℓ m := by
    apply List.ext_getElem <;> simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem getElem_flatMap_ofFn {m ℓ : Nat} (A : Fin ℓ → Fin m → Bool)
    (i : Fin ℓ) (j : Fin m)
    (h : i.val * m + j.val < ((List.finRange ℓ).flatMap (fun r => List.ofFn (A r))).length) :
    GetElem.getElem ((List.finRange ℓ).flatMap (fun r => List.ofFn (A r))) (i.val * m + j.val) h =
      A i j := by
  have hgen : ∀ (L : List (Fin ℓ)) (p : Nat) (hp : p < L.length)
      (hlt : p * m + j.val < (L.flatMap (fun r => List.ofFn (A r))).length),
      GetElem.getElem (L.flatMap (fun r => List.ofFn (A r))) (p * m + j.val) hlt =
        A (L[p]'hp) j := by
    intro L
    induction L with
    | nil => intro p hp; simp at hp
    | cons r t ih =>
        intro p hp hlt
        cases p with
        | zero =>
            simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
            rw [List.getElem_append_left (by simp [j.isLt])]
            simp
        | succ p =>
            simp only [List.flatMap_cons, List.getElem_cons_succ]
            have hge : (List.ofFn (A r)).length ≤ (p + 1) * m + j.val := by
              rw [List.length_ofFn, Nat.add_mul, Nat.one_mul]; omega
            rw [List.getElem_append_right hge]
            have hsub : (p + 1) * m + j.val - (List.ofFn (A r)).length = p * m + j.val := by
              rw [List.length_ofFn, Nat.add_mul, Nat.one_mul]; omega
            have hlt' : p * m + j.val < (t.flatMap (fun r => List.ofFn (A r))).length := by
              simp only [List.flatMap_cons, List.length_append, List.length_ofFn] at hlt
              rw [Nat.add_mul, Nat.one_mul] at hlt; omega
            have hih := ih p (Nat.lt_of_succ_lt_succ hp) hlt'
            have hidx_eq : (p + 1) * m + j.val - (List.ofFn (A r)).length = p * m + j.val := hsub
            exact Eq.trans (by congr 1) hih
  have hg := hgen (List.finRange ℓ) i.val (by simp [i.isLt]) h
  simpa [List.getElem_finRange] using hg

/-- `affineKeyOfFin` and `finOfAffineKey` form an exact equivalence
`Fin (2 ^ (ℓ * (m + 1))) ≃ AffineHashKey m ℓ`. -/
def affineKeyEquiv (m ℓ : Nat) : Fin (2 ^ (ℓ * (m + 1))) ≃ AffineHashKey m ℓ where
  toFun := affineKeyOfFin m ℓ
  invFun := finOfAffineKey
  left_inv idx := by
    apply wordOfFin_injective
    simp only [finOfAffineKey, wordOfFin_finOfWord]
    apply List.ext_getElem
    · rw [wordOfAffineKey_length, wordOfFin_length]
    · intro k hk1 hk2
      rw [wordOfFin_length] at hk2
      let flat := (List.finRange ℓ).flatMap (fun r => List.ofFn ((affineKeyOfFin m ℓ idx).1 r))
      have hflatLen : flat.length = ℓ * m := flatMap_ofFn_length (affineKeyOfFin m ℓ idx).1
      simp only [wordOfAffineKey]
      by_cases hlt : k < ℓ * m
      · rw [List.getElem_append_left (by rw [hflatLen]; exact hlt)]
        have hmPos : 0 < m := by
          by_contra hm0; push Not at hm0
          have : m = 0 := Nat.le_zero.mp hm0
          subst this; simp at hlt
        let i : Fin ℓ := ⟨k / m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)⟩
        let j : Fin m := ⟨k % m, Nat.mod_lt k hmPos⟩
        have hkEq : i.val * m + j.val = k := by
          simp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod k m
        have hidx_lt : i.val * m + j.val < flat.length := by rw [hflatLen, hkEq]; exact hlt
        have hg : flat[i.val * m + j.val]'hidx_lt = (affineKeyOfFin m ℓ idx).1 i j :=
          getElem_flatMap_ofFn (affineKeyOfFin m ℓ idx).1 i j hidx_lt
        let w := wordOfFin (ℓ * (m + 1)) idx
        have hdrop : (w.drop k).headD false =
            w[k]'(by simp only [w, wordOfFin_length]; exact hk2) := by
          rw [List.drop_eq_getElem_cons (by simp only [w, wordOfFin_length]; exact hk2)]; rfl
        have hcongr : flat[k]'(by rw [hflatLen]; exact hlt) = flat[i.val * m + j.val]'hidx_lt := by
          congr 1; exact hkEq.symm
        change flat[k]'(by rw [hflatLen]; exact hlt) = _
        rw [hcongr, hg]
        simp only [affineKeyOfFin, hkEq]
        exact hdrop
      · rw [List.getElem_append_right (by rw [hflatLen]; omega)]
        simp only [List.getElem_ofFn, affineKeyOfFin]
        have heq : ℓ * m + (k - flat.length) = k := by rw [hflatLen]; omega
        change ((wordOfFin (ℓ * (m + 1)) idx).drop (ℓ * m + (k - flat.length))).headD false = _
        rw [heq, List.drop_eq_getElem_cons (by rw [wordOfFin_length]; exact hk2)]
        rfl
  right_inv key := by
    rcases key with ⟨A, b⟩
    have hflatLen := flatMap_ofFn_length A
    apply Prod.ext
    · funext i j
      simp only [affineKeyOfFin, finOfAffineKey, wordOfFin_finOfWord, wordOfAffineKey]
      have hidx : i.val * m + j.val < ℓ * m := by
        have h1 : i.val + 1 ≤ ℓ := i.isLt
        have h2 : i.val * m + j.val < (i.val + 1) * m := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right m h1)
      have hlen : i.val * m + j.val <
          ((List.finRange ℓ).flatMap (fun r => List.ofFn (A r)) ++ List.ofFn b).length := by
        rw [List.length_append, hflatLen]; omega
      rw [List.drop_eq_getElem_cons hlen]
      simp only [List.headD_cons]
      rw [List.getElem_append_left (by rw [hflatLen]; exact hidx)]
      exact getElem_flatMap_ofFn A i j (by rw [hflatLen]; exact hidx)
    · funext i
      simp only [affineKeyOfFin, finOfAffineKey, wordOfFin_finOfWord, wordOfAffineKey]
      have hlen : ℓ * m + i.val <
          ((List.finRange ℓ).flatMap (fun r => List.ofFn (A r)) ++ List.ofFn b).length := by
        rw [List.length_append, hflatLen, List.length_ofFn]; omega
      rw [List.drop_eq_getElem_cons hlen]
      simp only [List.headD_cons]
      rw [List.getElem_append_right (by rw [hflatLen]; omega)]
      simp [hflatLen]

/-- `innerProdGF2` on `List.ofFn` agrees identically with `dotGF2`. -/
theorem innerProdGF2_ofFn {m : Nat} (a x : Fin m → Bool) :
    innerProdGF2 (List.ofFn a) (List.ofFn x) = dotGF2 a x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [List.ofFn_succ, innerProdGF2, dotGF2, List.finRange_succ, List.foldr_cons,
        List.foldr_map]
      congr 1
      exact ih (fun j => a j.succ) (fun j => x j.succ)

/-- `evalAffineHashWord` agrees with `evalAffineHash` under the canonical finite-coin bijections. -/
theorem evalAffineHashWord_eq_ofFn {m ℓ : Nat}
    (key : AffineHashKey m ℓ) (x : Fin m → Bool) :
    evalAffineHashWord m ℓ (wordOfAffineKey key) (List.ofFn x) =
      List.ofFn (evalAffineHash key x) := by
  simp only [evalAffineHashWord]
  apply congrArg List.ofFn
  funext i
  have hflatLen := flatMap_ofFn_length key.1
  have hrow : sliceChunk (wordOfAffineKey key) (i.val * m) m = List.ofFn (key.1 i) := by
    apply List.ext_getElem
    · simp only [sliceChunk, List.length_take, List.length_drop, wordOfAffineKey_length,
        List.length_ofFn]
      have h1 : i.val + 1 ≤ ℓ := i.isLt
      have h2 : i.val * m + m ≤ ℓ * m := by
        calc i.val * m + m = (i.val + 1) * m := by ring
          _ ≤ ℓ * m := Nat.mul_le_mul_right m h1
      have h3 : ℓ * m ≤ ℓ * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      omega
    · intro k hk1 hk2
      rw [List.length_ofFn] at hk2
      simp only [sliceChunk, List.getElem_take, List.getElem_drop, wordOfAffineKey,
        List.getElem_ofFn]
      have hidx : i.val * m + k < ℓ * m := by
        have h1 : i.val + 1 ≤ ℓ := i.isLt
        have h2 : i.val * m + k < (i.val + 1) * m := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hk2 _
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right m h1)
      rw [List.getElem_append_left (by rw [hflatLen]; exact hidx)]
      exact getElem_flatMap_ofFn key.1 i ⟨k, hk2⟩ (by rw [hflatLen]; exact hidx)
  have hbi : ((wordOfAffineKey key).drop (ℓ * m + i.val)).headD false = key.2 i := by
    have hlen : ℓ * m + i.val < (wordOfAffineKey key).length := by
      rw [wordOfAffineKey_length, Nat.mul_add, Nat.mul_one]; omega
    rw [List.drop_eq_getElem_cons hlen]
    simp only [List.headD_cons, wordOfAffineKey]
    rw [List.getElem_append_right (by rw [hflatLen]; omega)]
    simp [hflatLen]
  rw [hrow, hbi, innerProdGF2_ofFn]
  rfl

private def hashRowsStep (mW xW st : Word) : Word :=
  let remL_A := fstWord st
  let remL := fstWord remL_A
  let remA := sndWord remL_A
  let remB_acc := sndWord st
  let remB := fstWord remB_acc
  let acc := sndWord remB_acc
  if remL.isEmpty then st
  else
    let row := takeUnaryW mW remA
    let bit := xor (innerProdGF2 row xW) (remB.headD false)
    pairWord (pairWord remL.tail (dropUnaryW mW remA)) (pairWord remB.tail (bit :: acc))

private theorem repeat_hashRowsStep (m : Nat) (xW : Word) :
    ∀ (r : Nat) (remL remA remB acc : Word),
      remL.length = r →
      (sndWord (sndWord (Nat.repeat (hashRowsStep (unaryWord m) xW) r
        (pairWord (pairWord remL remA) (pairWord remB acc))))) =
      (List.ofFn (fun i : Fin r =>
        xor (innerProdGF2 (sliceChunk remA (i.val * m) m) xW)
          ((remB.drop i.val).headD false))).reverseAux acc
  | 0, _, _, _, acc, _ => by simp [Nat.repeat, sndWord_pairWord]
  | r + 1, [], _, _, _, h => by simp at h
  | r + 1, _ :: ls, remA, remB, acc, h => by
      have hstep_gen : ∀ c : Bool, hashRowsStep (unaryWord m) xW
            (pairWord (pairWord (c :: ls) remA) (pairWord remB acc)) =
          pairWord (pairWord ls (remA.drop m))
            (pairWord remB.tail
              (xor (innerProdGF2 (remA.take m) xW) (remB.headD false) :: acc)) := by
        intro c
        simp [hashRowsStep, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq,
          unaryWord_length]
      rw [repeat_succ_left, hstep_gen, repeat_hashRowsStep m xW r ls _ _ _ (Nat.succ.inj h)]
      simp only [List.ofFn_succ, List.reverseAux_cons]
      congr 1
      · apply congrArg List.ofFn
        funext i
        congr 1
        · congr 1
          simp only [sliceChunk, List.drop_drop, Fin.val_succ, Nat.add_mul, Nat.one_mul,
            Nat.add_comm m]
        · rw [← List.drop_one, List.drop_drop, Fin.val_succ, Nat.add_comm 1]
      · simp [sliceChunk]

private theorem core_hashRowsStep {fm fx : Word → Word}
    (hfm : CorePolyTimeFn fm) (hfx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun p =>
      hashRowsStep (unaryWord (fm (sndWord (sndWord p))).length)
        (fx (sndWord (sndWord p))) (fstWord (sndWord p))) := by
  have hmU := core_toUnaryLen hfm
  have hu := core_snd_of core_snd
  have hst := core_fst_of core_snd
  have hmW := core_comp hmU hu
  have hxW := core_comp hfx hu
  have hremLA := core_fst_of hst
  have hremL := core_fst_of hremLA
  have hremA := core_snd_of hremLA
  have hremB := core_fst_of (core_snd_of hst)
  have hacc := core_snd_of (core_snd_of hst)
  have hrow := core_takeUnaryW hmW hremA
  have hbit := core_xorBool (core_innerProdGF2 hrow hxW) (core_headDefFalse hremB)
  have hcons := core_iteBool hbit (core_consBit_of hacc true) (core_consBit_of hacc false)
  have hnext := core_pair (core_pair (core_tailW_of hremL) (core_dropUnaryW hmW hremA))
    (core_pair (core_tailW_of hremB) hcons)
  refine (core_iteBool (core_isNil_of hremL) hst hnext).of_eq fun p => ?_
  dsimp only [hashRowsStep]
  split_ifs with h1 h2
  · rfl
  · congr 1; congr 1; rw [h2]
  · congr 1; congr 1
    have h2f : (innerProdGF2 (takeUnaryW (unaryWord (fm (sndWord (sndWord p))).length)
        (sndWord (fstWord (fstWord (sndWord p))))) (fx (sndWord (sndWord p))) ^^
        (fstWord (sndWord (fstWord (sndWord p)))).headD false) = false :=
      Bool.eq_false_iff.mpr h2
    rw [h2f]

/-- Word-level affine hash evaluation `evalAffineHashWord` is certified in `CorePolyTimeFn`. -/
theorem core_evalAffineHashWord {fm fl fk fx : Word → Word}
    (hfm : CorePolyTimeFn fm) (hfl : CorePolyTimeFn fl)
    (hfk : CorePolyTimeFn fk) (hfx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun u =>
      evalAffineHashWord (fm u).length (fl u).length (fk u) (fx u)) := by
  have hmU := core_toUnaryLen hfm
  have hlU := core_toUnaryLen hfl
  have hlmU := core_unaryLenMul hlU hmU
  have hremB0 := core_dropUnaryW hlmU hfk
  have hinit : CorePolyTimeFn (fun u =>
      pairWord (pairWord (unaryWord (fl u).length) (fk u))
        (pairWord ((fk u).drop ((fl u).length * (fm u).length)) [])) :=
    (core_pair (core_pair hlU hfk) (core_pair hremB0 (core_const []))).of_eq fun u => by
      simp [dropUnaryW_eq, unaryWord_length]
  have hstep := core_hashRowsStep hfm hfx
  rcases hfl with ⟨wfl⟩
  rcases hfk with ⟨wfk⟩
  let D := max wfl.deg wfk.deg
  let C := 5 * wfl.coeff + 4 * wfk.coeff + 4
  have hloop := @core_loopN_bounded fl
    (fun u => pairWord (pairWord (unaryWord (fl u).length) (fk u))
      (pairWord ((fk u).drop ((fl u).length * (fm u).length)) []))
    (fun st u => hashRowsStep (unaryWord (fm u).length) (fx u) st)
    ⟨wfl⟩ hinit hstep
    (fun u st => ∃ rL rA rB acc, st = pairWord (pairWord rL rA) (pairWord rB acc) ∧
      rL.length + acc.length = (fl u).length ∧ rA.length ≤ (fk u).length ∧ rB.length ≤ (fk u).length)
    C D
    (fun u => ⟨unaryWord (fl u).length, fk u, (fk u).drop ((fl u).length * (fm u).length), [],
      rfl, by simp [unaryWord_length], le_rfl, by simp⟩)
    (fun u st hinv => by
      rcases hinv with ⟨rL, rA, rB, acc, rfl, hLacc, hA, hB⟩
      have hpos : 1 ≤ u.length + 1 := Nat.succ_pos u.length
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hpos
      have hkD : (fk u).length ≤ wfk.coeff * (u.length + 1) ^ D :=
        le_trans (wfk.len_le u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hpos (Nat.le_max_right _ _)))
      have hlD : (fl u).length ≤ wfl.coeff * (u.length + 1) ^ D :=
        le_trans (wfl.len_le u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hpos (Nat.le_max_left _ _)))
      have hbd : (pairWord (pairWord rL rA) (pairWord rB acc)).length ≤
          C * (u.length + 1) ^ D := by
        rw [pairWord_length, pairWord_length, pairWord_length]
        have h4 : 4 * rL.length + 2 * rA.length + 2 * rB.length + acc.length + 4 ≤
            5 * (fl u).length + 4 * (fk u).length + 4 := by omega
        calc
          2 * (2 * rL.length + rA.length + 1) + (2 * rB.length + acc.length + 1) + 1
              = 4 * rL.length + 2 * rA.length + 2 * rB.length + acc.length + 4 := by ring
          _ ≤ 5 * (fl u).length + 4 * (fk u).length + 4 := h4
          _ ≤ 5 * (wfl.coeff * (u.length + 1) ^ D) + 4 * (wfk.coeff * (u.length + 1) ^ D) +
                4 * (u.length + 1) ^ D := by
              have h5l := Nat.mul_le_mul_left 5 hlD
              have h4k := Nat.mul_le_mul_left 4 hkD
              omega
          _ = C * (u.length + 1) ^ D := by simp only [C]; ring
      refine ⟨hbd, ?_⟩
      cases rL with
      | nil =>
          exact ⟨[], rA, rB, acc, by simp [hashRowsStep, fstWord_pairWord], hLacc, hA, hB⟩
      | cons c cs =>
          have hstep_c : hashRowsStep (unaryWord (fm u).length) (fx u)
                (pairWord (pairWord (c :: cs) rA) (pairWord rB acc)) =
              pairWord (pairWord cs (rA.drop (fm u).length))
                (pairWord rB.tail
                  (xor (innerProdGF2 (rA.take (fm u).length) (fx u)) (rB.headD false) :: acc)) := by
            simp [hashRowsStep, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq,
              unaryWord_length]
          rw [hstep_c]
          refine ⟨cs, rA.drop (fm u).length, rB.tail, _, rfl, ?_,
            le_trans (by simp) hA, le_trans (by simp) hB⟩
          simp only [List.length_cons] at hLacc ⊢; omega)
  exact (core_revWord (core_snd_of (core_snd_of hloop))).of_eq fun u => by
    rw [repeat_hashRowsStep (fm u).length (fx u) (fl u).length
      (unaryWord (fl u).length) (fk u) ((fk u).drop ((fl u).length * (fm u).length)) []
      (unaryWord_length _)]
    change ((List.ofFn fun i : Fin (fl u).length => _).reverse).reverse = _
    rw [List.reverse_reverse]
    simp only [evalAffineHashWord]
    apply congrArg List.ofFn
    funext i
    simp [List.drop_drop]


/-- Canonical equivalence splitting a `(k + 1)`-tuple of `s`-bit coins into `Fin (2 ^ ((k + 1) * s))`. -/
def tupleCoinEquiv (k s : Nat) : Fin (2 ^ (k * s)) ≃ (Fin k → Fin (2 ^ s)) :=
  match k with
  | 0 =>
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => ⟨0, by simp⟩
        left_inv := fun i => Fin.ext (by
          have hi : i.val < 1 := by simpa using i.isLt
          simp; omega)
        right_inv := fun f => funext fun j => Fin.elim0 j }
  | k + 1 =>
      have heq : (k + 1) * s = s + k * s := by ring
      (finCongr (by rw [heq])).trans <|
        (joinEquiv s (k * s)).symm.trans <|
          (Equiv.prodCongr (Equiv.refl _) (tupleCoinEquiv k s)).trans
            { toFun := fun p => Fin.cons p.1 p.2
              invFun := fun f => (f 0, fun j => f j.succ)
              left_inv := fun ⟨a, f⟩ => by ext <;> simp
              right_inv := fun f => by
                funext j; cases j using Fin.cases with | zero => simp | succ j' => simp }


/-! ## Section 5: Pure-Rational Independent-Trial Tail Bounds and `AM` Calculus -/

/-- Exact rational exponential-moment tail bound for `N` i.i.d. uniform trials over `Fin M`
(`M > 0`): if `P : Fin M → Bool` holds on at most a fraction `pHi` of `Fin M`, then for any
`lam ≥ 1` and threshold `K : Nat`, the fraction of tuples `v : Fin N → Fin M` with at least `K`
hits of `P` is at most `(1 + (lam - 1) * pHi) ^ N / lam ^ K`. -/
theorem indep_bernoulli_tail {M N K : Nat} (hM : 0 < M) (P : Fin M → Bool)
    {pHi lam : ℚ} (hlam : 1 ≤ lam)
    (hp : ((Finset.univ.filter (fun c : Fin M => P c = true)).card : ℚ) / (M : ℚ) ≤ pHi) :
    ((Finset.univ.filter (fun v : Fin N → Fin M =>
        K ≤ (Finset.univ.filter (fun j : Fin N => P (v j) = true)).card)).card : ℚ) /
      ((M : ℚ) ^ N) ≤ (1 + (lam - 1) * pHi) ^ N / lam ^ K := by
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hMNpos : (0 : ℚ) < (M : ℚ) ^ N := by positivity
  have hlamPos : (0 : ℚ) < lam := by linarith
  have hlamKpos : (0 : ℚ) < lam ^ K := by positivity
  let hitCount (v : Fin N → Fin M) : Nat :=
    (Finset.univ.filter (fun j : Fin N => P (v j) = true)).card
  -- Step 1: Exact factorization of `∑ v, lam ^ (hitCount v)` via `Fintype.prod_sum`.
  have hpow_eq : ∀ v : Fin N → Fin M,
      lam ^ (hitCount v) = ∏ j : Fin N, if P (v j) = true then lam else 1 := by
    intro v
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hmgf : (∑ v : Fin N → Fin M, lam ^ (hitCount v)) =
      (∑ c : Fin M, if P c = true then lam else 1) ^ N := by
    simp_rw [hpow_eq]
    rw [← Fintype.prod_sum (fun (_ : Fin N) (c : Fin M) => if P c = true then lam else 1)]
    simp [Finset.prod_const]
  -- Step 2: Upper bound the single-trial factor by `M * (1 + (lam - 1) * pHi)`.
  have h1 : (∑ c : Fin M, if P c = true then lam else (1 : ℚ)) ≤
      (M : ℚ) * (1 + (lam - 1) * pHi) := by
    have hsplit : (∑ c : Fin M, if P c = true then lam else (1 : ℚ)) =
        ((Finset.univ.filter (fun c : Fin M => P c = true)).card : ℚ) * (lam - 1) + (M : ℚ) := by
      have hterm : ∀ c : Fin M, (if P c = true then lam else (1 : ℚ)) =
          (if P c = true then lam - 1 else 0) + 1 := fun c => by
        cases P c <;> simp
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [hsplit]
    have hp' : ((Finset.univ.filter (fun c : Fin M => P c = true)).card : ℚ) ≤ (M : ℚ) * pHi := by
      rw [div_le_iff₀ hMpos] at hp; linarith
    have hmul := mul_le_mul_of_nonneg_right hp' (by linarith : (0 : ℚ) ≤ lam - 1)
    linarith
  have hsum_nonneg : (0 : ℚ) ≤ ∑ c : Fin M, if P c = true then lam else (1 : ℚ) :=
    Finset.sum_nonneg fun c _ => by split_ifs <;> linarith
  have hmgf_le : (∑ v : Fin N → Fin M, lam ^ (hitCount v)) ≤
      (M : ℚ) ^ N * (1 + (lam - 1) * pHi) ^ N := by
    rw [hmgf, ← mul_pow]
    exact pow_le_pow_left₀ hsum_nonneg h1 N
  -- Step 3: Markov inequality `lam^K * |{v : K ≤ hitCount v}| ≤ ∑ v, lam^(hitCount v)`.
  have hmarkov : lam ^ K * ((Finset.univ.filter (fun v : Fin N → Fin M =>
      K ≤ hitCount v)).card : ℚ) ≤ ∑ v : Fin N → Fin M, lam ^ (hitCount v) := by
    calc
      lam ^ K * ((Finset.univ.filter (fun v : Fin N → Fin M => K ≤ hitCount v)).card : ℚ)
          = ∑ _v ∈ Finset.univ.filter (fun v : Fin N → Fin M => K ≤ hitCount v), lam ^ K := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin N → Fin M => K ≤ hitCount v),
            lam ^ (hitCount v) := by
            refine Finset.sum_le_sum fun v hv => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact pow_le_pow_right₀ hlam hv
      _ ≤ ∑ v : Fin N → Fin M, lam ^ (hitCount v) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  have hcomb := le_trans hmarkov hmgf_le
  rw [div_le_div_iff₀ hMNpos hlamKpos]
  nlinarith

/-- Specialization of `indep_bernoulli_tail` for `p ≤ 1/3`, `N = 2 * n`, `K = n`:
failure probability is at most `(8 / 9) ^ n`. -/
theorem indep_tail_third {M n : Nat} (hM : 0 < M) (P : Fin M → Bool)
    (hp : ((Finset.univ.filter (fun c : Fin M => P c = true)).card : ℚ) / (M : ℚ) ≤ (1 : ℚ) / 3) :
    ((Finset.univ.filter (fun v : Fin (2 * n) → Fin M =>
        n ≤ (Finset.univ.filter (fun j : Fin (2 * n) => P (v j) = true)).card)).card : ℚ) /
      ((M : ℚ) ^ (2 * n)) ≤ ((8 : ℚ) / 9) ^ n := by
  have h := indep_bernoulli_tail (N := 2 * n) (K := n) hM P (pHi := 1 / 3) (lam := 2)
    (by norm_num) hp
  have halg : (1 + (2 - 1) * ((1 : ℚ) / 3)) ^ (2 * n) / (2 : ℚ) ^ n = ((8 : ℚ) / 9) ^ n := by
    rw [pow_mul, ← div_pow]; congr 1; norm_num
  linarith

/-- Concrete geometric decay: `((8 : ℚ) / 9) ^ (6 * B) ≤ 1 / (2 ^ B : ℚ)` for all `B : Nat`. -/
theorem eight_ninths_pow_six_le (B : Nat) :
    ((8 : ℚ) / 9) ^ (6 * B) ≤ (1 : ℚ) / (2 ^ B : ℚ) := by
  have h6 : ((8 : ℚ) / 9) ^ 6 ≤ (1 : ℚ) / 2 := by norm_num
  calc
    ((8 : ℚ) / 9) ^ (6 * B) = (((8 : ℚ) / 9) ^ 6) ^ B := by rw [pow_mul]
    _ ≤ ((1 : ℚ) / 2) ^ B := pow_le_pow_left₀ (by positivity) h6 B
    _ = (1 : ℚ) / (2 ^ B : ℚ) := by rw [one_div_pow]

/-- Specialization of `indep_bernoulli_tail` for `p ≤ 1/4`, `N = 8 * n`, `K = 3 * n`:
tail probability is at most `(3 / 4) ^ n`. -/
theorem indep_tail_quarter {M n : Nat} (hM : 0 < M) (P : Fin M → Bool)
    (hp : ((Finset.univ.filter (fun c : Fin M => P c = true)).card : ℚ) / (M : ℚ) ≤ (1 : ℚ) / 4) :
    ((Finset.univ.filter (fun v : Fin (8 * n) → Fin M =>
        3 * n ≤ (Finset.univ.filter (fun j : Fin (8 * n) => P (v j) = true)).card)).card : ℚ) /
      ((M : ℚ) ^ (8 * n)) ≤ ((3 : ℚ) / 4) ^ n := by
  have h := indep_bernoulli_tail (N := 8 * n) (K := 3 * n) hM P (pHi := 1 / 4) (lam := 2)
    (by norm_num) hp
  have h1 : (1 + (2 - 1) * ((1 : ℚ) / 4)) ^ 8 / (2 : ℚ) ^ 3 ≤ (3 : ℚ) / 4 := by norm_num
  calc
    _ ≤ (1 + (2 - 1) * ((1 : ℚ) / 4)) ^ (8 * n) / (2 : ℚ) ^ (3 * n) := h
    _ = ((1 + (2 - 1) * ((1 : ℚ) / 4)) ^ 8 / (2 : ℚ) ^ 3) ^ n := by
          rw [pow_mul, pow_mul, ← div_pow]
    _ ≤ ((3 : ℚ) / 4) ^ n := pow_le_pow_left₀ (by positivity) h1 n

/-- Specialization of `indep_bernoulli_tail` for `p ≤ 1/2`, `N = 8 * n`, `K = 5 * n`:
tail probability is at most `(5 / 6) ^ n`. -/
theorem indep_tail_half {M n : Nat} (hM : 0 < M) (P : Fin M → Bool)
    (hp : ((Finset.univ.filter (fun c : Fin M => P c = true)).card : ℚ) / (M : ℚ) ≤ (1 : ℚ) / 2) :
    ((Finset.univ.filter (fun v : Fin (8 * n) → Fin M =>
        5 * n ≤ (Finset.univ.filter (fun j : Fin (8 * n) => P (v j) = true)).card)).card : ℚ) /
      ((M : ℚ) ^ (8 * n)) ≤ ((5 : ℚ) / 6) ^ n := by
  have h := indep_bernoulli_tail (N := 8 * n) (K := 5 * n) hM P (pHi := 1 / 2) (lam := 2)
    (by norm_num) hp
  have h1 : (1 + (2 - 1) * ((1 : ℚ) / 2)) ^ 8 / (2 : ℚ) ^ 5 ≤ (5 : ℚ) / 6 := by norm_num
  calc
    _ ≤ (1 + (2 - 1) * ((1 : ℚ) / 2)) ^ (8 * n) / (2 : ℚ) ^ (5 * n) := h
    _ = ((1 + (2 - 1) * ((1 : ℚ) / 2)) ^ 8 / (2 : ℚ) ^ 5) ^ n := by
          rw [pow_mul, pow_mul, ← div_pow]
    _ ≤ ((5 : ℚ) / 6) ^ n := pow_le_pow_left₀ (by positivity) h1 n

/-- Concrete geometric decay: `(3 / 4) ^ (4 * B) ≤ 1 / 2 ^ B` and `(5 / 6) ^ (4 * B) ≤ 1 / 2 ^ B`. -/
theorem five_sixths_pow_four_le (B : Nat) :
    ((5 : ℚ) / 6) ^ (4 * B) ≤ (1 : ℚ) / (2 ^ B : ℚ) := by
  have h4 : ((5 : ℚ) / 6) ^ 4 ≤ (1 : ℚ) / 2 := by norm_num
  calc
    ((5 : ℚ) / 6) ^ (4 * B) = (((5 : ℚ) / 6) ^ 4) ^ B := by rw [pow_mul]
    _ ≤ ((1 : ℚ) / 2) ^ B := pow_le_pow_left₀ (by positivity) h4 B
    _ = (1 : ℚ) / (2 ^ B : ℚ) := by rw [one_div_pow]

/-- Concrete geometric decay: `(3 / 4) ^ (4 * B) ≤ 1 / 2 ^ B`. -/
theorem three_quarters_pow_four_le (B : Nat) :
    ((3 : ℚ) / 4) ^ (4 * B) ≤ (1 : ℚ) / (2 ^ B : ℚ) := by
  have h4 : ((3 : ℚ) / 4) ^ 4 ≤ (1 : ℚ) / 2 := by norm_num
  calc
    ((3 : ℚ) / 4) ^ (4 * B) = (((3 : ℚ) / 4) ^ 4) ^ B := by rw [pow_mul]
    _ ≤ ((1 : ℚ) / 2) ^ B := pow_le_pow_left₀ (by positivity) h4 B
    _ = (1 : ℚ) / (2 ^ B : ℚ) := by rw [one_div_pow]

/-- Specialization of `indep_bernoulli_tail` for `p ≤ 1/32`, `N = 16 * n`, `K = n`:
tail probability is at most `(7 / 8) ^ n`. -/
theorem indep_tail_one_32 {M n : Nat} (hM : 0 < M) (P : Fin M → Bool)
    (hp : ((Finset.univ.filter (fun c : Fin M => P c = true)).card : ℚ) / (M : ℚ) ≤ (1 : ℚ) / 32) :
    ((Finset.univ.filter (fun v : Fin (16 * n) → Fin M =>
        n ≤ (Finset.univ.filter (fun j : Fin (16 * n) => P (v j) = true)).card)).card : ℚ) /
      ((M : ℚ) ^ (16 * n)) ≤ ((7 : ℚ) / 8) ^ n := by
  have h := indep_bernoulli_tail (N := 16 * n) (K := n) hM P (pHi := 1 / 32) (lam := 2)
    (by norm_num) hp
  have h1 : (1 + (2 - 1) * ((1 : ℚ) / 32)) ^ 16 / (2 : ℚ) ≤ (7 : ℚ) / 8 := by norm_num
  calc
    _ ≤ (1 + (2 - 1) * ((1 : ℚ) / 32)) ^ (16 * n) / (2 : ℚ) ^ n := h
    _ = ((1 + (2 - 1) * ((1 : ℚ) / 32)) ^ 16 / (2 : ℚ)) ^ n := by rw [pow_mul, ← div_pow]
    _ ≤ ((7 : ℚ) / 8) ^ n := pow_le_pow_left₀ (by positivity) h1 n

/-- Specialization of `indep_bernoulli_tail` for `p ≤ 7/8`, `N = 16 * n`, `K = 15 * n`:
tail probability is at most `(15 / 16) ^ n`. -/
theorem indep_tail_seven_8 {M n : Nat} (hM : 0 < M) (P : Fin M → Bool)
    (hp : ((Finset.univ.filter (fun c : Fin M => P c = true)).card : ℚ) / (M : ℚ) ≤ (7 : ℚ) / 8) :
    ((Finset.univ.filter (fun v : Fin (16 * n) → Fin M =>
        15 * n ≤ (Finset.univ.filter (fun j : Fin (16 * n) => P (v j) = true)).card)).card : ℚ) /
      ((M : ℚ) ^ (16 * n)) ≤ ((15 : ℚ) / 16) ^ n := by
  have h := indep_bernoulli_tail (N := 16 * n) (K := 15 * n) hM P (pHi := 7 / 8) (lam := 10 / 9)
    (by norm_num) hp
  have h1 : (1 + ((10 : ℚ) / 9 - 1) * ((7 : ℚ) / 8)) ^ 16 / ((10 : ℚ) / 9) ^ 15 ≤
      (15 : ℚ) / 16 := by norm_num
  calc
    _ ≤ (1 + ((10 : ℚ) / 9 - 1) * ((7 : ℚ) / 8)) ^ (16 * n) / ((10 : ℚ) / 9) ^ (15 * n) := h
    _ = ((1 + ((10 : ℚ) / 9 - 1) * ((7 : ℚ) / 8)) ^ 16 / ((10 : ℚ) / 9) ^ 15) ^ n := by
          rw [pow_mul, pow_mul, ← div_pow]
    _ ≤ ((15 : ℚ) / 16) ^ n := pow_le_pow_left₀ (by positivity) h1 n

/-- `wordOfFin` is invariant under `finCongr` across equal bit lengths. -/
theorem wordOfFin_finCongr {a b : Nat} (h : a = b) (i : Fin (2 ^ a)) :
    wordOfFin b (finCongr (by rw [h]) i) = wordOfFin a i := by
  subst h; rfl

/-- Cardinality of a `Fin a` filter depending only on `.val` is invariant under `a = b`. -/
theorem finFilter_card_congr {a b : Nat} (h : a = b) (P : Nat → Bool) :
    (Finset.univ.filter (fun j : Fin a => P j.val = true)).card =
      (Finset.univ.filter (fun j : Fin b => P j.val = true)).card := by
  subst h; rfl

/-- Singleton-word equality for `decide (t ≤ |filter Fin a|)` across `a = b`, `t₁ = t₂`, and
pointwise-equal predicates (avoids `Decidable` `whnf`). -/
theorem decide_le_finFilter_congr {a b t₁ t₂ : Nat} {P Q : Nat → Bool}
    (hab : a = b) (ht : t₁ = t₂) (hPQ : ∀ k, P k = Q k) :
    [decide (t₁ ≤ (Finset.univ.filter (fun j : Fin a => P j.val = true)).card)] =
      [decide (t₂ ≤ (Finset.univ.filter (fun j : Fin b => Q j.val = true)).card)] := by
  subst hab; subst ht
  have h : P = Q := funext hPQ
  subst h; rfl

/-- Helper: word-level slicing of `tupleCoinEquiv t m u j` equals `sliceChunk (wordOfFin (t * m) u) (j * m) m`. -/
theorem wordOfFin_tupleCoinEquiv (t m : Nat) (u : Fin (2 ^ (t * m))) (j : Fin t) :
    wordOfFin m (tupleCoinEquiv t m u j) = sliceChunk (wordOfFin (t * m) u) (j.val * m) m := by
  induction t with
  | zero => exact Fin.elim0 j
  | succ t ih =>
      simp only [tupleCoinEquiv]
      let u' : Fin (2 ^ (m + t * m)) := finCongr (by rw [Nat.succ_mul, Nat.add_comm]) u
      let p := splitFin m (t * m) u'
      have hw : wordOfFin ((t + 1) * m) u = wordOfFin m p.1 ++ wordOfFin (t * m) p.2 := by
        have h1 : wordOfFin (m + t * m) u' = wordOfFin ((t + 1) * m) u :=
          wordOfFin_finCongr (by rw [Nat.succ_mul, Nat.add_comm]) u
        rw [← h1, ← joinFin_splitFin m (t * m) u', wordOfFin_joinFin]
      cases j using Fin.cases with
      | zero =>
          change wordOfFin m p.1 = sliceChunk (wordOfFin ((t + 1) * m) u) (0 * m) m
          simp only [Nat.zero_mul, sliceChunk, List.drop_zero, hw]
          rw [List.take_left' (wordOfFin_length m p.1)]
      | succ j' =>
          change wordOfFin m (tupleCoinEquiv t m p.2 j') =
            sliceChunk (wordOfFin ((t + 1) * m) u) ((j'.val + 1) * m) m
          simp only [sliceChunk, hw]
          rw [show (j'.val + 1) * m = m + j'.val * m by ring, ← List.drop_drop,
            List.drop_left' (wordOfFin_length m p.1)]
          exact ih p.2 j'

/-- Helper: counts in unary how many of `N` parallel slices of `(cW, wW)` satisfy `V(x, c_j, w_j)`,
tracking remaining steps `remN` so the state length invariant `remN.length + acc.length ≤ N` holds
inductively on every step. -/
private def parCountStep (V : Lang) (rU mU x st : Word) : Word :=
  let remN := fstWord (fstWord st)
  let remC := sndWord (fstWord st)
  let remW := fstWord (sndWord st)
  let acc := sndWord (sndWord st)
  if remN.isEmpty then st
  else
    let cj := takeUnaryW rU remC
    let wj := takeUnaryW mU remW
    let ok := V (pairWord (pairWord x cj) wj)
    pairWord (pairWord remN.tail (dropUnaryW rU remC))
      (pairWord (dropUnaryW mU remW) (if ok then true :: acc else acc))

private theorem repeat_parCountStep (V : Lang) (r m : Nat) (x : Word) :
    ∀ (N : Nat) (remN remC remW acc : Word), remN.length = N →
      Nat.repeat (parCountStep V (unaryWord r) (unaryWord m) x) N
        (pairWord (pairWord remN remC) (pairWord remW acc)) =
      pairWord (pairWord [] (remC.drop (N * r)))
        (pairWord (remW.drop (N * m))
          (List.replicate
            (Finset.univ.filter (fun j : Fin N =>
              V (pairWord (pairWord x (sliceChunk remC (j.val * r) r))
                (sliceChunk remW (j.val * m) m)) = true)).card true ++ acc)) := by
  intro N
  induction N with
  | zero =>
      intro remN remC remW acc hlen
      cases remN with
      | nil => simp [Nat.repeat]
      | cons _ _ => simp at hlen
  | succ N ih =>
      intro remN remC remW acc hlen
      cases remN with
      | nil => simp at hlen
      | cons b rest =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hsucc : ∀ {α : Type} (f : α → α) (n : Nat) (a : α),
              Nat.repeat f (n + 1) a = Nat.repeat f n (f a) := by
            intro α f n
            induction n with
            | zero => intro a; rfl
            | succ n ihn => intro a; exact congrArg f (ihn a)
          rw [hsucc (parCountStep V (unaryWord r) (unaryWord m) x) N]
          have h1 : parCountStep V (unaryWord r) (unaryWord m) x
              (pairWord (pairWord (b :: rest) remC) (pairWord remW acc)) =
              pairWord (pairWord rest (remC.drop r))
                (pairWord (remW.drop m)
                  (if V (pairWord (pairWord x (remC.take r)) (remW.take m)) = true
                   then true :: acc else acc)) := by
            simp [parCountStep, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq,
              unaryWord_length]
          rw [h1, ih rest (remC.drop r) (remW.drop m) _ hlen]
          simp only [List.drop_drop]
          have hdropR : r + N * r = (N + 1) * r := by ring
          have hdropM : m + N * m = (N + 1) * m := by ring
          rw [hdropR, hdropM]
          congr 2
          let S1 := Finset.univ.filter (fun j : Fin (N + 1) =>
            V (pairWord (pairWord x (sliceChunk remC (j.val * r) r))
              (sliceChunk remW (j.val * m) m)) = true)
          let S0 := Finset.univ.filter (fun j : Fin N =>
            V (pairWord (pairWord x (sliceChunk (remC.drop r) (j.val * r) r))
              (sliceChunk (remW.drop m) (j.val * m) m)) = true)
          have hcard : S1.card = S0.card +
              if V (pairWord (pairWord x (remC.take r)) (remW.take m)) = true then 1 else 0 := by
            have hsp : S1 = S0.image Fin.succ ∪
                (if V (pairWord (pairWord x (remC.take r)) (remW.take m)) = true then {0} else ∅) := by
              ext j
              cases j using Fin.cases with
              | zero =>
                  have hnot : ¬∃ a ∈ S0, a.succ = 0 := by
                    rintro ⟨a, _, ha⟩; exact Fin.succ_ne_zero a ha
                  have h0L : (0 : Fin (N + 1)) ∈ S1 ↔
                      V (pairWord (pairWord x (remC.take r)) (remW.take m)) = true := by
                    dsimp only [S1]
                    rw [Finset.mem_filter]
                    simp only [Finset.mem_univ, true_and, Fin.val_zero, Nat.zero_mul,
                      sliceChunk, List.drop_zero]
                  rw [h0L, Finset.mem_union, Finset.mem_image]
                  simp only [hnot, false_or]
                  cases V (pairWord (pairWord x (remC.take r)) (remW.take m)) <;> simp
              | succ j' =>
                  have hne : j'.succ ≠ 0 := Fin.succ_ne_zero j'
                  have hsL : j'.succ ∈ S1 ↔ j' ∈ S0 := by
                    dsimp only [S1, S0]
                    rw [Finset.mem_filter, Finset.mem_filter]
                    simp only [Finset.mem_univ, true_and, Fin.val_succ, sliceChunk, List.drop_drop,
                      show r + j'.val * r = (j'.val + 1) * r by ring,
                      show m + j'.val * m = (j'.val + 1) * m by ring]
                  rw [hsL, Finset.mem_union, Finset.mem_image]
                  cases V (pairWord (pairWord x (remC.take r)) (remW.take m)) <;>
                    simp [hne, Fin.succ_inj]
            have hdisj : Disjoint (S0.image Fin.succ)
                (if V (pairWord (pairWord x (remC.take r)) (remW.take m)) = true then {0} else ∅) := by
              rw [Finset.disjoint_left]
              intro j h1 h2
              rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
              split_ifs at h2 with h0
              · simp only [Finset.mem_singleton] at h2; exact Fin.succ_ne_zero a h2
              · simp at h2
            rw [hsp, Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ (Fin.succ_injective N)]
            split_ifs <;> simp
          rw [hcard]
          split_ifs with h0
          · rw [List.replicate_add, List.replicate_one, List.append_assoc, List.singleton_append]
          · simp only [Nat.add_zero]; rfl

/-- Certified `CorePolyTimeFn` parallel majority threshold verifier for `N` copies of `V`. -/
theorem core_parCountGe {V : Lang} (hV : PClass V) {fN fT fr fm fx fc fw : Word → Word}
    (hfN : CorePolyTimeFn fN) (hfT : CorePolyTimeFn fT)
    (hfr : CorePolyTimeFn fr) (hfm : CorePolyTimeFn fm)
    (hfx : CorePolyTimeFn fx) (hfc : CorePolyTimeFn fc) (hfw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u =>
      [decide ((fT u).length ≤
        (Finset.univ.filter (fun j : Fin (fN u).length =>
          V (pairWord (pairWord (fx u) (sliceChunk (fc u) (j.val * (fr u).length) (fr u).length))
            (sliceChunk (fw u) (j.val * (fm u).length) (fm u).length)) = true)).card)]) := by
  have hst := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hremN := core_fst_of (core_fst_of hst)
  have hremC := core_snd_of (core_fst_of hst)
  have hremW := core_fst_of (core_snd_of hst)
  have hacc := core_snd_of (core_snd_of hst)
  have hrU := core_comp (core_toUnaryLen hfr) hu
  have hmU := core_comp (core_toUnaryLen hfm) hu
  have hcj := core_takeUnaryW hrU hremC
  have hwj := core_takeUnaryW hmU hremW
  have hok := core_comp hV (core_pair (core_pair (core_comp hfx hu) hcj) hwj)
  have hstep : CorePolyTimeFn (fun p =>
      parCountStep V (unaryWord (fr (sndWord (sndWord p))).length)
        (unaryWord (fm (sndWord (sndWord p))).length)
        (fx (sndWord (sndWord p))) (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hremN) hst
      (core_pair (core_pair (core_tailW_of hremN) (core_dropUnaryW hrU hremC))
        (core_pair (core_dropUnaryW hmU hremW)
          (core_iteBool hok (core_consBit_of hacc true) hacc)))).of_eq fun p => by
            simp only [parCountStep, List.isEmpty_iff]
  rcases hfN with ⟨wN⟩
  rcases hfc with ⟨wC⟩
  rcases hfw with ⟨wW⟩
  let D := max wN.deg (max wC.deg wW.deg)
  let C := 4 * wN.coeff + 2 * wC.coeff + 2 * wW.coeff + 4
  have hloop := @core_loopN_bounded fN
    (fun u => pairWord (pairWord (fN u) (fc u)) (pairWord (fw u) []))
    (fun st u => parCountStep V (unaryWord (fr u).length) (unaryWord (fm u).length) (fx u) st)
    ⟨wN⟩ (core_pair (core_pair ⟨wN⟩ ⟨wC⟩) (core_pair ⟨wW⟩ (core_const []))) hstep
    (fun u st => ∃ rN rc rw_ acc, st = pairWord (pairWord rN rc) (pairWord rw_ acc) ∧
      rN.length + acc.length ≤ (fN u).length ∧ rc.length ≤ (fc u).length ∧ rw_.length ≤ (fw u).length)
    C D
    (fun u => ⟨fN u, fc u, fw u, [], rfl, by simp, le_rfl, le_rfl⟩)
    (fun u st ⟨rN, rc, rw_, acc, hst_eq, hNacc, hrc, hrw⟩ => by
      subst hst_eq
      have hp : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hp
      have hNle : (fN u).length ≤ wN.coeff * (u.length + 1) ^ D :=
        le_trans (wN.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (Nat.le_max_left _ _)))
      have hCle : (fc u).length ≤ wC.coeff * (u.length + 1) ^ D :=
        le_trans (wC.len_le u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hp (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
      have hWle : (fw u).length ≤ wW.coeff * (u.length + 1) ^ D :=
        le_trans (wW.len_le u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hp (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      have hbd : (pairWord (pairWord rN rc) (pairWord rw_ acc)).length ≤ C * (u.length + 1) ^ D := by
        rw [pairWord_length, pairWord_length, pairWord_length]
        have h4n := Nat.mul_le_mul_left 4 hNle
        have h2c := Nat.mul_le_mul_left 2 hCle
        have h2w := Nat.mul_le_mul_left 2 hWle
        have h4 : 2 * (2 * rN.length + rc.length + 1) + (2 * rw_.length + acc.length + 1) + 1 ≤
            4 * (fN u).length + 2 * (fc u).length + 2 * (fw u).length + 4 := by omega
        calc
          2 * (2 * rN.length + rc.length + 1) + (2 * rw_.length + acc.length + 1) + 1
              ≤ 4 * (fN u).length + 2 * (fc u).length + 2 * (fw u).length + 4 := h4
          _ ≤ 4 * (wN.coeff * (u.length + 1) ^ D) + 2 * (wC.coeff * (u.length + 1) ^ D) +
                2 * (wW.coeff * (u.length + 1) ^ D) + 4 * (u.length + 1) ^ D := by omega
          _ = C * (u.length + 1) ^ D := by simp only [C]; ring
      refine ⟨hbd, ?_⟩
      cases rN with
      | nil =>
          exact ⟨[], rc, rw_, acc, by simp [parCountStep, fstWord_pairWord], hNacc, hrc, hrw⟩
      | cons b rest =>
          have hstep_c : parCountStep V (unaryWord (fr u).length) (unaryWord (fm u).length) (fx u)
              (pairWord (pairWord (b :: rest) rc) (pairWord rw_ acc)) =
              pairWord (pairWord rest (rc.drop (fr u).length))
                (pairWord (rw_.drop (fm u).length)
                  (if V (pairWord (pairWord (fx u) (rc.take (fr u).length))
                      (rw_.take (fm u).length)) = true
                   then true :: acc else acc)) := by
            simp [parCountStep, fstWord_pairWord, sndWord_pairWord, takeUnaryW_eq, dropUnaryW_eq,
              unaryWord_length]
          rw [hstep_c]
          refine ⟨rest, rc.drop (fr u).length, rw_.drop (fm u).length, _, rfl, ?_,
            le_trans (by simp) hrc, le_trans (by simp) hrw⟩
          split_ifs <;> simp only [List.length_cons] at hNacc ⊢ <;> omega)
  exact (core_unaryLeW hfT (core_snd_of (core_snd_of hloop))).of_eq fun u => by
    rw [unaryLeW_eq, repeat_parCountStep V (fr u).length (fm u).length (fx u) (fN u).length
      (fN u) (fc u) (fw u) [] rfl, sndWord_pairWord, sndWord_pairWord, List.append_nil,
      List.length_replicate]

/-- **Promise `AM` Parallel Amplification (`am_amplify_promise`):**
Given any `PClass` verifier `V` with coin/witness bounds `(r, m)` and any polynomial decay `B`,
there exist `(r', m', V')` (`PClass V'`) such that on every input `x`:
- if `2/3 ≤ acceptFrac R x (r(|x|))` then `1 - 1 / 2^(B(|x|) + 1) ≤ acceptFrac R' x (r'(|x|))`,
- if `acceptFrac R x (r(|x|)) ≤ 1/3` then `acceptFrac R' x (r'(|x|)) ≤ 1 / 2^(B(|x|) + 1)`. -/
theorem am_amplify_promise (r m : PolyExpr) {V : Lang} (hV : PClass V) (B : PolyExpr) :
    ∃ (r' m' : PolyExpr) (V' : Lang), PClass V' ∧
      (∀ n : Nat, r'.eval n = 12 * (B.eval n + 1) * r.eval n) ∧
      ∀ x : Word,
        let R : Word → Word → Bool := fun u c =>
          decide (∃ i : Fin (2 ^ m.eval u.length),
            V (pairWord (pairWord u c) (wordOfFin (m.eval u.length) i)) = true)
        let R' : Word → Word → Bool := fun u c =>
          decide (∃ i : Fin (2 ^ m'.eval u.length),
            V' (pairWord (pairWord u c) (wordOfFin (m'.eval u.length) i)) = true)
        ((2 : ℚ) / 3 ≤ acceptFrac R x (r.eval x.length) →
          1 - (1 : ℚ) / (2 ^ (B.eval x.length + 1) : ℚ) ≤ acceptFrac R' x (r'.eval x.length)) ∧
        (acceptFrac R x (r.eval x.length) ≤ (1 : ℚ) / 3 →
          acceptFrac R' x (r'.eval x.length) ≤ (1 : ℚ) / (2 ^ (B.eval x.length + 1) : ℚ)) := by
  let halfN : PolyExpr := .mul (.const 6) (.add B (.const 1))
  let fullN : PolyExpr := .mul (.const 2) halfN
  let r' : PolyExpr := .mul fullN r
  let m' : PolyExpr := .mul fullN m
  let V' : Lang := fun u =>
    let x := fstWord (fstWord u)
    let c := sndWord (fstWord u)
    let w := sndWord u
    let N := fullN.eval x.length
    let T := halfN.eval x.length
    let rL := r.eval x.length
    let mL := m.eval x.length
    decide (T ≤ (Finset.univ.filter (fun j : Fin N =>
      V (pairWord (pairWord x (sliceChunk c (j.val * rL) rL))
        (sliceChunk w (j.val * mL) mL)) = true)).card)
  have hV' : PClass V' := by
    have hx := core_fst_of core_fst
    have hc := core_snd_of core_fst
    have hw := core_snd
    have hfN := core_comp (core_polyExpr_unary fullN) hx
    have hfT := core_comp (core_polyExpr_unary halfN) hx
    have hfr := core_comp (core_polyExpr_unary r) hx
    have hfm := core_comp (core_polyExpr_unary m) hx
    refine (core_parCountGe hV hfN hfT hfr hfm hx hc hw).of_eq fun u => ?_
    exact decide_le_finFilter_congr
      (P := fun k => V (pairWord (pairWord (fstWord (fstWord u))
        (sliceChunk (sndWord (fstWord u)) (k * (unaryWord (r.eval (fstWord (fstWord u)).length)).length)
          (unaryWord (r.eval (fstWord (fstWord u)).length)).length))
        (sliceChunk (sndWord u) (k * (unaryWord (m.eval (fstWord (fstWord u)).length)).length)
          (unaryWord (m.eval (fstWord (fstWord u)).length)).length)))
      (Q := fun k => V (pairWord (pairWord (fstWord (fstWord u))
        (sliceChunk (sndWord (fstWord u)) (k * r.eval (fstWord (fstWord u)).length)
          (r.eval (fstWord (fstWord u)).length)))
        (sliceChunk (sndWord u) (k * m.eval (fstWord (fstWord u)).length)
          (m.eval (fstWord (fstWord u)).length))))
      (unaryWord_length _) (unaryWord_length _) fun k => by simp only [unaryWord_length]
  refine ⟨r', m', V', hV', fun n => by simp only [r', fullN, halfN, PolyExpr.eval]; ring, fun x => ?_⟩
  let b := B.eval x.length + 1
  let n := 6 * b
  let rL := r.eval x.length
  let mL := m.eval x.length
  let R : Word → Word → Bool := fun u c =>
    decide (∃ i : Fin (2 ^ m.eval u.length),
      V (pairWord (pairWord u c) (wordOfFin (m.eval u.length) i)) = true)
  let R' : Word → Word → Bool := fun u c =>
    decide (∃ i : Fin (2 ^ m'.eval u.length),
      V' (pairWord (pairWord u c) (wordOfFin (m'.eval u.length) i)) = true)
  have hN_eq : fullN.eval x.length = 2 * n := by simp [fullN, halfN, n, b, PolyExpr.eval]
  have hT_eq : halfN.eval x.length = n := by simp [halfN, n, b, PolyExpr.eval]
  have hr'_eq : r'.eval x.length = 2 * n * rL := by
    simp [r', rL, hN_eq, PolyExpr.eval]
  have hm'_eq : m'.eval x.length = 2 * n * mL := by
    simp [m', mL, hN_eq, PolyExpr.eval]
  have hV'_iff : ∀ (cW wW : Word),
      V' (pairWord (pairWord x cW) wW) = true ↔
        n ≤ (Finset.univ.filter (fun j : Fin (2 * n) =>
          V (pairWord (pairWord x (sliceChunk cW (j.val * rL) rL))
            (sliceChunk wW (j.val * mL) mL)) = true)).card := by
    intro cW wW
    have h1 : [V' (pairWord (pairWord x cW) wW)] =
        [decide (n ≤ (Finset.univ.filter (fun j : Fin (2 * n) =>
          V (pairWord (pairWord x (sliceChunk cW (j.val * rL) rL))
            (sliceChunk wW (j.val * mL) mL)) = true)).card)] :=
      decide_le_finFilter_congr
        (P := fun k => V (pairWord (pairWord (fstWord (fstWord (pairWord (pairWord x cW) wW)))
          (sliceChunk (sndWord (fstWord (pairWord (pairWord x cW) wW)))
            (k * r.eval (fstWord (fstWord (pairWord (pairWord x cW) wW))).length)
            (r.eval (fstWord (fstWord (pairWord (pairWord x cW) wW))).length)))
          (sliceChunk (sndWord (pairWord (pairWord x cW) wW))
            (k * m.eval (fstWord (fstWord (pairWord (pairWord x cW) wW))).length)
            (m.eval (fstWord (fstWord (pairWord (pairWord x cW) wW))).length))))
        (Q := fun k => V (pairWord (pairWord x (sliceChunk cW (k * rL) rL))
          (sliceChunk wW (k * mL) mL)))
        (by simp only [fstWord_pairWord, hN_eq])
        (by simp only [fstWord_pairWord, hT_eq])
        (fun k => by simp only [fstWord_pairWord, sndWord_pairWord, rL, mL])
    have h2 : V' (pairWord (pairWord x cW) wW) =
        decide (n ≤ (Finset.univ.filter (fun j : Fin (2 * n) =>
          V (pairWord (pairWord x (sliceChunk cW (j.val * rL) rL))
            (sliceChunk wW (j.val * mL) mL)) = true)).card) :=
      List.head_eq_of_cons_eq h1
    rw [h2, decide_eq_true_eq]
  -- Exact equivalence: `R' x (wordOfFin (2*n*rL) c)` iff `n ≤ #{j : R x (wordOfFin rL (c_j))}`.
  have hR'_iff : ∀ c : Fin (2 ^ (r'.eval x.length)),
      R' x (wordOfFin (r'.eval x.length) c) = true ↔
        n ≤ (Finset.univ.filter (fun j : Fin (2 * n) =>
          R x (wordOfFin rL (tupleCoinEquiv (2 * n) rL (finCongr (by rw [hr'_eq]) c) j)) =
            true)).card := by
    intro c
    let cTup := tupleCoinEquiv (2 * n) rL (finCongr (by rw [hr'_eq]) c)
    have hcSlice : ∀ j : Fin (2 * n),
        sliceChunk (wordOfFin (r'.eval x.length) c) (j.val * rL) rL = wordOfFin rL (cTup j) := by
      intro j
      have h1 := wordOfFin_tupleCoinEquiv (2 * n) rL (finCongr (by rw [hr'_eq]) c) j
      have h2 := wordOfFin_finCongr hr'_eq c
      rw [← h2, ← h1]
    simp only [R', decide_eq_true_eq]
    constructor
    · rintro ⟨wIdx, hw⟩
      rw [hV'_iff] at hw
      let wTup := tupleCoinEquiv (2 * n) mL (finCongr (by rw [hm'_eq]) wIdx)
      have hwSlice : ∀ j : Fin (2 * n),
          sliceChunk (wordOfFin (m'.eval x.length) wIdx) (j.val * mL) mL =
            wordOfFin mL (wTup j) := by
        intro j
        have h1 := wordOfFin_tupleCoinEquiv (2 * n) mL (finCongr (by rw [hm'_eq]) wIdx) j
        have h2 := wordOfFin_finCongr hm'_eq wIdx
        rw [← h2, ← h1]
      have hsub : (Finset.univ.filter (fun j : Fin (2 * n) =>
          V (pairWord (pairWord x (sliceChunk (wordOfFin (r'.eval x.length) c) (j.val * rL) rL))
            (sliceChunk (wordOfFin (m'.eval x.length) wIdx) (j.val * mL) mL)) = true)) ⊆
          Finset.univ.filter (fun j : Fin (2 * n) => R x (wordOfFin rL (cTup j)) = true) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcSlice, hwSlice] at hj ⊢
        simp only [R, decide_eq_true_eq]
        exact ⟨wTup j, hj⟩
      exact le_trans hw (Finset.card_le_card hsub)
    · intro hge
      let wTup : Fin (2 * n) → Fin (2 ^ mL) := fun j =>
        if h : ∃ i : Fin (2 ^ mL), V (pairWord (pairWord x (wordOfFin rL (cTup j)))
            (wordOfFin mL i)) = true
        then Classical.choose h else ⟨0, Nat.two_pow_pos mL⟩
      let wIdx : Fin (2 ^ (m'.eval x.length)) :=
        finCongr (by rw [hm'_eq]) ((tupleCoinEquiv (2 * n) mL).symm wTup)
      have hwSlice : ∀ j : Fin (2 * n),
          sliceChunk (wordOfFin (m'.eval x.length) wIdx) (j.val * mL) mL =
            wordOfFin mL (wTup j) := by
        intro j
        have h1 := wordOfFin_tupleCoinEquiv (2 * n) mL ((tupleCoinEquiv (2 * n) mL).symm wTup) j
        simp only [Equiv.apply_symm_apply] at h1
        have h2 := wordOfFin_finCongr hm'_eq.symm ((tupleCoinEquiv (2 * n) mL).symm wTup)
        change sliceChunk (wordOfFin (m'.eval x.length) (finCongr _ ((tupleCoinEquiv (2 * n) mL).symm wTup)))
          (j.val * mL) mL = wordOfFin mL (wTup j)
        rw [h2, ← h1]
      refine ⟨wIdx, (hV'_iff _ _).mpr ?_⟩
      have hsub : Finset.univ.filter (fun j : Fin (2 * n) => R x (wordOfFin rL (cTup j)) = true) ⊆
          Finset.univ.filter (fun j : Fin (2 * n) =>
            V (pairWord (pairWord x (sliceChunk (wordOfFin (r'.eval x.length) c) (j.val * rL) rL))
              (sliceChunk (wordOfFin (m'.eval x.length) wIdx) (j.val * mL) mL)) = true) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, decide_eq_true_eq] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcSlice, hwSlice]
        have hj' : ∃ i : Fin (2 ^ mL), V (pairWord (pairWord x (wordOfFin rL (cTup j)))
            (wordOfFin mL i)) = true := hj
        have hch : wTup j = Classical.choose hj' := by simp only [wTup, hj', ↓reduceDIte]
        rw [hch]
        exact Classical.choose_spec hj'
      exact le_trans hge (Finset.card_le_card hsub)
  let eC : Fin (2 ^ (r'.eval x.length)) ≃ (Fin (2 * n) → Fin (2 ^ rL)) :=
    (finCongr (by rw [hr'_eq])).trans (tupleCoinEquiv (2 * n) rL)
  have hpowC : ((2 ^ (r'.eval x.length) : Nat) : ℚ) = ((2 ^ rL : ℚ) ^ (2 * n)) := by
    rw [hr'_eq, Nat.mul_comm, pow_mul]; push_cast; rfl
  have hacc_eq : acceptFrac R' x (r'.eval x.length) =
      ((Finset.univ.filter (fun v : Fin (2 * n) → Fin (2 ^ rL) =>
          n ≤ (Finset.univ.filter (fun j : Fin (2 * n) => R x (wordOfFin rL (v j)) = true)).card)).card : ℚ) /
        ((2 ^ rL : ℚ) ^ (2 * n)) := by
    simp only [acceptFrac]
    rw [← show (2 ^ (r'.eval x.length) : ℚ) = ((2 ^ rL : ℚ) ^ (2 * n)) by
      have h' := hpowC; push_cast at h' ⊢; exact h']
    congr 1
    exact_mod_cast (by
      have himg : (Finset.univ.filter (fun c : Fin (2 ^ (r'.eval x.length)) =>
          R' x (wordOfFin (r'.eval x.length) c) = true)).image eC =
          Finset.univ.filter (fun v : Fin (2 * n) → Fin (2 ^ rL) =>
            n ≤ (Finset.univ.filter (fun j : Fin (2 * n) => R x (wordOfFin rL (v j)) = true)).card) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨c, hc, rfl⟩
          exact (hR'_iff c).mp hc
        · intro hv
          exact ⟨eC.symm v, (hR'_iff (eC.symm v)).mpr (by simpa [eC] using hv), eC.apply_symm_apply v⟩
      rw [← Finset.card_image_of_injective _ eC.injective, himg] :
        (Finset.univ.filter (fun c : Fin (2 ^ (r'.eval x.length)) =>
          R' x (wordOfFin (r'.eval x.length) c) = true)).card = _)
  constructor
  · intro hyes
    have hbad : ((Finset.univ.filter (fun c : Fin (2 ^ rL) =>
        (!R x (wordOfFin rL c)) = true)).card : ℚ) / ((2 ^ rL : Nat) : ℚ) ≤ (1 : ℚ) / 3 := by
      have hnot := acceptFrac_not R x rL
      have h1 : acceptFrac (fun u c => !R u c) x rL ≤ (1 : ℚ) / 3 := by linarith
      simpa [acceptFrac] using h1
    have htail := indep_tail_third (M := 2 ^ rL) (n := n) (Nat.two_pow_pos rL)
      (fun c => !R x (wordOfFin rL c)) hbad
    have hdec : ((8 : ℚ) / 9) ^ n ≤ (1 : ℚ) / (2 ^ b : ℚ) := eight_ninths_pow_six_le b
    have hsub : (Finset.univ.filter (fun v : Fin (2 * n) → Fin (2 ^ rL) =>
        ¬(n ≤ (Finset.univ.filter (fun j : Fin (2 * n) => R x (wordOfFin rL (v j)) = true)).card))) ⊆
        Finset.univ.filter (fun v : Fin (2 * n) → Fin (2 ^ rL) =>
          n ≤ (Finset.univ.filter (fun j : Fin (2 * n) => (!R x (wordOfFin rL (v j))) = true)).card) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv ⊢
      have hpart : (Finset.univ.filter (fun j : Fin (2 * n) => R x (wordOfFin rL (v j)) = true)).card +
          (Finset.univ.filter (fun j : Fin (2 * n) => (!R x (wordOfFin rL (v j))) = true)).card = 2 * n := by
        have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * n))))
          (p := fun j => R x (wordOfFin rL (v j)) = true)
        have h2 : Finset.univ.filter (fun j : Fin (2 * n) => ¬(R x (wordOfFin rL (v j)) = true)) =
            Finset.univ.filter (fun j : Fin (2 * n) => (!R x (wordOfFin rL (v j))) = true) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases R x (wordOfFin rL (v j)) <;> simp
        rw [← h2]; simpa using h1
      omega
    have htot : ((Finset.univ.filter (fun v : Fin (2 * n) → Fin (2 ^ rL) =>
          n ≤ (Finset.univ.filter (fun j : Fin (2 * n) => R x (wordOfFin rL (v j)) = true)).card)).card : ℚ) +
        ((Finset.univ.filter (fun v : Fin (2 * n) → Fin (2 ^ rL) =>
          ¬(n ≤ (Finset.univ.filter (fun j : Fin (2 * n) => R x (wordOfFin rL (v j)) = true)).card))).card : ℚ) =
        ((2 ^ rL : ℚ) ^ (2 * n)) := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * n) → Fin (2 ^ rL))))
        (p := fun v => n ≤ (Finset.univ.filter (fun j : Fin (2 * n) =>
          R x (wordOfFin rL (v j)) = true)).card)
      have hcard : (Finset.univ : Finset (Fin (2 * n) → Fin (2 ^ rL))).card = (2 ^ rL) ^ (2 * n) := by
        simp [Fintype.card_pi]
      rw [hcard] at h1
      exact_mod_cast h1
    have hcomp_le : ((Finset.univ.filter (fun v : Fin (2 * n) → Fin (2 ^ rL) =>
          ¬(n ≤ (Finset.univ.filter (fun j : Fin (2 * n) => R x (wordOfFin rL (v j)) = true)).card))).card : ℚ) /
        ((2 ^ rL : ℚ) ^ (2 * n)) ≤ (1 : ℚ) / (2 ^ b : ℚ) := by
      have htail' : ((Finset.univ.filter (fun v : Fin (2 * n) → Fin (2 ^ rL) =>
          n ≤ (Finset.univ.filter (fun j : Fin (2 * n) =>
            (!R x (wordOfFin rL (v j))) = true)).card)).card : ℚ) /
          ((2 ^ rL : ℚ) ^ (2 * n)) ≤ ((8 : ℚ) / 9) ^ n := by
        simpa using htail
      exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
        (by positivity)) (le_trans htail' hdec)
    rw [hacc_eq]
    have hpos : (0 : ℚ) < ((2 ^ rL : ℚ) ^ (2 * n)) := by positivity
    have hdiv_add : ((Finset.univ.filter (fun v : Fin (2 * n) → Fin (2 ^ rL) =>
          n ≤ (Finset.univ.filter (fun j : Fin (2 * n) => R x (wordOfFin rL (v j)) = true)).card)).card : ℚ) /
          ((2 ^ rL : ℚ) ^ (2 * n)) +
        ((Finset.univ.filter (fun v : Fin (2 * n) → Fin (2 ^ rL) =>
          ¬(n ≤ (Finset.univ.filter (fun j : Fin (2 * n) => R x (wordOfFin rL (v j)) = true)).card))).card : ℚ) /
          ((2 ^ rL : ℚ) ^ (2 * n)) = 1 := by
      rw [← add_div, htot, div_self (ne_of_gt hpos)]
    linarith
  · intro hno
    have hno' : ((Finset.univ.filter (fun c : Fin (2 ^ rL) => R x (wordOfFin rL c) = true)).card : ℚ) /
        ((2 ^ rL : Nat) : ℚ) ≤ (1 : ℚ) / 3 := by
      have h1 : acceptFrac R x rL ≤ (1 : ℚ) / 3 := hno
      unfold acceptFrac at h1; push_cast; exact h1
    have htail := indep_tail_third (M := 2 ^ rL) (n := n) (Nat.two_pow_pos rL)
      (fun c => R x (wordOfFin rL c)) hno'
    rw [hacc_eq]
    exact le_trans (by simpa using htail) (eight_ninths_pow_six_le b)

/-- **`AM` Parallel Amplification (`am_amplify`):**
For any `L ∈ InAM` and any polynomial error-decay exponent `B : PolyExpr`, there exist polynomials
`r' m'` and a `PClass` verifier `V'` achieving completeness `≥ 1 - 1 / 2 ^ (B(|x|) + 1)` and
soundness `≤ 1 / 2 ^ (B(|x|) + 1)`. -/
theorem am_amplify {L : Lang} (hL : InAM L) (B : PolyExpr) :
    ∃ (r' m' : PolyExpr) (V' : Lang), PClass V' ∧
      ∀ x : Word,
        let R' : Word → Word → Bool := fun u c =>
          decide (∃ i : Fin (2 ^ m'.eval u.length),
            V' (pairWord (pairWord u c) (wordOfFin (m'.eval u.length) i)) = true)
        (L x = true →
          1 - (1 : ℚ) / (2 ^ (B.eval x.length + 1) : ℚ) ≤ acceptFrac R' x (r'.eval x.length)) ∧
        (L x = false →
          acceptFrac R' x (r'.eval x.length) ≤ (1 : ℚ) / (2 ^ (B.eval x.length + 1) : ℚ)) := by
  rcases hL with ⟨r, m, V, hV, hspec⟩
  rcases am_amplify_promise r m hV B with ⟨r', m', V', hV', _, hpspec⟩
  exact ⟨r', m', V', hV', fun x =>
    ⟨fun ht => (hpspec x).1 ((hspec x).1 ht), fun hf => (hpspec x).2 ((hspec x).2 hf)⟩⟩


/-- `InAM` is closed under polynomial-time (`CorePolyTimeFn`) many-one reductions. -/
theorem am_pullback {L₁ L₂ : Lang} (hred : PolyManyOneReduces L₁ L₂) (hL₂ : InAM L₂) :
    InAM L₁ := by
  rcases hred with ⟨f, hf, hfeq⟩
  rcases hf with ⟨wf⟩
  rcases hL₂ with ⟨r, m, V, hV, hspec⟩
  let fLen : PolyExpr := .mul (.const wf.coeff) (.pow (.add .var (.const 1)) wf.deg)
  let r' : PolyExpr := r.comp fLen
  let m' : PolyExpr := m.comp fLen
  let V' : Lang := fun u =>
    let x := fstWord (fstWord u)
    let c := sndWord (fstWord u)
    let w := sndWord u
    let fx := f x
    V (pairWord (pairWord fx (sliceChunk c 0 (r.eval fx.length)))
      (sliceChunk w 0 (m.eval fx.length)))
  have hV' : PClass V' := by
    have hx := core_fst_of core_fst
    have hc := core_snd_of core_fst
    have hw := core_snd
    have hfx := core_comp ⟨wf⟩ hx
    have hr := core_comp (core_polyExpr_unary r) hfx
    have hm := core_comp (core_polyExpr_unary m) hfx
    have hc' : CorePolyTimeFn (fun u =>
        sliceChunk (sndWord (fstWord u)) 0 (r.eval (f (fstWord (fstWord u))).length)) :=
      (core_sliceChunk hc (core_const []) hr).of_eq fun u => by simp [unaryWord_length]
    have hw' : CorePolyTimeFn (fun u =>
        sliceChunk (sndWord u) 0 (m.eval (f (fstWord (fstWord u))).length)) :=
      (core_sliceChunk hw (core_const []) hm).of_eq fun u => by simp [unaryWord_length]
    exact (core_comp hV (core_pair (core_pair hfx hc') hw')).of_eq fun u => rfl
  refine ⟨r', m', V', hV', fun x => ?_⟩
  have hlen : (f x).length ≤ fLen.eval x.length := by
    simpa [fLen, PolyExpr.eval, PolyExpr.eval_pow] using wf.len_le x
  have hrLe : r.eval (f x).length ≤ r'.eval x.length := by
    simpa [r', PolyExpr.eval_comp] using r.eval_mono hlen
  have hmLe : m.eval (f x).length ≤ m'.eval x.length := by
    simpa [m', PolyExpr.eval_comp] using m.eval_mono hlen
  let R' : Word → Word → Bool := fun u c =>
    decide (∃ i : Fin (2 ^ m'.eval u.length),
      V' (pairWord (pairWord u c) (wordOfFin (m'.eval u.length) i)) = true)
  let R : Word → Word → Bool := fun u c =>
    decide (∃ i : Fin (2 ^ m.eval u.length),
      V (pairWord (pairWord u c) (wordOfFin (m.eval u.length) i)) = true)
  let dR := r'.eval x.length - r.eval (f x).length
  let dM := m'.eval x.length - m.eval (f x).length
  have hdR : r.eval (f x).length + dR = r'.eval x.length := by omega
  have hdM : m.eval (f x).length + dM = m'.eval x.length := by omega
  let eC : Fin (2 ^ r'.eval x.length) ≃ Fin (2 ^ r.eval (f x).length) × Fin (2 ^ dR) :=
    (finCongr (by rw [hdR])).trans (joinEquiv (r.eval (f x).length) dR).symm
  let eW : Fin (2 ^ m'.eval x.length) ≃ Fin (2 ^ m.eval (f x).length) × Fin (2 ^ dM) :=
    (finCongr (by rw [hdM])).trans (joinEquiv (m.eval (f x).length) dM).symm
  have hacc_eq : acceptFrac R' x (r'.eval x.length) = acceptFrac R (f x) (r.eval (f x).length) := by
    have hR'_eq : ∀ c : Fin (2 ^ r'.eval x.length),
        R' x (wordOfFin (r'.eval x.length) c) = R (f x) (wordOfFin (r.eval (f x).length) (eC c).1) := by
      intro c
      have hcSlice : sliceChunk (wordOfFin (r'.eval x.length) c) 0 (r.eval (f x).length) =
          wordOfFin (r.eval (f x).length) (eC c).1 := by
        have h1 : wordOfFin (r'.eval x.length) c =
            wordOfFin (r.eval (f x).length) (eC c).1 ++ wordOfFin dR (eC c).2 := by
          have h2 := wordOfFin_finCongr hdR.symm c
          rw [← h2, ← wordOfFin_joinFin]
          congr 1; exact (joinFin_splitFin _ _ _).symm
        simp [sliceChunk, h1, List.take_left' (wordOfFin_length _ _)]
      have hwSlice : ∀ w : Fin (2 ^ m'.eval x.length),
          sliceChunk (wordOfFin (m'.eval x.length) w) 0 (m.eval (f x).length) =
          wordOfFin (m.eval (f x).length) (eW w).1 := by
        intro w
        have h1 : wordOfFin (m'.eval x.length) w =
            wordOfFin (m.eval (f x).length) (eW w).1 ++ wordOfFin dM (eW w).2 := by
          have h2 := wordOfFin_finCongr hdM.symm w
          rw [← h2, ← wordOfFin_joinFin]
          congr 1; exact (joinFin_splitFin _ _ _).symm
        simp [sliceChunk, h1, List.take_left' (wordOfFin_length _ _)]
      rw [Bool.eq_iff_iff]
      simp only [R', R, decide_eq_true_eq, V', fstWord_pairWord, sndWord_pairWord, hcSlice]
      constructor
      · rintro ⟨w, hw⟩; rw [hwSlice w] at hw; exact ⟨(eW w).1, hw⟩
      · rintro ⟨i, hi⟩
        refine ⟨eW.symm (i, ⟨0, Nat.two_pow_pos dM⟩), ?_⟩
        rw [hwSlice]; simpa using hi
    have himg : (Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
        R' x (wordOfFin (r'.eval x.length) c) = true)).image eC =
        (Finset.univ.filter (fun c₀ : Fin (2 ^ r.eval (f x).length) =>
          R (f x) (wordOfFin (r.eval (f x).length) c₀) = true)) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ dR))) := by
      ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_true]
      constructor
      · rintro ⟨c, hc, rfl⟩; rwa [hR'_eq c] at hc
      · intro hp; exact ⟨eC.symm p, by rw [hR'_eq]; simpa using hp, eC.apply_symm_apply p⟩
    have hc : (Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
        R' x (wordOfFin (r'.eval x.length) c) = true)).card =
        (Finset.univ.filter (fun c₀ : Fin (2 ^ r.eval (f x).length) =>
          R (f x) (wordOfFin (r.eval (f x).length) c₀) = true)).card * 2 ^ dR := by
      rw [← Finset.card_image_of_injective _ eC.injective, himg, Finset.card_product]; simp
    simp only [acceptFrac, hc, ← hdR, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [(by positivity : (2 ^ r.eval (f x).length : ℚ) ≠ 0),
      (by positivity : (2 ^ dR : ℚ) ≠ 0)]
  dsimp only
  change (L₁ x = true → (2 : ℚ) / 3 ≤ acceptFrac R' x (r'.eval x.length)) ∧
    (L₁ x = false → acceptFrac R' x (r'.eval x.length) ≤ (1 : ℚ) / 3)
  rw [hacc_eq, hfeq x]
  exact hspec (f x)

/-- `InCoAM` is closed under polynomial-time (`CorePolyTimeFn`) many-one reductions. -/
theorem coam_pullback {L₁ L₂ : Lang} (hred : PolyManyOneReduces L₁ L₂) (hL₂ : InCoAM L₂) :
    InCoAM L₁ := by
  rcases hred with ⟨f, hf, hfeq⟩
  exact am_pullback ⟨f, hf, fun x => congrArg (!·) (hfeq x)⟩ hL₂


end PNP.Fortnow87PZKSimulatorCore
