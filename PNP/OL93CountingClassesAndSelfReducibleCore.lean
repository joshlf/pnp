/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license.
See LICENSE for details.

Mitsunori Ogiwara & Antoni Lozano (1993),
"On sparse hard sets for counting classes",
Theoretical Computer Science 112(2):255–275 (doi:10.1016/0304-3975(93)90020-t).

Core clocked complexity classes (`P`, `NP`, `coNP`, `Σ_2^P`, `#P`, `Mod_k P`, `⊕P`, `C=P`, `PP`,
`PSPACE`), bounded truth-table and conjunctive reducibilities to sparse sets, prime-divisor and
Lucas prime-power modulus decomposition (`Mod_k P` via `p ∣ k`), and Turing self-closure
`P^{Mod_p P} = Mod_p P` for every prime `p`.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import PNP.HeytingRefutationLattice
import PNP.HeytingFPBinaryBridge

/-!
# Ogiwara–Lozano (1993): Counting Classes, Modulus Decomposition, and `P^{Mod_p P} = Mod_p P`

This module builds the clocked polynomial-time foundation for the Ogiwara–Lozano (1993)
sparse-hardness collapse theorems (*Theoretical Computer Science* **112**(2):255–275,
`doi:10.1016/0304-3975(93)90020-t`).

## Main Components

1. **Clocked Polynomial-Time Word Computation (`InP`, `PolyExpr`, Word Gadgets):**
   Defines `InP` directly via `PNP.HeytingFPBinaryBridge.CorePolyTimeFn` (proved equivalent to
   physical clocked `BinaryMachine` transducers `BMPolyTimeFn`), polynomial expressions `PolyExpr`,
   MSB-first word/index bijections (`wordOfFin`, `finOfWord`, `natOfWord`), lexicographic
   comparisons, fixed-length binary increment, slicing (`take`/`drop`), word-list encodings, and
   bounded-loop closure lemmas.
2. **Witness Counting & Self-Reducible Trees (`countWitnesses`, `prefixCount`, `uptoCount`):**
   Proves exact binary prefix-tree self-reducibility
   `prefixCount V x u m = prefixCount V x (u ++ [false]) m + prefixCount V x (u ++ [true]) m`
   and exact one-word-decreasing (`1-wd`) chain self-reducibility
   `uptoCount V x m (w + 1) = uptoCount V x m w + [V(x, w + 1)]`.
3. **Counting & Space Classes, Sparsity, and Reducibilities:**
   Defines `InNP`, `InCoNP`, `InSigmaP2`, `InSharpP`, `InModP k`, `InParityP`, `InCeqP`, `InPP`,
   `InPSPACE` (via polynomial-depth alternating witness trees), `IsSparse`, `ReducesM`,
   `ReducesBTT k`, `ReducesCTT`, and adaptive oracle polynomial time `InPRel`.
4. **Prime-Divisor & Lucas Prime-Power Decomposition (`ol93_modk_eq_prime_factors_in_P`):**
   Proves that for every modulus `k ≥ 2`, `∀ p, Nat.Prime p → p ∣ k → InModP p ⊆ InModP k`
   (by scaling `#P` counts by `k / p`) and `(∀ p, Nat.Prime p → p ∣ k → InModP p ⊆ InP) →
   InModP k ⊆ InP` (via Lucas's theorem `Nat.choose n (p ^ j) % p = (n / p ^ j) % p`, closure of
   `#P` under constant-arity binomial coefficients `Nat.choose (f x) c`, and finite disjunction
   across prime-power factors `p ^ e ∥ k`).
5. **Turing Self-Closure (`ol93_P_modP_eq_modP`):**
   Constructs a concrete canonical `Mod_p P`-complete language `modPComplete p` via the universal
   clocked binary-machine simulator `evalBMCodeBounded` and proves `InPRel (modPComplete p) =
   InModP p` for every prime `p` (Beigel–Gill–Hertrampf / Papadimitriou–Zachos) using Fermat's
   Little Theorem `f^(p - 1)` indicators and unique valid query-answer transcript products.
-/

set_option autoImplicit false

namespace PNP.OL93CountingClassesAndSelfReducibleCore

open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Languages, Polynomial Bounds, and `CorePolyTimeFn` Word Gadgets -/

/-- A decision language over binary words `Word = List Bool`. -/
abbrev Lang := Word → Bool

/-- Deterministic polynomial-time decidability in the clocked pure-functional `WordExpr` model,
which is provably equivalent to clocked `BinaryMachine` transducers (`corePolyTimeFn_iff_bmPolyTimeFn`). -/
def InP (L : Lang) : Prop :=
  CorePolyTimeFn (fun x => [L x])

/-- Every `InP` language is decided by a physical clocked `BinaryMachine` transducer. -/
theorem inP_iff_bmPolyTime (L : Lang) :
    InP L ↔ BMPolyTimeFn (fun x => [L x]) :=
  corePolyTimeFn_iff_bmPolyTimeFn (fun x => [L x])

/-- Extensionality for `InP`. -/
theorem InP.of_eq {L₁ L₂ : Lang} (h : InP L₁) (heq : ∀ x, L₁ x = L₂ x) : InP L₂ :=
  CorePolyTimeFn.of_eq h fun x => congrArg (fun b => [b]) (heq x)

/-- Constant languages lie in `InP`. -/
theorem inP_const (b : Bool) : InP (fun _ => b) :=
  core_const [b]

/-- Negation of a singleton-Boolean `CorePolyTimeFn` predicate. -/
theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x])) :
    CorePolyTimeFn (fun x => [!p x]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun x => by cases p x <;> rfl

/-- Conjunction of two singleton-Boolean `CorePolyTimeFn` predicates. -/
theorem core_andBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by cases p x <;> rfl

/-- Disjunction of two singleton-Boolean `CorePolyTimeFn` predicates. -/
theorem core_orBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x || q x]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun x => by cases p x <;> rfl

/-- Exclusive-or of two singleton-Boolean `CorePolyTimeFn` predicates. -/
theorem core_xorBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [xor (p x) (q x)]) :=
  (core_iteBool hp (core_notBool hq) hq).of_eq fun x => by cases p x <;> cases q x <;> rfl

/-- `InP` is closed under complement. -/
theorem inP_not {L : Lang} (hL : InP L) : InP (fun x => !L x) := core_notBool hL

/-- `InP` is closed under conjunction. -/
theorem inP_and {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) : InP (fun x => L₁ x && L₂ x) :=
  core_andBool h₁ h₂

/-- `InP` is closed under disjunction. -/
theorem inP_or {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) : InP (fun x => L₁ x || L₂ x) :=
  core_orBool h₁ h₂

/-- `InP` is closed under exclusive-or. -/
theorem inP_xor {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) : InP (fun x => xor (L₁ x) (L₂ x)) :=
  core_xorBool h₁ h₂

/-- `InP` is closed under precomposition with any `CorePolyTimeFn`. -/
theorem inP_comp {L : Lang} {f : Word → Word} (hL : InP L) (hf : CorePolyTimeFn f) :
    InP (fun x => L (f x)) :=
  core_comp hL hf

/-- `InP` is closed under conditional branching on an `InP` condition. -/
theorem inP_ite {c t f : Lang} (hc : InP c) (ht : InP t) (hf : InP f) :
    InP (fun x => if c x then t x else f x) :=
  (core_iteBool hc ht hf).of_eq fun x => by cases h : c x <;> simp [h]

/-- Equality of two `CorePolyTimeFn` word outputs lies in `InP`. -/
theorem inP_eqWord {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    InP (fun x => f x == g x) :=
  core_eq hf hg

/-- Finite disjunction of `InP` languages indexed by `List α` lies in `InP`. -/
theorem inP_listAny {α : Type} (xs : List α) (P : α → Lang) (hP : ∀ a ∈ xs, InP (P a)) :
    InP (fun x => xs.any (fun a => P a x)) := by
  induction xs with
  | nil => exact inP_const false
  | cons a rest ih =>
      have ha : InP (P a) := hP a List.mem_cons_self
      have hr : InP (fun x => rest.any (fun b => P b x)) :=
        ih (fun b hb => hP b (List.mem_cons_of_mem a hb))
      exact (inP_or ha hr).of_eq fun x => by simp

/-- Finite conjunction of `InP` languages indexed by `List α` lies in `InP`. -/
theorem inP_listAll {α : Type} (xs : List α) (P : α → Lang) (hP : ∀ a ∈ xs, InP (P a)) :
    InP (fun x => xs.all (fun a => P a x)) := by
  induction xs with
  | nil => exact inP_const true
  | cons a rest ih =>
      have ha : InP (P a) := hP a List.mem_cons_self
      have hr : InP (fun x => rest.all (fun b => P b x)) :=
        ih (fun b hb => hP b (List.mem_cons_of_mem a hb))
      exact (inP_and ha hr).of_eq fun x => by simp

/-- Syntax tree for monotone univariate polynomial bounds over `Nat` (`const`, `var`, `add`, `mul`). -/
inductive PolyExpr where
  -- Constant natural-number bound `c`.
  | const (c : Nat)
  -- Input length variable `n`.
  | var
  -- Sum of two polynomial bounds.
  | add (p q : PolyExpr)
  -- Product of two polynomial bounds.
  | mul (p q : PolyExpr)
  deriving Repr, DecidableEq

/-- Evaluate a `PolyExpr` at input length `n : Nat`. -/
def PolyExpr.eval : PolyExpr → Nat → Nat
  | .const c, _ => c
  | .var, n => n
  | .add p q, n => p.eval n + q.eval n
  | .mul p q, n => p.eval n * q.eval n

/-- Monotonicity of `PolyExpr.eval`. -/
theorem PolyExpr.mono (p : PolyExpr) {a b : Nat} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p with
  | const _ => exact le_refl _
  | var => exact h
  | add p q ihp ihq => exact Nat.add_le_add ihp ihq
  | mul p q ihp ihq => exact Nat.mul_le_mul ihp ihq

/-- Substitution (composition) of two `PolyExpr` bounds. -/
def PolyExpr.comp : PolyExpr → PolyExpr → PolyExpr
  | .const c, _ => .const c
  | .var, q => q
  | .add p₁ p₂, q => .add (p₁.comp q) (p₂.comp q)
  | .mul p₁ p₂, q => .mul (p₁.comp q) (p₂.comp q)

/-- Evaluation law for `PolyExpr.comp`. -/
@[simp] theorem PolyExpr.eval_comp (p q : PolyExpr) (n : Nat) :
    (p.comp q).eval n = p.eval (q.eval n) := by
  induction p with
  | const _ => rfl
  | var => rfl
  | add p₁ p₂ ih₁ ih₂ => simp [PolyExpr.comp, PolyExpr.eval, ih₁, ih₂]
  | mul p₁ p₂ ih₁ ih₂ => simp [PolyExpr.comp, PolyExpr.eval, ih₁, ih₂]

/-- Standard polynomial expression `c * (n + 1) ^ d`. -/
def PolyExpr.monomial (c d : Nat) : PolyExpr :=
  match d with
  | 0 => .const c
  | k + 1 => .mul (.add .var (.const 1)) (.monomial c k)

/-- Evaluation law for `PolyExpr.monomial`. -/
@[simp] theorem PolyExpr.eval_monomial (c d n : Nat) :
    (PolyExpr.monomial c d).eval n = c * (n + 1) ^ d := by
  induction d with
  | zero => simp [PolyExpr.monomial, PolyExpr.eval]
  | succ k ih =>
      simp only [PolyExpr.monomial, PolyExpr.eval, ih, Nat.pow_succ]
      ring

/-- Exact length polynomial `2 * n + m(n) + 1` for `pairWord x y` with `|y| = m(|x|)`. -/
def PolyExpr.pairLen (m : PolyExpr) : PolyExpr :=
  .add (.add (.mul (.const 2) .var) m) (.const 1)

/-- Evaluation law for `PolyExpr.pairLen`. -/
@[simp] theorem PolyExpr.eval_pairLen (m : PolyExpr) (n : Nat) :
    (PolyExpr.pairLen m).eval n = 2 * n + m.eval n + 1 := by
  simp [PolyExpr.pairLen, PolyExpr.eval]

/-- Every `PolyExpr` admits a standard dominating bound `c * (n + 1) ^ d`. -/
theorem PolyExpr.exists_dom (p : PolyExpr) :
    ∃ c d : Nat, ∀ n : Nat, p.eval n ≤ c * (n + 1) ^ d := by
  induction p with
  | const k => exact ⟨k, 0, fun _ => by simp [PolyExpr.eval]⟩
  | var => exact ⟨1, 1, fun n => by simp [PolyExpr.eval]⟩
  | add p q ihp ihq =>
      rcases ihp with ⟨c₁, d₁, h₁⟩
      rcases ihq with ⟨c₂, d₂, h₂⟩
      refine ⟨c₁ + c₂, max d₁ d₂, fun n => ?_⟩
      have hn : 1 ≤ n + 1 := Nat.succ_pos n
      have hp1 : c₁ * (n + 1) ^ d₁ ≤ c₁ * (n + 1) ^ max d₁ d₂ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))
      have hp2 : c₂ * (n + 1) ^ d₂ ≤ c₂ * (n + 1) ^ max d₁ d₂ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _))
      simp only [PolyExpr.eval, Nat.add_mul]
      exact Nat.add_le_add (le_trans (h₁ n) hp1) (le_trans (h₂ n) hp2)
  | mul p q ihp ihq =>
      rcases ihp with ⟨c₁, d₁, h₁⟩
      rcases ihq with ⟨c₂, d₂, h₂⟩
      refine ⟨c₁ * c₂, d₁ + d₂, fun n => ?_⟩
      simp only [PolyExpr.eval]
      calc p.eval n * q.eval n
          ≤ (c₁ * (n + 1) ^ d₁) * (c₂ * (n + 1) ^ d₂) := Nat.mul_le_mul (h₁ n) (h₂ n)
        _ = (c₁ * c₂) * (n + 1) ^ (d₁ + d₂) := by rw [Nat.pow_add]; ring

/-- Unary representation of any `PolyExpr` evaluated on `|f x|` lies in `CorePolyTimeFn`. -/
theorem core_polyExpr_of (p : PolyExpr) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => List.replicate (p.eval (f x).length) true) := by
  induction p with
  | const c => exact core_const (List.replicate c true)
  | var =>
      exact (core_unaryLenMul hf (core_const [true])).of_eq fun x => by
        simp [PolyExpr.eval]
  | add p q ihp ihq =>
      exact (core_append ihp ihq).of_eq fun x => by
        rw [PolyExpr.eval, List.replicate_add]
  | mul p q ihp ihq =>
      exact (core_unaryLenMul ihp ihq).of_eq fun x => by
        simp [PolyExpr.eval, List.length_replicate]

/-- Unary representation of `p.eval x.length` lies in `CorePolyTimeFn`. -/
theorem core_polyExpr (p : PolyExpr) :
    CorePolyTimeFn (fun x => List.replicate (p.eval x.length) true) :=
  core_polyExpr_of p core_id

/-- Reversing a `Word` lies in `CorePolyTimeFn`. -/
theorem core_reverseW : CorePolyTimeFn (fun x : Word => x.reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hhd : CorePolyTimeFn (fun p : Word => match fstWord (fstWord (sndWord p)) with
      | [] => [] | b :: _ => [b]) := core_comp core_headBit hrem
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite hhd (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hl⟩ => by
      subst hacc_eq
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons b rs =>
          exact ⟨rs, b :: out, by
            simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
            by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs
    induction xs with
    | nil =>
        intro rem out u h
        cases rem with
        | nil => rfl
        | cons _ _ => simp only [List.length_cons, List.length_nil] at h; cases h
    | cons _ xs ih =>
        intro rem out u h
        cases rem with
        | nil => simp only [List.length_nil, List.length_cons] at h; cases h
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih rs (b :: out) u (Nat.succ.inj h)]
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold x x [] x rfl)

/-- Splitting a word `w` into `(w.take k, w.drop k)` where `k = bud.length` via bit-loop. -/
theorem core_take_drop {f bud : Word → Word} (hf : CorePolyTimeFn f) (hbud : CorePolyTimeFn bud) :
    CorePolyTimeFn (fun x => pairWord ((f x).take (bud x).length) ((f x).drop (bud x).length)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let revPref := fstWord acc
    let rem := sndWord acc
    if rem.isEmpty then acc else pairWord (rem.headD false :: revPref) rem.tail
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrev := core_fst_of hacc
  have hrem := core_snd_of hacc
  have hhd := core_comp core_headBit hrem
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_ite hhd (core_consBit_of hrev true) (core_consBit_of hrev false))
        (core_tailW_of hrem))).of_eq fun p => by
      dsimp only [step]
      cases sndWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  rcases hf with ⟨wf⟩
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  let cB := 3 * wf.coeff + 2
  let kB := wf.deg
  have hloop := core_loopBits_bounded hbud (core_pair (core_const []) hf') hstep
    (fun u acc => ∃ p r, acc = pairWord p r ∧ p.length + r.length = (f u).length) cB kB
    (fun u => ⟨[], f u, rfl, Nat.zero_add _⟩)
    (fun u _ acc ⟨p, r, hacc_eq, hl⟩ => by
      subst hacc_eq
      have hflen : (f u).length ≤ wf.coeff * (u.length + 1) ^ wf.deg := wf.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨by
        rw [pairWord_length]
        dsimp only [cB, kB]
        have : (3 * wf.coeff + 2) * (u.length + 1) ^ wf.deg =
            3 * (wf.coeff * (u.length + 1) ^ wf.deg) + 2 * (u.length + 1) ^ wf.deg := by ring
        omega, ?_⟩
      cases r with
      | nil =>
          exact ⟨p, [], by simp only [step, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons b rs =>
          exact ⟨b :: p, rs, by
            simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons],
            by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (bs p r u : Word),
      bs.foldl (fun a b => step b a u) (pairWord p r) =
        pairWord ((r.take bs.length).reverse ++ p) (r.drop bs.length) := by
    intro bs
    induction bs with
    | nil => intro p r u; simp
    | cons _ bs ih =>
        intro p r u
        cases r with
        | nil =>
            simp only [List.foldl_cons, step, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte]
            rw [ih p [] u]
            simp
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
            rw [ih (b :: p) rs u]
            simp [List.reverse_cons, List.append_assoc]
  exact (core_pair (core_comp core_reverseW (core_fst_of hloop)) (core_snd_of hloop)).of_eq fun x => by
    rw [hfold (bud x) [] (f x) x]
    simp [fstWord_pairWord, sndWord_pairWord, List.reverse_reverse]

/-- Taking the first `(bud x).length` bits of `f x` lies in `CorePolyTimeFn`. -/
theorem core_take {f bud : Word → Word} (hf : CorePolyTimeFn f) (hbud : CorePolyTimeFn bud) :
    CorePolyTimeFn (fun x => (f x).take (bud x).length) :=
  (core_fst_of (core_take_drop hf hbud)).of_eq fun x => by simp [fstWord_pairWord]

/-- Dropping the first `(bud x).length` bits of `f x` lies in `CorePolyTimeFn`. -/
theorem core_drop {f bud : Word → Word} (hf : CorePolyTimeFn f) (hbud : CorePolyTimeFn bud) :
    CorePolyTimeFn (fun x => (f x).drop (bud x).length) :=
  (core_snd_of (core_take_drop hf hbud)).of_eq fun x => by simp [sndWord_pairWord]

/-- Comparing lengths `|f x| = |g x|` lies in `InP`. -/
theorem inP_lenEq {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    InP (fun x => (f x).length == (g x).length) := by
  have hu1 := core_unaryLenMul hf (core_const [true])
  have hu2 := core_unaryLenMul hg (core_const [true])
  exact (core_eq hu1 hu2).of_eq fun x => by
    simp only [List.length_singleton, Nat.mul_one]
    congr 1
    by_cases h : (f x).length = (g x).length
    · simp [h]
    · simp [h, List.replicate_inj]

/-- Comparing lengths `|f x| ≤ |g x|` lies in `InP`. -/
theorem inP_lenLe {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    InP (fun x => decide ((f x).length ≤ (g x).length)) := by
  have hu1 := core_unaryLenMul hf (core_const [true])
  have hu2 := core_unaryLenMul hg (core_const [true])
  exact (core_isNil_of (core_drop hu1 hu2)).of_eq fun x => by
    simp only [List.length_singleton, Nat.mul_one, List.length_replicate, List.drop_replicate,
      List.isEmpty_replicate]
    congr 1
    by_cases h : (f x).length ≤ (g x).length
    · simp [h, Nat.sub_eq_zero_of_le h]
    · have hgt : (g x).length < (f x).length := Nat.lt_of_not_ge h
      have hne : (f x).length - (g x).length ≠ 0 := by omega
      simp [h, hne]

/-! ## Section 2: MSB-First Binary Words, Lexicographic Order, and Word-List Encoding -/

/-- MSB-first conversion from `i : Fin (2 ^ len)` to a `Word` of exact length `len`. -/
def wordOfFin : (len : Nat) → Fin (2 ^ len) → Word
  | 0, _ => []
  | k + 1, i =>
      decide (2 ^ k ≤ i.val) ::
        wordOfFin k ⟨i.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

/-- Exact length of `wordOfFin len i`. -/
@[simp] theorem wordOfFin_length (len : Nat) (i : Fin (2 ^ len)) :
    (wordOfFin len i).length = len := by
  induction len with
  | zero => rfl
  | succ k ih => simp [wordOfFin, ih]

/-- MSB-first integer value of a `Word`. -/
def natOfWord : Word → Nat
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + natOfWord bs

/-- Strict upper bound `natOfWord w < 2 ^ w.length`. -/
theorem natOfWord_lt (w : Word) : natOfWord w < 2 ^ w.length := by
  induction w with
  | nil => simp [natOfWord]
  | cons b bs ih =>
      simp only [natOfWord, List.length_cons, Nat.pow_succ]
      cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)

/-- Inverse conversion from a `Word` of length `len` to `Fin (2 ^ len)`. -/
def finOfWord (len : Nat) (w : Word) (hw : w.length = len) : Fin (2 ^ len) :=
  ⟨natOfWord w, hw ▸ natOfWord_lt w⟩

/-- Left inverse: `natOfWord (wordOfFin len i) = i.val`. -/
@[simp] theorem natOfWord_wordOfFin (len : Nat) (i : Fin (2 ^ len)) :
    natOfWord (wordOfFin len i) = i.val := by
  induction len with
  | zero =>
      have hi := i.isLt
      simp only [Nat.pow_zero] at hi
      simp only [wordOfFin, natOfWord]
      omega
  | succ k ih =>
      simp only [wordOfFin, natOfWord, wordOfFin_length, ih]
      have hlt : i.val < 2 ^ k * 2 := by simpa [Nat.pow_succ] using i.isLt
      by_cases hge : 2 ^ k ≤ i.val
      · simp only [decide_eq_true hge, ↓reduceIte]
        have hmod : i.val % 2 ^ k = i.val - 2 ^ k := by
          have hq : i.val / 2 ^ k = 1 := by
            apply Nat.div_eq_of_lt_le
            · simp [hge]
            · omega
          have hdiv := Nat.div_add_mod i.val (2 ^ k)
          rw [hq, Nat.mul_one] at hdiv
          omega
        omega
      · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact Nat.mod_eq_of_lt (Nat.lt_of_not_ge hge)

/-- Right inverse: `wordOfFin len (finOfWord len w hw) = w`. -/
@[simp] theorem wordOfFin_finOfWord (len : Nat) (w : Word) (hw : w.length = len) :
    wordOfFin len (finOfWord len w hw) = w := by
  induction w generalizing len with
  | nil =>
      subst hw; rfl
  | cons b bs ih =>
      cases len with
      | zero => simp at hw
      | succ k =>
          have hk : bs.length = k := Nat.succ.inj hw
          subst hk
          have hlt := natOfWord_lt bs
          simp only [finOfWord, wordOfFin, natOfWord]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have hnot : ¬ (2 ^ bs.length ≤ natOfWord bs) := by omega
            have hmod : natOfWord bs % 2 ^ bs.length = natOfWord bs := Nat.mod_eq_of_lt hlt
            simp only [decide_eq_false hnot, List.cons.injEq, true_and]
            have := ih bs.length rfl
            simpa only [finOfWord, hmod] using this
          · simp only [↓reduceIte]
            have hge : 2 ^ bs.length ≤ 2 ^ bs.length + natOfWord bs := Nat.le_add_right _ _
            have hmod : (2 ^ bs.length + natOfWord bs) % 2 ^ bs.length = natOfWord bs := by
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
            simp only [decide_eq_true hge, List.cons.injEq, true_and]
            have := ih bs.length rfl
            simpa only [finOfWord, hmod] using this

/-- Injectivity of `wordOfFin len`. -/
theorem wordOfFin_inj {len : Nat} {i j : Fin (2 ^ len)}
    (h : wordOfFin len i = wordOfFin len j) : i = j := by
  apply Fin.ext
  have := congrArg natOfWord h
  simpa only [natOfWord_wordOfFin] using this

/-- Concatenation formula for `natOfWord`. -/
theorem natOfWord_append (u v : Word) :
    natOfWord (u ++ v) = natOfWord u * 2 ^ v.length + natOfWord v := by
  induction u with
  | nil => simp [natOfWord]
  | cons b bs ih =>
      simp only [List.cons_append, natOfWord, List.length_append, ih, Nat.pow_add]
      cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; ring)

/-- Splitting `wordOfFin (a + b)` into prefix `wordOfFin a` and suffix `wordOfFin b`. -/
theorem wordOfFin_add (a b : Nat) (i : Fin (2 ^ (a + b))) :
    wordOfFin (a + b) i =
      wordOfFin a ⟨i.val / 2 ^ b, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr
        (by rw [← Nat.pow_add]; exact i.isLt)⟩ ++
      wordOfFin b ⟨i.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ := by
  have hlen : (wordOfFin a ⟨i.val / 2 ^ b, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr
      (by rw [← Nat.pow_add]; exact i.isLt)⟩ ++
      wordOfFin b ⟨i.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩).length = a + b := by
    simp
  have hval : natOfWord (wordOfFin a ⟨i.val / 2 ^ b, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr
      (by rw [← Nat.pow_add]; exact i.isLt)⟩ ++
      wordOfFin b ⟨i.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩) = i.val := by
    rw [natOfWord_append, wordOfFin_length, natOfWord_wordOfFin, natOfWord_wordOfFin]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i.val (2 ^ b)
  have heq := wordOfFin_finOfWord (a + b) _ hlen
  simpa only [finOfWord, hval, Fin.eta] using heq

/-- The zero index `⟨0, _⟩` encodes as `List.replicate k false`. -/
theorem wordOfFin_zero (k : Nat) :
    wordOfFin k ⟨0, Nat.two_pow_pos k⟩ = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [wordOfFin, List.replicate_succ, List.cons.injEq]
      have h0 : ¬ (2 ^ k ≤ 0) := by have := Nat.two_pow_pos k; omega
      exact ⟨by simp [h0], by simpa only [Nat.zero_mod] using ih⟩

/-- Checking whether all bits of a `Word` are `false` lies in `CorePolyTimeFn`. -/
theorem core_allFalse : CorePolyTimeFn (fun w : Word => [w.all (fun b => !b)]) := by
  let step : Bool → Word → Word → Word := fun b acc _ =>
    if (acc.headD false) && !b then [true] else [false]
  have hbit : CorePolyTimeFn (fun p : Word => [(fstWord p).headD false]) :=
    (core_ite (core_comp core_headBit core_fst) (core_const [true])
      (core_const [false])).of_eq fun p => by
      cases fstWord p with | nil => rfl | cons c _ => cases c <;> rfl
  have hacc : CorePolyTimeFn (fun p : Word => [(fstWord (sndWord p)).headD false]) :=
    (core_ite (core_comp core_headBit (core_fst_of core_snd)) (core_const [true])
      (core_const [false])).of_eq fun p => by
      cases fstWord (sndWord p) with | nil => rfl | cons c _ => cases c <;> rfl
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_andBool hacc (core_notBool hbit)) (core_const [true])
      (core_const [false])).of_eq fun _ => rfl
  have hloop := core_loopBits_bounded core_id (core_const [true]) hstep
    (fun _ acc => acc.length = 1) 1 0 (fun _ => rfl)
    (fun _ b acc hlen => ⟨by simp [hlen], by dsimp [step]; split <;> rfl⟩)
  have hfold : ∀ (bs : Word) (a : Bool) (u : Word),
      bs.foldl (fun acc b => step b acc u) [a] = [a && bs.all (fun b => !b)] := by
    intro bs
    induction bs with
    | nil => intro a _; simp
    | cons b bs ih =>
        intro a u
        rw [List.foldl_cons]
        have hst : step b [a] u = [a && !b] := by cases a <;> cases b <;> rfl
        rw [hst, ih (a && !b) u, List.all_cons, Bool.and_assoc]
  exact hloop.of_eq fun w => by simpa using hfold w true w

/-- All-`false` check equals equality with `List.replicate w.length false`. -/
theorem beq_replicate_false_eq_allFalse (w : Word) :
    (w == List.replicate w.length false) = w.all (fun b => !b) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b
      · simpa [List.replicate_succ] using ih
      · simp [List.replicate_succ]

/-- A `wordOfFin k j` has all `false` bits iff `j.val = 0`. -/
theorem allFalse_wordOfFin_iff (k : Nat) (j : Fin (2 ^ k)) :
    (wordOfFin k j).all (fun b => !b) = true ↔ j.val = 0 := by
  constructor
  · intro hall
    have hbeq : (wordOfFin k j == List.replicate (wordOfFin k j).length false) = true := by
      rw [beq_replicate_false_eq_allFalse]; exact hall
    rw [wordOfFin_length] at hbeq
    have heq : wordOfFin k j = wordOfFin k ⟨0, Nat.two_pow_pos k⟩ := by
      rw [wordOfFin_zero]; exact eq_of_beq hbeq
    exact congrArg Fin.val (wordOfFin_inj heq)
  · intro h0
    have hj : j = ⟨0, Nat.two_pow_pos k⟩ := Fin.ext h0
    rw [hj, wordOfFin_zero]
    simp

/-- Canonical split of `Fin (2 ^ (a + b))` into `Fin (2 ^ a) × Fin (2 ^ b)`. -/
def splitFinPow (a b : Nat) (idx : Fin (2 ^ (a + b))) : Fin (2 ^ a) × Fin (2 ^ b) :=
  (⟨idx.val / 2 ^ b, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr
      (by rw [← Nat.pow_add]; exact idx.isLt)⟩,
   ⟨idx.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩)

/-- `wordOfFin (a + b) idx` equals `wordOfFin a (splitFinPow a b idx).1 ++ wordOfFin b (splitFinPow a b idx).2`. -/
theorem wordOfFin_splitFinPow (a b : Nat) (idx : Fin (2 ^ (a + b))) :
    wordOfFin (a + b) idx =
      wordOfFin a (splitFinPow a b idx).1 ++ wordOfFin b (splitFinPow a b idx).2 :=
  wordOfFin_add a b idx

/-- Right inverse of `splitFinPow a b`. -/
def joinFinPow (a b : Nat) (pr : Fin (2 ^ a) × Fin (2 ^ b)) : Fin (2 ^ (a + b)) :=
  ⟨pr.1.val * 2 ^ b + pr.2.val, by
    rw [Nat.pow_add]
    have hm : (pr.1.val + 1) * 2 ^ b ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_right _ pr.1.isLt
    rw [Nat.add_mul, Nat.one_mul] at hm; have := pr.2.isLt; omega⟩

/-- `splitFinPow a b` is injective. -/
theorem splitFinPow_inj (a b : Nat) {i₁ i₂ : Fin (2 ^ (a + b))}
    (heq : splitFinPow a b i₁ = splitFinPow a b i₂) : i₁ = i₂ := by
  have h1 : i₁.val / 2 ^ b = i₂.val / 2 ^ b := congrArg (fun z => z.1.val) heq
  have h2 : i₁.val % 2 ^ b = i₂.val % 2 ^ b := congrArg (fun z => z.2.val) heq
  apply Fin.ext
  rw [← Nat.div_add_mod i₁.val (2 ^ b), ← Nat.div_add_mod i₂.val (2 ^ b), h1, h2]

/-- `splitFinPow a b (joinFinPow a b pr) = pr`. -/
theorem splitFinPow_joinFinPow (a b : Nat) (pr : Fin (2 ^ a) × Fin (2 ^ b)) :
    splitFinPow a b (joinFinPow a b pr) = pr :=
  Prod.ext
    (Fin.ext (by dsimp [splitFinPow, joinFinPow]; rw [Nat.mul_comm,
      Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt pr.2.isLt, Nat.add_zero]))
    (Fin.ext (by dsimp [splitFinPow, joinFinPow]; rw [Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt pr.2.isLt]))

/-- Cardinality invariance under splitting `Fin (2 ^ (a + b))` into `Fin (2 ^ a) × Fin (2 ^ b)`. -/
theorem card_filter_splitFinPow (a b : Nat) (P : Fin (2 ^ a) → Fin (2 ^ b) → Bool) :
    (Finset.univ.filter (fun idx : Fin (2 ^ (a + b)) =>
      P (splitFinPow a b idx).1 (splitFinPow a b idx).2 = true)).card =
    (Finset.univ.filter (fun pr : Fin (2 ^ a) × Fin (2 ^ b) => P pr.1 pr.2 = true)).card := by
  refine Finset.card_bij (fun idx _ => splitFinPow a b idx) ?_ ?_ ?_
  · intro idx hi; simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
  · intro _ _ _ _ heq; exact splitFinPow_inj a b heq
  · intro pr hpr
    refine ⟨joinFinPow a b pr, ?_, splitFinPow_joinFinPow a b pr⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, splitFinPow_joinFinPow] using hpr

/-- MSB-first strict lexicographic comparison on equal-length words (`false < true`). -/
def lexLtWord : Word → Word → Bool
  | [], [] => false
  | a :: as, b :: bs => if a == b then lexLtWord as bs else (!a && b)
  | _, _ => false

/-- MSB-first non-strict lexicographic comparison on equal-length words. -/
def lexLeWord (u v : Word) : Bool :=
  lexLtWord u v || (u == v)

/-- On equal-length words, `lexLtWord u v = true` iff `natOfWord u < natOfWord v`. -/
theorem lexLtWord_iff_natOfWord_lt {u v : Word} (hlen : u.length = v.length) :
    lexLtWord u v = true ↔ natOfWord u < natOfWord v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => simp [lexLtWord, natOfWord]
      | cons _ _ => simp at hlen
  | cons a as ih =>
      cases v with
      | nil => simp at hlen
      | cons b bs =>
          have hlen' : as.length = bs.length := Nat.succ.inj hlen
          have has := natOfWord_lt as
          rw [hlen'] at has
          have hbs := natOfWord_lt bs
          simp only [lexLtWord, natOfWord, hlen']
          cases a <;> cases b
          · simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
            exact ih hlen'
          · simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_self,
              Nat.zero_add, true_iff]
            omega
          · simp only [beq_iff_eq, Bool.true_eq_false, ↓reduceIte, Bool.not_true, Bool.and_self,
              Bool.false_eq_true, Nat.zero_add, false_iff, Nat.not_lt]
            omega
          · simp only [beq_self_eq_true, ↓reduceIte, Nat.add_lt_add_iff_left]
            exact ih hlen'

/-- On equal-length words, `lexLeWord u v = true` iff `natOfWord u ≤ natOfWord v`. -/
theorem lexLeWord_iff_natOfWord_le {u v : Word} (hlen : u.length = v.length) :
    lexLeWord u v = true ↔ natOfWord u ≤ natOfWord v := by
  simp only [lexLeWord, Bool.or_eq_true, lexLtWord_iff_natOfWord_lt hlen, beq_iff_eq]
  constructor
  · rintro (hlt | rfl)
    · exact Nat.le_of_lt hlt
    · exact le_refl _
  · intro hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · right
      have hu := wordOfFin_finOfWord u.length u rfl
      have hv := wordOfFin_finOfWord u.length v hlen.symm
      rw [← hu, ← hv]
      congr 1
      exact Fin.ext heq

/-- `lexLtWord` is computable in `CorePolyTimeFn`. -/
theorem core_lexLtWord {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [lexLtWord (f x) (g x)]) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let ab := fstWord acc
    let st := sndWord acc
    if !st.isEmpty then acc
    else
      let a := fstWord ab
      let b := sndWord ab
      if a.isEmpty || b.isEmpty then pairWord ab [false]
      else
        let ah := a.headD false
        let bh := b.headD false
        if ah == bh then pairWord (pairWord a.tail b.tail) []
        else pairWord ab [!ah && bh]
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hab := core_fst_of hacc
  have hst := core_snd_of hacc
  have ha := core_fst_of hab
  have hb := core_snd_of hab
  have hah : CorePolyTimeFn (fun p => [(fstWord (fstWord (fstWord (sndWord p)))).headD false]) :=
    (core_ite (core_comp core_headBit ha) (core_const [true]) (core_const [false])).of_eq fun p => by
      cases fstWord (fstWord (fstWord (sndWord p))) with | nil => rfl | cons c _ => cases c <;> rfl
  have hbh : CorePolyTimeFn (fun p => [(sndWord (fstWord (fstWord (sndWord p)))).headD false]) :=
    (core_ite (core_comp core_headBit hb) (core_const [true]) (core_const [false])).of_eq fun p => by
      cases sndWord (fstWord (fstWord (sndWord p))) with | nil => rfl | cons c _ => cases c <;> rfl
  have hstNonEmpty : CorePolyTimeFn (fun p => [!(sndWord (fstWord (sndWord p))).isEmpty]) :=
    core_notBool (core_isNil_of hst)
  have hAnyEmpty : CorePolyTimeFn (fun p =>
      [(fstWord (fstWord (fstWord (sndWord p)))).isEmpty ||
       (sndWord (fstWord (fstWord (sndWord p)))).isEmpty]) :=
    core_orBool (core_isNil_of ha) (core_isNil_of hb)
  have hEqHead : CorePolyTimeFn (fun p =>
      [((fstWord (fstWord (fstWord (sndWord p)))).headD false) ==
       ((sndWord (fstWord (fstWord (sndWord p)))).headD false)]) :=
    (core_eq hah hbh).of_eq fun p => by
      congr 1; cases (fstWord (fstWord (fstWord (sndWord p)))).headD false <;>
        cases (sndWord (fstWord (fstWord (sndWord p)))).headD false <;> rfl
  have hLtHead : CorePolyTimeFn (fun p =>
      [!((fstWord (fstWord (fstWord (sndWord p)))).headD false) &&
       ((sndWord (fstWord (fstWord (sndWord p)))).headD false)]) :=
    core_andBool (core_notBool hah) hbh
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hstNonEmpty hacc
      (core_iteBool hAnyEmpty (core_pair hab (core_const [false]))
        (core_iteBool hEqHead
          (core_pair (core_pair (core_tailW_of ha) (core_tailW_of hb)) (core_const []))
          (core_pair hab hLtHead)))).of_eq fun _ => rfl
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  have hg' : CorePolyTimeFn g := ⟨wg⟩
  let cB := 6 * (wf.coeff + wg.coeff) + 20
  let kB := max wf.deg wg.deg
  have hloop := core_loopBits_bounded (core_consBit_of hf' true)
    (core_pair (core_pair hf' hg') (core_const [])) hstep
    (fun u acc => ∃ a b st, acc = pairWord (pairWord a b) st ∧
      a.length ≤ (f u).length ∧ b.length ≤ (g u).length ∧ st.length ≤ 1) cB kB
    (fun u => ⟨f u, g u, [], rfl, le_refl _, le_refl _, Nat.zero_le 1⟩)
    (fun u _ acc ⟨a, b, st, hacc_eq, ha_le, hb_le, hst_le⟩ => by
      subst hacc_eq
      have h1 : 1 ≤ (u.length + 1) ^ kB := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hfu : (f u).length ≤ wf.coeff * (u.length + 1) ^ kB :=
        le_trans (wf.len_le u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hgu : (g u).length ≤ wg.coeff * (u.length + 1) ^ kB :=
        le_trans (wg.len_le u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      refine ⟨by
        rw [pairWord_length, pairWord_length]
        dsimp only [cB]
        have hmul : (6 * (wf.coeff + wg.coeff) + 20) * (u.length + 1) ^ kB =
            6 * (wf.coeff * (u.length + 1) ^ kB) + 6 * (wg.coeff * (u.length + 1) ^ kB) +
            20 * (u.length + 1) ^ kB := by ring
        omega, ?_⟩
      dsimp only [step]
      simp only [fstWord_pairWord, sndWord_pairWord]
      by_cases hstE : (!st.isEmpty) = true
      · simp only [hstE, ↓reduceIte]
        exact ⟨a, b, st, rfl, ha_le, hb_le, hst_le⟩
      · simp only [hstE, Bool.false_eq_true, ↓reduceIte]
        by_cases hem : (a.isEmpty || b.isEmpty) = true
        · simp only [hem, ↓reduceIte]
          exact ⟨a, b, [false], rfl, ha_le, hb_le, le_refl 1⟩
        · simp only [hem, Bool.false_eq_true, ↓reduceIte]
          by_cases heq : (a.headD false == b.headD false) = true
          · simp only [heq, ↓reduceIte]
            exact ⟨a.tail, b.tail, [], rfl, le_trans (by cases a <;> simp) ha_le,
              le_trans (by cases b <;> simp) hb_le, Nat.zero_le 1⟩
          · simp only [heq, Bool.false_eq_true, ↓reduceIte]
            exact ⟨a, b, [!a.headD false && b.headD false], rfl, ha_le, hb_le, le_refl 1⟩)
  have hfold_done : ∀ (bs ab : Word) (res : Bool) (u : Word),
      bs.foldl (fun acc bit => step bit acc u) (pairWord ab [res]) = pairWord ab [res] := by
    intro bs
    induction bs with
    | nil => intros; rfl
    | cons _ bs ih =>
        intro ab res u
        simp only [List.foldl_cons, step, sndWord_pairWord,
          List.isEmpty_cons, Bool.not_false, ↓reduceIte]
        exact ih ab res u
  have hfold_run : ∀ (bs a b u : Word), a.length < bs.length →
      sndWord (bs.foldl (fun acc bit => step bit acc u) (pairWord (pairWord a b) [])) =
        [lexLtWord a b] := by
    intro bs
    induction bs with
    | nil => intro a b u h; simp at h
    | cons _ bs ih =>
        intro a b u h
        cases a with
        | nil =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_or]
            rw [hfold_done bs (pairWord [] b) false u]
            cases b <;> simp [lexLtWord, sndWord_pairWord]
        | cons ah atail =>
            cases b with
            | nil =>
                simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
                  List.isEmpty_nil, List.isEmpty_cons, Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte, Bool.or_true]
                rw [hfold_done bs (pairWord (ah :: atail) []) false u]
                simp [lexLtWord, sndWord_pairWord]
            | cons bh btail =>
                simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
                  List.isEmpty_nil, List.isEmpty_cons, Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte, Bool.or_self, List.headD_cons, List.tail_cons, lexLtWord]
                by_cases heq : (ah == bh) = true
                · simp only [heq, ↓reduceIte]
                  exact ih atail btail u (by simp at h; omega)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte]
                  rw [hfold_done bs (pairWord (ah :: atail) (bh :: btail)) (!ah && bh) u]
                  simp [sndWord_pairWord]
  exact (core_snd_of hloop).of_eq fun x => hfold_run (true :: f x) (f x) (g x) x (by simp)

/-- `lexLeWord` is computable in `CorePolyTimeFn`. -/
theorem core_lexLeWord {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [lexLeWord (f x) (g x)]) :=
  (core_orBool (core_lexLtWord hf hg) (core_eq hf hg)).of_eq fun _ => rfl

/-- Fixed-length MSB-first binary increment (`w + 1 mod 2^|w|`) on a `Word`. -/
def incFixedWord : Word → Word
  | [] => []
  | b :: bs =>
      let rest := incFixedWord bs
      let carry := bs.all id
      (xor b carry) :: rest

/-- Length preservation for `incFixedWord`. -/
@[simp] theorem incFixedWord_length (w : Word) : (incFixedWord w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ bs ih => simp [incFixedWord, ih]

/-- Arithmetic characterization: `natOfWord (incFixedWord w) = (natOfWord w + 1) % 2^|w|`. -/
theorem natOfWord_incFixedWord (w : Word) :
    natOfWord (incFixedWord w) = (natOfWord w + 1) % 2 ^ w.length := by
  induction w with
  | nil => simp [incFixedWord, natOfWord]
  | cons b bs ih =>
      have hall_iff : bs.all id = true ↔ natOfWord bs + 1 = 2 ^ bs.length := by
        clear ih
        induction bs with
        | nil => simp [natOfWord]
        | cons c cs ihc =>
            have hcs := natOfWord_lt cs
            simp only [List.all_cons, id_eq, Bool.and_eq_true, natOfWord, List.length_cons,
              Nat.pow_succ]
            cases c
            · simp only [Bool.false_eq_true, false_and, ↓reduceIte, Nat.zero_add, false_iff]
              omega
            · simp only [true_and, ↓reduceIte]
              constructor
              · intro h; have := ihc.mp h; omega
              · intro h; exact ihc.mpr (by omega)
      have hbs := natOfWord_lt bs
      simp only [incFixedWord, natOfWord, incFixedWord_length, ih, List.length_cons, Nat.pow_succ]
      by_cases hcarry : bs.all id = true
      · have hmax := hall_iff.mp hcarry
        rw [hcarry, hmax, Nat.mod_self, Nat.add_zero]
        cases b
        · simp only [Bool.xor_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
          rw [show natOfWord bs + 1 = 2 ^ bs.length from hmax]
          symm; exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos bs.length; omega)
        · simp only [Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [show 2 ^ bs.length + natOfWord bs + 1 = 2 ^ bs.length * 2 by omega, Nat.mod_self]
      · have hlt : natOfWord bs + 1 < 2 ^ bs.length := by
          have hne : natOfWord bs + 1 ≠ 2 ^ bs.length := fun h => hcarry (hall_iff.mpr h)
          omega
        have hcb : bs.all id = false := Bool.eq_false_iff.mpr hcarry
        rw [hcb, Nat.mod_eq_of_lt hlt]
        cases b
        · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          symm; exact Nat.mod_eq_of_lt (by omega)
        · simp only [Bool.xor_false, ↓reduceIte]
          symm; exact Nat.mod_eq_of_lt (by omega)

/-- Computing `incFixedWord` lies in `CorePolyTimeFn`. -/
theorem core_incFixedWord : CorePolyTimeFn incFixedWord := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    let co := sndWord acc
    let carry := (fstWord co).headD false
    let out := sndWord co
    if rem.isEmpty then acc
    else
      let b := rem.headD false
      pairWord rem.tail (pairWord [b && carry] (xor b carry :: out))
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hco := core_snd_of hacc
  have hcarry : CorePolyTimeFn (fun p => [(fstWord (sndWord (fstWord (sndWord p)))).headD false]) :=
    (core_ite (core_comp core_headBit (core_fst_of hco)) (core_const [true])
      (core_const [false])).of_eq fun p => by
      cases fstWord (sndWord (fstWord (sndWord p))) with | nil => rfl | cons c _ => cases c <;> rfl
  have hout := core_snd_of hco
  have hb : CorePolyTimeFn (fun p => [(fstWord (fstWord (sndWord p))).headD false]) :=
    (core_ite (core_comp core_headBit hrem) (core_const [true])
      (core_const [false])).of_eq fun p => by
      cases fstWord (fstWord (sndWord p)) with | nil => rfl | cons c _ => cases c <;> rfl
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair (core_andBool hb hcarry)
          (core_iteBool (core_xorBool hb hcarry) (core_consBit_of hout true)
            (core_consBit_of hout false))))).of_eq fun p => by
      dsimp only [step]
      cases (fstWord (fstWord (sndWord p))).isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (fstWord (fstWord (sndWord p))).headD false <;>
          cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;> rfl
      · rfl
  have hloop := core_loopBits_bounded core_id
    (core_pair core_reverseW (core_pair (core_const [true]) (core_const []))) hstep
    (fun u acc => ∃ rem c out, acc = pairWord rem (pairWord [c] out) ∧
      rem.length + out.length = u.length) 6 1
    (fun u => ⟨u.reverse, true, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, c, out, hacc_eq, hl⟩ => by
      subst hacc_eq
      refine ⟨by rw [pairWord_length, pairWord_length, List.length_singleton, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], c, out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons b rs =>
          exact ⟨rs, b && c, xor b c :: out, by
            simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons],
            by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (bs rem out u : Word) (c : Bool), rem.length = bs.length →
      sndWord (sndWord (bs.foldl (fun a bit => step bit a u)
        (pairWord rem (pairWord [c] out)))) =
        (if c then incFixedWord rem.reverse else rem.reverse) ++ out := by
    intro bs
    induction bs with
    | nil =>
        intro rem out u c h
        cases rem with
        | nil => cases c <;> simp [incFixedWord, sndWord_pairWord]
        | cons _ _ => simp at h
    | cons _ bs ih =>
        intro rem out u c h
        cases rem with
        | nil => simp at h
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
            rw [ih rs (xor b c :: out) u (b && c) (Nat.succ.inj h)]
            -- Relate `(if b && c then incFixedWord rs.reverse else rs.reverse) ++ xor b c :: out`
            -- to `(if c then incFixedWord (rs.reverse ++ [b]) else rs.reverse ++ [b]) ++ out`
            suffices haux : ∀ (w : Word) (b c : Bool),
                (if b && c then incFixedWord w else w) ++ [xor b c] =
                  if c then incFixedWord (w ++ [b]) else w ++ [b] by
              have := haux rs.reverse b c
              simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
                congrArg (· ++ out) this
            intro w b c
            cases c with
            | false => simp
            | true =>
                simp only [Bool.and_true, Bool.xor_true, ↓reduceIte]
                induction w with
                | nil => cases b <;> rfl
                | cons a as iha =>
                    simp only [List.cons_append, incFixedWord, List.all_append, List.all_cons,
                      List.all_nil, id_eq, Bool.and_true]
                    cases b
                    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.xor_false,
                        List.cons_append, List.cons.injEq, true_and]
                      simpa only [Bool.false_eq_true, ↓reduceIte] using iha
                    · simp only [↓reduceIte, Bool.and_true, List.cons_append, List.cons.injEq, true_and]
                      simpa only [↓reduceIte] using iha
  exact (core_snd_of (core_snd_of hloop)).of_eq fun x => by
    have h := hfold x x.reverse [] x true (by simp)
    simpa only [List.reverse_reverse, ↓reduceIte, List.append_nil] using h

/-- Encoding a list of words into a single `Word` using self-delimiting `pairWord` cons cells. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- Decoding a `Word` back into a `List Word` (inverse to `encodeWordList`). -/
def decodeWordListAux : Nat → Word → List Word
  | 0, _ => []
  | fuel + 1, z =>
      match unpairWord z with
      | none => []
      | some (w, rest) => w :: decodeWordListAux fuel rest

/-- Canonical word-list decoder bounded by `z.length`. -/
def decodeWordList (z : Word) : List Word :=
  decodeWordListAux z.length z

/-- Helper: `decodeWordListAux` recovers `ws` whenever `fuel ≥ (encodeWordList ws).length`. -/
theorem decodeWordListAux_encodeWordList (ws : List Word) (fuel : Nat)
    (hfuel : (encodeWordList ws).length ≤ fuel) :
    decodeWordListAux fuel (encodeWordList ws) = ws := by
  induction ws generalizing fuel with
  | nil =>
      cases fuel with
      | zero => rfl
      | succ k => simp [encodeWordList, decodeWordListAux, unpairWord, SATCertificate.parseUnary]
  | cons w rest ih =>
      cases fuel with
      | zero =>
          simp only [encodeWordList, pairWord_length] at hfuel; omega
      | succ k =>
          simp only [encodeWordList, decodeWordListAux, unpairWord_pairWord]
          congr 1
          apply ih k
          simp only [encodeWordList, pairWord_length] at hfuel; omega

/-- Left inverse: `decodeWordList (encodeWordList ws) = ws`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws :=
  decodeWordListAux_encodeWordList ws _ (le_refl _)

/-- Membership of `q` in a `pairWord`-encoded word list `zs`, computable in `CorePolyTimeFn`. -/
def memWordList (q zs : Word) : Bool :=
  (decodeWordList zs).contains q

/-- `memWordList` is computable in `CorePolyTimeFn`. -/
theorem core_memWordList {fq fzs : Word → Word}
    (hfq : CorePolyTimeFn fq) (hfzs : CorePolyTimeFn fzs) :
    CorePolyTimeFn (fun x => [memWordList (fq x) (fzs x)]) := by
  -- Use `core_listSearch` on `(fzs x)` checking `w == fq x`!
  -- Wait: let's implement directly with `core_loopBits_bounded` over `fzs x` for self-containment.
  let step : Bool → Word → Word → Word := fun _ acc u =>
    let rem := fstWord acc
    let found := (sndWord acc).headD false
    if found || !isPairWord rem then acc
    else
      let w := fstWord rem
      let rest := sndWord rem
      if w == fq u then pairWord rest [true] else pairWord rest [false]
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of hacc
  have hfound : CorePolyTimeFn (fun p => [(sndWord (fstWord (sndWord p))).headD false]) :=
    (core_ite (core_comp core_headBit (core_snd_of hacc)) (core_const [true])
      (core_const [false])).of_eq fun p => by
      cases sndWord (fstWord (sndWord p)) with | nil => rfl | cons c _ => cases c <;> rfl
  have hisPair : CorePolyTimeFn (fun p => [isPairWord (fstWord (fstWord (sndWord p)))]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) hrem
  have hstop : CorePolyTimeFn (fun p =>
      [(sndWord (fstWord (sndWord p))).headD false ||
       !isPairWord (fstWord (fstWord (sndWord p)))]) :=
    core_orBool hfound (core_notBool hisPair)
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hstop hacc
      (core_iteBool (core_eq (core_fst_of hrem) (core_comp hfq hu))
        (core_pair (core_snd_of hrem) (core_const [true]))
        (core_pair (core_snd_of hrem) (core_const [false])))).of_eq fun _ => rfl
  rcases hfzs with ⟨wzs⟩
  have hfzs' : CorePolyTimeFn fzs := ⟨wzs⟩
  let cB := 3 * wzs.coeff + 5
  let kB := wzs.deg
  have hloop := core_loopBits_bounded hfzs' (core_pair hfzs' (core_const [false])) hstep
    (fun u acc => ∃ rem b, acc = pairWord rem [b] ∧ rem.length ≤ (fzs u).length) cB kB
    (fun u => ⟨fzs u, false, rfl, le_refl _⟩)
    (fun u _ acc ⟨rem, b, hacc_eq, hle⟩ => by
      subst hacc_eq
      have h1 : 1 ≤ (u.length + 1) ^ wzs.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hlen := wzs.len_le u
      refine ⟨by
        rw [pairWord_length, List.length_singleton]
        dsimp only [cB, kB]
        have : (3 * wzs.coeff + 5) * (u.length + 1) ^ wzs.deg =
            3 * (wzs.coeff * (u.length + 1) ^ wzs.deg) + 5 * (u.length + 1) ^ wzs.deg := by ring
        omega, ?_⟩
      dsimp only [step]
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      by_cases hs : (b || !isPairWord rem) = true
      · simp only [hs, ↓reduceIte]
        exact ⟨rem, b, rfl, hle⟩
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        by_cases heq : (fstWord rem == fq u) = true
        · simp only [heq, ↓reduceIte]
          exact ⟨sndWord rem, true, rfl, le_trans (sndWord_length_le rem) hle⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte]
          exact ⟨sndWord rem, false, rfl, le_trans (sndWord_length_le rem) hle⟩)
  have hfold_true : ∀ (bs rem u : Word),
      sndWord (bs.foldl (fun a bit => step bit a u) (pairWord rem [true])) = [true] := by
    intro bs
    induction bs with
    | nil => intros; simp [sndWord_pairWord]
    | cons _ bs ih =>
        intro rem u
        simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
          List.headD_cons, Bool.true_or, ↓reduceIte]
        exact ih rem u
  have hfold_run : ∀ (bs rem u : Word),
      sndWord (bs.foldl (fun a bit => step bit a u) (pairWord rem [false])) =
        [(decodeWordListAux bs.length rem).contains (fq u)] := by
    intro bs
    induction bs with
    | nil => intro rem u; simp [decodeWordListAux, sndWord_pairWord]
    | cons _ bs ih =>
        intro rem u
        simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
          List.headD_cons, Bool.false_or, List.length_cons, decodeWordListAux]
        cases hup : unpairWord rem with
        | none =>
            have hnotp : isPairWord rem = false :=
              Bool.eq_false_iff.mpr fun hb => by
                obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb
                simp [hup] at hxy
            simp only [hnotp, Bool.not_false, ↓reduceIte]
            have hstay : ∀ (cs : Word),
                sndWord (cs.foldl (fun a bit => step bit a u) (pairWord rem [false])) = [false] := by
              intro cs
              induction cs with
              | nil => simp [sndWord_pairWord]
              | cons _ cs ihc =>
                  simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
                    List.headD_cons, Bool.false_or, hnotp, Bool.not_false, ↓reduceIte]
                  exact ihc
            exact hstay bs
        | some pr =>
            rcases pr with ⟨w, rest⟩
            have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
            have hfst : fstWord rem = w := by simp [fstWord, hup]
            have hsnd : sndWord rem = rest := by simp [sndWord, hup]
            simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfst, hsnd,
              List.contains_cons]
            by_cases heq : (w == fq u) = true
            · have heq' : (fq u == w) = true := by
                rw [beq_iff_eq] at heq ⊢; exact heq.symm
              simp only [heq, heq', ↓reduceIte, Bool.true_or]
              exact hfold_true bs rest u
            · have heq' : (fq u == w) = false := by
                cases h : (fq u == w) with
                | false => rfl
                | true =>
                    exfalso; apply heq
                    rw [beq_iff_eq] at h ⊢; exact h.symm
              simp only [heq, heq', Bool.false_eq_true, ↓reduceIte, Bool.false_or]
              exact ih rest u
  exact (core_snd_of hloop).of_eq fun x => hfold_run (fzs x) (fzs x) x

/-! ## Section 3: Witness Counting, Binary Prefix Trees, and `1-wd` Chains -/

/-- Number of accepting witnesses `y ∈ {0, 1}^len` for verifier `V` on input `x`. -/
def countWitnesses (V : Lang) (x : Word) (len : Nat) : Nat :=
  (Finset.univ.filter (fun i : Fin (2 ^ len) => V (pairWord x (wordOfFin len i)) = true)).card

/-- Congruence for `countWitnesses` under pointwise agreement on `len`-bit witnesses. -/
theorem countWitnesses_congr {V₁ V₂ : Lang} {x : Word} {len : Nat}
    (h : ∀ i : Fin (2 ^ len), V₁ (pairWord x (wordOfFin len i)) = V₂ (pairWord x (wordOfFin len i))) :
    countWitnesses V₁ x len = countWitnesses V₂ x len := by
  unfold countWitnesses
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h i]

/-- Number of accepting extensions `v ∈ {0, 1}^{m - |u|}` of prefix `u` (`|u| ≤ m`). -/
def prefixCount (V : Lang) (x u : Word) (m : Nat) : Nat :=
  (Finset.univ.filter (fun i : Fin (2 ^ (m - u.length)) =>
    V (pairWord x (u ++ wordOfFin (m - u.length) i)) = true)).card

/-- At the empty root prefix `[]`, `prefixCount` equals `countWitnesses`. -/
@[simp] theorem prefixCount_nil (V : Lang) (x : Word) (m : Nat) :
    prefixCount V x [] m = countWitnesses V x m := by
  simp [prefixCount, countWitnesses]

/-- At any leaf `|u| = m`, `prefixCount` equals `1` if `V(x, u) = true` and `0` otherwise. -/
theorem prefixCount_leaf (V : Lang) (x u : Word) (m : Nat) (hu : u.length = m) :
    prefixCount V x u m = if V (pairWord x u) = true then 1 else 0 := by
  have hsub : m - u.length = 0 := by omega
  unfold prefixCount
  rw [hsub]
  have hfin : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, by decide⟩} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext; have := i.isLt; simp at this; omega
  rw [hfin]
  by_cases hV : V (pairWord x u) = true
  · simp [wordOfFin, hV]
  · simp [wordOfFin, hV]

/-- Exact binary prefix-tree self-reducibility:
`prefixCount V x u m = prefixCount V x (u ++ [false]) m + prefixCount V x (u ++ [true]) m`. -/
theorem prefixCount_branch (V : Lang) (x u : Word) (m : Nat) (hu : u.length < m) :
    prefixCount V x u m =
      prefixCount V x (u ++ [false]) m + prefixCount V x (u ++ [true]) m := by
  let r := m - (u.length + 1)
  have hr : m - u.length = r + 1 := by omega
  have hr0 : m - (u ++ [false]).length = r := by simp [r]
  have hr1 : m - (u ++ [true]).length = r := by simp [r]
  unfold prefixCount
  rw [hr0, hr1]
  have hcast :
      (Finset.univ.filter (fun i : Fin (2 ^ (m - u.length)) =>
          V (pairWord x (u ++ wordOfFin (m - u.length) i)) = true)).card =
      (Finset.univ.filter (fun i : Fin (2 ^ (r + 1)) =>
          V (pairWord x (u ++ wordOfFin (r + 1) i)) = true)).card := by
    generalize hk : m - u.length = k
    rw [hk] at hr; subst hr; rfl
  rw [hcast]
  let S := Finset.univ.filter (fun i : Fin (2 ^ (r + 1)) =>
    V (pairWord x (u ++ wordOfFin (r + 1) i)) = true)
  let S0 := Finset.univ.filter (fun i : Fin (2 ^ r) =>
    V (pairWord x ((u ++ [false]) ++ wordOfFin r i)) = true)
  let S1 := Finset.univ.filter (fun i : Fin (2 ^ r) =>
    V (pairWord x ((u ++ [true]) ++ wordOfFin r i)) = true)
  have hsplit : S = (S.filter (fun i => i.val < 2 ^ r)) ∪ (S.filter (fun i => ¬ i.val < 2 ^ r)) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (S.filter (fun i => i.val < 2 ^ r))
      (S.filter (fun i => ¬ i.val < 2 ^ r)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  change S.card = S0.card + S1.card
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun i _ => ⟨i.val % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, S0] at hi ⊢
      have hge : ¬ (2 ^ r ≤ i.val) := by omega
      have hwf : wordOfFin (r + 1) i = false :: wordOfFin r ⟨i.val % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩ := by
        simp [wordOfFin, decide_eq_false hge]
      simpa only [hwf, List.append_assoc, List.singleton_append] using hi.1
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, S] at hi₁ hi₂
      have hv : i₁.val % 2 ^ r = i₂.val % 2 ^ r := congrArg Fin.val heq
      rw [Nat.mod_eq_of_lt hi₁.2, Nat.mod_eq_of_lt hi₂.2] at hv
      exact Fin.ext hv
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0] at hj
      let i : Fin (2 ^ (r + 1)) := ⟨j.val, by rw [Nat.pow_succ]; have := j.isLt; omega⟩
      refine ⟨i, ?_, by ext; exact Nat.mod_eq_of_lt j.isLt⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      refine ⟨?_, j.isLt⟩
      have hge : ¬ (2 ^ r ≤ i.val) := by have := j.isLt; dsimp [i]; omega
      have hwf : wordOfFin (r + 1) i = false :: wordOfFin r j := by
        simp only [wordOfFin, decide_eq_false hge, List.cons.injEq, true_and]
        congr 1; ext; exact Nat.mod_eq_of_lt j.isLt
      simpa only [hwf, List.append_assoc, List.singleton_append] using hj
  · refine Finset.card_bij (fun i _ => ⟨i.val % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, S1] at hi ⊢
      have hge : 2 ^ r ≤ i.val := Nat.le_of_not_lt hi.2
      have hwf : wordOfFin (r + 1) i = true :: wordOfFin r ⟨i.val % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩ := by
        simp [wordOfFin, decide_eq_true hge]
      simpa only [hwf, List.append_assoc, List.singleton_append] using hi.1
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, S] at hi₁ hi₂
      have hge₁ : 2 ^ r ≤ i₁.val := Nat.le_of_not_lt hi₁.2
      have hge₂ : 2 ^ r ≤ i₂.val := Nat.le_of_not_lt hi₂.2
      have hlt₁ : i₁.val < 2 ^ r * 2 := by simpa [Nat.pow_succ] using i₁.isLt
      have hlt₂ : i₂.val < 2 ^ r * 2 := by simpa [Nat.pow_succ] using i₂.isLt
      have hm1 : i₁.val % 2 ^ r = i₁.val - 2 ^ r := by
        have hq : i₁.val / 2 ^ r = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        have hd := Nat.div_add_mod i₁.val (2 ^ r); rw [hq, Nat.mul_one] at hd; omega
      have hm2 : i₂.val % 2 ^ r = i₂.val - 2 ^ r := by
        have hq : i₂.val / 2 ^ r = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        have hd := Nat.div_add_mod i₂.val (2 ^ r); rw [hq, Nat.mul_one] at hd; omega
      have hv : i₁.val % 2 ^ r = i₂.val % 2 ^ r := congrArg Fin.val heq
      rw [hm1, hm2] at hv
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1] at hj
      let i : Fin (2 ^ (r + 1)) := ⟨2 ^ r + j.val, by rw [Nat.pow_succ]; have := j.isLt; omega⟩
      refine ⟨i, ?_, by ext; dsimp [i]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      refine ⟨?_, by dsimp [i]; omega⟩
      have hge : 2 ^ r ≤ i.val := by dsimp [i]; omega
      have hwf : wordOfFin (r + 1) i = true :: wordOfFin r j := by
        simp only [wordOfFin, decide_eq_true hge, List.cons.injEq, true_and]
        congr 1; ext; dsimp [i]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
      simpa only [hwf, List.append_assoc, List.singleton_append] using hj

/-- Cumulative count of accepting witnesses `i ≤ w` (the `1-wd` self-reducible witness chain). -/
def uptoCount (V : Lang) (x : Word) (m w : Nat) : Nat :=
  (Finset.univ.filter (fun i : Fin (2 ^ m) =>
    i.val ≤ w ∧ V (pairWord x (wordOfFin m i)) = true)).card

/-- Base case `w = 0` of the `1-wd` chain `uptoCount`. -/
theorem uptoCount_zero (V : Lang) (x : Word) (m : Nat) :
    uptoCount V x m 0 =
      if V (pairWord x (wordOfFin m ⟨0, Nat.two_pow_pos m⟩)) = true then 1 else 0 := by
  unfold uptoCount
  by_cases hV : V (pairWord x (wordOfFin m ⟨0, Nat.two_pow_pos m⟩)) = true
  · have heq : Finset.univ.filter (fun i : Fin (2 ^ m) =>
        i.val ≤ 0 ∧ V (pairWord x (wordOfFin m i)) = true) = {⟨0, Nat.two_pow_pos m⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ⟨h0, _⟩; exact Fin.ext (Nat.eq_zero_of_le_zero h0)
      · rintro rfl; exact ⟨le_refl 0, hV⟩
    rw [heq, Finset.card_singleton]
    simp only [hV, ↓reduceIte]
  · have heq : Finset.univ.filter (fun i : Fin (2 ^ m) =>
        i.val ≤ 0 ∧ V (pairWord x (wordOfFin m i)) = true) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro ⟨h0, hv⟩
      have hi : i = ⟨0, Nat.two_pow_pos m⟩ := Fin.ext (Nat.eq_zero_of_le_zero h0)
      rw [hi] at hv; exact hV hv
    rw [heq, Finset.card_empty]
    change 0 = if V (pairWord x (wordOfFin m ⟨0, Nat.two_pow_pos m⟩)) = true then 1 else 0
    split_ifs
    rfl

/-- Exact one-word-decreasing (`1-wd`) step recurrence for `uptoCount`. -/
theorem uptoCount_succ (V : Lang) (x : Word) (m w : Nat) (hw : w + 1 < 2 ^ m) :
    uptoCount V x m (w + 1) =
      uptoCount V x m w +
        if V (pairWord x (wordOfFin m ⟨w + 1, hw⟩)) = true then 1 else 0 := by
  unfold uptoCount
  let A := Finset.univ.filter (fun i : Fin (2 ^ m) =>
    i.val ≤ w ∧ V (pairWord x (wordOfFin m i)) = true)
  let B := Finset.univ.filter (fun i : Fin (2 ^ m) =>
    i.val ≤ w + 1 ∧ V (pairWord x (wordOfFin m i)) = true)
  let idx : Fin (2 ^ m) := ⟨w + 1, hw⟩
  change B.card = A.card + if V (pairWord x (wordOfFin m idx)) = true then 1 else 0
  by_cases hV : V (pairWord x (wordOfFin m idx)) = true
  · have hmem : idx ∉ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hle; dsimp [idx] at hle; omega
    have hB : B = insert idx A := by
      ext i
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hle, hv⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact Or.inr ⟨Nat.lt_succ_iff.mp hlt, hv⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hle, hv⟩)
        · exact ⟨le_refl _, hV⟩
        · exact ⟨Nat.le_succ_of_le hle, hv⟩
    rw [hB, Finset.card_insert_of_notMem hmem]
    simp only [hV, ↓reduceIte]
  · have hB : B = A := by
      ext i
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hle, hv⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact ⟨Nat.lt_succ_iff.mp hlt, hv⟩
        · exfalso
          have hi : i = idx := Fin.ext heq
          rw [hi] at hv; exact hV hv
      · intro ⟨hle, hv⟩; exact ⟨Nat.le_succ_of_le hle, hv⟩
    rw [hB]
    simp [hV]

/-- At the top index `2 ^ m - 1`, `uptoCount` equals `countWitnesses`. -/
theorem uptoCount_top (V : Lang) (x : Word) (m : Nat) :
    uptoCount V x m (2 ^ m - 1) = countWitnesses V x m := by
  unfold uptoCount countWitnesses
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro _; have := i.isLt; omega

/-- Upper bound `countWitnesses V x len ≤ 2 ^ len`. -/
theorem countWitnesses_le (V : Lang) (x : Word) (len : Nat) :
    countWitnesses V x len ≤ 2 ^ len := by
  unfold countWitnesses
  calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (2 ^ len))).card :=
        Finset.card_filter_le _ _
    _ = 2 ^ len := by simp

/-! ## Section 4: Complexity Classes, Sparsity, Reducibilities, and Adaptive Oracle Machines -/

/-- Nondeterministic polynomial time (`NP`) via polynomial-length witness search. -/
def InNP (L : Lang) : Prop :=
  ∃ (m : PolyExpr) (V : Lang), InP V ∧
    ∀ x : Word, L x = true ↔
      ∃ i : Fin (2 ^ m.eval x.length), V (pairWord x (wordOfFin (m.eval x.length) i)) = true

/-- Co-nondeterministic polynomial time (`coNP`). -/
def InCoNP (L : Lang) : Prop :=
  InNP (fun x => !L x)

/-- Second existential level of the polynomial-time hierarchy (`Σ_2^P`). -/
def InSigmaP2 (L : Lang) : Prop :=
  ∃ (m : PolyExpr) (F : Lang), InCoNP F ∧
    ∀ x : Word, L x = true ↔
      ∃ i : Fin (2 ^ m.eval x.length), F (pairWord x (wordOfFin (m.eval x.length) i)) = true

/-- Counting function class `#P`. -/
def InSharpP (f : Word → Nat) : Prop :=
  ∃ (m : PolyExpr) (V : Lang), InP V ∧
    ∀ x : Word, f x = countWitnesses V x (m.eval x.length)

/-- Modular counting class `Mod_k P`: `x ∈ L ↔ f(x) ≢ 0 (mod k)` for some `f ∈ #P`. -/
def InModP (k : Nat) (L : Lang) : Prop :=
  ∃ f : Word → Nat, InSharpP f ∧ ∀ x : Word, L x = decide (f x % k ≠ 0)

/-- Parity polynomial time `⊕P = Mod_2 P`. -/
abbrev InParityP (L : Lang) : Prop :=
  InModP 2 L

/-- Exact counting class `C=P`: accepting witness count equals exact half `2^m` of `2^(m+1)`. -/
def InCeqP (L : Lang) : Prop :=
  ∃ (m : PolyExpr) (V : Lang), InP V ∧
    ∀ x : Word, L x = decide (2 * countWitnesses V x (m.eval x.length + 1) = 2 ^ (m.eval x.length + 1))

/-- Probabilistic polynomial time `PP`: accepting witness count is at least half `2^(m-1)`. -/
def InPP (L : Lang) : Prop :=
  ∃ (m : PolyExpr) (V : Lang), InP V ∧
    ∀ x : Word, L x = decide (2 ^ m.eval x.length ≤ 2 * countWitnesses V x (m.eval x.length))

/-- Recursive alternating witness-tree evaluator (even depths existential `||`, odd depths universal `&&`). -/
def evalAltTree (V : Lang) (x : Word) : Nat → Word → Bool
  | 0, u => V (pairWord x u)
  | r + 1, u =>
      let b0 := evalAltTree V x r (u ++ [false])
      let b1 := evalAltTree V x r (u ++ [true])
      if u.length % 2 == 0 then (b0 || b1) else (b0 && b1)

/-- Polynomial-space / polynomial-depth alternating tree class (`PSPACE = APTIME`). -/
def InPSPACE (L : Lang) : Prop :=
  ∃ (m : PolyExpr) (V : Lang), InP V ∧
    ∀ x : Word, L x = evalAltTree V x (m.eval x.length) []

/-- Number of strings of exact length `n` belonging to language `S`. -/
def sparseCountAt (S : Lang) (n : Nat) : Nat :=
  (Finset.univ.filter (fun i : Fin (2 ^ n) => S (wordOfFin n i) = true)).card

/-- A language `S` is sparse if `|S^{= n}| ≤ c * (n + 1) ^ d` for fixed constants `c, d`. -/
def IsSparse (S : Lang) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, sparseCountAt S n ≤ c * (n + 1) ^ d

/-- Cumulative bound: for any `B`-sparse set `S`, the `Finset` of all `w ∈ S` of length `≤ L`
has cardinality at most `c * (L + 1) ^ (d + 1)`. -/
theorem IsSparse.exists_upto_finset {S : Lang} (hS : IsSparse S) :
    ∃ c d : Nat, ∀ L : Nat, ∃ T : Finset Word,
      (∀ w : Word, w ∈ T ↔ w.length ≤ L ∧ S w = true) ∧
      T.card ≤ c * (L + 1) ^ d := by
  rcases hS with ⟨c, d, hc⟩
  refine ⟨c, d + 1, fun L => ?_⟩
  let layer : Nat → Finset Word := fun n =>
    (Finset.univ.filter (fun i : Fin (2 ^ n) => S (wordOfFin n i) = true)).image (wordOfFin n)
  let T : Finset Word := (Finset.range (L + 1)).biUnion layer
  refine ⟨T, fun w => ?_, ?_⟩
  · simp only [T, Finset.mem_biUnion, Finset.mem_range, layer, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨n, hn, i, hi, rfl⟩
      exact ⟨by simp; omega, hi⟩
    · rintro ⟨hlen, hSw⟩
      refine ⟨w.length, by omega, finOfWord w.length w rfl, ?_, wordOfFin_finOfWord _ _ _⟩
      simpa only [wordOfFin_finOfWord] using hSw
  · calc T.card
        ≤ ∑ n ∈ Finset.range (L + 1), (layer n).card := Finset.card_biUnion_le
      _ ≤ ∑ n ∈ Finset.range (L + 1), c * (L + 1) ^ d := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hlt : n < L + 1 := Finset.mem_range.mp hn
          calc (layer n).card
              ≤ sparseCountAt S n := Finset.card_image_le
            _ ≤ c * (n + 1) ^ d := hc n
            _ ≤ c * (L + 1) ^ d :=
                Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
      _ = (L + 1) * (c * (L + 1) ^ d) := by simp
      _ = c * (L + 1) ^ (d + 1) := by rw [Nat.pow_succ]; ring

/-- Polynomial-time many-one reduction `L ≤_m^p S`. -/
def ReducesM (L S : Lang) : Prop :=
  ∃ f : Word → Word, CorePolyTimeFn f ∧ ∀ x : Word, L x = S (f x)

/-- Index a `2^k`-bit truth table word `tt` at query-answer assignment `bs : Fin k → Bool`. -/
def natOfBits : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, bs => (if bs 0 then 2 ^ k else 0) + natOfBits (fun i : Fin k => bs i.succ)

/-- Strict upper bound `natOfBits bs < 2 ^ k`. -/
theorem natOfBits_lt : {k : Nat} → (bs : Fin k → Bool) → natOfBits bs < 2 ^ k
  | 0, _ => by simp [natOfBits]
  | k + 1, bs => by
      have ih := natOfBits_lt (fun i : Fin k => bs i.succ)
      simp only [natOfBits, Nat.pow_succ]
      cases bs 0 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)

/-- Evaluate a truth-table word `tt` on a `k`-bit oracle answer vector `bs : Fin k → Bool`. -/
def evalTTWord (k : Nat) (tt : Word) (bs : Fin k → Bool) : Bool :=
  tt.getD (natOfBits bs) false

/-- Polynomial-time `k`-bounded truth-table reduction `L ≤_{k-tt}^p S`. -/
def ReducesBTT (k : Nat) (L S : Lang) : Prop :=
  ∃ (queries : Fin k → Word → Word) (ttGen : Word → Word),
    (∀ i : Fin k, CorePolyTimeFn (queries i)) ∧
    CorePolyTimeFn ttGen ∧
    ∀ x : Word, L x = evalTTWord k (ttGen x) (fun i => S (queries i x))

/-- Polynomial-time unbounded-arity conjunctive truth-table reduction `L ≤_c^p S`. -/
def ReducesCTT (L S : Lang) : Prop :=
  ∃ qList : Word → Word, CorePolyTimeFn qList ∧
    ∀ x : Word, L x = decide (∀ q ∈ decodeWordList (qList x), S q = true)

/-- Many-one reducibility implies `1`-bounded truth-table reducibility. -/
theorem reducesM_implies_btt_one {L S : Lang} (h : ReducesM L S) : ReducesBTT 1 L S := by
  rcases h with ⟨f, hf, hspec⟩
  refine ⟨fun _ => f, fun _ => [false, true], fun _ => hf, core_const [false, true], fun x => ?_⟩
  rw [hspec x]
  unfold evalTTWord natOfBits
  cases hsf : S (f x)
  · simp [hsf, natOfBits]
  · simp [hsf, natOfBits]; decide

/-- `ReducesBTT k` is closed under complementation of the source language `L`. -/
theorem reducesBTT_not {k : Nat} {L S : Lang} (h : ReducesBTT k L S) :
    ReducesBTT k (fun x => !L x) S := by
  rcases h with ⟨queries, ttGen, hq, htt, hspec⟩
  -- Build a `2^k`-bit negated truth table word directly by indexing bits `0 .. 2^k - 1`.
  have hbit : ∀ j : Nat, CorePolyTimeFn (fun x => [!(ttGen x).getD j false]) := by
    intro j
    have hdrop : CorePolyTimeFn (fun x => (ttGen x).drop j) := by
      simpa only [List.length_replicate] using core_drop htt (core_const (List.replicate j true))
    have hget : CorePolyTimeFn (fun x => [(ttGen x).getD j false]) :=
      (core_ite (core_comp core_headBit hdrop) (core_const [true])
        (core_const [false])).of_eq fun x => by
        rw [List.getD_eq_getElem?_getD]
        cases h : (ttGen x).drop j with
        | nil =>
            have hle : (ttGen x).length ≤ j := List.drop_eq_nil_iff.mp h
            rw [List.getElem?_eq_none hle]; rfl
        | cons b bs =>
            have hhd : ((ttGen x).drop j).head? = some b := by simp [h]
            rw [List.head?_drop] at hhd
            rw [hhd]; cases b <;> rfl
    exact core_notBool hget
  let negTT : Nat → Word → Word := fun len x =>
    (List.range len).map (fun j => !(ttGen x).getD j false)
  have hneg : ∀ len : Nat, CorePolyTimeFn (negTT len) := by
    intro len
    induction len with
    | zero => exact core_const []
    | succ n ih =>
        exact (core_append ih (hbit n)).of_eq fun x => by
          simp [negTT, List.range_succ]
  refine ⟨queries, negTT (2 ^ k), hq, hneg (2 ^ k), fun x => ?_⟩
  dsimp only
  rw [hspec x]
  unfold evalTTWord
  have hlt := natOfBits_lt (fun i : Fin k => S (queries i x))
  simp only [negTT, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hlt, Option.map_some, Option.getD_some]

/-- `ReducesBTT k` is closed under precomposition with any `CorePolyTimeFn`. -/
theorem reducesBTT_comp {k : Nat} {L S : Lang} {f : Word → Word}
    (h : ReducesBTT k L S) (hf : CorePolyTimeFn f) :
    ReducesBTT k (fun x => L (f x)) S := by
  rcases h with ⟨queries, ttGen, hq, htt, hspec⟩
  exact ⟨fun i x => queries i (f x), fun x => ttGen (f x),
    fun i => core_comp (hq i) hf, core_comp htt hf, fun x => hspec (f x)⟩

/-- `ReducesCTT` is closed under precomposition with any `CorePolyTimeFn`. -/
theorem reducesCTT_comp {L S : Lang} {f : Word → Word}
    (h : ReducesCTT L S) (hf : CorePolyTimeFn f) :
    ReducesCTT (fun x => L (f x)) S := by
  rcases h with ⟨qList, hq, hspec⟩
  exact ⟨fun x => qList (f x), core_comp hq hf, fun x => hspec (f x)⟩

/-- Adaptive polynomial-time oracle machine making `rounds(|x|)` sequential queries to oracle `A`,
with clocked polynomial-time `initFn`, `queryFn`, `stepFn`, `acceptFn` and state-length invariant. -/
structure OraclePolyMachine where
  -- Polynomial bound on the number of sequential adaptive oracle queries.
  rounds : PolyExpr
  -- Initial state function computed from input `x`.
  initFn : Word → Word
  -- Query function computed from `(x, state)`.
  queryFn : Word → Word
  -- State transition computed from `([oracle_bit], (x, state))`.
  stepFn : Word → Word
  -- Final acceptance predicate computed from `(x, state)`.
  acceptFn : Word → Bool
  -- Polynomial-time computability of `initFn`.
  hInit : CorePolyTimeFn initFn
  -- Polynomial-time computability of `queryFn`.
  hQuery : CorePolyTimeFn queryFn
  -- Polynomial-time computability of `stepFn`.
  hStep : CorePolyTimeFn stepFn
  -- Polynomial-time computability of `acceptFn`.
  hAccept : CorePolyTimeFn (fun z => [acceptFn z])
  -- Polynomial state-length invariant bound `cB * (|x| + 1) ^ kB`.
  stateCoeff : Nat
  -- Polynomial state-length invariant degree.
  stateDeg : Nat
  -- Initial state satisfies the length bound.
  hInitLen : ∀ x : Word, (initFn x).length ≤ stateCoeff * (x.length + 1) ^ stateDeg
  -- Each transition preserves the state-length bound for either oracle answer.
  hStepLen : ∀ (x st : Word) (b : Bool),
    st.length ≤ stateCoeff * (x.length + 1) ^ stateDeg →
    (stepFn (pairWord [b] (pairWord x st))).length ≤ stateCoeff * (x.length + 1) ^ stateDeg

/-- Run an `OraclePolyMachine` for `r` steps with oracle `A` starting from state `st`. -/
def OraclePolyMachine.runSteps (M : OraclePolyMachine) (A : Lang) (x : Word) :
    Nat → Word → Word
  | 0, st => st
  | r + 1, st =>
      let q := M.queryFn (pairWord x st)
      let b := A q
      M.runSteps A x r (M.stepFn (pairWord [b] (pairWord x st)))

/-- Decision output of `M` with oracle `A` on input `x`. -/
def OraclePolyMachine.decide (M : OraclePolyMachine) (A : Lang) (x : Word) : Bool :=
  M.acceptFn (pairWord x (M.runSteps A x (M.rounds.eval x.length) (M.initFn x)))

/-- Relativized polynomial time `P^A` via clocked adaptive `OraclePolyMachine`. -/
def InPRel (A : Lang) (L : Lang) : Prop :=
  ∃ M : OraclePolyMachine, ∀ x : Word, L x = M.decide A x

/-- Every `InP` language lies in `InPRel A` for any oracle `A` (`0` oracle queries). -/
theorem inP_subset_inPRel (A : Lang) {L : Lang} (hL : InP L) : InPRel A L := by
  refine ⟨⟨.const 0, fun _ => [], fun _ => [], fun _ => [], fun z => L (fstWord z),
    core_const [], core_const [], core_const [], inP_comp hL core_fst,
    1, 0, fun _ => by simp, fun _ _ _ _ => by simp⟩, fun x => ?_⟩
  simp [OraclePolyMachine.decide, OraclePolyMachine.runSteps, PolyExpr.eval, fstWord_pairWord]

/-- Any language `L` many-one reducible to `A` lies in `InPRel A` (`1` oracle query). -/
theorem reducesM_subset_inPRel {A L : Lang} (h : ReducesM L A) : InPRel A L := by
  rcases h with ⟨f, hf, hspec⟩
  refine ⟨⟨.const 1, fun _ => [], fun z => f (fstWord z), fun z => fstWord z,
    fun z => (sndWord z).headD false,
    core_const [], core_comp hf core_fst, core_fst,
    (core_ite (core_comp core_headBit core_snd) (core_const [true])
      (core_const [false])).of_eq fun z => by
      cases sndWord z with | nil => rfl | cons c _ => cases c <;> rfl,
    1, 0, fun _ => by simp, fun _ _ _ _ => by simp [fstWord_pairWord]⟩, fun x => ?_⟩
  simp [OraclePolyMachine.decide, OraclePolyMachine.runSteps, PolyExpr.eval,
    fstWord_pairWord, sndWord_pairWord, hspec x]

/-! ## Basic Inclusions Among `P`, `NP`, `coNP`, `Mod_k P`, `C=P`, `PP`, and `PSPACE` -/

/-- `InP ⊆ InNP`. -/
theorem inP_subset_np {L : Lang} (hL : InP L) : InNP L := by
  refine ⟨.const 0, fun z => L (fstWord z), inP_comp hL core_fst, fun x => ?_⟩
  simp only [PolyExpr.eval, Nat.pow_zero, fstWord_pairWord]
  exact ⟨fun h => ⟨⟨0, by decide⟩, h⟩, fun ⟨_, h⟩ => h⟩

/-- `InP ⊆ InCoNP`. -/
theorem inP_subset_coNP {L : Lang} (hL : InP L) : InCoNP L :=
  inP_subset_np (inP_not hL)

/-- `InP ⊆ InModP k` for every modulus `k ≥ 2`. -/
theorem inP_subset_modP {k : Nat} (hk : 2 ≤ k) {L : Lang} (hL : InP L) : InModP k L := by
  refine ⟨fun x => countWitnesses (fun z => L (fstWord z)) x 0,
    ⟨.const 0, fun z => L (fstWord z), inP_comp hL core_fst, fun _ => rfl⟩, fun x => ?_⟩
  have hc : countWitnesses (fun z => L (fstWord z)) x 0 = if L x = true then 1 else 0 := by
    have := prefixCount_leaf (fun z => L (fstWord z)) x [] 0 rfl
    simpa only [prefixCount_nil, fstWord_pairWord] using this
  change L x = decide (countWitnesses (fun z => L (fstWord z)) x 0 % k ≠ 0)
  rw [hc]
  cases L x
  · simp
  · simp [Nat.mod_eq_of_lt (by omega : 1 < k)]

/-- `InP ⊆ InCeqP`. -/
theorem inP_subset_ceqP {L : Lang} (hL : InP L) : InCeqP L := by
  let V : Lang := fun z =>
    if (sndWord z).headD false then !L (fstWord z) else true
  have hhd : CorePolyTimeFn (fun z => [(sndWord z).headD false]) :=
    (core_ite (core_comp core_headBit core_snd) (core_const [true])
      (core_const [false])).of_eq fun z => by
      cases sndWord z with | nil => rfl | cons c _ => cases c <;> rfl
  have hV : InP V := inP_ite hhd (inP_not (inP_comp hL core_fst)) (inP_const true)
  refine ⟨.const 0, V, hV, fun x => ?_⟩
  have hbr := prefixCount_branch V x [] 1 (by decide)
  rw [prefixCount_nil, List.nil_append, List.nil_append,
    prefixCount_leaf V x [false] 1 rfl, prefixCount_leaf V x [true] 1 rfl] at hbr
  simp only [PolyExpr.eval, Nat.zero_add, Nat.pow_one]
  rw [hbr]
  simp only [V, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
  cases L x <;> decide

/-- `InP ⊆ InPP`. -/
theorem inP_subset_pp {L : Lang} (hL : InP L) : InPP L := by
  refine ⟨.const 0, fun z => L (fstWord z), inP_comp hL core_fst, fun x => ?_⟩
  have hc : countWitnesses (fun z => L (fstWord z)) x 0 = if L x = true then 1 else 0 := by
    have := prefixCount_leaf (fun z => L (fstWord z)) x [] 0 rfl
    simpa only [prefixCount_nil, fstWord_pairWord] using this
  change L x = decide (2 ^ 0 ≤ 2 * countWitnesses (fun z => L (fstWord z)) x 0)
  rw [Nat.pow_zero, hc]
  cases L x <;> decide

/-- `InNP ⊆ InPP`: pad an `m`-bit `NP` verifier with `2^m` dummy accepting paths on `[false]`. -/
theorem inNP_subset_pp {L : Lang} (hL : InNP L) : InPP L := by
  rcases hL with ⟨m, V, hV, hspec⟩
  have hhd : CorePolyTimeFn (fun z => [(sndWord z).headD false]) :=
    (core_ite (core_comp core_headBit core_snd) (core_const [true])
      (core_const [false])).of_eq fun z => by
      cases sndWord z with | nil => rfl | cons c _ => cases c <;> rfl
  let V2 : Lang := fun z =>
    let x := fstWord z
    let y := sndWord z
    if y.headD false then V (pairWord x y.tail)
    else !(y.tail.all (fun b => !b))
  have hV2 : InP V2 :=
    inP_ite hhd
      (inP_comp hV (core_pair core_fst (core_tailW_of core_snd)))
      (inP_not (inP_comp core_allFalse (core_tailW_of core_snd)))
  refine ⟨.add (.const 1) m, V2, hV2, fun x => ?_⟩
  let len := m.eval x.length
  have hbr := prefixCount_branch V2 x [] (1 + len) (by simp)
  rw [prefixCount_nil, List.nil_append, List.nil_append] at hbr
  have hleft : prefixCount V2 x [false] (1 + len) = 2 ^ len - 1 := by
    unfold prefixCount
    have hsub : 1 + len - [false].length = len := by simp
    generalize hk : 1 + len - [false].length = k
    rw [hk] at hsub; subst hsub
    have hfil : Finset.univ.filter (fun i : Fin (2 ^ len) =>
        V2 (pairWord x ([false] ++ wordOfFin len i)) = true) =
        Finset.univ.erase ⟨0, Nat.two_pow_pos len⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
        V2, sndWord_pairWord, List.singleton_append, List.headD_cons,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons, Bool.not_eq_true',
        ne_eq, Fin.ext_iff]
      rw [Bool.eq_false_iff, ne_eq, allFalse_wordOfFin_iff]
    rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hright : prefixCount V2 x [true] (1 + len) = countWitnesses V x len := by
    unfold prefixCount countWitnesses
    have hsub : 1 + len - [true].length = len := by simp
    generalize hk : 1 + len - [true].length = k
    rw [hk] at hsub; subst hsub
    congr 1; ext i
    simp [V2, fstWord_pairWord, sndWord_pairWord]
  simp only [PolyExpr.eval]
  change L x = decide (2 ^ (1 + len) ≤ 2 * countWitnesses V2 x (1 + len))
  rw [hbr, hleft, hright]
  have hpos : 1 ≤ 2 ^ len := Nat.two_pow_pos len
  have hpow : 2 ^ (1 + len) = 2 * 2 ^ len := by rw [Nat.pow_add, Nat.pow_one]
  rw [hpow]
  cases hLx : L x
  · symm; rw [decide_eq_false_iff_not]
    have hnone : countWitnesses V x len = 0 := by
      unfold countWitnesses
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hv
      have := (hspec x).mpr ⟨i, hv⟩
      rw [hLx] at this; cases this
    rw [hnone]; omega
  · symm; rw [decide_eq_true_iff]
    rcases (hspec x).mp hLx with ⟨i, hv⟩
    have hge1 : 1 ≤ countWitnesses V x len := by
      unfold countWitnesses
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    omega

/-- `InCoNP ⊆ InCeqP`: a `coNP` language accepts iff its `NP` complement has `0` witnesses,
padded by `2^m` dummy accepting paths on `[false]` so total count equals `2^m` (half of `2^(m+1)`). -/
theorem inCoNP_subset_ceqP {L : Lang} (hL : InCoNP L) : InCeqP L := by
  rcases hL with ⟨m, V, hV, hspec⟩
  let V' : Lang := fun z =>
    let y := sndWord z
    if y.headD false then V (pairWord (fstWord z) y.tail) else true
  have hhd : CorePolyTimeFn (fun z => [(sndWord z).headD false]) :=
    (core_ite (core_comp core_headBit core_snd) (core_const [true])
      (core_const [false])).of_eq fun z => by
      cases sndWord z with | nil => rfl | cons c _ => cases c <;> rfl
  have hV' : InP V' :=
    inP_ite hhd (inP_comp hV (core_pair core_fst (core_tailW_of core_snd))) (inP_const true)
  refine ⟨m, V', hV', fun x => ?_⟩
  let len := m.eval x.length
  have hbr := prefixCount_branch V' x [] (len + 1) (by simp)
  rw [prefixCount_nil, List.nil_append, List.nil_append] at hbr
  have hleft : prefixCount V' x [false] (len + 1) = 2 ^ len := by
    unfold prefixCount
    simp [V', fstWord_pairWord, sndWord_pairWord]
  have hright : prefixCount V' x [true] (len + 1) = countWitnesses V x len := by
    unfold prefixCount countWitnesses
    have hsub : len + 1 - [true].length = len := by simp
    generalize hk : len + 1 - [true].length = k
    rw [hk] at hsub; subst hsub
    congr 1; ext i
    simp [V', fstWord_pairWord, sndWord_pairWord]
  change L x = decide (2 * countWitnesses V' x (len + 1) = 2 ^ (len + 1))
  rw [hbr, hleft, hright, Nat.pow_succ]
  cases hLx : L x
  · symm; rw [decide_eq_false_iff_not]
    have hnotL : (!L x) = true := by simp [hLx]
    rcases (hspec x).mp hnotL with ⟨i, hv⟩
    have hge1 : 1 ≤ countWitnesses V x len :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    omega
  · symm; rw [decide_eq_true_iff]
    have hzero : countWitnesses V x len = 0 := by
      unfold countWitnesses
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hv
      have := (hspec x).mpr ⟨i, hv⟩
      dsimp only at this
      rw [hLx] at this; cases this
    rw [hzero]; omega

/-- `InNP ⊆ InPSPACE`: an `m`-bit existential witness search embeds directly into a `2 * m`-depth
alternating tree whose odd levels ignore the universal bit (repeating the same subtree). -/
theorem inNP_subset_pspace {L : Lang} (hL : InNP L) : InPSPACE L := by
  rcases hL with ⟨m, V, hV, hspec⟩
  -- Extract even-indexed bits from a word `w` of length `2 * m`!
  let evenBits : Word → Word := fun w =>
    (w.foldl (fun acc b =>
      let parity := (fstWord acc).headD false
      let out := sndWord acc
      if !parity then pairWord [true] (b :: out) else pairWord [false] out)
      (pairWord [false] []) |> sndWord).reverse
  have hEvenCore : CorePolyTimeFn evenBits := by
    have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
    -- Track remaining bits in `acc` so `out.length` stays bounded!
    let step2 : Bool → Word → Word → Word := fun _ acc _ =>
      let rem := fstWord acc
      let po := sndWord acc
      let par := (fstWord po).headD false
      let out := sndWord po
      if rem.isEmpty then acc
      else
        let b := rem.headD false
        if !par then pairWord rem.tail (pairWord [true] (b :: out))
        else pairWord rem.tail (pairWord [false] out)
    have hrem := core_fst_of hacc
    have hpo := core_snd_of hacc
    have hpar2 : CorePolyTimeFn (fun p => [(fstWord (sndWord (fstWord (sndWord p)))).headD false]) :=
      (core_ite (core_comp core_headBit (core_fst_of hpo)) (core_const [true])
        (core_const [false])).of_eq fun p => by
        cases fstWord (sndWord (fstWord (sndWord p))) with | nil => rfl | cons c _ => cases c <;> rfl
    have hout2 := core_snd_of hpo
    have hb2 : CorePolyTimeFn (fun p => [(fstWord (fstWord (sndWord p))).headD false]) :=
      (core_ite (core_comp core_headBit hrem) (core_const [true])
        (core_const [false])).of_eq fun p => by
        cases fstWord (fstWord (sndWord p)) with | nil => rfl | cons c _ => cases c <;> rfl
    have hstep2 : CorePolyTimeFn (fun p =>
        step2 ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      (core_iteBool (core_isNil_of hrem) hacc
        (core_iteBool (core_notBool hpar2)
          (core_pair (core_tailW_of hrem)
            (core_pair (core_const [true])
              (core_iteBool hb2 (core_consBit_of hout2 true) (core_consBit_of hout2 false))))
          (core_pair (core_tailW_of hrem) (core_pair (core_const [false]) hout2)))).of_eq fun p => by
        dsimp only [step2]
        cases (fstWord (fstWord (sndWord p))).isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases (fstWord (sndWord (fstWord (sndWord p)))).headD false
          · simp only [Bool.not_false, ↓reduceIte]
            cases (fstWord (fstWord (sndWord p))).headD false <;> rfl
          · rfl
        · rfl
    have hloop := core_loopBits_bounded core_id
      (core_pair core_id (core_pair (core_const [false]) (core_const []))) hstep2
      (fun u acc => ∃ rem par out, acc = pairWord rem (pairWord [par] out) ∧
        rem.length + out.length ≤ u.length) 6 1
      (fun u => ⟨u, false, [], rfl, by simp⟩)
      (fun u _ acc ⟨rem, par, out, hacc_eq, hl⟩ => by
        subst hacc_eq
        refine ⟨by rw [pairWord_length, pairWord_length, List.length_singleton, Nat.pow_one]; omega, ?_⟩
        cases rem with
        | nil => exact ⟨[], par, out, by simp [step2, fstWord_pairWord], hl⟩
        | cons b rs =>
            cases par
            · exact ⟨rs, true, b :: out, by simp [step2, fstWord_pairWord, sndWord_pairWord],
                by simp only [List.length_cons] at hl ⊢; omega⟩
            · exact ⟨rs, false, out, by simp [step2, fstWord_pairWord, sndWord_pairWord],
                by simp only [List.length_cons] at hl ⊢; omega⟩)
    have hfold : ∀ (bs rem out u : Word) (par : Bool), rem.length = bs.length →
        sndWord (bs.foldl (fun a bit => step2 bit a u) (pairWord rem (pairWord [par] out))) =
          rem.foldl (fun acc b =>
            let p := (fstWord acc).headD false
            let o := sndWord acc
            if !p then pairWord [true] (b :: o) else pairWord [false] o)
            (pairWord [par] out) := by
      intro bs
      induction bs with
      | nil =>
          intro rem out u par h
          cases rem with | nil => simp [sndWord_pairWord] | cons _ _ => simp at h
      | cons _ bs ih =>
          intro rem out u par h
          cases rem with
          | nil => simp at h
          | cons b rs =>
              cases par
              · simp only [List.foldl_cons, step2, fstWord_pairWord, sndWord_pairWord,
                  List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
                  List.tail_cons, Bool.not_false]
                exact ih rs (b :: out) u true (Nat.succ.inj h)
              · simp only [List.foldl_cons, step2, fstWord_pairWord, sndWord_pairWord,
                  List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
                  List.tail_cons, Bool.not_true]
                exact ih rs out u false (Nat.succ.inj h)
    exact (core_comp core_reverseW (core_snd_of (core_snd_of hloop))).of_eq fun w => by
      dsimp only [evenBits]
      rw [hfold w w [] w false rfl]
  let V' : Lang := fun z => V (pairWord (fstWord z) (evenBits (sndWord z)))
  have hV' : InP V' := inP_comp hV (core_pair core_fst (core_comp hEvenCore core_snd))
  refine ⟨.mul (.const 2) m, V', hV', fun x => ?_⟩
  have heven_step : ∀ (u : Word) (b c : Bool) (v : Word), u.length % 2 = 0 →
      evenBits ((u ++ [b, c]) ++ v) = evenBits u ++ (b :: evenBits v) := by
    intro u b c v hu
    have hfold_even : ∀ (w : Word) (out : Word), w.length % 2 = 0 →
        w.foldl (fun acc d =>
          let p := (fstWord acc).headD false
          let o := sndWord acc
          if !p then pairWord [true] (d :: o) else pairWord [false] o)
          (pairWord [false] out) =
          pairWord [false] ((evenBits w).reverse ++ out) := by
      intro w
      induction hn : w.length using Nat.strong_induction_on generalizing w with
      | _ n ih =>
          cases w with
          | nil => intro out _; simp [evenBits, sndWord_pairWord]
          | cons d₁ rest =>
              cases rest with
              | nil => intro _ h; rw [← hn] at h; simp at h
              | cons d₂ ws =>
                  intro out hlen
                  have hws_lt : ws.length < n := by rw [← hn]; simp
                  have hws : ws.length % 2 = 0 := by rw [← hn] at hlen; simp at hlen; omega
                  simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                    Bool.not_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
                  have ih1 := ih ws.length hws_lt ws rfl (d₁ :: out) hws
                  have ih2 := ih ws.length hws_lt ws rfl [d₁] hws
                  dsimp only [evenBits]
                  simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                    Bool.not_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
                  rw [ih1, ih2]
                  simp [sndWord_pairWord, List.append_assoc]
    dsimp only [evenBits]
    rw [List.foldl_append, List.foldl_append, hfold_even u [] hu]
    simp only [List.foldl_cons, List.foldl_nil, fstWord_pairWord, sndWord_pairWord,
      List.headD_cons, Bool.not_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    let f : Word → Bool → Word := fun acc d =>
      if !(fstWord acc).headD false then pairWord [true] (d :: sndWord acc)
      else pairWord [false] (sndWord acc)
    have hgen : ∀ (w : Word) (p : Bool) (out : Word),
        w.foldl f (pairWord [p] out) =
          pairWord (fstWord (w.foldl f (pairWord [p] [])))
            (sndWord (w.foldl f (pairWord [p] [])) ++ out) := by
      intro w
      induction w with
      | nil => intro p out; simp [fstWord_pairWord, sndWord_pairWord]
      | cons d ds ihd =>
          intro p out
          cases p
          · simp only [List.foldl_cons, f, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
              Bool.not_false, ↓reduceIte]
            rw [ihd true (d :: out), ihd true [d]]
            simp [fstWord_pairWord, sndWord_pairWord, List.append_assoc]
          · simp only [List.foldl_cons, f, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ihd false out
    have hfold_any : ∀ (w out : Word),
        sndWord (w.foldl f (pairWord [false] out)) = sndWord (w.foldl f (pairWord [false] [])) ++ out := by
      intro w out; rw [hgen w false out, sndWord_pairWord]
    rw [hfold_any v (b :: ((evenBits u).reverse ++ [])), List.append_nil]
    simp [f, List.reverse_append, List.reverse_reverse, List.append_assoc]
  have heval : ∀ (k : Nat) (u : Word), u.length % 2 = 0 →
      (evalAltTree V' x (2 * k) u = true ↔
        ∃ i : Fin (2 ^ k), V (pairWord x (evenBits u ++ wordOfFin k i)) = true) := by
    intro k
    induction k with
    | zero =>
        intro u _
        simp only [evalAltTree, V', fstWord_pairWord, sndWord_pairWord, Nat.pow_zero]
        exact ⟨fun h => ⟨⟨0, by decide⟩, by simpa [wordOfFin] using h⟩,
          fun ⟨_, h⟩ => by simpa [wordOfFin] using h⟩
    | succ k ih =>
        intro u hu
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        simp only [evalAltTree, hu, beq_self_eq_true, ↓reduceIte]
        have hu0 : (u ++ [false]).length % 2 = 1 := by
          simp only [List.length_append, List.length_singleton]; omega
        have hu1 : (u ++ [true]).length % 2 = 1 := by
          simp only [List.length_append, List.length_singleton]; omega
        have hne0 : ((u ++ [false]).length % 2 == 0) = false := by rw [hu0]; rfl
        have hne1 : ((u ++ [true]).length % 2 == 0) = false := by rw [hu1]; rfl
        rw [hne0, hne1]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true]
        have h00 : ((u ++ [false]) ++ [false]).length % 2 = 0 := by simp; omega
        have h01 : ((u ++ [false]) ++ [true]).length % 2 = 0 := by simp; omega
        have h10 : ((u ++ [true]) ++ [false]).length % 2 = 0 := by simp; omega
        have h11 : ((u ++ [true]) ++ [true]).length % 2 = 0 := by simp; omega
        rw [ih _ h00, ih _ h01, ih _ h10, ih _ h11]
        have he00 : evenBits ((u ++ [false]) ++ [false]) = evenBits u ++ [false] := by
          simpa [List.append_assoc, evenBits] using heven_step u false false [] hu
        have he01 : evenBits ((u ++ [false]) ++ [true]) = evenBits u ++ [false] := by
          simpa [List.append_assoc, evenBits] using heven_step u false true [] hu
        have he10 : evenBits ((u ++ [true]) ++ [false]) = evenBits u ++ [true] := by
          simpa [List.append_assoc, evenBits] using heven_step u true false [] hu
        have he11 : evenBits ((u ++ [true]) ++ [true]) = evenBits u ++ [true] := by
          simpa [List.append_assoc, evenBits] using heven_step u true true [] hu
        rw [he00, he01, he10, he11, and_self, and_self]
        constructor
        · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
          · refine ⟨⟨j.val, by rw [Nat.pow_succ]; have := j.isLt; omega⟩, ?_⟩
            have hge : ¬ (2 ^ k ≤ j.val) := by have := j.isLt; omega
            have hwf : wordOfFin (k + 1) ⟨j.val, by rw [Nat.pow_succ]; have := j.isLt; omega⟩ =
                false :: wordOfFin k j := by
              simp only [wordOfFin, decide_eq_false hge, List.cons.injEq, true_and]
              congr 1; ext; exact Nat.mod_eq_of_lt j.isLt
            simpa only [hwf, List.append_assoc, List.singleton_append] using hj
          · refine ⟨⟨2 ^ k + j.val, by rw [Nat.pow_succ]; have := j.isLt; omega⟩, ?_⟩
            have hge : 2 ^ k ≤ 2 ^ k + j.val := Nat.le_add_right _ _
            have hwf : wordOfFin (k + 1) ⟨2 ^ k + j.val, by rw [Nat.pow_succ]; have := j.isLt; omega⟩ =
                true :: wordOfFin k j := by
              simp only [wordOfFin, decide_eq_true hge, List.cons.injEq, true_and]
              congr 1; apply Fin.ext; dsimp only
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
            simpa only [hwf, List.append_assoc, List.singleton_append] using hj
        · rintro ⟨i, hi⟩
          by_cases hge : 2 ^ k ≤ i.val
          · right
            refine ⟨⟨i.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩, ?_⟩
            have hwf : wordOfFin (k + 1) i =
                true :: wordOfFin k ⟨i.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ := by
              simp [wordOfFin, decide_eq_true hge]
            simpa only [hwf, List.append_assoc, List.singleton_append] using hi
          · left
            refine ⟨⟨i.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩, ?_⟩
            have hwf : wordOfFin (k + 1) i =
                false :: wordOfFin k ⟨i.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ := by
              simp [wordOfFin, decide_eq_false hge]
            simpa only [hwf, List.append_assoc, List.singleton_append] using hi
  have hroot := heval (m.eval x.length) [] rfl
  simp only [PolyExpr.eval, evenBits, List.foldl_nil, sndWord_pairWord, List.reverse_nil,
    List.nil_append] at hroot ⊢
  cases hLx : L x <;> cases hEv : evalAltTree V' x (2 * m.eval x.length) []
  · rfl
  · exfalso; have := (hspec x).mpr (hroot.mp hEv); rw [hLx] at this; cases this
  · exfalso; have := hroot.mpr ((hspec x).mp hLx); rw [hEv] at this; cases this
  · rfl

/-! ## Section 5: Prime-Divisor Scaling, Lucas Prime-Power Extraction, and Composite `Mod_k P` -/

/-- Lucas base-`p` digit extraction: for every prime `p`, `n`, and `j`,
`Nat.choose n (p ^ j) % p = (n / p ^ j) % p`. -/
theorem nat_choose_pow_prime_mod {p : Nat} (hp : Nat.Prime p) (n j : Nat) :
    Nat.choose n (p ^ j) % p = (n / p ^ j) % p := by
  have : Fact p.Prime := ⟨hp⟩
  induction j generalizing n with
  | zero => simp [Nat.choose_one_right]
  | succ k ih =>
      have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := p ^ (k + 1))
      have hpow : p ^ (k + 1) = p ^ k * p := Nat.pow_succ p k
      have hmod0 : p ^ (k + 1) % p = 0 := by rw [hpow]; exact Nat.mul_mod_left (p ^ k) p
      have hdiv : p ^ (k + 1) / p = p ^ k := by
        rw [hpow]; exact Nat.mul_div_left (p ^ k) hp.pos
      rw [hmod0, hdiv, Nat.choose_zero_right, Nat.one_mul] at hluc
      change Nat.choose n (p ^ (k + 1)) % p = Nat.choose (n / p) (p ^ k) % p at hluc
      rw [hluc, ih (n / p), Nat.div_div_eq_div_mul, Nat.mul_comm, ← hpow]

/-- Prime-power divisibility criterion via Lucas digits:
`n % p^e ≠ 0 ↔ ∃ j < e, Nat.choose n (p ^ j) % p ≠ 0`. -/
theorem mod_prime_pow_ne_zero_iff_exists_choose {p : Nat} (hp : Nat.Prime p) (n e : Nat) :
    n % p ^ e ≠ 0 ↔ ∃ j : Nat, j < e ∧ Nat.choose n (p ^ j) % p ≠ 0 := by
  induction e generalizing n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
      constructor
      · intro hne
        by_cases h0 : n % p = 0
        · have hdiv : (n / p) % p ^ k ≠ 0 := by
            intro hzero
            apply hne
            have h1 : p ∣ n := Nat.dvd_of_mod_eq_zero h0
            have h2 : p ^ k ∣ n / p := Nat.dvd_of_mod_eq_zero hzero
            have h3 : p * p ^ k ∣ n := by
              rcases h1 with ⟨q, rfl⟩
              rw [Nat.mul_div_cancel_left q hp.pos] at h2
              rcases h2 with ⟨r, rfl⟩
              exact ⟨r, by ring⟩
            rw [Nat.pow_succ', ← Nat.dvd_iff_mod_eq_zero]
            exact h3
          rcases (ih (n / p)).mp hdiv with ⟨j, hj, hcj⟩
          refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
          rw [nat_choose_pow_prime_mod hp, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
          rwa [nat_choose_pow_prime_mod hp] at hcj
        · exact ⟨0, Nat.succ_pos k, by simpa [Nat.choose_one_right] using h0⟩
      · rintro ⟨j, hj, hcj⟩
        rw [nat_choose_pow_prime_mod hp] at hcj
        intro hzero
        have hdvd : p ^ (k + 1) ∣ n := Nat.dvd_of_mod_eq_zero hzero
        have hstep : p ^ (j + 1) ∣ n := dvd_trans (Nat.pow_dvd_pow p (Nat.succ_le_of_lt hj)) hdvd
        rcases hstep with ⟨q, rfl⟩
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)] at hcj
        simp at hcj

/-- Scaling a `#P` function by any fixed natural-number constant `q` stays in `#P`. -/
theorem inSharpP_mul_const {f : Word → Nat} (hf : InSharpP f) (q : Nat) :
    InSharpP (fun x => q * f x) := by
  rcases hf with ⟨m, V, hV, hspec⟩
  let r := Nat.clog 2 (q + 1)
  have hq_le : q < 2 ^ r := by
    have : q + 1 ≤ 2 ^ r := Nat.le_pow_clog (by decide : 1 < 2) (q + 1)
    omega
  let V' : Lang := fun z =>
    let x := fstWord z
    let y := sndWord z
    let tag := y.take r
    let rest := y.drop r
    lexLtWord tag (wordOfFin r ⟨q, hq_le⟩) && V (pairWord x rest)
  have htag : CorePolyTimeFn (fun z => (sndWord z).take r) := by
    simpa only [List.length_replicate] using core_take core_snd (core_const (List.replicate r true))
  have hrest : CorePolyTimeFn (fun z => (sndWord z).drop r) := by
    simpa only [List.length_replicate] using core_drop core_snd (core_const (List.replicate r true))
  have hV' : InP V' :=
    inP_and (core_lexLtWord htag (core_const (wordOfFin r ⟨q, hq_le⟩)))
      (inP_comp hV (core_pair core_fst hrest))
  refine ⟨.add (.const r) m, V', hV', fun x => ?_⟩
  dsimp only
  rw [hspec x]
  simp only [PolyExpr.eval]
  let len := m.eval x.length
  unfold countWitnesses
  let A := Finset.univ.filter (fun j : Fin (2 ^ r) => j.val < q)
  let B := Finset.univ.filter (fun i : Fin (2 ^ len) => V (pairWord x (wordOfFin len i)) = true)
  have hcardA : A.card = q := by
    have hbij : A.card = (Finset.range q).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro a ha
        have hlt := Finset.mem_range.mp ha
        exact ⟨⟨a, lt_trans hlt hq_le⟩, by simp [A, hlt], rfl⟩
    simpa using hbij
  rw [← hcardA, ← Finset.card_product]
  symm
  let P : Fin (2 ^ r) → Fin (2 ^ len) → Bool := fun j i =>
    decide (j.val < q) && V (pairWord x (wordOfFin len i))
  have hf : ∀ idx : Fin (2 ^ (r + len)),
      V' (pairWord x (wordOfFin (r + len) idx)) =
        P (splitFinPow r len idx).1 (splitFinPow r len idx).2 := by
    intro idx
    simp only [V', P, fstWord_pairWord, sndWord_pairWord]
    rw [wordOfFin_splitFinPow r len idx, List.take_left' (wordOfFin_length r _),
      List.drop_left' (wordOfFin_length r _)]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [lexLtWord_iff_natOfWord_lt (by simp), natOfWord_wordOfFin, natOfWord_wordOfFin,
      decide_eq_true_eq]
  change (Finset.univ.filter (fun idx : Fin (2 ^ (r + len)) =>
    V' (pairWord x (wordOfFin (r + len) idx)) = true)).card = (A ×ˢ B).card
  simp_rw [hf]
  rw [card_filter_splitFinPow r len P]
  congr 1; ext pr
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, A, B, P,
    Bool.and_eq_true, decide_eq_true_eq]

/-- Exact cardinality of strictly increasing `c`-tuples in a finite subset `S ⊆ Fin N`
equals `Nat.choose S.card c`. -/
theorem card_strictMono_tuples_eq_choose {N : Nat} (S : Finset (Fin N)) (c : Nat) :
    (Finset.univ.filter (fun t : Fin c → Fin N =>
      (∀ a : Fin c, t a ∈ S) ∧ ∀ a b : Fin c, a < b → t a < t b)).card =
      Nat.choose S.card c := by
  let T := Finset.univ.filter (fun t : Fin c → Fin N =>
    (∀ a : Fin c, t a ∈ S) ∧ ∀ a b : Fin c, a < b → t a < t b)
  let P := S.powersetCard c
  have hP : P.card = Nat.choose S.card c := Finset.card_powersetCard c S
  rw [← hP]
  refine Finset.card_bij (fun t _ => Finset.univ.image t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [Finset.mem_powersetCard]
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
      exact ht.1 a
    · have hinj : Function.Injective t := by
        intro a b hab
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact absurd hab (ne_of_lt (ht.2 a b hlt))
        · rfl
        · exact absurd hab.symm (ne_of_lt (ht.2 b a hgt))
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro t₁ ht₁ t₂ ht₂ himg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    have hsm₁ : StrictMono t₁ := fun a b hab => ht₁.2 a b hab
    have hsm₂ : StrictMono t₂ := fun a b hab => ht₂.2 a b hab
    -- Two strictly monotone functions from `Fin c` with the same image are equal!
    have heq_idx : ∀ k : Nat, (hk : k < c) → t₁ ⟨k, hk⟩ = t₂ ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
          intro hk
          have hm1 : t₁ ⟨k, hk⟩ ∈ Finset.univ.image t₂ :=
            himg ▸ Finset.mem_image_of_mem t₁ (Finset.mem_univ _)
          rcases Finset.mem_image.mp hm1 with ⟨b, _, hb⟩
          have hm2 : t₂ ⟨k, hk⟩ ∈ Finset.univ.image t₁ :=
            himg.symm ▸ Finset.mem_image_of_mem t₂ (Finset.mem_univ _)
          rcases Finset.mem_image.mp hm2 with ⟨a, _, ha⟩
          have hge1 : k ≤ b.val := by
            by_contra hlt
            have hlt' : b.val < k := Nat.lt_of_not_ge hlt
            have heq_b := ih b.val hlt' (lt_trans hlt' hk)
            rw [← heq_b] at hb
            have : t₁ ⟨b.val, lt_trans hlt' hk⟩ < t₁ ⟨k, hk⟩ := hsm₁ (by exact hlt')
            exact ne_of_lt this hb
          have hge2 : k ≤ a.val := by
            by_contra hlt
            have hlt' : a.val < k := Nat.lt_of_not_ge hlt
            have heq_a := ih a.val hlt' (lt_trans hlt' hk)
            rw [heq_a] at ha
            have : t₂ ⟨a.val, lt_trans hlt' hk⟩ < t₂ ⟨k, hk⟩ := hsm₂ (by exact hlt')
            exact ne_of_lt this ha
          have hle1 : t₂ ⟨k, hk⟩ ≤ t₁ ⟨k, hk⟩ := by
            rw [← hb]; exact hsm₂.monotone hge1
          have hle2 : t₁ ⟨k, hk⟩ ≤ t₂ ⟨k, hk⟩ := by
            rw [← ha]; exact hsm₁.monotone hge2
          exact le_antisymm hle2 hle1
    funext i; exact heq_idx i.val i.isLt
  · intro U hU
    rcases Finset.mem_powersetCard.mp hU with ⟨hsub, hcard⟩
    let iso := U.orderIsoOfFin hcard
    let t : Fin c → Fin N := fun a => (iso a).val
    refine ⟨t, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun a => hsub (iso a).property, fun a b hab => iso.strictMono hab⟩
    · ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, t]
      constructor
      · rintro ⟨a, rfl⟩; exact (iso a).property
      · intro hy; exact ⟨iso.symm ⟨y, hy⟩, by simp⟩

/-- Closure of `#P` under any fixed-constant binomial coefficient `x ↦ Nat.choose (f x) c`. -/
theorem inSharpP_choose_const {f : Word → Nat} (hf : InSharpP f) (c : Nat) :
    InSharpP (fun x => Nat.choose (f x) c) := by
  rcases hf with ⟨m, V, hV, hspec⟩
  -- Witness is a `c`-block concatenation `w_0 ++ w_1 ++ ... ++ w_{c-1}` of `m(|x|)`-bit words!
  let sliceAt (j : Nat) : Word → Word := fun z =>
    let len := m.eval (fstWord z).length
    ((sndWord z).drop (j * len)).take len
  have hslice : ∀ j : Nat, CorePolyTimeFn (sliceAt j) := by
    intro j
    have hlen : CorePolyTimeFn (fun z => List.replicate (m.eval (fstWord z).length) true) :=
      core_polyExpr_of m core_fst
    have hjlen : CorePolyTimeFn (fun z => List.replicate (j * m.eval (fstWord z).length) true) := by
      simpa only [List.length_replicate] using core_unaryLenMul (core_const (List.replicate j true)) hlen
    exact (core_take (core_drop core_snd hjlen) hlen).of_eq fun z => by
      simp [sliceAt]
  let checkAll : Lang := fun z =>
    (List.range c).all (fun j => V (pairWord (fstWord z) (sliceAt j z))) &&
    (List.range (c - 1)).all (fun j => lexLtWord (sliceAt j z) (sliceAt (j + 1) z))
  have hcheck : InP checkAll :=
    inP_and
      (inP_listAll (List.range c) (fun j z => V (pairWord (fstWord z) (sliceAt j z)))
        (fun j _ => inP_comp hV (core_pair core_fst (hslice j))))
      (inP_listAll (List.range (c - 1)) (fun j z => lexLtWord (sliceAt j z) (sliceAt (j + 1) z))
        (fun j _ => core_lexLtWord (hslice j) (hslice (j + 1))))
  refine ⟨.mul (.const c) m, checkAll, hcheck, fun x => ?_⟩
  dsimp only
  rw [hspec x]
  let len := m.eval x.length
  let S := Finset.univ.filter (fun i : Fin (2 ^ len) => V (pairWord x (wordOfFin len i)) = true)
  have hS : S.card = countWitnesses V x len := rfl
  rw [← hS, ← card_strictMono_tuples_eq_choose S c]
  -- Bijection between `Fin (2 ^ (c * len))` and `Fin c → Fin (2 ^ len)` via `c` chunks of `len` bits!
  let toTuple (idx : Fin (2 ^ (c * len))) : Fin c → Fin (2 ^ len) := fun a =>
    let w := wordOfFin (c * len) idx
    let sl := (w.drop (a.val * len)).take len
    finOfWord len sl (by
      have ha : a.val + 1 ≤ c := a.isLt
      have hmul : a.val * len + len ≤ c * len := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right len ha
      simp [sl, w]; omega)
  have hconcat_len : ∀ (c' : Nat) (t : Fin c' → Fin (2 ^ len)),
      ((List.finRange c').flatMap (fun a => wordOfFin len (t a))).length = c' * len := by
    intro c' t
    induction c' with
    | zero => simp
    | succ k ih =>
        rw [List.finRange_succ, List.flatMap_cons, List.length_append, wordOfFin_length,
          List.flatMap_map]
        have h' : (List.flatMap (fun a : Fin k => wordOfFin len (t a.succ)) (List.finRange k)).length =
            k * len := ih (fun a => t a.succ)
        rw [h', Nat.succ_mul]; omega
  have hconcat_slice : ∀ (c' : Nat) (t : Fin c' → Fin (2 ^ len)) (a : Fin c'),
      (((List.finRange c').flatMap (fun b => wordOfFin len (t b))).drop (a.val * len)).take len =
        wordOfFin len (t a) := by
    intro c'
    induction c' with
    | zero => intro _ a; exact Fin.elim0 a
    | succ k ih =>
        intro t a
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
        cases a using Fin.cases with
        | zero =>
            simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero]
            exact List.take_left' (wordOfFin_length len _)
        | succ a' =>
            simp only [Fin.val_succ]
            rw [show (a'.val + 1) * len = len + a'.val * len by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm],
              ← List.drop_drop, List.drop_left' (wordOfFin_length len _)]
            exact ih (fun b => t b.succ) a'
  have hslice_reconstruct : ∀ (c' : Nat) (w : Word), w.length = c' * len →
      (List.finRange c').flatMap (fun a => (w.drop (a.val * len)).take len) = w := by
    intro c'
    induction c' with
    | zero => intro w hw; simp at hw; rw [hw]; rfl
    | succ k ih =>
        intro w hw
        rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
        simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, Fin.val_succ]
        have hdrop_len : (w.drop len).length = k * len := by
          rw [List.length_drop, hw, Nat.succ_mul]; omega
        have hstep := ih (w.drop len) hdrop_len
        have hmap_eq : (List.finRange k).flatMap (fun x => (w.drop ((x.val + 1) * len)).take len) =
            (List.finRange k).flatMap (fun x => ((w.drop len).drop (x.val * len)).take len) := by
          congr 1; funext x
          rw [List.drop_drop, show len + x.val * len = (x.val + 1) * len by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]]
        rw [hmap_eq, hstep, List.take_append_drop]
  simp only [PolyExpr.eval]
  unfold countWitnesses
  symm
  refine Finset.card_bij (fun idx _ => toTuple idx) ?_ ?_ ?_
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, checkAll, Bool.and_eq_true,
      List.all_eq_true, List.mem_range] at hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    have hV_ok : ∀ a : Fin c, V (pairWord x (wordOfFin len (toTuple idx a))) = true := by
      intro a
      have ha := hidx.1 a.val a.isLt
      simp only [sliceAt, fstWord_pairWord, sndWord_pairWord] at ha
      simpa only [toTuple, wordOfFin_finOfWord] using ha
    have hlt_adj : ∀ j : Nat, (hj : j + 1 < c) →
        toTuple idx ⟨j, by omega⟩ < toTuple idx ⟨j + 1, hj⟩ := by
      intro j hj
      have hlj := hidx.2 j (by omega)
      simp only [sliceAt, fstWord_pairWord, sndWord_pairWord] at hlj
      have hlen1 : (((wordOfFin (c * len) idx).drop (j * len)).take len).length = len := by
        have : j * len + len ≤ c * len := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right len (by omega)
        simp; omega
      have hlen2 : (((wordOfFin (c * len) idx).drop ((j + 1) * len)).take len).length = len := by
        have : (j + 1) * len + len ≤ c * len := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right len (by omega)
        simp; omega
      have hnat := (lexLtWord_iff_natOfWord_lt (hlen1.trans hlen2.symm)).mp hlj
      exact hnat
    have hsm : ∀ a b : Fin c, a < b → toTuple idx a < toTuple idx b := by
      intro a b hab
      have hchain : ∀ d : Nat, (h : a.val + d + 1 < c) →
          toTuple idx a < toTuple idx ⟨a.val + d + 1, h⟩ := by
        intro d
        induction d with
        | zero => intro h; exact hlt_adj a.val h
        | succ d' ihd =>
            intro h
            exact lt_trans (ihd (by omega)) (hlt_adj (a.val + d' + 1) h)
      have hd : b.val = a.val + (b.val - a.val - 1) + 1 := by
        have : a.val < b.val := hab; omega
      have h := hchain (b.val - a.val - 1) (by omega)
      convert h using 2; exact Fin.ext hd
    exact ⟨hV_ok, hsm⟩
  · intro idx₁ _ idx₂ _ heq
    apply wordOfFin_inj
    rw [← hslice_reconstruct c (wordOfFin (c * len) idx₁) (wordOfFin_length _ _),
      ← hslice_reconstruct c (wordOfFin (c * len) idx₂) (wordOfFin_length _ _)]
    congr 1; funext a
    have ha := congrArg (fun f => wordOfFin len (f a)) heq
    simpa only [toTuple, wordOfFin_finOfWord] using ha
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at ht
    let w := (List.finRange c).flatMap (fun a => wordOfFin len (t a))
    let idx := finOfWord (c * len) w (hconcat_len c t)
    have hto : toTuple idx = t := by
      funext a
      apply wordOfFin_inj
      simp only [toTuple, idx, wordOfFin_finOfWord]
      exact hconcat_slice c t a
    refine ⟨idx, ?_, hto⟩
    have hwf : wordOfFin (c * m.eval x.length) idx = w :=
      wordOfFin_finOfWord (c * len) w (hconcat_len c t)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, checkAll, Bool.and_eq_true,
      List.all_eq_true, List.mem_range, sliceAt, fstWord_pairWord, sndWord_pairWord, hwf]
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have h := hconcat_slice c t ⟨j, hj⟩
      dsimp only [w, len] at h ⊢
      rw [h]; exact ht.1 ⟨j, hj⟩
    · have hj1 : j < c := by omega
      have hj2 : j + 1 < c := by omega
      have h1 := hconcat_slice c t ⟨j, hj1⟩
      have h2 := hconcat_slice c t ⟨j + 1, hj2⟩
      dsimp only [w, len] at h1 h2 ⊢
      rw [h1, h2]
      exact (lexLtWord_iff_natOfWord_lt (by simp)).mpr (by
        simp only [natOfWord_wordOfFin]
        exact ht.2 ⟨j, hj1⟩ ⟨j + 1, hj2⟩ (by exact Nat.lt_succ_self j))

/-- **Prime-Divisor Embedding (`p ∣ k → Mod_p P ⊆ Mod_k P`):**
For every modulus `k ≥ 2` and every prime `p ∣ k`, every `Mod_p P` language lies in `Mod_k P`
by scaling witness counts by `k / p`. -/
theorem ol93_modp_subset_modk {k p : Nat} (hk : 2 ≤ k) (_hp : Nat.Prime p) (hdvd : p ∣ k)
    {L : Lang} (hL : InModP p L) : InModP k L := by
  rcases hdvd with ⟨q, hkq⟩
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp at hkq; omega
    · exact hpos
  rcases hL with ⟨f, hf, hspec⟩
  refine ⟨fun x => q * f x, inSharpP_mul_const hf q, fun x => ?_⟩
  rw [hspec x, hkq, Nat.mul_comm p q, Nat.mul_mod_mul_left]
  congr 1; apply propext
  constructor
  · intro h h0
    apply h
    rcases Nat.mul_eq_zero.mp h0 with hq0 | hf0
    · omega
    · exact hf0
  · intro h h0
    apply h
    rw [h0, Nat.mul_zero]

/-- **Prime-Power Lifting (`Mod_p P ⊆ P → Mod_{p^e} P ⊆ P`):**
By Lucas's base-`p` digit extraction `Nat.choose n (p^j) % p = (n / p^j) % p`, if `Mod_p P ⊆ P`,
then `Mod_{p^e} P ⊆ P` for every exponent `e ≥ 1`. -/
theorem ol93_mod_prime_pow_in_P {p : Nat} (hp : Nat.Prime p)
    (hP : ∀ L : Lang, InModP p L → InP L) (e : Nat) {L : Lang} (hL : InModP (p ^ e) L) :
    InP L := by
  rcases hL with ⟨f, hf, hspec⟩
  let digitLang : Nat → Lang := fun j x => decide (Nat.choose (f x) (p ^ j) % p ≠ 0)
  have hdigit : ∀ j ∈ List.range e, InP (digitLang j) := by
    intro j _
    exact hP (digitLang j) ⟨fun x => Nat.choose (f x) (p ^ j), inSharpP_choose_const hf (p ^ j),
      fun _ => rfl⟩
  refine (inP_listAny (List.range e) digitLang hdigit).of_eq fun x => ?_
  rw [hspec x]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, digitLang, decide_eq_true_eq]
  exact (mod_prime_pow_ne_zero_iff_exists_choose hp (f x) e).symm

/-- **Composite Modulus Decomposition (`ol93_modk_eq_prime_factors_in_P`):**
For every modulus `k ≥ 2`:
1. Every prime divisor `p ∣ k` satisfies `InModP p ⊆ InModP k`;
2. If every prime divisor `p ∣ k` satisfies `InModP p ⊆ InP`, then `InModP k ⊆ InP`. -/
theorem ol93_modk_eq_prime_factors_in_P {k : Nat} (hk : 2 ≤ k) :
    (∀ p : Nat, Nat.Prime p → p ∣ k → ∀ L : Lang, InModP p L → InModP k L) ∧
    ((∀ p : Nat, Nat.Prime p → p ∣ k → ∀ L : Lang, InModP p L → InP L) →
      ∀ L : Lang, InModP k L → InP L) := by
  refine ⟨fun p hp hdvd _ hL => ol93_modp_subset_modk hk hp hdvd hL, fun hall L hL => ?_⟩
  rcases hL with ⟨f, hf, hspec⟩
  let ps : List Nat := k.primeFactors.toList
  let compLang : Nat → Lang := fun p x => decide (f x % p ^ (k.factorization p) ≠ 0)
  have hcomp : ∀ p ∈ ps, InP (compLang p) := by
    intro p hp
    have hmem : p ∈ k.primeFactors := Finset.mem_toList.mp hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hmem
    have hdvd : p ∣ k := Nat.dvd_of_mem_primeFactors hmem
    exact ol93_mod_prime_pow_in_P hprime (hall p hprime hdvd) (k.factorization p)
      ⟨f, hf, fun _ => rfl⟩
  refine (inP_listAny ps compLang hcomp).of_eq fun x => ?_
  rw [hspec x]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, compLang, decide_eq_true_eq, ps, Finset.mem_toList]
  have hk0 : k ≠ 0 := by omega
  constructor
  · rintro ⟨p, hp, hne⟩ hzero
    have hdvd_k : k ∣ f x := Nat.dvd_of_mod_eq_zero hzero
    have hdvd_pe : p ^ k.factorization p ∣ k := Nat.ordProj_dvd k p
    exact hne (Nat.mod_eq_zero_of_dvd (dvd_trans hdvd_pe hdvd_k))
  · intro hne
    by_contra hnot
    push Not at hnot
    apply hne
    apply Nat.mod_eq_zero_of_dvd
    rw [← Nat.prod_factorization_pow_eq_self hk0]
    have hprod_dvd : ∀ s : Finset Nat, (∀ p ∈ s, Nat.Prime p) →
        (∀ p ∈ s, p ^ k.factorization p ∣ f x) → (∏ p ∈ s, p ^ k.factorization p) ∣ f x := by
      intro s
      induction s using Finset.induction_on with
      | empty => intros; simp
      | @insert a s ha ih =>
          intro hpr hd
          rw [Finset.prod_insert ha]
          have ha_pr : Nat.Prime a := hpr a (Finset.mem_insert_self a s)
          have hcop : Nat.Coprime (a ^ k.factorization a) (∏ p ∈ s, p ^ k.factorization p) :=
            Nat.Coprime.prod_right fun p hp =>
              ((Nat.coprime_primes ha_pr (hpr p (Finset.mem_insert_of_mem hp))).mpr
                (fun heq => ha (heq ▸ hp))).pow _ _
          exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
            (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
              (fun p hp => hd p (Finset.mem_insert_of_mem hp)))
    exact hprod_dvd k.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
      (fun p hp => Nat.dvd_of_mod_eq_zero (hnot p hp))

/-! ## Section 6: Canonical `modPComplete p` and Turing Self-Closure `P^{Mod_p P} = Mod_p P` -/

/-- Canonical `Mod_p P`-complete language: unpacks `z = pairWord (pairWord code x) (pairWord pad_t pad_m)`
and accepts iff the number of `|pad_m|`-bit witnesses `y` for which `evalBMCodeBounded |pad_t| 0 code (pairWord x y)`
outputs `[true]` is nonzero modulo `p`. -/
def modPComplete (p : Nat) (z : Word) : Bool :=
  let cx := fstWord z
  let tm := sndWord z
  let code := fstWord cx
  let x := sndWord cx
  let padT := fstWord tm
  let padM := sndWord tm
  let V : Lang := fun arg =>
    evalBMCodeBounded padT.length 0 code (pairWord x (sndWord arg)) == [true]
  decide (countWitnesses V x padM.length % p ≠ 0)

private def modPCompleteVerifier (arg : Word) : Bool :=
  let z := fstWord arg
  let y := sndWord arg
  let cx := fstWord z
  let tm := sndWord z
  let code := fstWord cx
  let x := sndWord cx
  let padT := fstWord tm
  let padM := sndWord tm
  let yPref := y.take padM.length
  let yTail := y.drop padM.length
  yTail.all (fun b => !b) &&
    (evalBMCodeBounded padT.length 0 code (pairWord x yPref) == [true])

private theorem modPCompleteVerifier_inP : InP modPCompleteVerifier := by
  have hcx := core_fst_of core_fst
  have htm := core_snd_of core_fst
  have hcode := core_fst_of hcx
  have hx := core_snd_of hcx
  have hpadT := core_fst_of htm
  have hpadM := core_snd_of htm
  have hyPref := core_take core_snd hpadM
  have hyTail := core_drop core_snd hpadM
  have hev := core_evalBMCodeBounded hcode (core_pair hx hyPref) hpadT 0
  exact (inP_and (inP_comp core_allFalse hyTail) (core_eq hev (core_const [true]))).of_eq
    fun _ => rfl

/-- `modPComplete p` lies in `InModP p`. -/
theorem modPComplete_in_modP (p : Nat) : InModP p (modPComplete p) := by
  refine ⟨fun z => countWitnesses modPCompleteVerifier z z.length,
    ⟨.var, modPCompleteVerifier, modPCompleteVerifier_inP, fun _ => rfl⟩, fun z => ?_⟩
  simp only [modPComplete]
  congr 1; apply propext
  suffices hcnt : countWitnesses modPCompleteVerifier z z.length =
      countWitnesses (fun arg =>
        evalBMCodeBounded (fstWord (sndWord z)).length 0 (fstWord (fstWord z))
          (pairWord (sndWord (fstWord z)) (sndWord arg)) == [true])
        (sndWord (fstWord z)) (sndWord (sndWord z)).length by
    rw [hcnt]
  let padM := sndWord (sndWord z)
  have hpadM_le : padM.length ≤ z.length :=
    le_trans (sndWord_length_le (sndWord z)) (sndWord_length_le z)
  let diff := z.length - padM.length
  have hlen_eq : z.length = padM.length + diff := by omega
  unfold countWitnesses
  have hcast :
      (Finset.univ.filter (fun i : Fin (2 ^ z.length) =>
        modPCompleteVerifier (pairWord z (wordOfFin z.length i)) = true)).card =
      (Finset.univ.filter (fun i : Fin (2 ^ (padM.length + diff)) =>
        modPCompleteVerifier (pairWord z (wordOfFin (padM.length + diff) i)) = true)).card := by
    generalize hk : z.length = k
    rw [hk] at hlen_eq; subst hlen_eq; rfl
  rw [hcast]
  let P : Fin (2 ^ padM.length) → Fin (2 ^ diff) → Bool := fun j d =>
    decide (d.val = 0) &&
      (evalBMCodeBounded (fstWord (sndWord z)).length 0 (fstWord (fstWord z))
        (pairWord (sndWord (fstWord z)) (wordOfFin padM.length j)) == [true])
  have heq_f : ∀ i : Fin (2 ^ (padM.length + diff)),
      modPCompleteVerifier (pairWord z (wordOfFin (padM.length + diff) i)) =
        P (splitFinPow padM.length diff i).1 (splitFinPow padM.length diff i).2 := by
    intro i
    simp only [modPCompleteVerifier, P, fstWord_pairWord, sndWord_pairWord]
    rw [wordOfFin_splitFinPow padM.length diff i,
      List.take_left' (wordOfFin_length padM.length _),
      List.drop_left' (wordOfFin_length padM.length _)]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using allFalse_wordOfFin_iff diff _)
  have hcard1 :
      (Finset.univ.filter (fun i : Fin (2 ^ (padM.length + diff)) =>
        modPCompleteVerifier (pairWord z (wordOfFin (padM.length + diff) i)) = true)).card =
      (Finset.univ.filter (fun pr : Fin (2 ^ padM.length) × Fin (2 ^ diff) =>
        P pr.1 pr.2 = true)).card := by
    simp_rw [heq_f]
    exact card_filter_splitFinPow padM.length diff P
  rw [hcard1]
  refine Finset.card_bij (fun pr _ => pr.1) ?_ ?_ ?_
  · intro pr hpr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Bool.and_eq_true,
      sndWord_pairWord] at hpr ⊢
    exact hpr.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Bool.and_eq_true,
      decide_eq_true_eq] at hp₁ hp₂
    exact Prod.ext heq (Fin.ext (hp₁.1.trans hp₂.1.symm))
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sndWord_pairWord] at hj
    refine ⟨(j, ⟨0, Nat.two_pow_pos diff⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Bool.and_eq_true,
      decide_eq_true_eq]
    exact hj

private def modPCompleteRedFn (code : Word) (tBound m : PolyExpr) (x : Word) : Word :=
  pairWord (pairWord code x)
    (pairWord (List.replicate (tBound.eval x.length) true)
      (List.replicate (m.eval x.length) true))

/-- Every `InModP p` language reduces via `ReducesM` to `modPComplete p`. -/
theorem inModP_reducesM_modPComplete {p : Nat} {L : Lang} (hL : InModP p L) :
    ReducesM L (modPComplete p) := by
  rcases hL with ⟨f, ⟨m, V, hV, hcnt⟩, hspec⟩
  rcases (inP_iff_bmPolyTime V).mp hV with ⟨wV⟩
  let pLen : PolyExpr := PolyExpr.pairLen m
  let tBound : PolyExpr := (PolyExpr.monomial wV.coeff wV.deg).comp pLen
  have hred : CorePolyTimeFn (modPCompleteRedFn (encBMProg wV.prog) tBound m) :=
    core_pair (core_pair (core_const (encBMProg wV.prog)) core_id)
      (core_pair (core_polyExpr tBound) (core_polyExpr m))
  refine ⟨modPCompleteRedFn (encBMProg wV.prog) tBound m, hred, fun x => ?_⟩
  rw [hspec x, hcnt x]
  simp only [modPComplete, modPCompleteRedFn, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  suffices hce : countWitnesses V x (m.eval x.length) =
      countWitnesses (fun arg =>
        evalBMCodeBounded (tBound.eval x.length) 0 (encBMProg wV.prog)
          (pairWord x (sndWord arg)) == [true]) x (m.eval x.length) by
    rw [hce]
  refine countWitnesses_congr fun i => ?_
  simp only [sndWord_pairWord]
  rw [evalBMCodeBounded_eq wV.prog (pairWord x (wordOfFin (m.eval x.length) i))
    (tBound.eval x.length) 0, Nat.pow_zero, Nat.mul_one]
  have harglen : (pairWord x (wordOfFin (m.eval x.length) i)).length = pLen.eval x.length := by
    simp [pLen, pairWord_length]
  have hsp := wV.spec (pairWord x (wordOfFin (m.eval x.length) i))
  rw [harglen] at hsp
  have ht_eq : wV.coeff * (pLen.eval x.length + 1) ^ wV.deg = tBound.eval x.length := by
    simp [tBound]
  rw [ht_eq] at hsp
  have hstep : evalTransducer wV.prog (pairWord x (wordOfFin (m.eval x.length) i))
      (tBound.eval x.length + 1) = some [V (pairWord x (wordOfFin (m.eval x.length) i))] := by
    obtain ⟨t, ht, final, hex, hhalt⟩ := (evalTransducer_spec _ _ _ _).mp hsp
    exact (evalTransducer_spec _ _ _ _).mpr ⟨t, Nat.le_succ_of_le ht, final, hex, hhalt⟩
  rw [hstep, Option.getD_some]
  cases hVi : V (pairWord x (wordOfFin (m.eval x.length) i)) <;> rfl

/-- Fermat's Little Theorem `{0, 1}` indicator modulo a prime `p`:
`n ^ (p - 1) % p = if n % p ≠ 0 then 1 else 0`. -/
theorem fermat_indicator_mod {p : Nat} (hp : Nat.Prime p) (n : Nat) :
    n ^ (p - 1) % p = if n % p ≠ 0 then 1 else 0 := by
  have hp1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
  by_cases hdiv : p ∣ n
  · have hmod0 : n % p = 0 := Nat.mod_eq_zero_of_dvd hdiv
    simp only [hmod0, ne_eq, not_true_eq_false, ↓reduceIte]
    have hd : p ∣ n ^ (p - 1) := dvd_trans hdiv (dvd_pow_self n (by omega))
    exact Nat.mod_eq_zero_of_dvd hd
  · have hmodne : n % p ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
    simp only [hmodne, ne_eq, not_false_eq_true, ↓reduceIte]
    have hcop : n.Coprime p := (hp.coprime_iff_not_dvd.mpr hdiv).symm
    have hferm := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    change n ^ (p - 1) % p = 1 % p at hferm
    rw [hferm, Nat.mod_eq_of_lt hp.one_lt]

/-- Complement indicator modulo a prime `p`:
`(1 + (p - 1) * n ^ (p - 1)) % p = if n % p = 0 then 1 else 0`. -/
theorem fermat_neg_indicator_mod {p : Nat} (hp : Nat.Prime p) (n : Nat) :
    (1 + (p - 1) * n ^ (p - 1)) % p = if n % p = 0 then 1 else 0 := by
  rw [Nat.add_mod, Nat.mul_mod, fermat_indicator_mod hp n]
  by_cases h0 : n % p = 0
  · simp [h0, Nat.mod_eq_of_lt hp.one_lt]
  · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, Nat.mul_one, Nat.mod_mod]
    have hlt : p - 1 < p := Nat.sub_lt hp.pos Nat.one_pos
    rw [Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_of_lt hlt,
      show 1 + (p - 1) = p by omega, Nat.mod_self]

private def ol93CheckTuple (c : Nat) (mA : PolyExpr) (VA : Lang)
    (y : Word) (mQlen : Nat) (rest : Word) : Bool :=
  (List.range c).all fun j =>
    let w := (rest.drop (j * mQlen)).take mQlen
    let yLen := mA.eval y.length
    (w.drop yLen).all (fun b => !b) && VA (pairWord y (w.take yLen))

private def ol93CheckBlock (p : Nat) (hp_lt : p < 2 ^ Nat.clog 2 (p + 1))
    (mA : PolyExpr) (VA : Lang) (y : Word) (a : Bool) (blk : Word) (mQlen : Nat) : Bool :=
  let pBits := Nat.clog 2 (p + 1)
  let tag := blk.take pBits
  let rest := blk.drop pBits
  let allValid := ol93CheckTuple (p - 1) mA VA y mQlen rest
  if a then
    (tag == wordOfFin pBits ⟨0, Nat.two_pow_pos pBits⟩) && allValid
  else
    ((tag == wordOfFin pBits ⟨0, Nat.two_pow_pos pBits⟩) && rest.all (fun b => !b)) ||
    (lexLtWord (wordOfFin pBits ⟨0, Nat.two_pow_pos pBits⟩) tag &&
      lexLtWord tag (wordOfFin pBits ⟨p, hp_lt⟩) && allValid)

private theorem ol93CheckTuple_inP (c : Nat) (mA : PolyExpr) {VA : Lang} (hVA : InP VA) :
    InP (fun z =>
      let y := fstWord z
      let rm := sndWord z
      ol93CheckTuple c mA VA y (sndWord rm).length (fstWord rm)) := by
  have hy := core_fst
  have hrm := core_snd
  have hrest := core_fst_of hrm
  have hmQbud := core_snd_of hrm
  have hyLen : CorePolyTimeFn (fun z => List.replicate (mA.eval (fstWord z).length) true) :=
    core_polyExpr_of mA hy
  refine inP_listAll (List.range c)
    (fun j z =>
      let w := ((fstWord (sndWord z)).drop (j * (sndWord (sndWord z)).length)).take
        (sndWord (sndWord z)).length
      let yL := mA.eval (fstWord z).length
      (w.drop yL).all (fun b => !b) && VA (pairWord (fstWord z) (w.take yL)))
    (fun j _ => ?_)
  have hjlen : CorePolyTimeFn (fun z => List.replicate (j * (sndWord (sndWord z)).length) true) := by
    simpa only [List.length_replicate] using core_unaryLenMul (core_const (List.replicate j true)) hmQbud
  have hw : CorePolyTimeFn (fun z =>
      ((fstWord (sndWord z)).drop (j * (sndWord (sndWord z)).length)).take
        (sndWord (sndWord z)).length) :=
    (core_take (core_drop hrest hjlen) hmQbud).of_eq fun z => by simp [List.length_replicate]
  have hwPref : CorePolyTimeFn (fun z =>
      (((fstWord (sndWord z)).drop (j * (sndWord (sndWord z)).length)).take
        (sndWord (sndWord z)).length).take (mA.eval (fstWord z).length)) :=
    (core_take hw hyLen).of_eq fun z => by simp [List.length_replicate]
  have hwTail : CorePolyTimeFn (fun z =>
      (((fstWord (sndWord z)).drop (j * (sndWord (sndWord z)).length)).take
        (sndWord (sndWord z)).length).drop (mA.eval (fstWord z).length)) :=
    (core_drop hw hyLen).of_eq fun z => by simp [List.length_replicate]
  exact inP_and (inP_comp core_allFalse hwTail) (inP_comp hVA (core_pair hy hwPref))

private theorem ol93CheckBlock_inP (p : Nat) (hp_lt : p < 2 ^ Nat.clog 2 (p + 1))
    (mA : PolyExpr) {VA : Lang} (hVA : InP VA) :
    InP (fun z =>
      let ya := fstWord z
      let bm := sndWord z
      ol93CheckBlock p hp_lt mA VA (fstWord ya) ((sndWord ya).headD false)
        (fstWord bm) (sndWord bm).length) := by
  let pBits := Nat.clog 2 (p + 1)
  have hya := core_fst
  have hbm := core_snd
  have hy := core_fst_of hya
  have ha : CorePolyTimeFn (fun z => [(sndWord (fstWord z)).headD false]) :=
    (core_ite (core_comp core_headBit (core_snd_of hya)) (core_const [true])
      (core_const [false])).of_eq fun z => by
      cases sndWord (fstWord z) with | nil => rfl | cons c _ => cases c <;> rfl
  have hblk := core_fst_of hbm
  have hmQbud := core_snd_of hbm
  have htag : CorePolyTimeFn (fun z => (fstWord (sndWord z)).take pBits) := by
    simpa only [List.length_replicate] using core_take hblk (core_const (List.replicate pBits true))
  have hrest : CorePolyTimeFn (fun z => (fstWord (sndWord z)).drop pBits) := by
    simpa only [List.length_replicate] using core_drop hblk (core_const (List.replicate pBits true))
  have hAllValid : InP (fun z =>
      ol93CheckTuple (p - 1) mA VA (fstWord (fstWord z)) (sndWord (sndWord z)).length
        ((fstWord (sndWord z)).drop pBits)) :=
    (inP_comp (ol93CheckTuple_inP (p - 1) mA hVA)
      (core_pair hy (core_pair hrest hmQbud))).of_eq fun z => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hTag0 := inP_eqWord htag (core_const (wordOfFin pBits ⟨0, Nat.two_pow_pos pBits⟩))
  have hTagGt0 := core_lexLtWord (core_const (wordOfFin pBits ⟨0, Nat.two_pow_pos pBits⟩)) htag
  have hTagLtP := core_lexLtWord htag (core_const (wordOfFin pBits ⟨p, hp_lt⟩))
  exact (inP_ite ha
    (inP_and hTag0 hAllValid)
    (inP_or (inP_and hTag0 (inP_comp core_allFalse hrest))
      (inP_and (inP_and hTagGt0 hTagLtP) hAllValid))).of_eq fun _ => rfl

private theorem ol93SinglePad_count (mA : PolyExpr) (VA : Lang) (y : Word) (mQlen : Nat)
    (hmQle : mA.eval y.length ≤ mQlen) :
    (Finset.univ.filter (fun idx : Fin (2 ^ mQlen) =>
      let w := wordOfFin mQlen idx
      ((w.drop (mA.eval y.length)).all (fun b => !b) &&
        VA (pairWord y (w.take (mA.eval y.length)))) = true)).card =
      countWitnesses VA y (mA.eval y.length) := by
  let yLen := mA.eval y.length
  let diff := mQlen - yLen
  have heq : mQlen = yLen + diff := by omega
  have hcast :
      (Finset.univ.filter (fun idx : Fin (2 ^ mQlen) =>
        (((wordOfFin mQlen idx).drop yLen).all (fun b => !b) &&
          VA (pairWord y ((wordOfFin mQlen idx).take yLen))) = true)).card =
      (Finset.univ.filter (fun idx : Fin (2 ^ (yLen + diff)) =>
        (((wordOfFin (yLen + diff) idx).drop yLen).all (fun b => !b) &&
          VA (pairWord y ((wordOfFin (yLen + diff) idx).take yLen))) = true)).card := by
    generalize hk : mQlen = k
    rw [hk] at heq; subst heq; rfl
  rw [hcast]
  let P : Fin (2 ^ yLen) → Fin (2 ^ diff) → Bool := fun j d =>
    decide (d.val = 0) && VA (pairWord y (wordOfFin yLen j))
  have hf : ∀ idx : Fin (2 ^ (yLen + diff)),
      (((wordOfFin (yLen + diff) idx).drop yLen).all (fun b => !b) &&
        VA (pairWord y ((wordOfFin (yLen + diff) idx).take yLen))) =
        P (splitFinPow yLen diff idx).1 (splitFinPow yLen diff idx).2 := by
    intro idx
    rw [wordOfFin_splitFinPow yLen diff idx,
      List.take_left' (wordOfFin_length yLen _),
      List.drop_left' (wordOfFin_length yLen _)]
    simp only [P]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using allFalse_wordOfFin_iff diff _)
  simp_rw [hf]
  rw [card_filter_splitFinPow yLen diff P]
  unfold countWitnesses
  refine Finset.card_bij (fun pr _ => pr.1) ?_ ?_ ?_
  · intro pr hpr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Bool.and_eq_true] at hpr ⊢
    exact hpr.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Bool.and_eq_true,
      decide_eq_true_eq] at hp₁ hp₂
    exact Prod.ext heq (Fin.ext (hp₁.1.trans hp₂.1.symm))
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨(j, ⟨0, Nat.two_pow_pos diff⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Bool.and_eq_true,
      decide_eq_true_eq]
    exact hj

private theorem ol93CheckTuple_count (c : Nat) (mA : PolyExpr) (VA : Lang) (y : Word) (mQlen : Nat)
    (hmQle : mA.eval y.length ≤ mQlen) :
    (Finset.univ.filter (fun idx : Fin (2 ^ (c * mQlen)) =>
      ol93CheckTuple c mA VA y mQlen (wordOfFin (c * mQlen) idx) = true)).card =
      (countWitnesses VA y (mA.eval y.length)) ^ c := by
  induction c with
  | zero =>
      simp only [Nat.zero_mul, Nat.pow_zero, ol93CheckTuple, List.range_zero, List.all_nil,
        Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  | succ k ih =>
      have hlen : (k + 1) * mQlen = mQlen + k * mQlen := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hcast :
          (Finset.univ.filter (fun idx : Fin (2 ^ ((k + 1) * mQlen)) =>
            ol93CheckTuple (k + 1) mA VA y mQlen (wordOfFin ((k + 1) * mQlen) idx) = true)).card =
          (Finset.univ.filter (fun idx : Fin (2 ^ (mQlen + k * mQlen)) =>
            ol93CheckTuple (k + 1) mA VA y mQlen (wordOfFin (mQlen + k * mQlen) idx) = true)).card := by
        generalize hn : (k + 1) * mQlen = n
        rw [hn] at hlen; subst hlen; rfl
      rw [hcast]
      let P1 : Fin (2 ^ mQlen) → Bool := fun j =>
        let w := wordOfFin mQlen j
        (w.drop (mA.eval y.length)).all (fun b => !b) && VA (pairWord y (w.take (mA.eval y.length)))
      let P2 : Fin (2 ^ (k * mQlen)) → Bool := fun r =>
        ol93CheckTuple k mA VA y mQlen (wordOfFin (k * mQlen) r)
      have hsplit : ∀ idx : Fin (2 ^ (mQlen + k * mQlen)),
          ol93CheckTuple (k + 1) mA VA y mQlen (wordOfFin (mQlen + k * mQlen) idx) =
            (P1 (splitFinPow mQlen (k * mQlen) idx).1 &&
              P2 (splitFinPow mQlen (k * mQlen) idx).2) := by
        intro idx
        rw [wordOfFin_splitFinPow mQlen (k * mQlen) idx]
        set w0 := wordOfFin mQlen (splitFinPow mQlen (k * mQlen) idx).1
        set wr := wordOfFin (k * mQlen) (splitFinPow mQlen (k * mQlen) idx).2
        have hw0_len : w0.length = mQlen := wordOfFin_length mQlen _
        simp only [ol93CheckTuple, P1, P2, List.range_succ_eq_map, List.all_cons, List.all_map,
          Nat.zero_mul, List.drop_zero, List.take_left' hw0_len]
        congr 1
        refine congrArg (List.all (List.range k)) ?_
        funext j
        simp only [Function.comp_def]
        have hdrop : (w0 ++ wr).drop ((j + 1) * mQlen) = wr.drop (j * mQlen) := by
          rw [show (j + 1) * mQlen = mQlen + j * mQlen by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm],
            ← List.drop_drop, List.drop_left' hw0_len]
        rw [hdrop]
      simp_rw [hsplit]
      rw [card_filter_splitFinPow mQlen (k * mQlen) (fun a b => P1 a && P2 b)]
      have hprod :
          Finset.univ.filter (fun pr : Fin (2 ^ mQlen) × Fin (2 ^ (k * mQlen)) =>
            (P1 pr.1 && P2 pr.2) = true) =
          (Finset.univ.filter (fun a : Fin (2 ^ mQlen) => P1 a = true)) ×ˢ
          (Finset.univ.filter (fun b : Fin (2 ^ (k * mQlen)) => P2 b = true)) := by
        ext pr; simp [Finset.mem_product, Bool.and_eq_true]
      rw [hprod, Finset.card_product, ol93SinglePad_count mA VA y mQlen hmQle, ih, Nat.pow_succ']

private theorem ol93CheckBlock_count {p : Nat} (_hp : Nat.Prime p)
    (hp_lt : p < 2 ^ Nat.clog 2 (p + 1)) (mA : PolyExpr) (VA : Lang) (y : Word) (a : Bool)
    (mQlen : Nat) (hmQle : mA.eval y.length ≤ mQlen) :
    (Finset.univ.filter (fun idx : Fin (2 ^ (Nat.clog 2 (p + 1) + (p - 1) * mQlen)) =>
      ol93CheckBlock p hp_lt mA VA y a
        (wordOfFin (Nat.clog 2 (p + 1) + (p - 1) * mQlen) idx) mQlen = true)).card =
      if a then (countWitnesses VA y (mA.eval y.length)) ^ (p - 1)
      else 1 + (p - 1) * (countWitnesses VA y (mA.eval y.length)) ^ (p - 1) := by
  let pBits := Nat.clog 2 (p + 1)
  let N := (p - 1) * mQlen
  let VR := Finset.univ.filter (fun r : Fin (2 ^ N) =>
    ol93CheckTuple (p - 1) mA VA y mQlen (wordOfFin N r) = true)
  have hVR : VR.card = (countWitnesses VA y (mA.eval y.length)) ^ (p - 1) :=
    ol93CheckTuple_count (p - 1) mA VA y mQlen hmQle
  let P : Fin (2 ^ pBits) → Fin (2 ^ N) → Bool := fun t r =>
    if a then decide (t.val = 0) && decide (r ∈ VR)
    else (decide (t.val = 0) && decide (r.val = 0)) ||
      (decide (0 < t.val) && decide (t.val < p) && decide (r ∈ VR))
  have hrew : ∀ idx : Fin (2 ^ (pBits + N)),
      ol93CheckBlock p hp_lt mA VA y a (wordOfFin (pBits + N) idx) mQlen =
        P (splitFinPow pBits N idx).1 (splitFinPow pBits N idx).2 := by
    intro idx
    simp only [ol93CheckBlock, P]
    rw [wordOfFin_splitFinPow pBits N idx,
      List.take_left' (wordOfFin_length pBits _),
      List.drop_left' (wordOfFin_length pBits _)]
    set t := (splitFinPow pBits N idx).1
    set r := (splitFinPow pBits N idx).2
    have ht0 : (wordOfFin pBits t == wordOfFin pBits ⟨0, Nat.two_pow_pos pBits⟩) =
        decide (t.val = 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun h => congrArg Fin.val (wordOfFin_inj h),
        fun h => by have : t = ⟨0, Nat.two_pow_pos pBits⟩ := Fin.ext h; rw [this]⟩
    have hgt0 : lexLtWord (wordOfFin pBits ⟨0, Nat.two_pow_pos pBits⟩) (wordOfFin pBits t) =
        decide (0 < t.val) := by
      apply Bool.eq_iff_iff.mpr
      rw [lexLtWord_iff_natOfWord_lt (by simp), natOfWord_wordOfFin, natOfWord_wordOfFin,
        decide_eq_true_eq]
    have hltp : lexLtWord (wordOfFin pBits t) (wordOfFin pBits ⟨p, hp_lt⟩) =
        decide (t.val < p) := by
      apply Bool.eq_iff_iff.mpr
      rw [lexLtWord_iff_natOfWord_lt (by simp), natOfWord_wordOfFin, natOfWord_wordOfFin,
        decide_eq_true_eq]
    have hr0 : (wordOfFin N r).all (fun b => !b) = decide (r.val = 0) :=
      Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using allFalse_wordOfFin_iff N r)
    have hok : ol93CheckTuple (p - 1) mA VA y mQlen (wordOfFin N r) = decide (r ∈ VR) := by
      apply Bool.eq_iff_iff.mpr
      simp [VR]
    rw [ht0, hgt0, hltp, hr0, hok]
  change (Finset.univ.filter (fun idx : Fin (2 ^ (pBits + N)) =>
    ol93CheckBlock p hp_lt mA VA y a (wordOfFin (pBits + N) idx) mQlen = true)).card = _
  simp_rw [hrew]
  rw [card_filter_splitFinPow pBits N P]
  cases a
  · simp only [P, Bool.false_eq_true, ↓reduceIte]
    let S0 := ({(⟨0, Nat.two_pow_pos pBits⟩, ⟨0, Nat.two_pow_pos N⟩)} :
      Finset (Fin (2 ^ pBits) × Fin (2 ^ N)))
    let T := Finset.univ.filter (fun t : Fin (2 ^ pBits) => 0 < t.val ∧ t.val < p)
    have hT : T.card = p - 1 := by
      have hbij : T.card = (Finset.Ico 1 p).card := by
        refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
        · intro t ht; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact Finset.mem_Ico.mpr ⟨ht.1, ht.2⟩
        · intro t₁ _ t₂ _ h; exact Fin.ext h
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
          exact ⟨⟨k, lt_trans h2 hp_lt⟩,
            by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega, h2⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    have heqU :
        Finset.univ.filter (fun pr : Fin (2 ^ pBits) × Fin (2 ^ N) =>
          ((decide (pr.1.val = 0) && decide (pr.2.val = 0)) ||
           (decide (0 < pr.1.val) && decide (pr.1.val < p) && decide (pr.2 ∈ VR))) = true) =
        S0 ∪ (T ×ˢ VR) := by
      ext pr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_product, S0, T, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, Prod.ext_iff, Fin.ext_iff]
    have hdisj : Disjoint S0 (T ×ˢ VR) := by
      rw [Finset.disjoint_left]
      intro pr h1 h2
      simp only [S0, Finset.mem_singleton] at h1; subst h1
      simp only [T, Finset.mem_product, Finset.mem_filter] at h2
      exact Nat.lt_irrefl 0 h2.1.2.1
    rw [heqU, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
      Finset.card_product, hT, hVR]
  · simp only [P, ↓reduceIte]
    have heqP :
        Finset.univ.filter (fun pr : Fin (2 ^ pBits) × Fin (2 ^ N) =>
          (decide (pr.1.val = 0) && decide (pr.2 ∈ VR)) = true) =
        ({⟨0, Nat.two_pow_pos pBits⟩} : Finset (Fin (2 ^ pBits))) ×ˢ VR := by
      ext pr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
    rw [heqP, Finset.card_product, Finset.card_singleton, Nat.one_mul, hVR]

private def ol93OracleSimStep (M : OraclePolyMachine) (p : Nat)
    (hp_lt : p < 2 ^ Nat.clog 2 (p + 1)) (mA : PolyExpr) (VA : Lang)
    (mQ blkLen : PolyExpr) (_ : Bool) (acc u : Word) : Word :=
  let x := fstWord u
  let remAB := fstWord acc
  let stOk := sndWord acc
  let remA := fstWord remAB
  let remB := sndWord remAB
  let st := fstWord stOk
  let ok := (sndWord stOk).headD false
  let aBit := remA.headD false
  let restA := remA.tail
  let bLen := blkLen.eval x.length
  let mQlen := mQ.eval x.length
  let blk := remB.take bLen
  let restB := remB.drop bLen
  let q := M.queryFn (pairWord x st)
  let ok' := ok && ol93CheckBlock p hp_lt mA VA q aBit blk mQlen
  let st' := M.stepFn (pairWord [aBit] (pairWord x st))
  pairWord (pairWord restA restB) (pairWord st' [ok'])

private theorem ol93OracleSimStep_inP (M : OraclePolyMachine) (p : Nat)
    (hp_lt : p < 2 ^ Nat.clog 2 (p + 1)) (mA : PolyExpr) {VA : Lang} (hVA : InP VA)
    (mQ blkLen : PolyExpr) :
    CorePolyTimeFn (fun q =>
      ol93OracleSimStep M p hp_lt mA VA mQ blkLen
        ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hx := core_fst_of hu
  have hremAB := core_fst_of hacc
  have hstOk := core_snd_of hacc
  have hremA := core_fst_of hremAB
  have hremB := core_snd_of hremAB
  have hst := core_fst_of hstOk
  have hok : CorePolyTimeFn (fun q => [(sndWord (sndWord (fstWord (sndWord q)))).headD false]) :=
    (core_ite (core_comp core_headBit (core_snd_of hstOk)) (core_const [true])
      (core_const [false])).of_eq fun q => by
      cases sndWord (sndWord (fstWord (sndWord q))) with | nil => rfl | cons c _ => cases c <;> rfl
  have haBit : CorePolyTimeFn (fun q => [(fstWord (fstWord (fstWord (sndWord q)))).headD false]) :=
    (core_ite (core_comp core_headBit hremA) (core_const [true])
      (core_const [false])).of_eq fun q => by
      cases fstWord (fstWord (fstWord (sndWord q))) with | nil => rfl | cons c _ => cases c <;> rfl
  have hrestA := core_tailW_of hremA
  have hbBud := core_polyExpr_of blkLen hx
  have hmQBud := core_polyExpr_of mQ hx
  have hblk : CorePolyTimeFn (fun q =>
      (sndWord (fstWord (fstWord (sndWord q)))).take
        (blkLen.eval (fstWord (sndWord (sndWord q))).length)) :=
    (core_take hremB hbBud).of_eq fun q => by simp [List.length_replicate]
  have hrestB : CorePolyTimeFn (fun q =>
      (sndWord (fstWord (fstWord (sndWord q)))).drop
        (blkLen.eval (fstWord (sndWord (sndWord q))).length)) :=
    (core_drop hremB hbBud).of_eq fun q => by simp [List.length_replicate]
  have hquery := core_comp M.hQuery (core_pair hx hst)
  have hcb : InP (fun q =>
      ol93CheckBlock p hp_lt mA VA
        (M.queryFn (pairWord (fstWord (sndWord (sndWord q)))
          (fstWord (sndWord (fstWord (sndWord q))))))
        ((fstWord (fstWord (fstWord (sndWord q)))).headD false)
        ((sndWord (fstWord (fstWord (sndWord q)))).take
          (blkLen.eval (fstWord (sndWord (sndWord q))).length))
        (mQ.eval (fstWord (sndWord (sndWord q))).length)) :=
    (inP_comp (ol93CheckBlock_inP p hp_lt mA hVA)
      (core_pair (core_pair hquery haBit) (core_pair hblk hmQBud))).of_eq fun q => by
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, List.length_replicate]
  have hok' := core_andBool hok hcb
  have hst' := core_comp M.hStep (core_pair haBit (core_pair hx hst))
  exact (core_pair (core_pair hrestA hrestB) (core_pair hst' hok')).of_eq fun _ => rfl

private def ol93OracleSimRun (M : OraclePolyMachine) (p : Nat)
    (hp_lt : p < 2 ^ Nat.clog 2 (p + 1)) (mA : PolyExpr) (VA : Lang)
    (mQ blkLen : PolyExpr) (u : Word) : Word :=
  let x := fstWord u
  let w := sndWord u
  let r := M.rounds.eval x.length
  let init := pairWord (pairWord (w.take r) (w.drop r)) (pairWord (M.initFn x) [true])
  (List.replicate r true).foldl
    (fun acc bit => ol93OracleSimStep M p hp_lt mA VA mQ blkLen bit acc u) init

private def ol93OracleSimVerifier (M : OraclePolyMachine) (p : Nat)
    (hp_lt : p < 2 ^ Nat.clog 2 (p + 1)) (mA : PolyExpr) (VA : Lang)
    (mQ blkLen : PolyExpr) (u : Word) : Bool :=
  let res := ol93OracleSimRun M p hp_lt mA VA mQ blkLen u
  let st := fstWord (sndWord res)
  let ok := (sndWord (sndWord res)).headD false
  ok && M.acceptFn (pairWord (fstWord u) st)

private theorem ol93OracleSimVerifier_inP (M : OraclePolyMachine) (p : Nat)
    (hp_lt : p < 2 ^ Nat.clog 2 (p + 1)) (mA : PolyExpr) {VA : Lang} (hVA : InP VA)
    (mQ blkLen : PolyExpr) :
    InP (ol93OracleSimVerifier M p hp_lt mA VA mQ blkLen) := by
  have hSimStep := ol93OracleSimStep_inP M p hp_lt mA hVA mQ blkLen
  have hRounds := core_polyExpr_of M.rounds core_fst
  have hInit : CorePolyTimeFn (fun u =>
      pairWord (pairWord ((sndWord u).take (M.rounds.eval (fstWord u).length))
          ((sndWord u).drop (M.rounds.eval (fstWord u).length)))
        (pairWord (M.initFn (fstWord u)) [true])) :=
    (core_pair (core_pair (core_take core_snd hRounds) (core_drop core_snd hRounds))
      (core_pair (core_comp M.hInit core_fst) (core_const [true]))).of_eq fun u => by
      simp only [List.length_replicate]
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ remA remB st ok, acc = pairWord (pairWord remA remB) (pairWord st [ok]) ∧
      remA.length ≤ (sndWord u).length ∧ remB.length ≤ (sndWord u).length ∧
      st.length ≤ M.stateCoeff * ((fstWord u).length + 1) ^ M.stateDeg
  let cB := 12 * M.stateCoeff + 30
  let kB := max M.stateDeg 1
  have hRunSim : CorePolyTimeFn (ol93OracleSimRun M p hp_lt mA VA mQ blkLen) := by
    have hloop := core_loopBits_bounded hRounds hInit hSimStep Inv cB kB
      (fun u => ⟨(sndWord u).take (M.rounds.eval (fstWord u).length),
        (sndWord u).drop (M.rounds.eval (fstWord u).length), M.initFn (fstWord u), true, rfl,
        by simp, by simp, M.hInitLen (fstWord u)⟩)
      (fun u _ acc ⟨remA, remB, st, ok, hacc_eq, hA_le, hB_le, hst_le⟩ => by
        subst hacc_eq
        have hpow1 : (u.length + 1) ^ 1 ≤ (u.length + 1) ^ kB :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
        have hpowD : ((fstWord u).length + 1) ^ M.stateDeg ≤ (u.length + 1) ^ kB :=
          le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ (fstWord_length_le u)) _)
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
        have h1 : 1 ≤ (u.length + 1) ^ kB := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hsnd : (sndWord u).length ≤ (u.length + 1) ^ kB := by
          have := sndWord_length_le u
          have : u.length + 1 ≤ (u.length + 1) ^ kB := by simpa using hpow1
          omega
        refine ⟨by
          rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton]
          have hst_b : st.length ≤ M.stateCoeff * (u.length + 1) ^ kB :=
            le_trans hst_le (Nat.mul_le_mul_left _ hpowD)
          dsimp only [cB]
          have : (12 * M.stateCoeff + 30) * (u.length + 1) ^ kB =
              12 * (M.stateCoeff * (u.length + 1) ^ kB) + 30 * (u.length + 1) ^ kB := by ring
          omega, ?_⟩
        refine ⟨remA.tail, remB.drop (blkLen.eval (fstWord u).length),
          M.stepFn (pairWord [remA.headD false] (pairWord (fstWord u) st)),
          ok && ol93CheckBlock p hp_lt mA VA (M.queryFn (pairWord (fstWord u) st))
            (remA.headD false) (remB.take (blkLen.eval (fstWord u).length))
            (mQ.eval (fstWord u).length),
          by simp [ol93OracleSimStep, fstWord_pairWord, sndWord_pairWord],
          le_trans (by cases remA <;> simp) hA_le,
          le_trans (by simp) hB_le,
          M.hStepLen (fstWord u) st (remA.headD false) hst_le⟩)
    exact hloop.of_eq fun _ => rfl
  have hok_res : CorePolyTimeFn (fun u =>
      [(sndWord (sndWord (ol93OracleSimRun M p hp_lt mA VA mQ blkLen u))).headD false]) :=
    (core_ite (core_comp core_headBit (core_snd_of (core_snd_of hRunSim)))
      (core_const [true]) (core_const [false])).of_eq fun u => by
      cases sndWord (sndWord (ol93OracleSimRun M p hp_lt mA VA mQ blkLen u)) with
      | nil => rfl | cons c _ => cases c <;> rfl
  exact inP_and hok_res
    (inP_comp M.hAccept (core_pair core_fst (core_fst_of (core_snd_of hRunSim))))

/-- **Beigel–Gill–Hertrampf / Papadimitriou–Zachos Closure (`P^{Mod_p P} ⊆ Mod_p P`):**
For every prime `p` and every oracle `A ∈ InModP p`, every language in `InPRel A` lies in `InModP p`. -/
theorem ol93_inPRel_modP_subset_modP {p : Nat} (hp : Nat.Prime p)
    {A : Lang} (hA : InModP p A) {L : Lang} (hL : InPRel A L) : InModP p L := by
  rcases hA with ⟨fA, ⟨mA, VA, hVA, hfAspec⟩, hAspec⟩
  rcases hL with ⟨M, hMspec⟩
  rcases M.hQuery with ⟨wQ⟩
  let stBound : PolyExpr := PolyExpr.monomial M.stateCoeff M.stateDeg
  let qArgLen : PolyExpr := PolyExpr.pairLen stBound
  let qLenMax : PolyExpr := (PolyExpr.monomial wQ.coeff wQ.deg).comp qArgLen
  let mQ : PolyExpr := mA.comp qLenMax
  let pBits := Nat.clog 2 (p + 1)
  have hp_lt : p < 2 ^ pBits := by
    have : p + 1 ≤ 2 ^ pBits := Nat.le_pow_clog (by decide : 1 < 2) (p + 1)
    omega
  let blkLen : PolyExpr := .add (.const pBits) (.mul (.const (p - 1)) mQ)
  let totalLen : PolyExpr := .add M.rounds (.mul M.rounds blkLen)
  let Vtot := ol93OracleSimVerifier M p hp_lt mA VA mQ blkLen
  have hVtot : InP Vtot := ol93OracleSimVerifier_inP M p hp_lt mA hVA mQ blkLen
  let simStep := ol93OracleSimStep M p hp_lt mA VA mQ blkLen
  refine ⟨fun x => countWitnesses Vtot x (totalLen.eval x.length),
    ⟨totalLen, Vtot, hVtot, fun _ => rfl⟩, fun x => ?_⟩
  rw [hMspec x]
  let bLen := blkLen.eval x.length
  let mQlen := mQ.eval x.length
  have hsim_false : ∀ (r : Nat) (remA remB st : Word),
      (sndWord (sndWord ((List.replicate r true).foldl
        (fun acc bit => simStep bit acc (pairWord x []))
        (pairWord (pairWord remA remB) (pairWord st [false]))))).headD false = false := by
    intro r
    induction r with
    | zero => intros; simp [sndWord_pairWord]
    | succ k ih =>
        intro remA remB st
        rw [List.replicate_succ, List.foldl_cons]
        have hstep : simStep true (pairWord (pairWord remA remB) (pairWord st [false])) (pairWord x []) =
            pairWord (pairWord remA.tail (remB.drop bLen))
              (pairWord (M.stepFn (pairWord [remA.headD false] (pairWord x st))) [false]) := by
          simp [simStep, ol93OracleSimStep, fstWord_pairWord, sndWord_pairWord, bLen]
        rw [hstep]
        exact ih _ _ _
  have hrun_count : ∀ (r : Nat) (st : Word),
      st.length ≤ M.stateCoeff * (x.length + 1) ^ M.stateDeg →
      (Finset.univ.filter (fun pr : Fin (2 ^ r) × Fin (2 ^ (r * bLen)) =>
        let res := (List.replicate r true).foldl
          (fun acc bit => simStep bit acc (pairWord x []))
          (pairWord (pairWord (wordOfFin r pr.1) (wordOfFin (r * bLen) pr.2))
            (pairWord st [true]))
        let ok := (sndWord (sndWord res)).headD false
        let stEnd := fstWord (sndWord res)
        (ok && M.acceptFn (pairWord x stEnd)) = true)).card % p =
        if M.acceptFn (pairWord x (M.runSteps A x r st)) = true then 1 else 0 := by
    intro r
    induction r with
    | zero =>
        intro st _
        simp only [List.replicate_zero, List.foldl_nil,
          fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.true_and,
          OraclePolyMachine.runSteps]
        by_cases hacc : M.acceptFn (pairWord x st) = true
        · simp [hacc, Finset.card_univ, Fintype.card_prod, Nat.mod_eq_of_lt hp.one_lt]
        · simp [hacc, Nat.zero_mod]
    | succ k ih =>
        intro st hst_le
        let q := M.queryFn (pairWord x st)
        have hq_len : q.length ≤ qLenMax.eval x.length := by
          have h1 := wQ.len_le (pairWord x st)
          have harg : (pairWord x st).length ≤ qArgLen.eval x.length := by
            rw [pairWord_length]
            simp only [qArgLen, PolyExpr.eval_pairLen, stBound, PolyExpr.eval_monomial]
            omega
          calc q.length ≤ wQ.coeff * ((pairWord x st).length + 1) ^ wQ.deg := h1
            _ ≤ wQ.coeff * (qArgLen.eval x.length + 1) ^ wQ.deg :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ harg) _)
            _ = qLenMax.eval x.length := by simp [qLenMax]
        have hmQ_le : mA.eval q.length ≤ mQlen := by
          simpa only [mQlen, mQ, PolyExpr.eval_comp] using mA.mono hq_len
        have hbLen_eq : bLen = pBits + (p - 1) * mQlen := rfl
        have hpow_b : (k + 1) * bLen = bLen + k * bLen := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        let countBlk (b : Bool) : Nat :=
          (Finset.univ.filter (fun idx : Fin (2 ^ bLen) =>
            ol93CheckBlock p hp_lt mA VA q b (wordOfFin bLen idx) mQlen = true)).card
        let countRest (b : Bool) : Nat :=
          (Finset.univ.filter (fun pr : Fin (2 ^ k) × Fin (2 ^ (k * bLen)) =>
            let res := (List.replicate k true).foldl
              (fun acc bit => simStep bit acc (pairWord x []))
              (pairWord (pairWord (wordOfFin k pr.1) (wordOfFin (k * bLen) pr.2))
                (pairWord (M.stepFn (pairWord [b] (pairWord x st))) [true]))
            ((sndWord (sndWord res)).headD false &&
              M.acceptFn (pairWord x (fstWord (sndWord res)))) = true)).card
        have hsplit_card :
            (Finset.univ.filter (fun pr : Fin (2 ^ (k + 1)) × Fin (2 ^ ((k + 1) * bLen)) =>
              let res := (List.replicate (k + 1) true).foldl
                (fun acc bit => simStep bit acc (pairWord x []))
                (pairWord (pairWord (wordOfFin (k + 1) pr.1) (wordOfFin ((k + 1) * bLen) pr.2))
                  (pairWord st [true]))
              ((sndWord (sndWord res)).headD false &&
                M.acceptFn (pairWord x (fstWord (sndWord res)))) = true)).card =
            countBlk false * countRest false + countBlk true * countRest true := by
          let PStep : Fin (2 ^ 1) × Fin (2 ^ k) → Fin (2 ^ bLen) × Fin (2 ^ (k * bLen)) → Bool :=
            fun aP bP =>
              let b := decide (aP.1.val = 1)
              let okBlk := ol93CheckBlock p hp_lt mA VA q b (wordOfFin bLen bP.1) mQlen
              let res := (List.replicate k true).foldl
                (fun acc bit => simStep bit acc (pairWord x []))
                (pairWord (pairWord (wordOfFin k aP.2) (wordOfFin (k * bLen) bP.2))
                  (pairWord (M.stepFn (pairWord [b] (pairWord x st))) [true]))
              okBlk && (sndWord (sndWord res)).headD false &&
                M.acceptFn (pairWord x (fstWord (sndWord res)))
          have hcast :
              (Finset.univ.filter (fun pr : Fin (2 ^ (k + 1)) × Fin (2 ^ ((k + 1) * bLen)) =>
                let res := (List.replicate (k + 1) true).foldl
                  (fun acc bit => simStep bit acc (pairWord x []))
                  (pairWord (pairWord (wordOfFin (k + 1) pr.1) (wordOfFin ((k + 1) * bLen) pr.2))
                    (pairWord st [true]))
                ((sndWord (sndWord res)).headD false &&
                  M.acceptFn (pairWord x (fstWord (sndWord res)))) = true)).card =
              (Finset.univ.filter (fun pr : Fin (2 ^ (1 + k)) × Fin (2 ^ (bLen + k * bLen)) =>
                PStep (splitFinPow 1 k pr.1) (splitFinPow bLen (k * bLen) pr.2) = true)).card := by
            have hk1 : k + 1 = 1 + k := Nat.add_comm k 1
            let e1 : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ (1 + k)) := finCongr (by rw [hk1])
            let e2 : Fin (2 ^ ((k + 1) * bLen)) ≃ Fin (2 ^ (bLen + k * bLen)) :=
              finCongr (by rw [hpow_b])
            have hw1_eq : ∀ i : Fin (2 ^ (k + 1)), wordOfFin (k + 1) i = wordOfFin (1 + k) (e1 i) := by
              intro i
              have he := wordOfFin_finOfWord (1 + k) (wordOfFin (k + 1) i) (by simp [hk1])
              have hv : finOfWord (1 + k) (wordOfFin (k + 1) i) (by simp [hk1]) = e1 i := by
                apply Fin.ext; simp [finOfWord, e1]
              rw [hv] at he; exact he.symm
            have hw2_eq : ∀ i : Fin (2 ^ ((k + 1) * bLen)),
                wordOfFin ((k + 1) * bLen) i = wordOfFin (bLen + k * bLen) (e2 i) := by
              intro i
              have he := wordOfFin_finOfWord (bLen + k * bLen) (wordOfFin ((k + 1) * bLen) i)
                (by simp [hpow_b])
              have hv : finOfWord (bLen + k * bLen) (wordOfFin ((k + 1) * bLen) i)
                  (by simp [hpow_b]) = e2 i := by
                apply Fin.ext; simp [finOfWord, e2]
              rw [hv] at he; exact he.symm
            have hpred : ∀ pr : Fin (2 ^ (1 + k)) × Fin (2 ^ (bLen + k * bLen)),
                (let res := (List.replicate (k + 1) true).foldl
                  (fun acc bit => simStep bit acc (pairWord x []))
                  (pairWord (pairWord (wordOfFin (1 + k) pr.1) (wordOfFin (bLen + k * bLen) pr.2))
                    (pairWord st [true]))
                (sndWord (sndWord res)).headD false &&
                  M.acceptFn (pairWord x (fstWord (sndWord res)))) =
                PStep (splitFinPow 1 k pr.1) (splitFinPow bLen (k * bLen) pr.2) := by
              intro pr
              dsimp only [PStep]
              rw [List.replicate_succ, List.foldl_cons]
              have hw1 : wordOfFin 1 (splitFinPow 1 k pr.1).1 =
                  [decide ((splitFinPow 1 k pr.1).1.val = 1)] := by
                have hlt : (splitFinPow 1 k pr.1).1.val < 2 := by
                  simpa [Nat.pow_one] using (splitFinPow 1 k pr.1).1.isLt
                simp only [wordOfFin, Nat.pow_zero, List.cons.injEq, and_true]
                rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
                · have h0' : (splitFinPow 1 k pr.1).1.val = 0 := Nat.lt_one_iff.mp h0
                  simp [h0']
                · simp [h1]
              have hstep1 :
                  simStep true
                    (pairWord (pairWord (wordOfFin (1 + k) pr.1) (wordOfFin (bLen + k * bLen) pr.2))
                      (pairWord st [true])) (pairWord x []) =
                  pairWord (pairWord (wordOfFin k (splitFinPow 1 k pr.1).2)
                      (wordOfFin (k * bLen) (splitFinPow bLen (k * bLen) pr.2).2))
                    (pairWord (M.stepFn (pairWord [decide ((splitFinPow 1 k pr.1).1.val = 1)] (pairWord x st)))
                      [ol93CheckBlock p hp_lt mA VA q (decide ((splitFinPow 1 k pr.1).1.val = 1))
                        (wordOfFin bLen (splitFinPow bLen (k * bLen) pr.2).1) mQlen]) := by
                simp only [simStep, ol93OracleSimStep, fstWord_pairWord, sndWord_pairWord,
                  List.headD_cons, Bool.true_and]
                rw [wordOfFin_splitFinPow 1 k pr.1, wordOfFin_splitFinPow bLen (k * bLen) pr.2,
                  hw1, List.singleton_append, List.headD_cons, List.tail_cons,
                  List.take_left' (wordOfFin_length bLen _), List.drop_left' (wordOfFin_length bLen _)]
              rw [hstep1]
              cases hcb : ol93CheckBlock p hp_lt mA VA q (decide ((splitFinPow 1 k pr.1).1.val = 1))
                  (wordOfFin bLen (splitFinPow bLen (k * bLen) pr.2).1) mQlen
              · simp only [Bool.false_and]
                rw [hsim_false]; rfl
              · simp only [Bool.true_and]
            refine Finset.card_bij (fun pr _ => (e1 pr.1, e2 pr.2)) ?_ ?_ ?_
            · intro pr hpr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpr ⊢
              rw [hw1_eq pr.1, hw2_eq pr.2] at hpr
              rwa [← hpred (e1 pr.1, e2 pr.2)]
            · intro p₁ _ p₂ _ heq
              exact Prod.ext (e1.injective (congrArg Prod.fst heq))
                (e2.injective (congrArg Prod.snd heq))
            · intro pr hpr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpr
              refine ⟨(e1.symm pr.1, e2.symm pr.2), ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hw1_eq, hw2_eq, e1.apply_symm_apply, e2.apply_symm_apply, hpred pr]
              exact hpr
          rw [hcast]
          have hbij :
              (Finset.univ.filter (fun pr : Fin (2 ^ (1 + k)) × Fin (2 ^ (bLen + k * bLen)) =>
                PStep (splitFinPow 1 k pr.1) (splitFinPow bLen (k * bLen) pr.2) = true)).card =
              (Finset.univ.filter (fun z : (Fin (2 ^ 1) × Fin (2 ^ k)) ×
                  (Fin (2 ^ bLen) × Fin (2 ^ (k * bLen))) => PStep z.1 z.2 = true)).card := by
            refine Finset.card_bij
              (fun pr _ => (splitFinPow 1 k pr.1, splitFinPow bLen (k * bLen) pr.2)) ?_ ?_ ?_
            · intro pr hpr; simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hpr
            · intro _ _ _ _ heq
              exact Prod.ext (splitFinPow_inj 1 k (congrArg Prod.fst heq))
                (splitFinPow_inj bLen (k * bLen) (congrArg Prod.snd heq))
            · intro z hz
              refine ⟨(joinFinPow 1 k z.1, joinFinPow bLen (k * bLen) z.2), ?_,
                Prod.ext (splitFinPow_joinFinPow 1 k z.1)
                  (splitFinPow_joinFinPow bLen (k * bLen) z.2)⟩
              simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
                splitFinPow_joinFinPow] using hz
          rw [hbij]
          let S := Finset.univ.filter (fun z : (Fin (2 ^ 1) × Fin (2 ^ k)) ×
            (Fin (2 ^ bLen) × Fin (2 ^ (k * bLen))) => PStep z.1 z.2 = true)
          have hpart : S = S.filter (fun z => z.1.1.val = 0) ∪ S.filter (fun z => z.1.1.val = 1) := by
            ext z; simp only [Finset.mem_union, Finset.mem_filter]
            have hlt := z.1.1.isLt; simp only [Nat.pow_one] at hlt
            constructor
            · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
              · exact Or.inl ⟨h, Nat.lt_one_iff.mp h0⟩
              · exact Or.inr ⟨h, h1⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          have hdisj : Disjoint (S.filter (fun z => z.1.1.val = 0))
              (S.filter (fun z => z.1.1.val = 1)) :=
            Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
          change S.card = countBlk false * countRest false + countBlk true * countRest true
          rw [hpart, Finset.card_union_of_disjoint hdisj]
          have hbranch : ∀ (b : Bool) (v : Nat) (hv : v < 2 ^ 1),
              decide (v = 1) = b →
              (S.filter (fun z => z.1.1.val = v)).card = countBlk b * countRest b := by
            intro b v hv hvb
            rw [← Finset.card_product]
            refine Finset.card_bij (fun z _ => (z.2.1, (z.1.2, z.2.2))) ?_ ?_ ?_
            · intro z hz
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, PStep,
                Bool.and_eq_true] at hz
              rw [hz.2, hvb] at hz
              exact Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1.1.1⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                   (Bool.and_eq_true _ _).mpr ⟨hz.1.1.2, hz.1.2⟩⟩⟩
            · intro z₁ hz₁ z₂ hz₂ heq
              simp only [Finset.mem_filter] at hz₁ hz₂
              have h1 := congrArg Prod.fst heq
              have h2 := congrArg (fun w => w.2.1) heq
              have h3 := congrArg (fun w => w.2.2) heq
              dsimp only at h1 h2 h3
              exact Prod.ext (Prod.ext (Fin.ext (hz₁.2.trans hz₂.2.symm)) h2) (Prod.ext h1 h3)
            · intro pr hpr
              rcases Finset.mem_product.mp hpr with ⟨hb_mem, hr_mem⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hb_mem hr_mem
              refine ⟨((⟨v, hv⟩, pr.2.1), (pr.1, pr.2.2)), ?_, rfl⟩
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, PStep,
                Bool.and_eq_true, hvb]
              exact ⟨⟨⟨hb_mem, hr_mem.1⟩, hr_mem.2⟩, trivial⟩
          rw [hbranch false 0 (by decide) rfl, hbranch true 1 (by decide) rfl]
        rw [hsplit_card]
        have hbf : countBlk false = 1 + (p - 1) * (fA q) ^ (p - 1) := by
          have h := ol93CheckBlock_count hp hp_lt mA VA q false mQlen hmQ_le
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          rw [hfAspec q]; exact h
        have hbt : countBlk true = (fA q) ^ (p - 1) := by
          have h := ol93CheckBlock_count hp hp_lt mA VA q true mQlen hmQ_le
          simp only [↓reduceIte] at h
          rw [hfAspec q]; exact h
        have hbf_mod : countBlk false % p = if A q = false then 1 else 0 := by
          rw [hbf, fermat_neg_indicator_mod hp (fA q), hAspec q]
          cases h0 : decide (fA q % p ≠ 0) <;> simp_all
        have hbt_mod : countBlk true % p = if A q = true then 1 else 0 := by
          rw [hbt, fermat_indicator_mod hp (fA q), hAspec q]
          cases h0 : decide (fA q % p ≠ 0) <;> simp_all
        have hrf := ih (M.stepFn (pairWord [false] (pairWord x st)))
          (M.hStepLen x st false hst_le)
        have hrt := ih (M.stepFn (pairWord [true] (pairWord x st)))
          (M.hStepLen x st true hst_le)
        rw [Nat.add_mod, Nat.mul_mod (countBlk false), Nat.mul_mod (countBlk true),
          hbf_mod, hbt_mod]
        simp only [OraclePolyMachine.runSteps]
        by_cases hAq : A q = true
        · have hAq' : A (M.queryFn (pairWord x st)) = true := hAq
          simp only [hAq, hAq', Bool.true_eq_false, ↓reduceIte, Nat.zero_mul, Nat.zero_mod,
            Nat.zero_add, Nat.one_mul, Nat.mod_mod]
          exact hrt
        · have hAqf : A q = false := Bool.eq_false_iff.mpr hAq
          have hAqf' : A (M.queryFn (pairWord x st)) = false := hAqf
          simp only [hAqf, hAqf', ↓reduceIte, Bool.false_eq_true, Nat.zero_mul, Nat.zero_mod,
            Nat.add_zero, Nat.one_mul, Nat.mod_mod]
          exact hrf
  let r := M.rounds.eval x.length
  have hsim_indep : ∀ (k : Nat) (acc w : Word),
      (List.replicate k true).foldl (fun a b => simStep b a (pairWord x w)) acc =
        (List.replicate k true).foldl (fun a b => simStep b a (pairWord x [])) acc := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
        intro acc w
        simp only [List.replicate_succ, List.foldl_cons]
        have h1 : simStep true acc (pairWord x w) = simStep true acc (pairWord x []) := by
          simp [simStep, ol93OracleSimStep, fstWord_pairWord]
        rw [h1]; exact ih _ w
  have hcard_eq : countWitnesses Vtot x (totalLen.eval x.length) =
      (Finset.univ.filter (fun pr : Fin (2 ^ r) × Fin (2 ^ (r * bLen)) =>
        let res := (List.replicate r true).foldl
          (fun acc bit => simStep bit acc (pairWord x []))
          (pairWord (pairWord (wordOfFin r pr.1) (wordOfFin (r * bLen) pr.2))
            (pairWord (M.initFn x) [true]))
        ((sndWord (sndWord res)).headD false &&
          M.acceptFn (pairWord x (fstWord (sndWord res)))) = true)).card := by
    unfold countWitnesses
    change (Finset.univ.filter (fun idx : Fin (2 ^ (r + r * bLen)) =>
      Vtot (pairWord x (wordOfFin (r + r * bLen) idx)) = true)).card = _
    let P : Fin (2 ^ r) → Fin (2 ^ (r * bLen)) → Bool := fun a b =>
      let res := (List.replicate r true).foldl
        (fun acc bit => simStep bit acc (pairWord x []))
        (pairWord (pairWord (wordOfFin r a) (wordOfFin (r * bLen) b))
          (pairWord (M.initFn x) [true]))
      (sndWord (sndWord res)).headD false && M.acceptFn (pairWord x (fstWord (sndWord res)))
    have hf : ∀ idx : Fin (2 ^ (r + r * bLen)),
        Vtot (pairWord x (wordOfFin (r + r * bLen) idx)) =
          P (splitFinPow r (r * bLen) idx).1 (splitFinPow r (r * bLen) idx).2 := by
      intro idx
      simp only [Vtot, ol93OracleSimVerifier, ol93OracleSimRun, P, fstWord_pairWord, sndWord_pairWord]
      rw [wordOfFin_splitFinPow r (r * bLen) idx,
        List.take_left' (wordOfFin_length r _),
        List.drop_left' (wordOfFin_length r _),
        hsim_indep]
    simp_rw [hf]
    exact card_filter_splitFinPow r (r * bLen) P
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, OraclePolyMachine.decide]
  rw [hcard_eq, hrun_count r (M.initFn x) (M.hInitLen x)]
  cases M.acceptFn (pairWord x (M.runSteps A x r (M.initFn x))) <;> simp

/-- **Turing Self-Closure of Prime Modular Counting Classes (`ol93_P_modP_eq_modP`):**
For every prime `p`, `P^{Mod_p P} = Mod_p P`, witnessed concretely by `modPComplete p`. -/
theorem ol93_P_modP_eq_modP {p : Nat} (hp : Nat.Prime p) :
    ∀ L : Lang, InPRel (modPComplete p) L ↔ InModP p L := by
  intro L
  constructor
  · intro h
    exact ol93_inPRel_modP_subset_modP hp (modPComplete_in_modP p) h
  · intro h
    exact reducesM_subset_inPRel (inModP_reducesM_modPComplete h)

end PNP.OL93CountingClassesAndSelfReducibleCore
