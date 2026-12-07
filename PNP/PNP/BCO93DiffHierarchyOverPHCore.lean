/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Relativized `PH` and Generalized Difference Hierarchies `DIFF_k(Σ_j^{P,A})` (BCO 1993)

This module builds the concrete clocked oracle computation model, relativized polynomial hierarchy,
universal `Σ_j^{P,A}`-complete languages, and generalized difference hierarchies `DIFF_k(𝒞)` /
`co-DIFF_k(𝒞)` for Richard Beigel, Richard Chang, and Mitsunori Ogiwara, *"A relationship between
difference hierarchies and relativized polynomial hierarchies"*, *Mathematical Systems Theory*
**26**(3):293–310 (September 1993), `doi:10.1007/bf01371729`.

## Main Components

1. **Structured Values (`Val`), Bit Codec, and Tuples (`Section 1`):**
   Concrete finite binary-tree values `Val` with structural size `Val.size`, linear embeddings for
   unary naturals (`natToVal`), binary words (`wordToVal`), lists (`listToVal`), fixed-arity tuples
   (`valToTuple` / `valListGet`), and a prefix-free binary codec (`encodeVal` / `decodeVal`).
2. **Concrete Clocked Oracle Transducers (`OExpr`, `execFuel`, `PolyOProg`, `Section 2`):**
   An 11-constructor deterministic oracle transducer syntax (`id`, `const`, `fst`, `snd`, `pair`,
   `eqVal`, `ite`, `comp`, `oracle`, `iter`, `size`) with explicit step-counted operational
   semantics `execFuel`. Proves fuel monotonicity (`execFuel_mono`), step-budget soundness
   (`execFuel_steps_le`), the output-size bound `y.size ≤ x.size + steps` (`execFuel_size_le`), and
   non-vacuity (`no_oexpr_exp_output`), together with a compositional `PolyOProg` / `PolyPureFn`
   combinator library including unary arithmetic and polynomial evaluation.
3. **Self-Interpretable CEK Universal Simulator Inside `OExpr` (`Section 3`):**
   Encodes `OExpr` syntax faithfully into `Val` (`encodeOExpr`), implements the loop-free
   single-step CEK transition `cekStep` and size-capped step `cekStepCapped` inside `PolyOProg`,
   and proves exact step-bounded simulation (`execFuel_implies_cekRun`) with polynomial runtime
   (`univEval_polyOProg`).
4. **Relativized Polynomial Hierarchy `Σ_j^{P,A}`, `Π_j^{P,A}`, `Δ_j^{P,A}`, `PH^A` (`Section 4`):**
   Defines `InPA`, `InSigmaP`, `InPiP`, `InPH`, bounded-query adaptive oracle classes
   `InPQueryConst` (`P^{𝒞[q]}`), and `InDeltaP`. Proves complement duality, closure under `∧`, `∨`,
   `PolyOProg` reductions, existential/universal quantifier absorption, monotonicity, upward `PH`
   collapse (`ph_upward_collapse`), and `≤_m^p`-completeness of the canonical universal language
   `univSigmaLang A j` (`U_j^A`) for every `j ≥ 1` and every oracle `A`.
5. **Generalized Difference Hierarchies `DIFF_k(𝒞)` and `co-DIFF_k(𝒞)` (`Section 5`):**
   Defines `InDiffK` and `InCoDiffK` over arbitrary base classes `𝒞`, proves the Hausdorff
   descending-chain normal form (`inDiffK_iff_descending_chain`), defines the suffix-OR alternating
   evaluator `bhEval` and canonical `≤_m^p`-complete `k`-tuple languages `diffCompleteLang A j k`
   and `coDiffCompleteLang A j k`, proves the exact inclusion chain
   `DIFF_k(Σ_j^{P,A}) ∪ co-DIFF_k(Σ_j^{P,A}) ⊆ DIFF_{k+1}(Σ_j^{P,A}) ∩ co-DIFF_{k+1}(Σ_j^{P,A})`
   `⊆ P^{Σ_j^{P,A}[k]} ⊆ Δ_{j+1}^{P,A}`, and proves exact upward difference-hierarchy collapse
   (`diff_hierarchy_upward_collapse`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BCO93DiffHierarchyOverPHCore

/-! ## Section 1: Polynomial Arithmetic, Structured Values (`Val`), and Encodings -/

/-- Monotonicity of `N ^ d` in the exponent when `1 ≤ N`. -/
theorem pow_le_pow_of_le {N d₁ d₂ : ℕ} (hN : 1 ≤ N) (hd : d₁ ≤ d₂) :
    N ^ d₁ ≤ N ^ d₂ :=
  Nat.pow_le_pow_right hN hd

private theorem exists_succ_of_pos {n : ℕ} (h : 1 ≤ n) : ∃ f : ℕ, n = f + 1 :=
  ⟨n - 1, by omega⟩

/-- Composition bound: `(c * N ^ d + k) ^ e ≤ (c + k) ^ e * N ^ (d * e)` for `1 ≤ N`. -/
theorem poly_comp_pow_le {N c d k e : ℕ} (hN : 1 ≤ N) :
    (c * N ^ d + k) ^ e ≤ (c + k) ^ e * N ^ (d * e) := by
  have hpow : 1 ≤ N ^ d := Nat.one_le_pow d N hN; have hk : k ≤ k * N ^ d := Nat.le_mul_of_pos_right k (by omega)
  have hbase : c * N ^ d + k ≤ (c + k) * N ^ d := by rw [Nat.add_mul]; exact Nat.add_le_add_left hk _
  calc
    (c * N ^ d + k) ^ e ≤ ((c + k) * N ^ d) ^ e := Nat.pow_le_pow_left hbase e
    _ = (c + k) ^ e * (N ^ d) ^ e := Nat.mul_pow (c + k) (N ^ d) e
    _ = (c + k) ^ e * N ^ (d * e) := by rw [← Nat.pow_mul]

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Concrete finite binary-tree value manipulated by clocked oracle transducers. -/
inductive Val : Type
  -- Empty atom / list terminator / unary zero.
  | nil : Val
  -- Single Boolean atom.
  | bit : Bool → Val
  -- Ordered pair / list cons cell.
  | pair : Val → Val → Val
  deriving DecidableEq, Repr

/-- Oracle type: arbitrary Boolean predicate on `Val`. -/
abbrev Oracle := Val → Bool

/-- Language type: Boolean decision predicate on `Val`. -/
abbrev Lang := Val → Bool

/-- Empty (all-`false`) oracle representing unrelativized computation. -/
def emptyOracle : Oracle := fun _ => false

/-- Complement of a language. -/
def compLang (L : Lang) : Lang := fun x => !L x

/-- Structural size of a `Val` tree (every node contributes `1`, so `1 ≤ v.size`). -/
def Val.size : Val → ℕ
  | .nil => 1
  | .bit _ => 1
  | .pair a b => a.size + b.size + 1

/-- Every `Val` has structural size at least `1`. -/
theorem Val.size_pos (v : Val) : 1 ≤ v.size := by
  cases v with
  | nil => exact le_rfl
  | bit _ => exact le_rfl
  | pair a b => simp only [Val.size]; omega

/-- Boolean interpretation of a `Val`: only `.bit true` evaluates to `true`. -/
def Val.toBool : Val → Bool
  | .bit true => true
  | _ => false

/-- Left projection on `Val`, returning `.nil` on atoms. -/
def Val.fstVal : Val → Val
  | .pair a _ => a
  | _ => .nil

/-- Right projection on `Val`, returning `.nil` on atoms. -/
def Val.sndVal : Val → Val
  | .pair _ b => b
  | _ => .nil

/-- Size bound for `Val.fstVal`. -/
theorem Val.fstVal_size_le (v : Val) : v.fstVal.size ≤ v.size := by
  cases v with
  | nil => exact le_rfl
  | bit _ => exact le_rfl
  | pair a b => simp only [Val.fstVal, Val.size]; have := b.size_pos; omega

/-- Size bound for `Val.sndVal`. -/
theorem Val.sndVal_size_le (v : Val) : v.sndVal.size ≤ v.size := by
  cases v with
  | nil => exact le_rfl
  | bit _ => exact le_rfl
  | pair a b => simp only [Val.sndVal, Val.size]; have := a.size_pos; omega

/-- Boolean predicate testing whether a `Val` is a `.pair` constructor. -/
def Val.isPair : Val → Bool
  | .pair _ _ => true
  | _ => false

/-- Unary encoding of a natural number into `Val`. -/
def natToVal : ℕ → Val
  | 0 => .nil
  | n + 1 => .pair (.bit true) (natToVal n)

/-- Unary decoding of a `Val` back to a natural number (counting right-nested pairs). -/
def valToNat : Val → ℕ
  | .pair _ r => valToNat r + 1
  | _ => 0

/-- Exact round-trip `valToNat (natToVal n) = n`. -/
@[simp] theorem valToNat_natToVal (n : ℕ) : valToNat (natToVal n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natToVal, valToNat, ih]

/-- Exact size formula for `natToVal n`. -/
@[simp] theorem natToVal_size (n : ℕ) : (natToVal n).size = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natToVal, Val.size, ih]; omega

/-- Upper bound `valToNat v < v.size`. -/
theorem valToNat_lt_size (v : Val) : valToNat v < v.size := by
  induction v with
  | nil => simp [valToNat, Val.size]
  | bit _ => simp [valToNat, Val.size]
  | pair a b _ ihb => simp only [valToNat, Val.size]; have := a.size_pos; omega

/-- `natToVal` is injective. -/
theorem natToVal_injective {m n : ℕ} (h : natToVal m = natToVal n) : m = n := by
  have := congrArg valToNat h; simpa using this

/-- Decidable equality simplification for `natToVal`. -/
@[simp] theorem natToVal_eq_iff (m n : ℕ) : natToVal m = natToVal n ↔ m = n :=
  ⟨natToVal_injective, congrArg natToVal⟩

/-- Embed a binary `Word` into `Val`. -/
def wordToVal : Word → Val
  | [] => .nil
  | b :: bs => .pair (.bit b) (wordToVal bs)

/-- Decode a `Val` back to a binary `Word`. -/
def valToWord : Val → Word
  | .pair a r => a.toBool :: valToWord r
  | _ => []

/-- Round-trip `valToWord (wordToVal w) = w`. -/
@[simp] theorem valToWord_wordToVal (w : Word) : valToWord (wordToVal w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [wordToVal, valToWord, Val.toBool, ih]

/-- Exact size of `wordToVal w`. -/
@[simp] theorem wordToVal_size (w : Word) : (wordToVal w).size = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons _ bs ih => simp [wordToVal, Val.size, ih]; omega

/-- Embed a `List Val` into `Val` as a right-nested pair list. -/
def listToVal : List Val → Val
  | [] => .nil
  | x :: xs => .pair x (listToVal xs)

/-- Size bound for `listToVal xs` when every element has size `≤ B`. -/
theorem listToVal_size_le_of_forall {xs : List Val} {B : ℕ}
    (h : ∀ x ∈ xs, x.size ≤ B) :
    (listToVal xs).size ≤ xs.length * (B + 1) + 1 := by
  induction xs with
  | nil => simp [listToVal, Val.size]
  | cons x rest ih =>
    have hx : x.size ≤ B := h x (by simp)
    have hr : (listToVal rest).size ≤ rest.length * (B + 1) + 1 :=
      ih fun y hy => h y (by simp [hy])
    simp only [listToVal, Val.size, List.length_cons]
    have hmul : (rest.length + 1) * (B + 1) = rest.length * (B + 1) + (B + 1) := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- `i`-th element projection from a right-nested pair list `v` (returning `.nil` out of range). -/
def valListGet : ℕ → Val → Val
  | 0, v => v.fstVal
  | i + 1, v => valListGet i v.sndVal

/-- Exact correspondence between `valListGet` and `List.getD` on `listToVal`. -/
theorem valListGet_listToVal (i : ℕ) (xs : List Val) :
    valListGet i (listToVal xs) = xs.getD i .nil := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => rfl
  | succ i ih =>
    cases xs with
    | nil => simp only [listToVal, valListGet, Val.sndVal, List.getD_nil]; exact ih []
    | cons _ rest => simp only [listToVal, valListGet, Val.sndVal]; exact ih rest

/-- Extract a fixed-length `k`-element list from any `Val` via `valListGet`. -/
def valToTuple : ℕ → Val → List Val
  | 0, _ => []
  | k + 1, v => v.fstVal :: valToTuple k v.sndVal

/-- `valToTuple k v` always has exact length `k`. -/
@[simp] theorem valToTuple_length (k : ℕ) (v : Val) : (valToTuple k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [valToTuple, ih]

/-- `valToTuple` is a left inverse to `listToVal` on lists of length `k`. -/
theorem valToTuple_listToVal {k : ℕ} {xs : List Val} (hlen : xs.length = k) :
    valToTuple k (listToVal xs) = xs := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases xs with
    | nil => simp at hlen
    | cons x rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp [valToTuple, listToVal, Val.fstVal, Val.sndVal, ih hlen]

/-- Indexing into `valToTuple k v` matches `valListGet`. -/
theorem valToTuple_getD {k i : ℕ} (hi : i < k) (v : Val) :
    (valToTuple k v).getD i .nil = valListGet i v := by
  induction k generalizing i v with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [valToTuple, List.getD_cons_succ, valListGet]; exact ih (by omega) v.sndVal

/-- Every entry of `valToTuple k v` has size `≤ v.size`. -/
theorem mem_valToTuple_size_le {k : ℕ} {v x : Val} (hx : x ∈ valToTuple k v) : x.size ≤ v.size := by
  induction k generalizing v with
  | zero => simp [valToTuple] at hx
  | succ k ih =>
    simp only [valToTuple, List.mem_cons] at hx; rcases hx with rfl | hmem
    · exact v.fstVal_size_le
    · exact le_trans (ih hmem) v.sndVal_size_le

/-! ## Section 2: Concrete Clocked Oracle Transducers (`OExpr`, `execFuel`, `PolyOProg`) -/

/-- Concrete 11-constructor deterministic clocked oracle transducer syntax over `Val`. -/
inductive OExpr : Type
  -- Identity transducer `x ↦ x`.
  | id : OExpr
  -- Constant value `x ↦ v`.
  | const : Val → OExpr
  -- Left projection `pair a b ↦ a` (else `nil`).
  | fst : OExpr
  -- Right projection `pair a b ↦ b` (else `nil`).
  | snd : OExpr
  -- Pair formation `x ↦ pair (e₁ x) (e₂ x)`.
  | pair : OExpr → OExpr → OExpr
  -- Structural equality test `pair a b ↦ bit (a == b)` (else `bit false`).
  | eqVal : OExpr
  -- Conditional branch `ite c t f`: evaluates `t` if `(c x).toBool` else `f`.
  | ite : OExpr → OExpr → OExpr → OExpr
  -- Sequential composition `comp f g`: `x ↦ f (g x)`.
  | comp : OExpr → OExpr → OExpr
  -- Oracle query `x ↦ bit (A x)`.
  | oracle : OExpr
  -- Bounded iteration `iter body`: on `pair n init`, applies `body` `valToNat n` times to `init`.
  | iter : OExpr → OExpr
  -- Structural size measurement `x ↦ natToVal x.size`.
  | size : OExpr
  deriving DecidableEq, Repr

/-- AST nesting depth of an `OExpr`. -/
def OExpr.depth : OExpr → ℕ
  | .pair e₁ e₂ => max e₁.depth e₂.depth + 1
  | .ite c t f => max c.depth (max t.depth f.depth) + 1
  | .comp f g => max f.depth g.depth + 1
  | .iter b => b.depth + 1
  | _ => 1

/-- Every `OExpr` has AST depth at least `1`. -/
theorem OExpr.depth_pos (e : OExpr) : 1 ≤ e.depth := by cases e <;> simp [OExpr.depth]

/-- Predicate indicating an `OExpr` contains no `oracle` instructions (oracle-free). -/
def OExpr.isPure : OExpr → Bool
  | .oracle => false
  | .pair e₁ e₂ => e₁.isPure && e₂.isPure
  | .ite c t f => c.isPure && t.isPure && f.isPure
  | .comp f g => f.isPure && g.isPure
  | .iter b => b.isPure
  | _ => true

/-- Structural equality helper on a `Val` input pair. -/
def evalEqVal : Val → Val
  | .pair a b => .bit (decide (a = b))
  | _ => .bit false

/-- Explicit step-counted operational semantics `execFuel fuel e A x = some (out, steps)`.
Every recursive subcall strictly decreases `fuel` and charges real operational steps, including
writing constructed pairs, scanning equality, computing `Val.size`, querying `A`, and stepping
`iter`. -/
def execFuel : ℕ → OExpr → Oracle → Val → Option (Val × ℕ)
  | 0, _, _, _ => none
  | _ + 1, .id, _, x => some (x, 1)
  | fuel + 1, .const v, _, _ => if v.size + 1 ≤ fuel + 1 then some (v, v.size + 1) else none
  | _ + 1, .fst, _, x => some (x.fstVal, 1)
  | _ + 1, .snd, _, x => some (x.sndVal, 1)
  | fuel + 1, .pair e₁ e₂, A, x =>
    match execFuel fuel e₁ A x with
    | none => none
    | some (v₁, s₁) =>
      match execFuel (fuel - s₁) e₂ A x with
      | none => none
      | some (v₂, s₂) =>
        let cost := v₁.size + v₂.size + 1
        if s₁ + s₂ + cost ≤ fuel + 1 then some (.pair v₁ v₂, s₁ + s₂ + cost) else none
  | fuel + 1, .eqVal, _, x =>
    match x with
    | .pair a b =>
      let cost := a.size + b.size + 1
      if cost ≤ fuel + 1 then some (.bit (decide (a = b)), cost) else none
    | _ => some (.bit false, 1)
  | fuel + 1, .ite c t f, A, x =>
    match execFuel fuel c A x with
    | none => none
    | some (vc, sc) =>
      let branch := if vc.toBool then t else f
      match execFuel (fuel - sc) branch A x with
      | none => none
      | some (vb, sb) => some (vb, sc + sb + 1)
  | fuel + 1, .comp f g, A, x =>
    match execFuel fuel g A x with
    | none => none
    | some (vg, sg) =>
      match execFuel (fuel - sg) f A vg with
      | none => none
      | some (vf, sf) => some (vf, sg + sf + 1)
  | fuel + 1, .oracle, A, x => if x.size + 1 ≤ fuel + 1 then some (.bit (A x), x.size + 1) else none
  | fuel + 1, .size, _, x => if x.size + 1 ≤ fuel + 1 then some (natToVal x.size, x.size + 1) else none
  | fuel + 1, .iter body, A, x =>
    match x with
    | .pair (.pair _ n') init =>
      match execFuel fuel body A init with
      | none => none
      | some (st', s₁) =>
        match execFuel (fuel - s₁) (.iter body) A (.pair n' st') with
        | none => none
        | some (res, s₂) => some (res, 1 + s₁ + s₂)
    | .pair _ init => some (init, 1)
    | _ => some (.nil, 1)

/-- Joint step-budget soundness (`1 ≤ s ≤ fuel`), output-size bound (`v.size ≤ x.size + s`), and
fuel monotonicity for `execFuel`. -/
theorem execFuel_core_properties :
    ∀ (fuel : ℕ) (e : OExpr) (A : Oracle) (x v : Val) (s : ℕ),
      execFuel fuel e A x = some (v, s) →
      (1 ≤ s ∧ s ≤ fuel) ∧
      (v.size ≤ x.size + s) ∧
      (∀ fuel', fuel ≤ fuel' → execFuel fuel' e A x = some (v, s)) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro e A x v s heq
    cases fuel with
    | zero => simp [execFuel] at heq
    | succ f =>
      cases e with
      | id =>
        simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        exact ⟨⟨by omega, by omega⟩, by omega, fun fuel' h => by
          obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩; simp [execFuel]⟩
      | const c =>
        simp only [execFuel] at heq; split_ifs at heq with hc
        injection heq with hp; injection hp with hv hs; subst hv hs
        exact ⟨⟨by omega, by omega⟩, by omega, fun fuel' h => by
          obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
          simp [execFuel, show c.size + 1 ≤ f' + 1 by omega]⟩
      | fst =>
        simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        have := x.fstVal_size_le
        exact ⟨⟨by omega, by omega⟩, by omega, fun fuel' h => by
          obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩; simp [execFuel]⟩
      | snd =>
        simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        have := x.sndVal_size_le
        exact ⟨⟨by omega, by omega⟩, by omega, fun fuel' h => by
          obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩; simp [execFuel]⟩
      | pair e₁ e₂ =>
        simp only [execFuel] at heq
        cases h1 : execFuel f e₁ A x with
        | none => rw [h1] at heq; cases heq
        | some p1 =>
          rcases p1 with ⟨v₁, s₁⟩; rw [h1] at heq; dsimp only at heq
          have ih1 := ih f (Nat.lt_succ_self f) e₁ A x v₁ s₁ h1
          cases h2 : execFuel (f - s₁) e₂ A x with
          | none => rw [h2] at heq; cases heq
          | some p2 =>
            rcases p2 with ⟨v₂, s₂⟩; rw [h2] at heq; dsimp only at heq
            have ih2 := ih (f - s₁) (by omega) e₂ A x v₂ s₂ h2
            split_ifs at heq with hc
            injection heq with hp; injection hp with hv hs; subst hv hs
            exact ⟨⟨by omega, by omega⟩, by simp only [Val.size]; omega, fun fuel' h => by
              obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
              have hc' : s₁ + s₂ + (v₁.size + v₂.size + 1) ≤ f' + 1 := by omega
              simp only [execFuel, ih1.2.2 f' (by omega), ih2.2.2 (f' - s₁) (by omega), hc', ↓reduceIte]⟩
      | eqVal =>
        cases x with
        | nil | bit _ =>
          simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          exact ⟨⟨by omega, by omega⟩, by simp [Val.size], fun fuel' h => by
            obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩; simp [execFuel]⟩
        | pair a b =>
          simp only [execFuel] at heq; split_ifs at heq with hc
          injection heq with hp; injection hp with hv hs; subst hv hs
          exact ⟨⟨by omega, by omega⟩, by simp only [Val.size]; omega, fun fuel' h => by
            obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
            simp [execFuel, show a.size + b.size + 1 ≤ f' + 1 by omega]⟩
      | ite c t fa =>
        simp only [execFuel] at heq
        cases h1 : execFuel f c A x with
        | none => rw [h1] at heq; cases heq
        | some p1 =>
          rcases p1 with ⟨vc, sc⟩; rw [h1] at heq; dsimp only at heq
          have ih1 := ih f (Nat.lt_succ_self f) c A x vc sc h1
          cases h2 : execFuel (f - sc) (if vc.toBool then t else fa) A x with
          | none => rw [h2] at heq; cases heq
          | some p2 =>
            rcases p2 with ⟨vb, sb⟩; rw [h2] at heq; dsimp only at heq
            have ih2 := ih (f - sc) (by omega) _ A x vb sb h2
            injection heq with hp; injection hp with hv hs; subst hv hs
            exact ⟨⟨by omega, by omega⟩, by omega, fun fuel' h => by
              obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
              simp only [execFuel, ih1.2.2 f' (by omega), ih2.2.2 (f' - sc) (by omega)]⟩
      | comp fa g =>
        simp only [execFuel] at heq
        cases h1 : execFuel f g A x with
        | none => rw [h1] at heq; cases heq
        | some p1 =>
          rcases p1 with ⟨vg, sg⟩; rw [h1] at heq; dsimp only at heq
          have ih1 := ih f (Nat.lt_succ_self f) g A x vg sg h1
          cases h2 : execFuel (f - sg) fa A vg with
          | none => rw [h2] at heq; cases heq
          | some p2 =>
            rcases p2 with ⟨vf, sf⟩; rw [h2] at heq; dsimp only at heq
            have ih2 := ih (f - sg) (by omega) fa A vg vf sf h2
            injection heq with hp; injection hp with hv hs; subst hv hs
            exact ⟨⟨by omega, by omega⟩, by omega, fun fuel' h => by
              obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
              simp only [execFuel, ih1.2.2 f' (by omega), ih2.2.2 (f' - sg) (by omega)]⟩
      | oracle =>
        simp only [execFuel] at heq; split_ifs at heq with hc
        injection heq with hp; injection hp with hv hs; subst hv hs
        exact ⟨⟨by omega, by omega⟩, by simp only [Val.size]; omega, fun fuel' h => by
          obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
          simp [execFuel, show x.size + 1 ≤ f' + 1 by omega]⟩
      | size =>
        simp only [execFuel] at heq; split_ifs at heq with hc
        injection heq with hp; injection hp with hv hs; subst hv hs
        exact ⟨⟨by omega, by omega⟩, by simp [natToVal_size]; omega, fun fuel' h => by
          obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
          simp [execFuel, show x.size + 1 ≤ f' + 1 by omega]⟩
      | iter body =>
        cases x with
        | nil | bit _ =>
          simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          exact ⟨⟨by omega, by omega⟩, by simp [Val.size], fun fuel' h => by
            obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩; simp [execFuel]⟩
        | pair n init =>
          cases n with
          | nil | bit _ =>
            simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
            exact ⟨⟨by omega, by omega⟩, by simp [Val.size]; omega, fun fuel' h => by
              obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩; simp [execFuel]⟩
          | pair a n' =>
            simp only [execFuel] at heq
            cases h1 : execFuel f body A init with
            | none => rw [h1] at heq; cases heq
            | some p1 =>
              rcases p1 with ⟨st', s₁⟩; rw [h1] at heq; dsimp only at heq
              have ih1 := ih f (Nat.lt_succ_self f) body A init st' s₁ h1
              cases h2 : execFuel (f - s₁) (.iter body) A (.pair n' st') with
              | none => rw [h2] at heq; cases heq
              | some p2 =>
                rcases p2 with ⟨res, s₂⟩; rw [h2] at heq; dsimp only at heq
                have ih2 := ih (f - s₁) (by omega) (.iter body) A (.pair n' st') res s₂ h2
                injection heq with hp; injection hp with hv hs; subst hv hs
                exact ⟨⟨by omega, by omega⟩, by have := a.size_pos; simp only [Val.size] at ih2 ⊢; omega,
                  fun fuel' h => by
                    obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
                    simp only [execFuel, ih1.2.2 f' (by omega), ih2.2.2 (f' - s₁) (by omega)]⟩

/-- Step-budget upper bound: `execFuel fuel e A x = some (v, s) → s ≤ fuel`. -/
theorem execFuel_steps_le {fuel s : ℕ} {e : OExpr} {A : Oracle} {x v : Val}
    (h : execFuel fuel e A x = some (v, s)) : s ≤ fuel :=
  (execFuel_core_properties fuel e A x v s h).1.2

/-- Positive step count: `execFuel fuel e A x = some (v, s) → 1 ≤ s`. -/
theorem execFuel_steps_pos {fuel s : ℕ} {e : OExpr} {A : Oracle} {x v : Val}
    (h : execFuel fuel e A x = some (v, s)) : 1 ≤ s :=
  (execFuel_core_properties fuel e A x v s h).1.1

/-- Output-size bound: `execFuel fuel e A x = some (v, s) → v.size ≤ x.size + s`. -/
theorem execFuel_size_le {fuel s : ℕ} {e : OExpr} {A : Oracle} {x v : Val}
    (h : execFuel fuel e A x = some (v, s)) : v.size ≤ x.size + s :=
  (execFuel_core_properties fuel e A x v s h).2.1

/-- Fuel monotonicity: increasing fuel preserves the output and exact step count. -/
theorem execFuel_mono {fuel fuel' s : ℕ} {e : OExpr} {A : Oracle} {x v : Val}
    (h : execFuel fuel e A x = some (v, s)) (hle : fuel ≤ fuel') :
    execFuel fuel' e A x = some (v, s) :=
  (execFuel_core_properties fuel e A x v s h).2.2 fuel' hle

/-- Oracle independence for pure (`OExpr.isPure = true`) expressions. -/
theorem execFuel_pure :
    ∀ (fuel : ℕ) (e : OExpr) (A B : Oracle) (x : Val),
      e.isPure = true → execFuel fuel e A x = execFuel fuel e B x := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro e A B x hp
    cases fuel with
    | zero => simp [execFuel]
    | succ f =>
      cases e with
      | id | const _ | fst | snd | size => simp [execFuel]
      | eqVal => cases x <;> simp [execFuel]
      | oracle => simp [OExpr.isPure] at hp
      | pair e₁ e₂ =>
        simp only [OExpr.isPure, Bool.and_eq_true] at hp
        simp only [execFuel]; rw [ih f (Nat.lt_succ_self f) e₁ A B x hp.1]
        cases h1 : execFuel f e₁ B x with
        | none => rfl
        | some p1 =>
          rcases p1 with ⟨v₁, s₁⟩; have := execFuel_steps_pos h1
          dsimp only; rw [ih (f - s₁) (by omega) e₂ A B x hp.2]
      | ite c t fa =>
        simp only [OExpr.isPure, Bool.and_eq_true] at hp
        simp only [execFuel]; rw [ih f (Nat.lt_succ_self f) c A B x hp.1.1]
        cases h1 : execFuel f c B x with
        | none => rfl
        | some p1 =>
          rcases p1 with ⟨vc, sc⟩; have := execFuel_steps_pos h1
          have hbr : (if vc.toBool then t else fa).isPure = true := by split_ifs <;> [exact hp.1.2; exact hp.2]
          dsimp only; rw [ih (f - sc) (by omega) _ A B x hbr]
      | comp fa g =>
        simp only [OExpr.isPure, Bool.and_eq_true] at hp
        simp only [execFuel]; rw [ih f (Nat.lt_succ_self f) g A B x hp.2]
        cases h1 : execFuel f g B x with
        | none => rfl
        | some p1 =>
          rcases p1 with ⟨vg, sg⟩; have := execFuel_steps_pos h1
          dsimp only; rw [ih (f - sg) (by omega) fa A B vg hp.1]
      | iter body =>
        cases x with
        | nil | bit _ => simp [execFuel]
        | pair n init =>
          cases n with
          | nil | bit _ => simp [execFuel]
          | pair a n' =>
            simp only [execFuel]; rw [ih f (Nat.lt_succ_self f) body A B init hp]
            cases h1 : execFuel f body B init with
            | none => rfl
            | some p1 =>
              rcases p1 with ⟨st', s₁⟩; have := execFuel_steps_pos h1
              dsimp only; rw [ih (f - s₁) (by omega) (.iter body) A B (.pair n' st') hp]

/-- Unified polynomial-time clocked oracle computability predicate `PolyFn pure A f`:
when `pure = false` this is `PolyOProg A f` (`P^A` transducers); when `pure = true` the expression
is oracle-free (`OExpr.isPure = true`). -/
def PolyFn (pure : Bool) (A : Oracle) (f : Val → Val) : Prop :=
  ∃ (e : OExpr) (c d : ℕ), (pure = true → e.isPure = true) ∧ ∀ x : Val, ∃ s : ℕ,
    execFuel (c * (x.size + 1) ^ d) e A x = some (f x, s)

/-- Concrete polynomial-time oracle-computable function (`P^A` transducer). -/
abbrev PolyOProg (A : Oracle) (f : Val → Val) : Prop := PolyFn false A f

/-- Oracle-free polynomial-time computable function (valid simultaneously for every oracle `A`). -/
abbrev PolyPureFn (f : Val → Val) : Prop := PolyFn true emptyOracle f

/-- Every oracle-free `PolyPureFn` belongs to `PolyOProg A` for every oracle `A`. -/
theorem PolyPureFn.toPolyOProg {f : Val → Val} (hf : PolyPureFn f) (A : Oracle) :
    PolyOProg A f := by
  rcases hf with ⟨e, c, d, hp, he⟩
  have hpe : e.isPure = true := hp rfl
  refine ⟨e, c, d, (fun h => by cases h), fun x => ?_⟩
  obtain ⟨s, hs⟩ := he x
  refine ⟨s, ?_⟩
  rwa [execFuel_pure _ e A emptyOracle x hpe]

/-- Every `PolyPureFn` satisfies `PolyFn true A f` for any oracle `A`. -/
theorem PolyPureFn.toPolyFn {f : Val → Val} (hf : PolyPureFn f) (pure : Bool) (A : Oracle) :
    PolyFn pure A f := by
  rcases hf with ⟨e, c, d, hp, he⟩; have hpe : e.isPure = true := hp rfl
  refine ⟨e, c, d, fun _ => hpe, fun x => ?_⟩; obtain ⟨s, hs⟩ := he x
  exact ⟨s, by rwa [execFuel_pure _ e A emptyOracle x hpe]⟩

/-- Loop-free predicate on `OExpr`: true iff the expression contains no `iter` node. -/
def OExpr.isLoopFree : OExpr → Bool
  | .iter _ => false
  | .pair e₁ e₂ => e₁.isLoopFree && e₂.isLoopFree
  | .ite c t f => c.isLoopFree && t.isLoopFree && f.isLoopFree
  | .comp f g => f.isLoopFree && g.isLoopFree
  | _ => true

/-- Direct mathematical evaluator for loop-free `OExpr` expressions. -/
def evalLoopFree : OExpr → Oracle → Val → Val
  | .id, _, x => x
  | .const v, _, _ => v
  | .fst, _, x => x.fstVal
  | .snd, _, x => x.sndVal
  | .pair e₁ e₂, A, x => .pair (evalLoopFree e₁ A x) (evalLoopFree e₂ A x)
  | .eqVal, _, x => evalEqVal x
  | .ite c t f, A, x => if (evalLoopFree c A x).toBool then evalLoopFree t A x else evalLoopFree f A x
  | .comp f g, A, x => evalLoopFree f A (evalLoopFree g A x)
  | .oracle, A, x => .bit (A x)
  | .size, _, x => natToVal x.size
  | .iter _, _, _ => .nil

/-- Linear step-and-size bound theorem for every loop-free `OExpr`: any loop-free expression runs
in linear steps `≤ K * (x.size + 1)` uniformly across all oracles `A` and inputs `x`, computing
`evalLoopFree e A x`. -/
theorem execFuel_loopFree_linear {e : OExpr} (hlf : e.isLoopFree = true) :
    ∃ K : ℕ, ∀ (A : Oracle) (x : Val), ∃ s : ℕ,
      execFuel (K * (x.size + 1)) e A x = some (evalLoopFree e A x, s) := by
  induction e with
  | id | fst | snd =>
    exact ⟨1, fun _ x => ⟨1, by
      have hx := x.size_pos; obtain ⟨f, hf⟩ : ∃ f, 1 * (x.size + 1) = f + 1 := ⟨x.size, by omega⟩
      rw [hf]; simp [execFuel, evalLoopFree]⟩⟩
  | const v =>
    refine ⟨v.size + 1, fun _ x => ⟨v.size + 1, ?_⟩⟩
    have hx := x.size_pos; have hge : v.size + 1 ≤ (v.size + 1) * (x.size + 1) := Nat.le_mul_of_pos_right _ (by omega)
    obtain ⟨f, hf⟩ := exists_succ_of_pos (n := (v.size + 1) * (x.size + 1)) (by omega)
    rw [hf]; simp [execFuel, evalLoopFree, show v.size + 1 ≤ f + 1 by omega]
  | eqVal =>
    refine ⟨2, fun _ x => ?_⟩
    have hx := x.size_pos; obtain ⟨f, hf⟩ := exists_succ_of_pos (n := 2 * (x.size + 1)) (by omega)
    cases x with
    | nil | bit _ => exact ⟨1, by rw [hf]; simp [execFuel, evalLoopFree, evalEqVal]⟩
    | pair a b =>
      refine ⟨a.size + b.size + 1, ?_⟩
      rw [hf]
      simp [execFuel, evalLoopFree, evalEqVal,
        show a.size + b.size + 1 ≤ f + 1 by simp [Val.size] at hf; omega]
  | oracle | size =>
    refine ⟨2, fun A x => ⟨x.size + 1, ?_⟩⟩
    have hx := x.size_pos; obtain ⟨f, hf⟩ := exists_succ_of_pos (n := 2 * (x.size + 1)) (by omega)
    rw [hf]; simp [execFuel, evalLoopFree, show x.size + 1 ≤ f + 1 by omega]
  | iter _ => simp [OExpr.isLoopFree] at hlf
  | pair e₁ e₂ ih₁ ih₂ =>
    simp only [OExpr.isLoopFree, Bool.and_eq_true] at hlf
    obtain ⟨K₁, hK₁⟩ := ih₁ hlf.1; obtain ⟨K₂, hK₂⟩ := ih₂ hlf.2
    refine ⟨2 * K₁ + 2 * K₂ + 4, fun A x => ?_⟩
    obtain ⟨s₁, hs₁⟩ := hK₁ A x; obtain ⟨s₂, hs₂⟩ := hK₂ A x
    have hst1 := execFuel_steps_le hs₁; have hst2 := execFuel_steps_le hs₂
    have hsz1 := execFuel_size_le hs₁; have hsz2 := execFuel_size_le hs₂; have hx := x.size_pos
    have hFexp : (2 * K₁ + 2 * K₂ + 4) * (x.size + 1) =
        2 * (K₁ * (x.size + 1)) + 2 * (K₂ * (x.size + 1)) + 4 * (x.size + 1) := by ring
    obtain ⟨f, hf⟩ := exists_succ_of_pos (n := (2 * K₁ + 2 * K₂ + 4) * (x.size + 1)) (by omega)
    have hm1 := execFuel_mono hs₁ (fuel' := f) (by omega); have hm2 := execFuel_mono hs₂ (fuel' := f - s₁) (by omega)
    have hcost : s₁ + s₂ + ((evalLoopFree e₁ A x).size + (evalLoopFree e₂ A x).size + 1) ≤ f + 1 := by omega
    exact ⟨s₁ + s₂ + ((evalLoopFree e₁ A x).size + (evalLoopFree e₂ A x).size + 1), by
      rw [hf]; simp only [execFuel, evalLoopFree, hm1, hm2, hcost, ↓reduceIte]⟩
  | ite c t fa ihc iht ihf =>
    simp only [OExpr.isLoopFree, Bool.and_eq_true] at hlf
    obtain ⟨Kc, hKc⟩ := ihc hlf.1.1; obtain ⟨Kt, hKt⟩ := iht hlf.1.2; obtain ⟨Kf, hKf⟩ := ihf hlf.2
    refine ⟨Kc + max Kt Kf + 2, fun A x => ?_⟩
    obtain ⟨sc, hsc⟩ := hKc A x; have hstc := execFuel_steps_le hsc; have hx := x.size_pos
    have hFexp : (Kc + max Kt Kf + 2) * (x.size + 1) =
        Kc * (x.size + 1) + max Kt Kf * (x.size + 1) + 2 * (x.size + 1) := by ring
    obtain ⟨f, hf⟩ := exists_succ_of_pos (n := (Kc + max Kt Kf + 2) * (x.size + 1)) (by omega)
    have hmc := execFuel_mono hsc (fuel' := f) (by omega)
    by_cases hb : (evalLoopFree c A x).toBool = true
    · obtain ⟨st, hst⟩ := hKt A x; have hktle := Nat.mul_le_mul_right (x.size + 1) (le_max_left Kt Kf)
      have hmt := execFuel_mono hst (fuel' := f - sc) (by omega)
      exact ⟨sc + st + 1, by rw [hf]; simp only [execFuel, evalLoopFree, hmc, hb, ↓reduceIte, hmt]⟩
    · have hbf := Bool.eq_false_iff.mpr hb; obtain ⟨sf, hsf⟩ := hKf A x
      have hkfLe := Nat.mul_le_mul_right (x.size + 1) (le_max_right Kt Kf)
      have hmf := execFuel_mono hsf (fuel' := f - sc) (by omega)
      exact ⟨sc + sf + 1, by rw [hf]; simp only [execFuel, evalLoopFree, hmc, hbf, Bool.false_eq_true, ↓reduceIte, hmf]⟩
  | comp fa g ihf ihg =>
    simp only [OExpr.isLoopFree, Bool.and_eq_true] at hlf
    obtain ⟨Kf, hKf⟩ := ihf hlf.1; obtain ⟨Kg, hKg⟩ := ihg hlf.2
    refine ⟨Kg + Kf * (Kg + 2) + 2, fun A x => ?_⟩
    obtain ⟨sg, hsg⟩ := hKg A x; have hstg := execFuel_steps_le hsg; have hszg := execFuel_size_le hsg
    obtain ⟨sf, hsf⟩ := hKf A (evalLoopFree g A x); have hx := x.size_pos
    have hFexp : (Kg + Kf * (Kg + 2) + 2) * (x.size + 1) =
        Kg * (x.size + 1) + Kf * ((Kg + 2) * (x.size + 1)) + 2 * (x.size + 1) := by ring
    obtain ⟨f, hf⟩ := exists_succ_of_pos (n := (Kg + Kf * (Kg + 2) + 2) * (x.size + 1)) (by omega)
    have hmg := execFuel_mono hsg (fuel' := f) (by omega)
    have hszg' : (evalLoopFree g A x).size + 1 ≤ (Kg + 2) * (x.size + 1) := by
      have : (Kg + 2) * (x.size + 1) = Kg * (x.size + 1) + 2 * (x.size + 1) := by ring
      omega
    have hmul := Nat.mul_le_mul_left Kf hszg'; have hmf := execFuel_mono hsf (fuel' := f - sg) (by omega)
    exact ⟨sg + sf + 1, by rw [hf]; simp only [execFuel, evalLoopFree, hmg, hmf]⟩

/-- Output-size bound for any `PolyFn pure A f`: polynomial in `x.size + 1`. -/
theorem PolyFn.size_bound {pure : Bool} {A : Oracle} {f : Val → Val} (hf : PolyFn pure A f) :
    ∃ C D : ℕ, ∀ x : Val, (f x).size ≤ C * (x.size + 1) ^ D := by
  rcases hf with ⟨e, c, d, _, he⟩
  refine ⟨c + 1, max d 1, fun x => ?_⟩
  obtain ⟨s, hs⟩ := he x; have hsz := execFuel_size_le hs; have hst := execFuel_steps_le hs
  have h1 : c * (x.size + 1) ^ d ≤ c * (x.size + 1) ^ max d 1 :=
    Nat.mul_le_mul_left c (pow_le_pow_of_le (by omega) (le_max_left d 1))
  have h2 : x.size ≤ 1 * (x.size + 1) ^ max d 1 := by
    have hpow : x.size + 1 ≤ (x.size + 1) ^ max d 1 := by
      have := pow_le_pow_of_le (N := x.size + 1) (d₁ := 1) (d₂ := max d 1) (by omega) (le_max_right d 1)
      simpa using this
    omega
  rw [Nat.add_mul]; omega

/-- Extensionality for `PolyFn`. -/
theorem PolyFn.of_eq {pure : Bool} {A : Oracle} {f g : Val → Val}
    (hf : PolyFn pure A f) (heq : ∀ x, f x = g x) : PolyFn pure A g := by
  rcases hf with ⟨e, c, d, hp, he⟩
  exact ⟨e, c, d, hp, fun x => by simpa [heq x] using he x⟩

/-- Every loop-free `OExpr` defines a `PolyOProg A` for every oracle `A`. -/
theorem polyOProg_of_loopFree {e : OExpr} (hlf : e.isLoopFree = true) (A : Oracle) :
    PolyOProg A (evalLoopFree e A) := by
  obtain ⟨K, hK⟩ := execFuel_loopFree_linear hlf
  exact ⟨e, K, 1, (fun h => by cases h), fun x => by simpa [pow_one] using hK A x⟩

/-- Every pure loop-free `OExpr` defines an oracle-free `PolyPureFn`. -/
theorem polyPureFn_of_loopFree {e : OExpr} (hlf : e.isLoopFree = true) (hp : e.isPure = true) :
    PolyPureFn (evalLoopFree e emptyOracle) := by
  obtain ⟨K, hK⟩ := execFuel_loopFree_linear hlf
  exact ⟨e, K, 1, fun _ => hp, fun x => by simpa [pow_one] using hK emptyOracle x⟩

/-- Identity function is in `PolyPureFn`. -/
theorem polyPureFn_id : PolyPureFn (fun x => x) :=
  polyPureFn_of_loopFree (e := .id) rfl rfl

/-- Constant function is in `PolyPureFn`. -/
theorem polyPureFn_const (v : Val) : PolyPureFn (fun _ => v) :=
  polyPureFn_of_loopFree (e := .const v) rfl rfl

/-- Left projection is in `PolyPureFn`. -/
theorem polyPureFn_fst : PolyPureFn Val.fstVal :=
  polyPureFn_of_loopFree (e := .fst) rfl rfl

/-- Right projection is in `PolyPureFn`. -/
theorem polyPureFn_snd : PolyPureFn Val.sndVal :=
  polyPureFn_of_loopFree (e := .snd) rfl rfl

/-- Size function `x ↦ natToVal x.size` is in `PolyPureFn`. -/
theorem polyPureFn_size : PolyPureFn (fun x => natToVal x.size) :=
  polyPureFn_of_loopFree (e := .size) rfl rfl

/-- Oracle query `x ↦ .bit (A x)` is in `PolyOProg A`. -/
theorem polyOProg_oracle (A : Oracle) : PolyOProg A (fun x => .bit (A x)) :=
  polyOProg_of_loopFree (e := .oracle) rfl A

/-- `PolyFn pure A` is closed under pairing. -/
theorem PolyFn.pair {pure : Bool} {A : Oracle} {f g : Val → Val}
    (hf : PolyFn pure A f) (hg : PolyFn pure A g) :
    PolyFn pure A (fun x => .pair (f x) (g x)) := by
  rcases hf with ⟨e₁, c₁, d₁, hp₁, h₁⟩; rcases hg with ⟨e₂, c₂, d₂, hp₂, h₂⟩
  let D := max (max d₁ d₂) 1; let C := 2 * c₁ + 2 * c₂ + 4
  refine ⟨.pair e₁ e₂, C, D, fun h => by simp [OExpr.isPure, hp₁ h, hp₂ h], fun x => ?_⟩
  obtain ⟨s₁, hs₁⟩ := h₁ x; obtain ⟨s₂, hs₂⟩ := h₂ x
  have hst1 := execFuel_steps_le hs₁; have hst2 := execFuel_steps_le hs₂
  have hsz1 := execFuel_size_le hs₁; have hsz2 := execFuel_size_le hs₂
  have hN : 1 ≤ x.size + 1 := by omega
  have hpowD : 1 ≤ (x.size + 1) ^ D := Nat.one_le_pow D _ hN
  have hP1 := Nat.mul_le_mul_left c₁ (pow_le_pow_of_le hN (show d₁ ≤ D by dsimp [D]; omega))
  have hP2 := Nat.mul_le_mul_left c₂ (pow_le_pow_of_le hN (show d₂ ≤ D by dsimp [D]; omega))
  have hpowx : x.size + 1 ≤ (x.size + 1) ^ D := by
    simpa [pow_one] using pow_le_pow_of_le hN (show 1 ≤ D by dsimp [D]; omega)
  have hCexp : C * (x.size + 1) ^ D =
      2 * (c₁ * (x.size + 1) ^ D) + 2 * (c₂ * (x.size + 1) ^ D) + 4 * (x.size + 1) ^ D := by
    dsimp [C]; ring
  obtain ⟨fuel, hfuel⟩ := exists_succ_of_pos (n := C * (x.size + 1) ^ D) (by omega)
  have hm1 := execFuel_mono hs₁ (fuel' := fuel) (by omega)
  have hm2 := execFuel_mono hs₂ (fuel' := fuel - s₁) (by omega)
  have hcost : s₁ + s₂ + ((f x).size + (g x).size + 1) ≤ fuel + 1 := by omega
  exact ⟨s₁ + s₂ + ((f x).size + (g x).size + 1), by
    rw [hfuel]; simp only [execFuel, hm1, hm2, hcost, ↓reduceIte]⟩

/-- `PolyFn pure A` is closed under composition. -/
theorem PolyFn.comp {pure : Bool} {A : Oracle} {f g : Val → Val}
    (hf : PolyFn pure A f) (hg : PolyFn pure A g) :
    PolyFn pure A (fun x => f (g x)) := by
  rcases hf with ⟨ef, cf, df, hpf, hfa⟩; rcases hg with ⟨eg, cg, dg, hpg, hga⟩
  let Dg := max dg 1; let D := max (Dg * df) Dg; let C := cg + cf * (cg + 2) ^ df + 2
  refine ⟨.comp ef eg, C, D, fun h => by simp [OExpr.isPure, hpf h, hpg h], fun x => ?_⟩
  obtain ⟨sg, hsg⟩ := hga x; have hstg := execFuel_steps_le hsg; have hszg := execFuel_size_le hsg
  obtain ⟨sf, hsf⟩ := hfa (g x); have hN : 1 ≤ x.size + 1 := by omega
  have hpowD : 1 ≤ (x.size + 1) ^ D := Nat.one_le_pow D _ hN
  have hpowg : (x.size + 1) ^ dg ≤ (x.size + 1) ^ Dg := pow_le_pow_of_le hN (le_max_left dg 1)
  have hpowx : x.size + 1 ≤ (x.size + 1) ^ Dg := by simpa [pow_one] using pow_le_pow_of_le hN (le_max_right dg 1)
  have hgBound : (g x).size + 1 ≤ (cg + 1) * (x.size + 1) ^ Dg + 1 := by
    have := Nat.mul_le_mul_left cg hpowg; rw [Nat.add_mul, Nat.one_mul]; omega
  have hfBound : ((g x).size + 1) ^ df ≤ (cg + 2) ^ df * (x.size + 1) ^ (Dg * df) :=
    le_trans (Nat.pow_le_pow_left hgBound df) (poly_comp_pow_le hN)
  have h1 : cg * (x.size + 1) ^ dg ≤ cg * (x.size + 1) ^ D :=
    Nat.mul_le_mul_left cg (le_trans hpowg (pow_le_pow_of_le hN (le_max_right (Dg * df) Dg)))
  have h2 : cf * ((g x).size + 1) ^ df ≤ cf * (cg + 2) ^ df * (x.size + 1) ^ D := by
    have := Nat.mul_le_mul_left cf hfBound; rw [← Nat.mul_assoc] at this
    exact le_trans this (Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_max_left (Dg * df) Dg)))
  have hCexp : C * (x.size + 1) ^ D =
      cg * (x.size + 1) ^ D + cf * (cg + 2) ^ df * (x.size + 1) ^ D + 2 * (x.size + 1) ^ D := by
    dsimp [C]; ring
  obtain ⟨fuel, hfuel⟩ := exists_succ_of_pos (n := C * (x.size + 1) ^ D) (by omega)
  have hmg := execFuel_mono hsg (fuel' := fuel) (by omega)
  have hmf := execFuel_mono hsf (fuel' := fuel - sg) (by omega)
  exact ⟨sg + sf + 1, by rw [hfuel]; simp only [execFuel, hmg, hmf]⟩

/-- `PolyFn pure A` is closed under conditional branching. -/
theorem PolyFn.ite {pure : Bool} {A : Oracle} {c t f : Val → Val}
    (hc : PolyFn pure A c) (ht : PolyFn pure A t) (hf : PolyFn pure A f) :
    PolyFn pure A (fun x => if (c x).toBool then t x else f x) := by
  rcases hc with ⟨ec, cc, dc, hpc, hca⟩; rcases ht with ⟨et, ct, dt, hpt, hta⟩
  rcases hf with ⟨ef, cf, df, hpf, hfa⟩
  let D := max dc (max dt df); let C := cc + max ct cf + 2
  refine ⟨.ite ec et ef, C, D, fun h => by simp [OExpr.isPure, hpc h, hpt h, hpf h], fun x => ?_⟩
  obtain ⟨sc, hsc⟩ := hca x; have hstc := execFuel_steps_le hsc; have hN : 1 ≤ x.size + 1 := by omega
  have hpowD : 1 ≤ (x.size + 1) ^ D := Nat.one_le_pow D _ hN
  have hPc : cc * (x.size + 1) ^ dc ≤ cc * (x.size + 1) ^ D :=
    Nat.mul_le_mul_left cc (pow_le_pow_of_le hN (le_max_left dc (max dt df)))
  have hCexp : C * (x.size + 1) ^ D =
      cc * (x.size + 1) ^ D + max ct cf * (x.size + 1) ^ D + 2 * (x.size + 1) ^ D := by
    dsimp [C]; ring
  obtain ⟨fuel, hfuel⟩ := exists_succ_of_pos (n := C * (x.size + 1) ^ D) (by omega)
  have hmc := execFuel_mono hsc (fuel' := fuel) (by omega)
  by_cases hb : (c x).toBool = true
  · obtain ⟨st, hst⟩ := hta x
    have hPt : ct * (x.size + 1) ^ dt ≤ max ct cf * (x.size + 1) ^ D :=
      Nat.mul_le_mul (le_max_left ct cf)
        (pow_le_pow_of_le hN (le_trans (le_max_left dt df) (le_max_right dc _)))
    have hmt := execFuel_mono hst (fuel' := fuel - sc) (by omega)
    exact ⟨sc + st + 1, by rw [hfuel]; simp only [execFuel, hmc, hb, ↓reduceIte, hmt]⟩
  · have hbf := Bool.eq_false_iff.mpr hb; obtain ⟨sf, hsf⟩ := hfa x
    have hPf : cf * (x.size + 1) ^ df ≤ max ct cf * (x.size + 1) ^ D :=
      Nat.mul_le_mul (le_max_right ct cf)
        (pow_le_pow_of_le hN (le_trans (le_max_right dt df) (le_max_right dc _)))
    have hmf := execFuel_mono hsf (fuel' := fuel - sc) (by omega)
    exact ⟨sc + sf + 1, by rw [hfuel]; simp only [execFuel, hmc, hbf, Bool.false_eq_true, ↓reduceIte, hmf]⟩

/-- Loop-free Boolean negation combinator in `OExpr`. -/
def OExpr.notB (e : OExpr) : OExpr := .ite e (.const (.bit false)) (.const (.bit true))

/-- Loop-free Boolean disjunction combinator in `OExpr`. -/
def OExpr.orB (e₁ e₂ : OExpr) : OExpr := .ite e₁ (.const (.bit true)) e₂

/-- Loop-free constant-equality test `x ↦ bit (x == v)`. -/
def OExpr.eqConst (v : Val) : OExpr := .comp .eqVal (.pair .id (.const v))

/-- Loop-free test `x ↦ bit x.isPair`. -/
def OExpr.isPairExpr : OExpr :=
  OExpr.notB (OExpr.orB (OExpr.eqConst .nil)
    (OExpr.orB (OExpr.eqConst (.bit false)) (OExpr.eqConst (.bit true))))

/-- Exact evaluation of `OExpr.isPairExpr`. -/
theorem evalLoopFree_isPairExpr (A : Oracle) (x : Val) :
    evalLoopFree OExpr.isPairExpr A x = .bit x.isPair := by
  cases x with
  | nil => rfl
  | bit b => cases b <;> rfl
  | pair a b => rfl

/-- `x ↦ bit x.isPair` belongs to `PolyPureFn`. -/
theorem polyPureFn_isPair : PolyPureFn (fun x => .bit x.isPair) :=
  (polyPureFn_of_loopFree (e := OExpr.isPairExpr) rfl rfl).of_eq (evalLoopFree_isPairExpr emptyOracle)

/-- `valToNat` decreases by `1` on each `.sndVal` step. -/
theorem valToNat_iterate_sndVal (k : ℕ) (v : Val) :
    valToNat (Val.sndVal^[k] v) = valToNat v - k := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    cases v with
    | nil => simp [Val.sndVal, valToNat]
    | bit _ => simp [Val.sndVal, valToNat]
    | pair _ r => simp only [Val.sndVal, valToNat]; omega

/-- `v.isPair = true` iff `1 ≤ valToNat v`. -/
theorem isPair_iff_one_le_valToNat (v : Val) : v.isPair = true ↔ 1 ≤ valToNat v := by
  cases v <;> simp [Val.isPair, valToNat]

/-- General countdown-invariant iteration lemma for `execFuel` on `.iter body`. -/
theorem execIter_invariant {body : OExpr} {A : Oracle} {f : Val → Val}
    {Inv : ℕ → Val → Prop} {S : ℕ}
    (hstep : ∀ k st, Inv (k + 1) st →
      ∃ s, execFuel S body A st = some (f st, s) ∧ Inv k (f st)) :
    ∀ (n init : Val), Inv (valToNat n) init →
      ∃ s, s ≤ valToNat n * (S + 1) + 1 ∧
        execFuel (valToNat n * (S + 1) + 1) (.iter body) A (.pair n init) =
          some (f^[valToNat n] init, s) ∧
        Inv 0 (f^[valToNat n] init) := by
  intro n
  induction n with
  | nil =>
    intro init hinit
    exact ⟨1, by simp [valToNat], by simp only [valToNat, Nat.zero_mul, Nat.zero_add]; simp [execFuel], hinit⟩
  | bit _ =>
    intro init hinit
    exact ⟨1, by simp [valToNat], by simp only [valToNat, Nat.zero_mul, Nat.zero_add]; simp [execFuel], hinit⟩
  | pair _ n' _ ihn' =>
    intro init hinit; simp only [valToNat] at hinit ⊢
    obtain ⟨s₁, hs₁, hinv₁⟩ := hstep (valToNat n') init hinit; have hs1_le : s₁ ≤ S := execFuel_steps_le hs₁
    obtain ⟨s₂, hs2_le, heq₂, hinv₂⟩ := ihn' (f init) hinv₁; have hfuel : (valToNat n' + 1) * (S + 1) + 1 =
        (valToNat n' * (S + 1) + S + 1) + 1 := by ring
    have hm1 := execFuel_mono hs₁ (fuel' := valToNat n' * (S + 1) + S + 1) (by omega); have hm2 := execFuel_mono heq₂
      (fuel' := valToNat n' * (S + 1) + S + 1 - s₁) (by omega)
    refine ⟨1 + s₁ + s₂, ?_, ?_, ?_⟩
    · nlinarith
    · rw [hfuel]; simp only [execFuel, hm1, hm2, Function.iterate_succ_apply]
    · simpa [Function.iterate_succ_apply] using hinv₂

/-- General polynomial-time bounded-size iteration combinator for `PolyFn pure A`. -/
theorem PolyFn.iterBounded {pure : Bool} {A : Oracle} {step count init : Val → Val}
    (hstep : PolyFn pure A step) (hcount : PolyFn pure A count) (hinit : PolyFn pure A init)
    {cm dm : ℕ}
    (hbound : ∀ (x : Val) (i : ℕ), i ≤ valToNat (count x) →
      (step^[i] (init x)).size ≤ cm * (x.size + 1) ^ dm) :
    PolyFn pure A (fun x => step^[valToNat (count x)] (init x)) := by
  rcases hstep with ⟨estep, cstep, dstep, hpstep, hstepRun⟩
  have hprep : PolyFn pure A (fun x => Val.pair (count x) (init x)) := hcount.pair hinit
  rcases hprep with ⟨eprep, cprep, dprep, hpprep, hprepRun⟩
  obtain ⟨cc, dc, hcsz⟩ := hcount.size_bound; let D1 := max dprep (max dc (dm * dstep))
  let D := D1 + dc + 1; let Scoeff := cstep * (cm + 1) ^ dstep + 1; let C := cprep + (cc + 1) * (Scoeff + 1) + 5
  refine ⟨.comp (.iter estep) eprep, C, D,
    fun h => by simp [OExpr.isPure, hpstep h, hpprep h], fun x => ?_⟩
  have hN : 1 ≤ x.size + 1 := by omega
  obtain ⟨sprep, hsprep⟩ := hprepRun x
  have hsprep_le : sprep ≤ cprep * (x.size + 1) ^ dprep := execFuel_steps_le hsprep; let N0 := valToNat (count x)
  have hN0_le : N0 ≤ cc * (x.size + 1) ^ dc :=
    le_trans (le_of_lt (valToNat_lt_size (count x))) (hcsz x)
  let S := Scoeff * (x.size + 1) ^ (dm * dstep)
  let Inv : ℕ → Val → Prop := fun rem st =>
    rem ≤ N0 ∧ st = step^[N0 - rem] (init x)
  have hInvStep : ∀ (k : ℕ) (st : Val), Inv (k + 1) st →
      ∃ s, execFuel S estep A st = some (step st, s) ∧ Inv k (step st) := by
    intro k st ⟨hk, hst⟩; have hidx : N0 - (k + 1) ≤ N0 := Nat.sub_le _ _
    have hsz : st.size ≤ cm * (x.size + 1) ^ dm := by rw [hst]; exact hbound x (N0 - (k + 1)) hidx
    obtain ⟨s, hs⟩ := hstepRun st
    have hst_pow : (st.size + 1) ^ dstep ≤ (cm + 1) ^ dstep * (x.size + 1) ^ (dm * dstep) := by
      calc
        (st.size + 1) ^ dstep ≤ (cm * (x.size + 1) ^ dm + 1) ^ dstep :=
          Nat.pow_le_pow_left (by omega) dstep
        _ ≤ (cm + 1) ^ dstep * (x.size + 1) ^ (dm * dstep) := poly_comp_pow_le hN
    have hleS : cstep * (st.size + 1) ^ dstep ≤ S := by
      dsimp [S, Scoeff]
      calc
        cstep * (st.size + 1) ^ dstep
            ≤ cstep * ((cm + 1) ^ dstep * (x.size + 1) ^ (dm * dstep)) :=
              Nat.mul_le_mul_left cstep hst_pow
        _ = (cstep * (cm + 1) ^ dstep) * (x.size + 1) ^ (dm * dstep) := by rw [Nat.mul_assoc]
        _ ≤ (cstep * (cm + 1) ^ dstep + 1) * (x.size + 1) ^ (dm * dstep) :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
    refine ⟨s, execFuel_mono hs hleS, by omega, ?_⟩
    rw [hst, ← Function.iterate_succ_apply' step (N0 - (k + 1)) (init x)]; congr 1; omega
  obtain ⟨siter, hsiter_le, hiter_eq, _⟩ :=
    execIter_invariant (body := estep) (A := A) (f := step) (Inv := Inv) (S := S)
      hInvStep (count x) (init x) ⟨le_rfl, by simp [N0]⟩
  have hpow_prep : (x.size + 1) ^ dprep ≤ (x.size + 1) ^ D :=
    pow_le_pow_of_le hN (by dsimp [D, D1]; omega)
  have hpow_iter : (x.size + 1) ^ dc * (x.size + 1) ^ (dm * dstep) ≤ (x.size + 1) ^ D := by
    rw [← pow_add]; exact pow_le_pow_of_le hN (by dsimp [D, D1]; omega)
  have hpow_1 : 1 ≤ (x.size + 1) ^ D := Nat.one_le_pow D _ hN
  have hS1 : S + 1 ≤ (Scoeff + 1) * (x.size + 1) ^ (dm * dstep) := by
    have hpow_dm : 1 ≤ (x.size + 1) ^ (dm * dstep) := Nat.one_le_pow _ _ hN; rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hpow_dm _
  have hIterFuel : N0 * (S + 1) + 1 ≤ (cc + 1) * (Scoeff + 1) * (x.size + 1) ^ D + 1 := by
    have hmul : N0 * (S + 1) ≤ (cc * (x.size + 1) ^ dc) * ((Scoeff + 1) * (x.size + 1) ^ (dm * dstep)) :=
      Nat.mul_le_mul hN0_le hS1
    have hrearr : (cc * (x.size + 1) ^ dc) * ((Scoeff + 1) * (x.size + 1) ^ (dm * dstep)) =
        cc * (Scoeff + 1) * ((x.size + 1) ^ dc * (x.size + 1) ^ (dm * dstep)) := by ring
    have hle1 : cc * (Scoeff + 1) * ((x.size + 1) ^ dc * (x.size + 1) ^ (dm * dstep)) ≤
        (cc + 1) * (Scoeff + 1) * (x.size + 1) ^ D :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ cc)) hpow_iter
    omega
  have hPrepFuel : cprep * (x.size + 1) ^ dprep ≤ cprep * (x.size + 1) ^ D :=
    Nat.mul_le_mul_left cprep hpow_prep
  have hCexpand : C * (x.size + 1) ^ D =
      cprep * (x.size + 1) ^ D + (cc + 1) * (Scoeff + 1) * (x.size + 1) ^ D +
        5 * (x.size + 1) ^ D := by dsimp [C]; ring
  obtain ⟨f1, hf1⟩ : ∃ f1, C * (x.size + 1) ^ D = f1 + 1 := ⟨C * (x.size + 1) ^ D - 1, by omega⟩
  have hm_prep := execFuel_mono hsprep (fuel' := f1) (by omega)
  have hIterLe : valToNat (count x) * (S + 1) + 1 ≤ f1 - sprep := by change N0 * (S + 1) + 1 ≤ f1 - sprep; omega
  have hm_iter := execFuel_mono hiter_eq (fuel' := f1 - sprep) hIterLe
  refine ⟨sprep + siter + 1, ?_⟩
  rw [hf1]; simp only [execFuel, hm_prep, hm_iter]

/-- Unary comparison `x ↦ bit (decide (valToNat x.fstVal ≤ valToNat x.sndVal))` is in
`PolyPureFn`. -/
theorem polyPureFn_unaryLe :
    PolyPureFn (fun x => .bit (decide (valToNat x.fstVal ≤ valToNat x.sndVal))) := by
  have hiter : PolyPureFn (fun x => Val.sndVal^[valToNat x.fstVal] (.pair (.bit true) x.sndVal)) :=
    PolyFn.iterBounded polyPureFn_snd polyPureFn_fst
      ((polyPureFn_const (.bit true)).pair polyPureFn_snd) (cm := 3) (dm := 1) fun x i _ => by
        have hsz : ∀ k (v : Val), (Val.sndVal^[k] v).size ≤ v.size := by
          intro k
          induction k with
          | zero => intro v; exact le_rfl
          | succ k ih => intro v; rw [Function.iterate_succ_apply]; exact le_trans (ih v.sndVal) v.sndVal_size_le
        have h1 := hsz i (.pair (.bit true) x.sndVal); have h2 := x.sndVal_size_le
        simp only [Val.size, pow_one] at h1 ⊢; omega
  refine (polyPureFn_isPair.comp hiter).of_eq fun x => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [isPair_iff_one_le_valToNat, valToNat_iterate_sndVal]; simp only [valToNat, decide_eq_true_eq]; omega

/-- Exact `natToVal` identity for iterated `.pair (.bit true)` prepending. -/
theorem iter_cons_bit_natToVal (k m : ℕ) :
    (fun v => Val.pair (.bit true) v)^[k] (natToVal m) = natToVal (k + m) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    change (fun v => Val.pair (.bit true) v)^[k] (natToVal (m + 1)) = natToVal (k + 1 + m)
    rw [ih (m + 1)]; congr 1; omega

/-- Size of iterated `.pair (.bit true)` prepending. -/
theorem size_iter_cons_bit (k : ℕ) (v : Val) :
    ((fun u => Val.pair (.bit true) u)^[k] v).size = v.size + 2 * k := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih]; simp only [Val.size]; omega

/-- Unary addition `x ↦ (fun v => .pair (.bit true) v)^[valToNat x.fstVal] x.sndVal` is in
`PolyPureFn`. -/
theorem polyPureFn_unaryAdd :
    PolyPureFn (fun x => (fun v => Val.pair (.bit true) v)^[valToNat x.fstVal] x.sndVal) :=
  PolyFn.iterBounded ((polyPureFn_const (.bit true)).pair polyPureFn_id)
    polyPureFn_fst polyPureFn_snd (cm := 4) (dm := 1) fun x i hi => by
      rw [size_iter_cons_bit]; have hssz := x.sndVal_size_le
      have hna : valToNat x.fstVal < x.size :=
        lt_of_lt_of_le (valToNat_lt_size x.fstVal) x.fstVal_size_le
      simp only [pow_one]; omega

/-- Exact multiplication iteration lemma. -/
theorem iter_unaryMulStep (k m acc : ℕ) :
    (fun v : Val => Val.pair v.fstVal
      ((fun u => Val.pair (.bit true) u)^[valToNat v.fstVal] v.sndVal))^[k]
        (.pair (natToVal m) (natToVal acc)) =
      .pair (natToVal m) (natToVal (k * m + acc)) := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
    let f : Val → Val := fun v =>
      Val.pair v.fstVal ((fun u => Val.pair (.bit true) u)^[valToNat v.fstVal] v.sndVal)
    change f^[k + 1] (.pair (natToVal m) (natToVal acc)) = _; rw [Function.iterate_succ_apply]
    have hf : f (.pair (natToVal m) (natToVal acc)) = .pair (natToVal m) (natToVal (m + acc)) := by
      dsimp only [f]; simp only [Val.fstVal, Val.sndVal, valToNat_natToVal, iter_cons_bit_natToVal]
    rw [hf]; simpa [f, Nat.add_mul, Nat.one_mul, Nat.add_assoc] using ih (m + acc)

/-- Unary multiplication `x ↦ natToVal (valToNat x.fstVal * valToNat x.sndVal)` is in
`PolyPureFn`. -/
theorem polyPureFn_unaryMul :
    PolyPureFn (fun x => natToVal (valToNat x.fstVal * valToNat x.sndVal)) := by
  have hnorm : PolyPureFn (fun x => natToVal (valToNat x)) := by
    refine (polyPureFn_unaryAdd.comp (polyPureFn_id.pair (polyPureFn_const .nil))).of_eq fun x => ?_
    simpa [Val.fstVal, Val.sndVal, natToVal] using iter_cons_bit_natToVal (valToNat x) 0
  let step : Val → Val := fun v =>
    Val.pair v.fstVal ((fun u => Val.pair (.bit true) u)^[valToNat v.fstVal] v.sndVal)
  have hstep : PolyPureFn step := polyPureFn_fst.pair polyPureFn_unaryAdd
  have hinit : PolyPureFn (fun x => Val.pair (natToVal (valToNat x.sndVal)) .nil) :=
    (hnorm.comp polyPureFn_snd).pair (polyPureFn_const .nil)
  have hiter : PolyPureFn (fun x =>
      step^[valToNat x.fstVal] (.pair (natToVal (valToNat x.sndVal)) .nil)) :=
    PolyFn.iterBounded hstep polyPureFn_fst hinit (cm := 5) (dm := 2) fun x i hi => by
      have heq := iter_unaryMulStep i (valToNat x.sndVal) 0; simp only [natToVal, Nat.add_zero] at heq
      change (step^[i] (.pair (natToVal (valToNat x.sndVal)) .nil)).size ≤ 5 * (x.size + 1) ^ 2; rw [heq]
      simp only [Val.size, natToVal_size]
      have ha : valToNat x.fstVal < x.size :=
        lt_of_lt_of_le (valToNat_lt_size x.fstVal) x.fstVal_size_le
      have hb : valToNat x.sndVal < x.size :=
        lt_of_lt_of_le (valToNat_lt_size x.sndVal) x.sndVal_size_le
      have him : i * valToNat x.sndVal ≤ x.size * x.size := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
  refine (polyPureFn_snd.comp hiter).of_eq fun x => ?_
  have heq := iter_unaryMulStep (valToNat x.fstVal) (valToNat x.sndVal) 0; simp only [natToVal, Nat.add_zero] at heq
  change (step^[valToNat x.fstVal] (.pair (natToVal (valToNat x.sndVal)) .nil)).sndVal = _; rw [heq]; rfl

/-- Constant-exponent unary power `x ↦ natToVal ((valToNat x) ^ d)` is in `PolyPureFn`. -/
theorem polyPureFn_unaryPow (d : ℕ) :
    PolyPureFn (fun x => natToVal (valToNat x ^ d)) := by
  induction d with
  | zero => exact (polyPureFn_const (natToVal 1)).of_eq fun _ => by simp
  | succ d ih =>
    refine (polyPureFn_unaryMul.comp (ih.pair polyPureFn_id)).of_eq fun x => ?_
    simp [Val.fstVal, Val.sndVal, pow_succ]

/-- Constant-polynomial unary evaluation `x ↦ natToVal (c * (valToNat x + 1) ^ d)` is in
`PolyPureFn`. -/
theorem polyPureFn_unaryPoly (c d : ℕ) :
    PolyPureFn (fun x => natToVal (c * (valToNat x + 1) ^ d)) := by
  have hsucc : PolyPureFn (fun x => Val.pair (.bit true) x) :=
    (polyPureFn_const (.bit true)).pair polyPureFn_id
  have hpow : PolyPureFn (fun x => natToVal ((valToNat x + 1) ^ d)) := by
    refine ((polyPureFn_unaryPow d).comp hsucc).of_eq fun x => ?_
    simp [valToNat]
  refine (polyPureFn_unaryMul.comp ((polyPureFn_const (natToVal c)).pair hpow)).of_eq fun x => ?_
  simp [Val.fstVal, Val.sndVal]

/-- Fixed-index projection `valListGet i` is in `PolyPureFn`. -/
theorem polyPureFn_valListGet (i : ℕ) : PolyPureFn (valListGet i) := by
  induction i with
  | zero => exact polyPureFn_fst
  | succ i ih => exact ih.comp polyPureFn_snd

/-- Structural equality `evalEqVal` is in `PolyPureFn`. -/
theorem polyPureFn_eqVal : PolyPureFn evalEqVal :=
  polyPureFn_of_loopFree (e := .eqVal) rfl rfl

/-- `PolyFn pure A` Boolean negation. -/
theorem PolyFn.notBit {pure : Bool} {A : Oracle} {f : Val → Bool}
    (hf : PolyFn pure A (fun x => .bit (f x))) :
    PolyFn pure A (fun x => .bit (!f x)) := by
  refine (hf.ite ((polyPureFn_const (.bit false)).toPolyFn pure A)
    ((polyPureFn_const (.bit true)).toPolyFn pure A)).of_eq fun x => ?_
  cases f x <;> simp [Val.toBool]

/-- `PolyFn pure A` Boolean conjunction. -/
theorem PolyFn.andBit {pure : Bool} {A : Oracle} {f g : Val → Bool}
    (hf : PolyFn pure A (fun x => .bit (f x))) (hg : PolyFn pure A (fun x => .bit (g x))) :
    PolyFn pure A (fun x => .bit (f x && g x)) := by
  refine (hf.ite hg ((polyPureFn_const (.bit false)).toPolyFn pure A)).of_eq fun x => ?_
  cases f x <;> simp [Val.toBool]

/-- `PolyFn pure A` Boolean disjunction. -/
theorem PolyFn.orBit {pure : Bool} {A : Oracle} {f g : Val → Bool}
    (hf : PolyFn pure A (fun x => .bit (f x))) (hg : PolyFn pure A (fun x => .bit (g x))) :
    PolyFn pure A (fun x => .bit (f x || g x)) := by
  refine (hf.ite ((polyPureFn_const (.bit true)).toPolyFn pure A) hg).of_eq fun x => ?_
  cases f x <;> simp [Val.toBool]

/-- Checking `x.fstVal.size ≤ c * (x.sndVal.size + 1) ^ d` is in `PolyPureFn`. -/
theorem polyPureFn_sizeLePoly (c d : ℕ) :
    PolyPureFn (fun x => .bit (decide (x.fstVal.size ≤ c * (x.sndVal.size + 1) ^ d))) := by
  have h1 : PolyPureFn (fun x => natToVal x.fstVal.size) := polyPureFn_size.comp polyPureFn_fst
  have h2 : PolyPureFn (fun x => natToVal (c * (x.sndVal.size + 1) ^ d)) := by
    refine ((polyPureFn_unaryPoly c d).comp (polyPureFn_size.comp polyPureFn_snd)).of_eq fun x => ?_
    rw [valToNat_natToVal]
  refine (polyPureFn_unaryLe.comp (h1.pair h2)).of_eq fun x => ?_
  change Val.bit (decide (valToNat (natToVal x.fstVal.size) ≤
    valToNat (natToVal (c * (x.sndVal.size + 1) ^ d)))) = _
  rw [valToNat_natToVal, valToNat_natToVal]

/-! ## Section 3: Self-Interpretable CEK Universal Simulator Inside `OExpr` -/

/-- Faithful encoding of `OExpr` syntax into `Val`. -/
def encodeOExpr : OExpr → Val
  | .id => .pair (natToVal 0) .nil
  | .const v => .pair (natToVal 1) v
  | .fst => .pair (natToVal 2) .nil
  | .snd => .pair (natToVal 3) .nil
  | .pair e₁ e₂ => .pair (natToVal 4) (.pair (encodeOExpr e₁) (encodeOExpr e₂))
  | .eqVal => .pair (natToVal 5) .nil
  | .ite c t f => .pair (natToVal 6) (.pair (encodeOExpr c) (.pair (encodeOExpr t) (encodeOExpr f)))
  | .comp f g => .pair (natToVal 7) (.pair (encodeOExpr f) (encodeOExpr g))
  | .oracle => .pair (natToVal 8) .nil
  | .iter b => .pair (natToVal 9) (encodeOExpr b)
  | .size => .pair (natToVal 10) .nil

/-- CEK continuation frame: evaluate encoded expression `encE` on environment value `env`. -/
def cekFrameEval (encE env : Val) : Val := .pair (natToVal 0) (.pair encE env)

/-- Exact size formula for `cekFrameEval`. -/
@[simp] theorem cekFrameEval_size (encE env : Val) :
    (cekFrameEval encE env).size = encE.size + env.size + 3 := by
  simp [cekFrameEval, natToVal, Val.size]; omega

/-- CEK continuation frame: pop two values and push their pair. -/
def cekFramePair : Val := .pair (natToVal 1) .nil

/-- CEK continuation frame: pop condition bit and dispatch to encoded `t` or `f` under `env`. -/
def cekFrameIte (encT encF env : Val) : Val := .pair (natToVal 2) (.pair (.pair encT encF) env)

/-- CEK continuation frame: pop intermediate value `v` and evaluate encoded `f` on `v`. -/
def cekFrameComp (encF : Val) : Val := .pair (natToVal 3) encF

/-- CEK continuation frame: pop `pair n init` and step/finish `iter body`. -/
def cekFrameIter (encBody : Val) : Val := .pair (natToVal 4) encBody

/-- CEK continuation frame: pop next state `st'` and push `pair n' st'` back to `cekFrameIter`. -/
def cekFrameIterNext (n' encBody : Val) : Val := .pair (natToVal 5) (.pair n' encBody)

/-- Single small-step transition of the CEK abstract machine for `OExpr` with oracle `A`, operating
directly on a `Val` state `pair frames vals`. -/
def cekStep (A : Oracle) (st : Val) : Val :=
  let frames := st.fstVal; let vals := st.sndVal
  if frames = .nil then st
  else
    let fr := frames.fstVal; let rest := frames.sndVal; let ftag := fr.fstVal; let payload := fr.sndVal
    if ftag = natToVal 0 then
      let encE := payload.fstVal; let env := payload.sndVal; let etag := encE.fstVal; let earg := encE.sndVal
      if etag = natToVal 0 then
        .pair rest (.pair env vals)
      else if etag = natToVal 1 then
        .pair rest (.pair earg vals)
      else if etag = natToVal 2 then
        .pair rest (.pair env.fstVal vals)
      else if etag = natToVal 3 then
        .pair rest (.pair env.sndVal vals)
      else if etag = natToVal 4 then
        .pair (.pair (cekFrameEval earg.fstVal env)
          (.pair (cekFrameEval earg.sndVal env) (.pair cekFramePair rest))) vals
      else if etag = natToVal 5 then
        .pair rest (.pair (evalEqVal env) vals)
      else if etag = natToVal 6 then
        .pair (.pair (cekFrameEval earg.fstVal env)
          (.pair (cekFrameIte earg.sndVal.fstVal earg.sndVal.sndVal env) rest)) vals
      else if etag = natToVal 7 then
        .pair (.pair (cekFrameEval earg.sndVal env)
          (.pair (cekFrameComp earg.fstVal) rest)) vals
      else if etag = natToVal 8 then
        .pair rest (.pair (.bit (A env)) vals)
      else if etag = natToVal 9 then
        .pair (.pair (cekFrameIter earg) rest) (.pair env vals)
      else if etag = natToVal 10 then
        .pair rest (.pair (natToVal env.size) vals)
      else st
    else if ftag = natToVal 1 then
      let v2 := vals.fstVal; let v1 := vals.sndVal.fstVal; let vrest := vals.sndVal.sndVal
      .pair rest (.pair (.pair v1 v2) vrest)
    else if ftag = natToVal 2 then
      let vc := vals.fstVal; let vrest := vals.sndVal; let t := payload.fstVal.fstVal; let f := payload.fstVal.sndVal
      let env := payload.sndVal
      if vc.toBool then
        .pair (.pair (cekFrameEval t env) rest) vrest
      else
        .pair (.pair (cekFrameEval f env) rest) vrest
    else if ftag = natToVal 3 then
      let v := vals.fstVal; let vrest := vals.sndVal
      .pair (.pair (cekFrameEval payload v) rest) vrest
    else if ftag = natToVal 4 then
      let v := vals.fstVal; let vrest := vals.sndVal
      if v.isPair then
        let n := v.fstVal; let init := v.sndVal
        if n.isPair then
          .pair (.pair (cekFrameEval payload init)
            (.pair (cekFrameIterNext n.sndVal payload) rest)) vrest
        else
          .pair rest (.pair init vrest)
      else
        .pair rest (.pair .nil vrest)
    else if ftag = natToVal 5 then
      let st' := vals.fstVal; let vrest := vals.sndVal; let n' := payload.fstVal; let body := payload.sndVal
      .pair (.pair (cekFrameIter body) rest) (.pair (.pair n' st') vrest)
    else st

/-- `cekStep A` is computable in `PolyOProg A` for every oracle `A`. -/
theorem cekStep_polyOProg (A : Oracle) : PolyOProg A (cekStep A) := by
  have hPure : ∀ f, PolyPureFn f → PolyOProg A f := fun _ h => h.toPolyOProg A
  have hid := hPure _ polyPureFn_id; have hfst := hPure _ polyPureFn_fst; have hsnd := hPure _ polyPureFn_snd
  have hconst : ∀ v, PolyOProg A (fun _ => v) := fun v => hPure _ (polyPureFn_const v)
  have hiteEq : ∀ {g : Val → Val} (v : Val) {t f : Val → Val}, PolyOProg A g → PolyOProg A t → PolyOProg A f →
      PolyOProg A (fun x => if g x = v then t x else f x) := fun {g} v {_ _} hg ht hf =>
    ((((hPure _ polyPureFn_eqVal).comp (hg.pair (hconst v))).of_eq fun _ => rfl).ite ht hf).of_eq fun x => by
      by_cases h : g x = v <;> simp [h, evalEqVal, Val.toBool]
  have hitePair : ∀ {g : Val → Val} {t f : Val → Val}, PolyOProg A g → PolyOProg A t → PolyOProg A f →
      PolyOProg A (fun x => if (g x).isPair then t x else f x) := fun {g _ _} hg ht hf =>
    (((hPure _ polyPureFn_isPair).comp hg).ite ht hf).of_eq fun x => by cases (g x).isPair <;> simp [Val.toBool]
  let frames := fun st : Val => st.fstVal; let vals := fun st : Val => st.sndVal
  let fr := fun st : Val => st.fstVal.fstVal; let rest := fun st : Val => st.fstVal.sndVal
  let ftag := fun st : Val => st.fstVal.fstVal.fstVal; let payload := fun st : Val => st.fstVal.fstVal.sndVal
  let encE := fun st : Val => (payload st).fstVal; let env := fun st : Val => (payload st).sndVal
  let etag := fun st : Val => (encE st).fstVal; let earg := fun st : Val => (encE st).sndVal
  have hframes : PolyOProg A frames := hfst; have hvals : PolyOProg A vals := hsnd
  have hfr : PolyOProg A fr := hfst.comp hframes; have hrest : PolyOProg A rest := hsnd.comp hframes
  have hftag : PolyOProg A ftag := hfst.comp hfr; have hpayload : PolyOProg A payload := hsnd.comp hfr
  have hencE : PolyOProg A encE := hfst.comp hpayload; have henv : PolyOProg A env := hsnd.comp hpayload
  have hetag : PolyOProg A etag := hfst.comp hencE; have hearg : PolyOProg A earg := hsnd.comp hencE
  have hmkEval : ∀ {e v : Val → Val}, PolyOProg A e → PolyOProg A v →
      PolyOProg A (fun st => cekFrameEval (e st) (v st)) := fun he hv => (hconst (natToVal 0)).pair (he.pair hv)
  have hb10 := hiteEq (natToVal 10) hetag (hrest.pair (((hPure _ polyPureFn_size).comp henv).pair hvals)) hid
  have hb9 := hiteEq (natToVal 9) hetag ((((hconst (natToVal 4)).pair hearg).pair hrest).pair (henv.pair hvals)) hb10
  have hb8 := hiteEq (natToVal 8) hetag (hrest.pair (((polyOProg_oracle A).comp henv).pair hvals)) hb9
  have hb7 := hiteEq (natToVal 7) hetag
    (((hmkEval (hsnd.comp hearg) henv).pair (((hconst (natToVal 3)).pair (hfst.comp hearg)).pair hrest)).pair hvals) hb8
  have hb6 := hiteEq (natToVal 6) hetag (((hmkEval (hfst.comp hearg) henv).pair (((hconst (natToVal 2)).pair
    (((hfst.comp (hsnd.comp hearg)).pair (hsnd.comp (hsnd.comp hearg))).pair henv)).pair hrest)).pair hvals) hb7
  have hb5 := hiteEq (natToVal 5) hetag (hrest.pair (((hPure _ polyPureFn_eqVal).comp henv).pair hvals)) hb6
  have hb4 := hiteEq (natToVal 4) hetag
    (((hmkEval (hfst.comp hearg) henv).pair
      ((hmkEval (hsnd.comp hearg) henv).pair ((hconst cekFramePair).pair hrest))).pair hvals) hb5
  have hb3 := hiteEq (natToVal 3) hetag (hrest.pair ((hsnd.comp henv).pair hvals)) hb4
  have hb2 := hiteEq (natToVal 2) hetag (hrest.pair ((hfst.comp henv).pair hvals)) hb3
  have hb1 := hiteEq (natToVal 1) hetag (hrest.pair (hearg.pair hvals)) hb2
  have hb0 := hiteEq (natToVal 0) hetag (hrest.pair (henv.pair hvals)) hb1
  have hf5 := hiteEq (natToVal 5) hftag
    ((((hconst (natToVal 4)).pair (hsnd.comp hpayload)).pair hrest).pair
      (((hfst.comp hpayload).pair (hfst.comp hvals)).pair (hsnd.comp hvals))) hid
  have hf4 := hiteEq (natToVal 4) hftag (hitePair (hfst.comp hvals) (hitePair (hfst.comp (hfst.comp hvals))
    (((hmkEval hpayload (hsnd.comp (hfst.comp hvals))).pair
      (((hconst (natToVal 5)).pair ((hsnd.comp (hfst.comp (hfst.comp hvals))).pair hpayload)).pair hrest)).pair
      (hsnd.comp hvals)) (hrest.pair ((hsnd.comp (hfst.comp hvals)).pair (hsnd.comp hvals))))
    (hrest.pair ((hconst .nil).pair (hsnd.comp hvals)))) hf5
  have hf3 := hiteEq (natToVal 3) hftag (((hmkEval hpayload (hfst.comp hvals)).pair hrest).pair (hsnd.comp hvals)) hf4
  have hf2 := hiteEq (natToVal 2) hftag ((hfst.comp hvals).ite
    (((hmkEval (hfst.comp (hfst.comp hpayload)) (hsnd.comp hpayload)).pair hrest).pair (hsnd.comp hvals))
    (((hmkEval (hsnd.comp (hfst.comp hpayload)) (hsnd.comp hpayload)).pair hrest).pair (hsnd.comp hvals))) hf3
  have hf1 := hiteEq (natToVal 1) hftag
    (hrest.pair (((hfst.comp (hsnd.comp hvals)).pair (hfst.comp hvals)).pair (hsnd.comp (hsnd.comp hvals)))) hf2
  have hf0 := hiteEq (natToVal 0) hftag hb0 hf1
  exact (hiteEq .nil hframes hid hf0).of_eq fun st => by
    simp only [cekStep, cekFrameEval, cekFrameIte, cekFrameComp, cekFrameIter, cekFrameIterNext,
      frames, vals, fr, rest, ftag, payload, encE, env, etag, earg]

/-- Size-capped single step of the CEK machine: on `pair cap st`, advances `st` via `cekStep A`
only when `st.size ≤ valToNat cap`; otherwise leaves `st` unchanged. -/
def cekStepCapped (A : Oracle) (p : Val) : Val :=
  let cap := p.fstVal; let st := p.sndVal
  if st.size ≤ valToNat cap then .pair cap (cekStep A st) else .pair cap st

/-- `cekStepCapped A` belongs to `PolyOProg A`. -/
theorem cekStepCapped_polyOProg (A : Oracle) : PolyOProg A (cekStepCapped A) := by
  have hcond : PolyOProg A (fun p => .bit (decide (p.sndVal.size ≤ valToNat p.fstVal))) := by
    have hle := (polyPureFn_unaryLe.toPolyOProg A).comp
      (((polyPureFn_size.toPolyOProg A).comp (polyPureFn_snd.toPolyOProg A)).pair
        (polyPureFn_fst.toPolyOProg A))
    refine hle.of_eq fun p => ?_
    change Val.bit (decide (valToNat (natToVal p.sndVal.size) ≤ valToNat p.fstVal)) = _; rw [valToNat_natToVal]
  have ht : PolyOProg A (fun p => Val.pair p.fstVal (cekStep A p.sndVal)) :=
    (polyPureFn_fst.toPolyOProg A).pair ((cekStep_polyOProg A).comp (polyPureFn_snd.toPolyOProg A))
  have hf : PolyOProg A (fun p => Val.pair p.fstVal p.sndVal) :=
    (polyPureFn_fst.toPolyOProg A).pair (polyPureFn_snd.toPolyOProg A)
  refine (hcond.ite ht hf).of_eq fun p => ?_
  by_cases h : p.sndVal.size ≤ valToNat p.fstVal <;> simp [cekStepCapped, h, Val.toBool]

/-- Linear size growth bound for a single `cekStep A` transition:
`(cekStep A st).size ≤ 10 * st.size + 40`. -/
theorem cekStep_size_le (A : Oracle) (st : Val) : (cekStep A st).size ≤ 10 * st.size + 40 := by
  have := st.fstVal_size_le; have := st.sndVal_size_le; have := st.fstVal.fstVal_size_le
  have := st.fstVal.sndVal_size_le; have := st.fstVal.fstVal.fstVal_size_le
  have := st.fstVal.fstVal.sndVal_size_le; have := st.fstVal.fstVal.sndVal.fstVal_size_le
  have := st.fstVal.fstVal.sndVal.sndVal_size_le; have := st.fstVal.fstVal.sndVal.fstVal.sndVal_size_le
  have := st.fstVal.fstVal.sndVal.fstVal.sndVal.fstVal_size_le
  have := st.fstVal.fstVal.sndVal.fstVal.sndVal.sndVal_size_le
  have := st.fstVal.fstVal.sndVal.fstVal.sndVal.sndVal.fstVal_size_le
  have := st.fstVal.fstVal.sndVal.fstVal.sndVal.sndVal.sndVal_size_le
  have := st.fstVal.fstVal.sndVal.sndVal.fstVal_size_le; have := st.fstVal.fstVal.sndVal.sndVal.sndVal_size_le
  have := st.sndVal.fstVal_size_le; have := st.sndVal.sndVal_size_le
  have := st.sndVal.sndVal.fstVal_size_le; have := st.sndVal.sndVal.sndVal_size_le
  have := st.sndVal.fstVal.fstVal_size_le; have := st.sndVal.fstVal.sndVal_size_le
  have := st.sndVal.fstVal.fstVal.sndVal_size_le; have := st.fstVal.fstVal.sndVal.fstVal.fstVal_size_le
  have heqv : (evalEqVal st.fstVal.fstVal.sndVal.sndVal).size = 1 := by cases st.fstVal.fstVal.sndVal.sndVal <;> rfl
  unfold cekStep; dsimp only
  by_cases hf : st.fstVal = .nil; · simp only [hf, ↓reduceIte]; omega
  simp only [hf, ↓reduceIte]
  by_cases ht0 : st.fstVal.fstVal.fstVal = natToVal 0
  · simp only [ht0, ↓reduceIte]
    set et := st.fstVal.fstVal.sndVal.fstVal.fstVal
    by_cases h0 : et = natToVal 0; · simp only [h0, ↓reduceIte, Val.size]; omega
    simp only [h0, ↓reduceIte]; by_cases h1 : et = natToVal 1; · simp only [h1, ↓reduceIte, Val.size]; omega
    simp only [h1, ↓reduceIte]; by_cases h2 : et = natToVal 2; · simp only [h2, ↓reduceIte, Val.size]; omega
    simp only [h2, ↓reduceIte]; by_cases h3 : et = natToVal 3; · simp only [h3, ↓reduceIte, Val.size]; omega
    simp only [h3, ↓reduceIte]; by_cases h4 : et = natToVal 4
    · simp only [h4, ↓reduceIte, cekFrameEval, cekFramePair, Val.size, natToVal_size]; omega
    simp only [h4, ↓reduceIte]; by_cases h5 : et = natToVal 5; · simp only [h5, ↓reduceIte, Val.size, heqv]; omega
    simp only [h5, ↓reduceIte]; by_cases h6 : et = natToVal 6
    · simp only [h6, ↓reduceIte, cekFrameEval, cekFrameIte, Val.size, natToVal_size]; omega
    simp only [h6, ↓reduceIte]; by_cases h7 : et = natToVal 7
    · simp only [h7, ↓reduceIte, cekFrameEval, cekFrameComp, Val.size, natToVal_size]; omega
    simp only [h7, ↓reduceIte]; by_cases h8 : et = natToVal 8; · simp only [h8, ↓reduceIte, Val.size]; omega
    simp only [h8, ↓reduceIte]; by_cases h9 : et = natToVal 9
    · simp only [h9, ↓reduceIte, cekFrameIter, Val.size, natToVal_size]; omega
    simp only [h9, ↓reduceIte]; by_cases h10 : et = natToVal 10
    · simp only [h10, ↓reduceIte, Val.size, natToVal_size]; omega
    simp only [h10, ↓reduceIte]; omega
  simp only [ht0, ↓reduceIte]; set ft := st.fstVal.fstVal.fstVal
  by_cases ht1 : ft = natToVal 1; · simp only [ht1, ↓reduceIte, Val.size]; omega
  simp only [ht1, ↓reduceIte]; by_cases ht2 : ft = natToVal 2
  · simp only [ht2, ↓reduceIte]; cases st.sndVal.fstVal.toBool <;>
      simp only [Bool.false_eq_true, ↓reduceIte, cekFrameEval, Val.size, natToVal_size] <;> omega
  simp only [ht2, ↓reduceIte]; by_cases ht3 : ft = natToVal 3
  · simp only [ht3, ↓reduceIte, cekFrameEval, Val.size, natToVal_size]; omega
  simp only [ht3, ↓reduceIte]; by_cases ht4 : ft = natToVal 4
  · simp only [ht4, ↓reduceIte]; cases st.sndVal.fstVal.isPair
    · simp only [Bool.false_eq_true, ↓reduceIte, Val.size]; omega
    · simp only [↓reduceIte]; cases st.sndVal.fstVal.fstVal.isPair
      · simp only [Bool.false_eq_true, ↓reduceIte, Val.size]; omega
      · simp only [↓reduceIte, cekFrameEval, cekFrameIterNext, Val.size, natToVal_size]; omega
  simp only [ht4, ↓reduceIte]; by_cases ht5 : ft = natToVal 5
  · simp only [ht5, ↓reduceIte, cekFrameIter, Val.size, natToVal_size]; omega
  simp only [ht5, ↓reduceIte]; omega

/-- Invariant size bound for iterating `cekStepCapped A`. -/
theorem cekStepCapped_iter_bound (A : Oracle) (cap st₀ : Val) (i : ℕ) :
    ((cekStepCapped A)^[i] (.pair cap st₀)).fstVal = cap ∧
    ((cekStepCapped A)^[i] (.pair cap st₀)).sndVal.size ≤
      max st₀.size (10 * valToNat cap + 40) := by
  induction i with
  | zero => simp [Val.fstVal, Val.sndVal]
  | succ i ih =>
    rw [Function.iterate_succ_apply']; set p := (cekStepCapped A)^[i] (.pair cap st₀)
    have hfst : p.fstVal = cap := ih.1; have hsnd : p.sndVal.size ≤ max st₀.size (10 * valToNat cap + 40) := ih.2
    unfold cekStepCapped; dsimp only; rw [hfst]
    split_ifs with hle
    · refine ⟨rfl, ?_⟩
      have hgrow := cekStep_size_le A p.sndVal
      exact le_trans (by omega : (cekStep A p.sndVal).size ≤ 10 * valToNat cap + 40) (le_max_right _ _)
    · exact ⟨rfl, hsnd⟩

/-- Universal clocked CEK evaluator function: on input `pair encE (pair x (pair fuel cap))`,
runs `valToNat fuel` steps of `cekStepCapped A` starting from initial state
`pair (pair (cekFrameEval encE x) nil) nil` and returns the top value on the value stack. -/
def univEvalVal (A : Oracle) (inp : Val) : Val :=
  let encE := inp.fstVal; let x := inp.sndVal.fstVal
  let fuel := inp.sndVal.sndVal.fstVal; let cap := inp.sndVal.sndVal.sndVal
  let initSt : Val := .pair (.pair (cekFrameEval encE x) .nil) .nil
  let finalP := (cekStepCapped A)^[valToNat fuel] (.pair cap initSt)
  finalP.sndVal.sndVal.fstVal

/-- Universal Boolean evaluator: returns `(univEvalVal A inp).toBool`. -/
def univEvalBool (A : Oracle) (inp : Val) : Bool := (univEvalVal A inp).toBool

/-- **Self-Universality Theorem (`univEval_polyOProg`):** `univEvalVal A` is computable in
polynomial time (`PolyOProg A`) for every oracle `A`. -/
theorem univEval_polyOProg (A : Oracle) : PolyOProg A (univEvalVal A) := by
  have hPure : ∀ f, PolyPureFn f → PolyOProg A f := fun _ h => h.toPolyOProg A
  have hfst : PolyOProg A Val.fstVal := hPure _ polyPureFn_fst
  have hsnd : PolyOProg A Val.sndVal := hPure _ polyPureFn_snd
  have hconst : ∀ v, PolyOProg A (fun _ => v) := fun v => hPure _ (polyPureFn_const v)
  let getFuel : Val → Val := fun inp => inp.sndVal.sndVal.fstVal
  let getInit : Val → Val := fun inp =>
    let encE := inp.fstVal; let x := inp.sndVal.fstVal; let cap := inp.sndVal.sndVal.sndVal
    .pair cap (.pair (.pair (cekFrameEval encE x) .nil) .nil)
  have hfuel : PolyOProg A getFuel := hfst.comp (hsnd.comp hsnd)
  have hinit : PolyOProg A getInit :=
    (hsnd.comp (hsnd.comp hsnd)).pair
      ((((hconst (natToVal 0)).pair (hfst.pair (hfst.comp hsnd))).pair (hconst .nil)).pair (hconst .nil))
  have hiter : PolyOProg A (fun inp => (cekStepCapped A)^[valToNat (getFuel inp)] (getInit inp)) :=
    PolyFn.iterBounded (cekStepCapped_polyOProg A) hfuel hinit (cm := 50) (dm := 1) fun inp i _ => by
      have hb := cekStepCapped_iter_bound A inp.sndVal.sndVal.sndVal
        (.pair (.pair (cekFrameEval inp.fstVal inp.sndVal.fstVal) .nil) .nil) i
      set p := (cekStepCapped A)^[i] (getInit inp)
      have hcap_le : inp.sndVal.sndVal.sndVal.size ≤ inp.size :=
        le_trans inp.sndVal.sndVal.sndVal_size_le (le_trans inp.sndVal.sndVal_size_le inp.sndVal_size_le)
      have hcap_nat : valToNat inp.sndVal.sndVal.sndVal < inp.size :=
        lt_of_lt_of_le (valToNat_lt_size _) hcap_le
      have he_le : inp.fstVal.size ≤ inp.size := inp.fstVal_size_le
      have hx_le : inp.sndVal.fstVal.size ≤ inp.size :=
        le_trans inp.sndVal.fstVal_size_le inp.sndVal_size_le
      have hinit_sz : (Val.pair (.pair (cekFrameEval inp.fstVal inp.sndVal.fstVal) .nil) .nil).size ≤
          2 * inp.size + 10 := by
        simp only [cekFrameEval, Val.size, natToVal_size]; omega
      have hp_sz : p.size ≤ p.fstVal.size + p.sndVal.size + 1 := by
        cases hp : p with
        | nil => simp [Val.size]
        | bit _ => simp [Val.size]
        | pair a b => simp [Val.size, Val.fstVal, Val.sndVal]
      have h1 : p.fstVal = inp.sndVal.sndVal.sndVal := hb.1
      have h2 : p.sndVal.size ≤ max (2 * inp.size + 10) (10 * valToNat inp.sndVal.sndVal.sndVal + 40) :=
        le_trans hb.2 (max_le_max hinit_sz le_rfl)
      rw [h1] at hp_sz; have hmax : max (2 * inp.size + 10) (10 * valToNat inp.sndVal.sndVal.sndVal + 40) ≤
          10 * inp.size + 40 := max_le (by omega) (by omega)
      simp only [pow_one]; omega
  exact (hfst.comp (hsnd.comp (hsnd.comp hiter))).of_eq fun _ => rfl

/-- `univEvalBool A` belongs to `PolyOProg A` (as a Boolean indicator). -/
theorem univEvalBool_polyOProg (A : Oracle) :
    PolyOProg A (fun inp => .bit (univEvalBool A inp)) := by
  refine ((univEval_polyOProg A).ite
    ((polyPureFn_const (.bit true)).toPolyOProg A)
    ((polyPureFn_const (.bit false)).toPolyOProg A)).of_eq fun inp => ?_
  cases h : (univEvalVal A inp).toBool <;> simp [univEvalBool, h]

/-- If `frames = nil`, `cekStep A` stays halted forever. -/
theorem cekStep_halted (A : Oracle) (vals : Val) (t : ℕ) :
    (cekStep A)^[t] (.pair .nil vals) = .pair .nil vals := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem cekStep_eval_id (A : Oracle) (x frames vals : Val) :
    cekStep A (.pair (.pair (cekFrameEval (encodeOExpr .id) x) frames) vals) = .pair frames (.pair x vals) := by
  simp [cekStep, cekFrameEval, encodeOExpr, Val.fstVal, Val.sndVal]
private theorem cekStep_eval_const (A : Oracle) (c x frames vals : Val) :
    cekStep A (.pair (.pair (cekFrameEval (encodeOExpr (.const c)) x) frames) vals) = .pair frames (.pair c vals) := by
  simp [cekStep, cekFrameEval, encodeOExpr, Val.fstVal, Val.sndVal]
private theorem cekStep_eval_fst (A : Oracle) (x frames vals : Val) :
    cekStep A (.pair (.pair (cekFrameEval (encodeOExpr .fst) x) frames) vals) =
      .pair frames (.pair x.fstVal vals) := by simp [cekStep, cekFrameEval, encodeOExpr, Val.fstVal, Val.sndVal]
private theorem cekStep_eval_snd (A : Oracle) (x frames vals : Val) :
    cekStep A (.pair (.pair (cekFrameEval (encodeOExpr .snd) x) frames) vals) =
      .pair frames (.pair x.sndVal vals) := by simp [cekStep, cekFrameEval, encodeOExpr, Val.fstVal, Val.sndVal]
private theorem cekStep_eval_pair (A : Oracle) (e₁ e₂ : OExpr) (x frames vals : Val) :
    cekStep A (.pair (.pair (cekFrameEval (encodeOExpr (.pair e₁ e₂)) x) frames) vals) =
      .pair (.pair (cekFrameEval (encodeOExpr e₁) x)
        (.pair (cekFrameEval (encodeOExpr e₂) x) (.pair cekFramePair frames))) vals := by
  simp [cekStep, cekFrameEval, encodeOExpr, Val.fstVal, Val.sndVal]
private theorem cekStep_eval_eqVal (A : Oracle) (x frames vals : Val) :
    cekStep A (.pair (.pair (cekFrameEval (encodeOExpr .eqVal) x) frames) vals) =
      .pair frames (.pair (evalEqVal x) vals) := by simp [cekStep, cekFrameEval, encodeOExpr, Val.fstVal, Val.sndVal]
private theorem cekStep_eval_ite (A : Oracle) (c t f : OExpr) (x frames vals : Val) :
    cekStep A (.pair (.pair (cekFrameEval (encodeOExpr (.ite c t f)) x) frames) vals) =
      .pair (.pair (cekFrameEval (encodeOExpr c) x)
        (.pair (cekFrameIte (encodeOExpr t) (encodeOExpr f) x) frames)) vals := by
  simp [cekStep, cekFrameEval, encodeOExpr, Val.fstVal, Val.sndVal]
private theorem cekStep_eval_comp (A : Oracle) (f g : OExpr) (x frames vals : Val) :
    cekStep A (.pair (.pair (cekFrameEval (encodeOExpr (.comp f g)) x) frames) vals) =
      .pair (.pair (cekFrameEval (encodeOExpr g) x)
        (.pair (cekFrameComp (encodeOExpr f)) frames)) vals := by
  simp [cekStep, cekFrameEval, encodeOExpr, Val.fstVal, Val.sndVal]
private theorem cekStep_eval_oracle (A : Oracle) (x frames vals : Val) :
    cekStep A (.pair (.pair (cekFrameEval (encodeOExpr .oracle) x) frames) vals) =
      .pair frames (.pair (.bit (A x)) vals) := by simp [cekStep, cekFrameEval, encodeOExpr, Val.fstVal, Val.sndVal]
private theorem cekStep_eval_iter (A : Oracle) (body : OExpr) (x frames vals : Val) :
    cekStep A (.pair (.pair (cekFrameEval (encodeOExpr (.iter body)) x) frames) vals) =
      .pair (.pair (cekFrameIter (encodeOExpr body)) frames) (.pair x vals) := by
  simp [cekStep, cekFrameEval, encodeOExpr, Val.fstVal, Val.sndVal]
private theorem cekStep_eval_size (A : Oracle) (x frames vals : Val) :
    cekStep A (.pair (.pair (cekFrameEval (encodeOExpr .size) x) frames) vals) =
      .pair frames (.pair (natToVal x.size) vals) := by
  simp [cekStep, cekFrameEval, encodeOExpr, Val.fstVal, Val.sndVal]
private theorem cekStep_kPair (A : Oracle) (frames v₂ v₁ vals : Val) :
    cekStep A (.pair (.pair cekFramePair frames) (.pair v₂ (.pair v₁ vals))) =
      .pair frames (.pair (.pair v₁ v₂) vals) := by simp [cekStep, cekFramePair, Val.fstVal, Val.sndVal]
private theorem cekStep_kIte (A : Oracle) (encT encF env frames vc vals : Val) :
    cekStep A (.pair (.pair (cekFrameIte encT encF env) frames) (.pair vc vals)) =
      .pair (.pair (cekFrameEval (if vc.toBool then encT else encF) env) frames) vals := by
  cases h : vc.toBool <;> simp [cekStep, cekFrameIte, Val.fstVal, Val.sndVal, h]
private theorem cekStep_kComp (A : Oracle) (encF frames v vals : Val) :
    cekStep A (.pair (.pair (cekFrameComp encF) frames) (.pair v vals)) =
      .pair (.pair (cekFrameEval encF v) frames) vals := by simp [cekStep, cekFrameComp, Val.fstVal, Val.sndVal]
private theorem cekStep_kIter_atom (A : Oracle) (encB frames v vals : Val) (hv : v.isPair = false) :
    cekStep A (.pair (.pair (cekFrameIter encB) frames) (.pair v vals)) =
      .pair frames (.pair .nil vals) := by simp [cekStep, cekFrameIter, Val.fstVal, Val.sndVal, hv]
private theorem cekStep_kIter_zero (A : Oracle) (encB frames n init vals : Val) (hn : n.isPair = false) :
    cekStep A (.pair (.pair (cekFrameIter encB) frames) (.pair (.pair n init) vals)) =
      .pair frames (.pair init vals) := by
  cases n with
  | nil | bit _ => simp [cekStep, cekFrameIter, Val.fstVal, Val.sndVal, Val.isPair]
  | pair _ _ => simp [Val.isPair] at hn
private theorem cekStep_kIter_succ (A : Oracle) (encB frames a n' init vals : Val) :
    cekStep A (.pair (.pair (cekFrameIter encB) frames) (.pair (.pair (.pair a n') init) vals)) =
      .pair (.pair (cekFrameEval encB init) (.pair (cekFrameIterNext n' encB) frames)) vals := by
  simp [cekStep, cekFrameIter, Val.fstVal, Val.sndVal, Val.isPair]
private theorem cekStep_kIterNext (A : Oracle) (n' encB frames st' vals : Val) :
    cekStep A (.pair (.pair (cekFrameIterNext n' encB) frames) (.pair st' vals)) =
      .pair (.pair (cekFrameIter encB) frames) (.pair (.pair n' st') vals) := by
  simp [cekStep, cekFrameIterNext, Val.fstVal, Val.sndVal]

/-- If every state along `r < t` satisfies `size ≤ cap`, then `cekStepCapped A` tracks `cekStep A`
identically for all `t` steps. -/
theorem cekStepCapped_eq_cekStep {A : Oracle} {cap : ℕ} {st₀ : Val} {t : ℕ}
    (hcap : ∀ r < t, ((cekStep A)^[r] st₀).size ≤ cap) :
    (cekStepCapped A)^[t] (.pair (natToVal cap) st₀) =
      .pair (natToVal cap) ((cekStep A)^[t] st₀) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun r hr => hcap r (Nat.lt_succ_of_lt hr))]
    unfold cekStepCapped; have hle : ((cekStep A)^[t] st₀).size ≤ cap := hcap t (Nat.lt_succ_self t)
    simp only [Val.fstVal, Val.sndVal, valToNat_natToVal, hle, ↓reduceIte]

/-- Helper for composing two `cekStep` iterate runs with a common state-size cap `B`. -/
theorem cek_split_iter (A : Oracle) (s₀ s₁ s₂ : Val) (t₁ t₂ B : ℕ)
    (h1 : (cekStep A)^[t₁] s₀ = s₁) (h2 : (cekStep A)^[t₂] s₁ = s₂)
    (hb1 : ∀ r < t₁, ((cekStep A)^[r] s₀).size ≤ B)
    (hb2 : ∀ r < t₂, ((cekStep A)^[r] s₁).size ≤ B) :
    (cekStep A)^[t₁ + t₂] s₀ = s₂ ∧ ∀ r < t₁ + t₂, ((cekStep A)^[r] s₀).size ≤ B := by
  refine ⟨by rw [Nat.add_comm, Function.iterate_add_apply, h1, h2], fun r hr => ?_⟩
  by_cases hlt : r < t₁
  · exact hb1 r hlt
  · have heq : r = (r - t₁) + t₁ := by omega
    rw [heq, Function.iterate_add_apply, h1]; exact hb2 (r - t₁) (by omega)

/-- Prepend a single `cekStep` transition before an iterate run under size cap `B`. -/
theorem cek_step1_iter (A : Oracle) (s₀ s₁ s₂ : Val) (t₂ B : ℕ)
    (h1 : cekStep A s₀ = s₁) (h2 : (cekStep A)^[t₂] s₁ = s₂)
    (hb0 : s₀.size ≤ B) (hb2 : ∀ r < t₂, ((cekStep A)^[r] s₁).size ≤ B) :
    (cekStep A)^[1 + t₂] s₀ = s₂ ∧ ∀ r < 1 + t₂, ((cekStep A)^[r] s₀).size ≤ B := by
  refine cek_split_iter A s₀ s₁ s₂ 1 t₂ B (by simpa [Function.iterate_one] using h1) h2 ?_ hb2
  intro r hr
  have hr0 : r = 0 := by omega
  rw [hr0]; exact hb0

/-- Append a single `cekStep` transition after an iterate run under size cap `B`. -/
theorem cek_post1_iter (A : Oracle) (s₀ s₁ s₂ : Val) (t₁ B : ℕ)
    (h1 : (cekStep A)^[t₁] s₀ = s₁) (h2 : cekStep A s₁ = s₂)
    (hb1 : ∀ r < t₁, ((cekStep A)^[r] s₀).size ≤ B) (hb2 : s₁.size ≤ B) :
    (cekStep A)^[t₁ + 1] s₀ = s₂ ∧ ∀ r < t₁ + 1, ((cekStep A)^[r] s₀).size ≤ B := by
  refine cek_split_iter A s₀ s₁ s₂ t₁ 1 B h1 (by simpa [Function.iterate_one] using h2) hb1 ?_
  intro r hr
  have hr0 : r = 0 := by omega
  rw [hr0]; exact hb2

/-- Single-step CEK simulation helper for leaf `OExpr` constructors. -/
theorem cek_leaf_run (e : OExpr) (A : Oracle) (x res frames vals : Val) (steps : ℕ)
    (hpos : 1 ≤ steps) (hstep : cekStep A (.pair (.pair (cekFrameEval (encodeOExpr e) x) frames) vals) =
      .pair frames (.pair res vals)) :
    ∃ t : ℕ, t ≤ 4 * steps ∧
      (cekStep A)^[t] (.pair (.pair (cekFrameEval (encodeOExpr e) x) frames) vals) =
        .pair frames (.pair res vals) ∧
      ∀ r < t,
        ((cekStep A)^[r] (.pair (.pair (cekFrameEval (encodeOExpr e) x) frames) vals)).size ≤
          frames.size + vals.size + 40 * e.depth * ((encodeOExpr e).size + x.size + steps + 10) := by
  refine ⟨1, by omega, by simpa [Function.iterate_one] using hstep, fun r hr => ?_⟩
  have hr0 : r = 0 := by omega
  rw [hr0]; have hdp := e.depth_pos; have hmul : 40 * 1 * ((encodeOExpr e).size + x.size + steps + 10) ≤
      40 * e.depth * ((encodeOExpr e).size + x.size + steps + 10) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hdp)
  simp only [Function.iterate_zero_apply, Val.size, cekFrameEval_size]; omega

/-- Two-step CEK simulation helper for base cases of `OExpr.iter`. -/
theorem cek_iter_base_run (body : OExpr) (A : Oracle) (x res frames vals : Val)
    (hstep2 : cekStep A (.pair (.pair (cekFrameIter (encodeOExpr body)) frames) (.pair x vals)) =
      .pair frames (.pair res vals)) :
    ∃ t : ℕ, t ≤ 4 * 1 ∧
      (cekStep A)^[t] (.pair (.pair (cekFrameEval (encodeOExpr (.iter body)) x) frames) vals) =
        .pair frames (.pair res vals) ∧
      ∀ r < t,
        ((cekStep A)^[r] (.pair (.pair (cekFrameEval (encodeOExpr (.iter body)) x) frames) vals)).size ≤
          frames.size + vals.size +
            40 * (OExpr.iter body).depth * ((encodeOExpr (.iter body)).size + x.size + 1 + 10) := by
  have h2 : (cekStep A)^[2] (.pair (.pair (cekFrameEval (encodeOExpr (.iter body)) x) frames) vals) =
      .pair frames (.pair res vals) := by
    rw [Function.iterate_succ_apply, Function.iterate_one, cekStep_eval_iter, hstep2]
  have hdp : 1 ≤ (OExpr.iter body).depth := (OExpr.iter body).depth_pos
  have hmul : 40 * 1 * ((encodeOExpr (.iter body)).size + x.size + 1 + 10) ≤
      40 * (OExpr.iter body).depth * ((encodeOExpr (.iter body)).size + x.size + 1 + 10) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hdp)
  refine ⟨2, by omega, h2, fun r hr => ?_⟩
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [Function.iterate_zero_apply, Val.size, cekFrameEval_size]; omega
  · rw [Function.iterate_one, cekStep_eval_iter]
    have he : (encodeOExpr body).size < (encodeOExpr (.iter body)).size := by
      simp only [encodeOExpr, Val.size, natToVal_size]; omega
    simp only [cekFrameIter, Val.size, natToVal_size]; omega

private theorem cek_depth_inc {d₁ d₂ m₁ m₂ : ℕ} (hd : d₁ + 1 ≤ d₂) (hm : m₁ ≤ m₂) :
    40 * d₁ * m₁ + 40 * m₂ ≤ 40 * d₂ * m₂ := by
  have h1 := Nat.mul_le_mul_left (40 * d₁) hm; have h2 := Nat.mul_le_mul_right m₂ (Nat.mul_le_mul_left 40 hd)
  have h3 : 40 * (d₁ + 1) * m₂ = 40 * d₁ * m₂ + 40 * m₂ := by ring
  omega

private theorem cek_depth_base {d m : ℕ} (hd : 1 ≤ d) : 40 * m ≤ 40 * d * m := by
  have h := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 40 hd); rwa [Nat.mul_one] at h

/-- Exact step-and-size simulation theorem: whenever `execFuel fuel e A x = some (res, steps)`,
there exists a CEK step count `t ≤ 4 * steps` such that running `cekStep A` for `t` steps from
`((cekFrameEval (encodeOExpr e) x :: frames), vals)` lands on `(frames, res :: vals)`, and EVERY
intermediate CEK state has size at most
`frames.size + vals.size + 40 * e.depth * ((encodeOExpr e).size + x.size + steps + 10)`. -/
theorem execFuel_implies_cekRun :
    ∀ (fuel : ℕ) (e : OExpr) (A : Oracle) (x res : Val) (steps : ℕ) (frames vals : Val),
      execFuel fuel e A x = some (res, steps) →
      ∃ t : ℕ, t ≤ 4 * steps ∧
        (cekStep A)^[t] (.pair (.pair (cekFrameEval (encodeOExpr e) x) frames) vals) =
          .pair frames (.pair res vals) ∧
        ∀ r < t,
          ((cekStep A)^[r] (.pair (.pair (cekFrameEval (encodeOExpr e) x) frames) vals)).size ≤
            frames.size + vals.size +
              40 * e.depth * ((encodeOExpr e).size + x.size + steps + 10) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro e A x res steps frames vals heq
    cases fuel with
    | zero => simp [execFuel] at heq
    | succ f =>
      cases e with
      | id =>
        simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        exact cek_leaf_run .id A x x frames vals 1 le_rfl (cekStep_eval_id A x frames vals)
      | const c =>
        simp only [execFuel] at heq; split_ifs at heq with hc
        injection heq with hp; injection hp with hv hs; subst hv hs
        exact cek_leaf_run (.const c) A x c frames vals _ (by omega)
          (cekStep_eval_const A c x frames vals)
      | fst =>
        simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        exact cek_leaf_run .fst A x x.fstVal frames vals 1 le_rfl (cekStep_eval_fst A x frames vals)
      | snd =>
        simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        exact cek_leaf_run .snd A x x.sndVal frames vals 1 le_rfl (cekStep_eval_snd A x frames vals)
      | eqVal =>
        cases x with
        | nil | bit _ =>
          simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          exact cek_leaf_run .eqVal A _ _ frames vals 1 le_rfl (cekStep_eval_eqVal A _ frames vals)
        | pair a b =>
          simp only [execFuel] at heq; split_ifs at heq with hc
          injection heq with hp; injection hp with hv hs; subst hv hs
          exact cek_leaf_run .eqVal A (.pair a b) _ frames vals _ (by omega)
            (cekStep_eval_eqVal A (.pair a b) frames vals)
      | oracle =>
        simp only [execFuel] at heq; split_ifs at heq with hc
        injection heq with hp; injection hp with hv hs; subst hv hs
        exact cek_leaf_run .oracle A x _ frames vals _ (by omega)
          (cekStep_eval_oracle A x frames vals)
      | size =>
        simp only [execFuel] at heq; split_ifs at heq with hc
        injection heq with hp; injection hp with hv hs; subst hv hs
        exact cek_leaf_run .size A x _ frames vals _ (by omega)
          (cekStep_eval_size A x frames vals)
      | pair e₁ e₂ =>
        simp only [execFuel] at heq
        cases h1 : execFuel f e₁ A x with
        | none => rw [h1] at heq; cases heq
        | some p1 =>
          rcases p1 with ⟨v₁, s₁⟩; rw [h1] at heq; dsimp only at heq
          have hs1_pos := execFuel_steps_pos h1; have hv1_sz := execFuel_size_le h1
          cases h2 : execFuel (f - s₁) e₂ A x with
          | none => rw [h2] at heq; cases heq
          | some p2 =>
            rcases p2 with ⟨v₂, s₂⟩; rw [h2] at heq; dsimp only at heq
            have hv2_sz := execFuel_size_le h2
            split_ifs at heq with hc
            injection heq with hp; injection hp with hv hs; subst hv hs
            let fr1 := Val.pair (cekFrameEval (encodeOExpr e₂) x) (.pair cekFramePair frames)
            obtain ⟨t₁, ht1_le, ht1_eq, ht1_sz⟩ := ih f (Nat.lt_succ_self f) e₁ A x v₁ s₁ fr1 vals h1
            let fr2 := Val.pair cekFramePair frames
            obtain ⟨t₂, ht2_le, ht2_eq, ht2_sz⟩ :=
              ih (f - s₁) (by omega) e₂ A x v₂ s₂ fr2 (.pair v₁ vals) h2
            set S := s₁ + s₂ + (v₁.size + v₂.size + 1); set E := (encodeOExpr (.pair e₁ e₂)).size
            set M := E + x.size + S + 10; set B := frames.size + vals.size + 40 * (OExpr.pair e₁ e₂).depth * M
            have hd1 : e₁.depth + 1 ≤ (OExpr.pair e₁ e₂).depth :=
              Nat.add_le_add_right (le_max_left _ _) 1
            have hd2 : e₂.depth + 1 ≤ (OExpr.pair e₁ e₂).depth :=
              Nat.add_le_add_right (le_max_right _ _) 1
            have he1 : (encodeOExpr e₁).size < E := by simp only [E, encodeOExpr, Val.size, natToVal_size]; omega
            have he2 : (encodeOExpr e₂).size < E := by simp only [E, encodeOExpr, Val.size, natToVal_size]; omega
            have hBge : frames.size + vals.size + 40 * M ≤ B :=
              Nat.add_le_add_left (cek_depth_base (OExpr.pair e₁ e₂).depth_pos) _
            have hsz0 : (Val.pair (.pair (cekFrameEval (encodeOExpr (.pair e₁ e₂)) x) frames)
                vals).size ≤ B := by
              simp only [Val.size, cekFrameEval_size]; dsimp [M, E] at hBge ⊢; omega
            have hsz1 : ∀ r < t₁, ((cekStep A)^[r]
                (.pair (.pair (cekFrameEval (encodeOExpr e₁) x) fr1) vals)).size ≤ B := by
              intro r hr; have hb := ht1_sz r hr
              have hfr1 : fr1.size ≤ frames.size + E + x.size + 15 := by
                simp only [fr1, cekFrameEval_size, cekFramePair, Val.size, natToVal_size]; omega
              have hd := cek_depth_inc hd1
                (show (encodeOExpr e₁).size + x.size + s₁ + 10 ≤ M by dsimp [M, S]; omega)
              dsimp [B, M] at hd ⊢; omega
            have hsz2 : ∀ r < t₂, ((cekStep A)^[r] (.pair (.pair (cekFrameEval (encodeOExpr e₂) x)
                fr2) (.pair v₁ vals))).size ≤ B := by
              intro r hr; have hb := ht2_sz r hr; have hfr2 : fr2.size + (Val.pair v₁ vals).size ≤
                  frames.size + vals.size + x.size + s₁ + 12 := by
                simp only [fr2, Val.size, cekFramePair, natToVal_size]; omega
              have hd := cek_depth_inc hd2
                (show (encodeOExpr e₂).size + x.size + s₂ + 10 ≤ M by dsimp [M, S]; omega)
              dsimp [B, M] at hd ⊢; omega
            have hszEnd : (Val.pair fr2 (.pair v₂ (.pair v₁ vals))).size ≤ B := by
              have : (Val.pair fr2 (.pair v₂ (.pair v₁ vals))).size ≤
                  frames.size + vals.size + 2 * x.size + s₁ + s₂ + 15 := by
                simp only [fr2, cekFramePair, Val.size, natToVal_size]; omega
              dsimp [M, S] at hBge; omega
            have hc1 := cek_step1_iter A _ _ _ t₁ B (cekStep_eval_pair A e₁ e₂ x frames vals)
              ht1_eq hsz0 hsz1
            have hc2 := cek_split_iter A _ _ _ (1 + t₁) t₂ B hc1.1 ht2_eq hc1.2 hsz2
            have hc3 := cek_post1_iter A _ _ _ (1 + t₁ + t₂) B hc2.1
              (cekStep_kPair A frames v₂ v₁ vals) hc2.2 hszEnd
            have := v₁.size_pos; have := v₂.size_pos; exact ⟨1 + t₁ + t₂ + 1, by dsimp [S]; omega, hc3.1, hc3.2⟩
      | ite c t fa =>
        simp only [execFuel] at heq
        cases h1 : execFuel f c A x with
        | none => rw [h1] at heq; cases heq
        | some p1 =>
          rcases p1 with ⟨vc, sc⟩; rw [h1] at heq; dsimp only at heq
          have hsc_pos := execFuel_steps_pos h1; have hvc_sz := execFuel_size_le h1
          cases h2 : execFuel (f - sc) (if vc.toBool then t else fa) A x with
          | none => rw [h2] at heq; cases heq
          | some p2 =>
            rcases p2 with ⟨vb, sb⟩; rw [h2] at heq; dsimp only at heq
            injection heq with hp; injection hp with hv hs; subst hv hs
            let fr1 := Val.pair (cekFrameIte (encodeOExpr t) (encodeOExpr fa) x) frames
            obtain ⟨t₁, ht1_le, ht1_eq, ht1_sz⟩ := ih f (Nat.lt_succ_self f) c A x vc sc fr1 vals h1
            obtain ⟨t₂, ht2_le, ht2_eq, ht2_sz⟩ :=
              ih (f - sc) (by omega) _ A x vb sb frames vals h2
            set E := (encodeOExpr (.ite c t fa)).size; set S := sc + sb + 1
            set M := E + x.size + S + 10; set B := frames.size + vals.size + 40 * (OExpr.ite c t fa).depth * M
            have hdc : c.depth + 1 ≤ (OExpr.ite c t fa).depth :=
              Nat.add_le_add_right (le_max_left _ _) 1
            have hdb : (if vc.toBool then t else fa).depth ≤ (OExpr.ite c t fa).depth := by
              simp only [OExpr.depth]; split_ifs
              · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_succ _)
              · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_succ _)
            have hec : (encodeOExpr c).size < E := by simp only [E, encodeOExpr, Val.size, natToVal_size]; omega
            have heb : (encodeOExpr (if vc.toBool then t else fa)).size ≤ E := by
              split_ifs <;> (simp only [E, encodeOExpr, Val.size, natToVal_size]; omega)
            have hStepMid : cekStep A (.pair fr1 (.pair vc vals)) =
                .pair (.pair (cekFrameEval (encodeOExpr (if vc.toBool then t else fa)) x) frames)
                  vals := by dsimp only [fr1]; rw [cekStep_kIte]; cases vc.toBool <;> rfl
            have hBge : frames.size + vals.size + 40 * M ≤ B :=
              Nat.add_le_add_left (cek_depth_base (OExpr.ite c t fa).depth_pos) _
            have hsz0 : (Val.pair (.pair (cekFrameEval (encodeOExpr (.ite c t fa)) x) frames)
                vals).size ≤ B := by
              simp only [Val.size, cekFrameEval_size]; dsimp [M, E] at hBge ⊢; omega
            have hfr1 : fr1.size ≤ frames.size + E + x.size + 15 := by
              simp only [fr1, E, cekFrameIte, encodeOExpr, Val.size, natToVal_size]; omega
            have hsz1 : ∀ r < t₁, ((cekStep A)^[r]
                (.pair (.pair (cekFrameEval (encodeOExpr c) x) fr1) vals)).size ≤ B := by
              intro r hr; have hb := ht1_sz r hr; have hd := cek_depth_inc hdc
                (show (encodeOExpr c).size + x.size + sc + 10 ≤ M by dsimp [M, S]; omega)
              dsimp [B, M] at hd ⊢; omega
            have hszMid : (Val.pair fr1 (.pair vc vals)).size ≤ B := by
              simp only [Val.size]; dsimp [M, S] at hBge; omega
            have hsz2 : ∀ r < t₂, ((cekStep A)^[r] (.pair (.pair (cekFrameEval
                (encodeOExpr (if vc.toBool then t else fa)) x) frames) vals)).size ≤ B := by
              intro r hr; have hb := ht2_sz r hr; have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 40 hdb)
                (show (encodeOExpr (if vc.toBool then t else fa)).size + x.size + sb + 10 ≤ M by
                  dsimp [M, S]; omega)
              dsimp [B]; omega
            have hc1 := cek_step1_iter A _ _ _ t₁ B (cekStep_eval_ite A c t fa x frames vals)
              ht1_eq hsz0 hsz1
            have hc2 := cek_post1_iter A _ _ _ (1 + t₁) B hc1.1 hStepMid hc1.2 hszMid
            have hc3 := cek_split_iter A _ _ _ (1 + t₁ + 1) t₂ B hc2.1 ht2_eq hc2.2 hsz2
            exact ⟨1 + t₁ + 1 + t₂, by dsimp [S]; omega, hc3.1, hc3.2⟩
      | comp fa g =>
        simp only [execFuel] at heq
        cases h1 : execFuel f g A x with
        | none => rw [h1] at heq; cases heq
        | some p1 =>
          rcases p1 with ⟨vg, sg⟩; rw [h1] at heq; dsimp only at heq
          have hsg_pos := execFuel_steps_pos h1; have hvg_sz := execFuel_size_le h1
          cases h2 : execFuel (f - sg) fa A vg with
          | none => rw [h2] at heq; cases heq
          | some p2 =>
            rcases p2 with ⟨vf, sf⟩; rw [h2] at heq; dsimp only at heq
            injection heq with hp; injection hp with hv hs; subst hv hs
            let fr1 := Val.pair (cekFrameComp (encodeOExpr fa)) frames
            obtain ⟨t₁, ht1_le, ht1_eq, ht1_sz⟩ := ih f (Nat.lt_succ_self f) g A x vg sg fr1 vals h1
            obtain ⟨t₂, ht2_le, ht2_eq, ht2_sz⟩ :=
              ih (f - sg) (by omega) fa A vg vf sf frames vals h2
            set E := (encodeOExpr (.comp fa g)).size; set S := sg + sf + 1
            set M := E + x.size + S + 10; set B := frames.size + vals.size + 40 * (OExpr.comp fa g).depth * M
            have hdg : g.depth + 1 ≤ (OExpr.comp fa g).depth :=
              Nat.add_le_add_right (le_max_right _ _) 1
            have hdf : fa.depth ≤ (OExpr.comp fa g).depth :=
              le_trans (le_max_left _ _) (Nat.le_succ _)
            have heg : (encodeOExpr g).size < E := by simp only [E, encodeOExpr, Val.size, natToVal_size]; omega
            have hef : (encodeOExpr fa).size < E := by simp only [E, encodeOExpr, Val.size, natToVal_size]; omega
            have hBge : frames.size + vals.size + 40 * M ≤ B :=
              Nat.add_le_add_left (cek_depth_base (OExpr.comp fa g).depth_pos) _
            have hsz0 : (Val.pair (.pair (cekFrameEval (encodeOExpr (.comp fa g)) x) frames)
                vals).size ≤ B := by
              simp only [Val.size, cekFrameEval_size]; dsimp [M, E] at hBge ⊢; omega
            have hfr1 : fr1.size ≤ frames.size + E + 15 := by
              simp only [fr1, E, cekFrameComp, encodeOExpr, Val.size, natToVal_size]; omega
            have hsz1 : ∀ r < t₁, ((cekStep A)^[r]
                (.pair (.pair (cekFrameEval (encodeOExpr g) x) fr1) vals)).size ≤ B := by
              intro r hr; have hb := ht1_sz r hr; have hd := cek_depth_inc hdg
                (show (encodeOExpr g).size + x.size + sg + 10 ≤ M by dsimp [M, S]; omega)
              dsimp [B, M] at hd ⊢; omega
            have hszMid : (Val.pair fr1 (.pair vg vals)).size ≤ B := by
              simp only [Val.size]; dsimp [M, S] at hBge; omega
            have hsz2 : ∀ r < t₂, ((cekStep A)^[r]
                (.pair (.pair (cekFrameEval (encodeOExpr fa) vg) frames) vals)).size ≤ B := by
              intro r hr; have hb := ht2_sz r hr; have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 40 hdf)
                (show (encodeOExpr fa).size + vg.size + sf + 10 ≤ M by dsimp [M, S]; omega)
              dsimp [B]; omega
            have hc1 := cek_step1_iter A _ _ _ t₁ B (cekStep_eval_comp A fa g x frames vals)
              ht1_eq hsz0 hsz1
            have hc2 := cek_post1_iter A _ _ _ (1 + t₁) B hc1.1
              (cekStep_kComp A (encodeOExpr fa) frames vg vals) hc1.2 hszMid
            have hc3 := cek_split_iter A _ _ _ (1 + t₁ + 1) t₂ B hc2.1 ht2_eq hc2.2 hsz2
            exact ⟨1 + t₁ + 1 + t₂, by dsimp [S]; omega, hc3.1, hc3.2⟩
      | iter body =>
        cases x with
        | nil | bit _ =>
          simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          exact cek_iter_base_run body A _ .nil frames vals (cekStep_kIter_atom A _ frames _ vals rfl)
        | pair n init =>
          cases n with
          | nil | bit _ =>
            simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
            exact cek_iter_base_run body A (.pair _ init) init frames vals
              (cekStep_kIter_zero A _ frames _ init vals rfl)
          | pair a n' =>
            simp only [execFuel] at heq
            cases h1 : execFuel f body A init with
            | none => rw [h1] at heq; cases heq
            | some p1 =>
              rcases p1 with ⟨st', s₁⟩; rw [h1] at heq; dsimp only at heq
              have hs1_pos := execFuel_steps_pos h1; have hst'_sz := execFuel_size_le h1
              cases h2 : execFuel (f - s₁) (.iter body) A (.pair n' st') with
              | none => rw [h2] at heq; cases heq
              | some p2 =>
                rcases p2 with ⟨res', s₂⟩; rw [h2] at heq; dsimp only at heq
                injection heq with hp; injection hp with hv hs; subst hv hs
                let fr1 := Val.pair (cekFrameIterNext n' (encodeOExpr body)) frames
                obtain ⟨t₁, ht1_le, ht1_eq, ht1_sz⟩ :=
                  ih f (Nat.lt_succ_self f) body A init st' s₁ fr1 vals h1
                obtain ⟨t₂, ht2_le, ht2_eq, ht2_sz⟩ :=
                  ih (f - s₁) (by omega) (.iter body) A (.pair n' st') res' s₂ frames vals h2
                set E := (encodeOExpr (.iter body)).size; set X := (Val.pair (.pair a n') init).size
                set S := 1 + s₁ + s₂; set M := E + X + S + 10
                set B := frames.size + vals.size + 40 * (OExpr.iter body).depth * M
                have heb : (encodeOExpr body).size < E := by
                  simp only [E, encodeOExpr, Val.size, natToVal_size]; omega
                have hStep0 := cekStep_eval_iter A body (.pair (.pair a n') init) frames vals
                have hStep1 := cekStep_kIter_succ A (encodeOExpr body) frames a n' init vals
                have hStepMid := cekStep_kIterNext A n' (encodeOExpr body) frames st' vals
                have hStepNext0 := cekStep_eval_iter A body (.pair n' st') frames vals
                have ht2_pos : 1 ≤ t₂ := by
                  by_contra h0
                  have ht20 : t₂ = 0 := by omega
                  subst ht20; simp only [Function.iterate_zero_apply] at ht2_eq
                  have hsz_eq := congrArg (fun v => v.fstVal.size) ht2_eq
                  simp only [Val.fstVal, Val.size] at hsz_eq; omega
                have ht2_from_iter : (cekStep A)^[t₂ - 1] (.pair (.pair (cekFrameIter (encodeOExpr body)) frames)
                      (.pair (.pair n' st') vals)) = .pair frames (.pair res' vals) := by
                  have hsplit : t₂ = (t₂ - 1) + 1 := by omega
                  rw [hsplit, Function.iterate_add_apply, Function.iterate_one, hStepNext0] at ht2_eq; exact ht2_eq
                have hBge : frames.size + vals.size + 40 * M ≤ B :=
                  Nat.add_le_add_left (cek_depth_base (OExpr.iter body).depth_pos) _
                have hsz0 : (Val.pair (.pair (cekFrameEval (encodeOExpr (.iter body))
                    (.pair (.pair a n') init)) frames) vals).size ≤ B := by
                  have : (Val.pair (.pair (cekFrameEval (encodeOExpr (.iter body))
                      (.pair (.pair a n') init)) frames) vals).size = E + X + frames.size + vals.size + 5 := by
                    simp only [E, X, Val.size, cekFrameEval_size]; omega
                  dsimp [M] at hBge; omega
                have hsz0' : (Val.pair (.pair (cekFrameIter (encodeOExpr body)) frames)
                    (.pair (.pair (.pair a n') init) vals)).size ≤ B := by
                  have : (Val.pair (.pair (cekFrameIter (encodeOExpr body)) frames)
                      (.pair (.pair (.pair a n') init) vals)).size =
                      (encodeOExpr body).size + X + frames.size + vals.size + 13 := by
                    simp only [X, cekFrameIter, Val.size, natToVal_size]; omega
                  dsimp [M] at hBge; omega
                have hfr1 : fr1.size ≤ frames.size + n'.size + (encodeOExpr body).size + 20 := by
                  simp only [fr1, cekFrameIterNext, Val.size, natToVal_size]; omega
                have hinit_lt : init.size < X := by simp only [X, Val.size]; omega
                have hn'_lt : n'.size < X := by simp only [X, Val.size]; omega
                have hsz1 : ∀ r < t₁, ((cekStep A)^[r]
                    (.pair (.pair (cekFrameEval (encodeOExpr body) init) fr1) vals)).size ≤ B := by
                  intro r hr; have hb := ht1_sz r hr
                  have hd := cek_depth_inc (le_rfl : body.depth + 1 ≤ (OExpr.iter body).depth)
                    (show (encodeOExpr body).size + init.size + s₁ + 10 ≤ M by dsimp [M, S]; omega)
                  have hB' : frames.size + vals.size + 40 * (OExpr.iter body).depth * M = B := rfl
                  rw [← hB']; dsimp [OExpr.depth, M] at hd ⊢; omega
                have hszMid : (Val.pair fr1 (.pair st' vals)).size ≤ B := by
                  simp only [Val.size]; dsimp [M, S] at hBge; omega
                have hsz2 : ∀ r < t₂ - 1, ((cekStep A)^[r]
                    (.pair (.pair (cekFrameIter (encodeOExpr body)) frames)
                      (.pair (.pair n' st') vals))).size ≤ B := by
                  intro r hr; have hb := ht2_sz (r + 1) (by omega)
                  rw [Function.iterate_add_apply, Function.iterate_one, hStepNext0] at hb
                  have hst_bound : (Val.pair n' st').size + s₂ ≤ X + S := by
                    have := a.size_pos; simp only [X, S, Val.size]; omega
                  have hm := Nat.mul_le_mul_left (40 * (OExpr.iter body).depth)
                    (show E + (Val.pair n' st').size + s₂ + 10 ≤ M by dsimp [M]; omega)
                  dsimp [B]; omega
                have hc1 := cek_step1_iter A _ _ _ 1 B hStep0
                  (by simpa [Function.iterate_one] using hStep1) hsz0
                  (fun r hr => by
                    have hr0 : r = 0 := by omega
                    rw [hr0]; exact hsz0')
                have hc2 := cek_split_iter A _ _ _ (1 + 1) t₁ B hc1.1 ht1_eq hc1.2 hsz1
                have hc3 := cek_post1_iter A _ _ _ (1 + 1 + t₁) B hc2.1 hStepMid hc2.2 hszMid
                have hc4 := cek_split_iter A _ _ _ (1 + 1 + t₁ + 1) (t₂ - 1) B hc3.1 ht2_from_iter hc3.2 hsz2
                exact ⟨1 + 1 + t₁ + 1 + (t₂ - 1), by dsimp [S]; omega, hc4.1, hc4.2⟩

/-- Exact simulation corollary for `univEvalVal A`: whenever `execFuel fuel e A x = some (res, steps)`,
running `univEvalVal A` with unary fuel `T ≥ 4 * steps` and unary cap
`cap ≥ 2 + 40 * e.depth * ((encodeOExpr e).size + x.size + steps + 10)` returns `res` identically. -/
theorem univEvalVal_simulates {e : OExpr} {A : Oracle} {x res : Val} {fuel steps T cap : ℕ}
    (h : execFuel fuel e A x = some (res, steps))
    (hT : 4 * steps ≤ T)
    (hcap : 2 + 40 * e.depth * ((encodeOExpr e).size + x.size + steps + 10) ≤ cap) :
    univEvalVal A (.pair (encodeOExpr e) (.pair x (.pair (natToVal T) (natToVal cap)))) = res := by
  obtain ⟨t, ht_le, ht_eq, ht_sz⟩ := execFuel_implies_cekRun fuel e A x res steps .nil .nil h
  let st₀ : Val := .pair (.pair (cekFrameEval (encodeOExpr e) x) .nil) .nil
  have hFinal : (cekStep A)^[T] st₀ = .pair .nil (.pair res .nil) := by
    have hsplit : T = (T - t) + t := by omega
    rw [hsplit, Function.iterate_add_apply, ht_eq, cekStep_halted]
  have hAllCap : ∀ r < T, ((cekStep A)^[r] st₀).size ≤ cap := by
    intro r hr
    by_cases hlt : r < t
    · have h1 := ht_sz r hlt; simp only [Val.size] at h1; dsimp only [st₀]; omega
    · have hsplit : r = (r - t) + t := by omega
      rw [hsplit, Function.iterate_add_apply, ht_eq, cekStep_halted]; have hres_sz := execFuel_size_le h
      have hdp := e.depth_pos; have hmul : 40 * 1 * ((encodeOExpr e).size + x.size + steps + 10) ≤
          40 * e.depth * ((encodeOExpr e).size + x.size + steps + 10) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hdp)
      simp only [Val.size]; omega
  unfold univEvalVal; simp only [Val.fstVal, Val.sndVal, valToNat_natToVal]
  change ((cekStepCapped A)^[T] (.pair (natToVal cap) st₀)).sndVal.sndVal.fstVal = res
  rw [cekStepCapped_eq_cekStep hAllCap, hFinal]; rfl

/-! ## Section 4: Relativized Polynomial Hierarchy (`P^A`, `Σ_j^{P,A}`, `Π_j^{P,A}`, `Δ_j^{P,A}`, `PH^A`) -/

/-- Relativized deterministic polynomial time `P^A`: `L` is decided by a `PolyOProg A`. -/
def InPA (A : Oracle) (L : Lang) : Prop :=
  PolyOProg A (fun x => .bit (L x))

/-- Relativized polynomial-time many-one reducibility `L₁ ≤_m^{p,A} L₂`. -/
def PolyReduces (A : Oracle) (L₁ L₂ : Lang) : Prop :=
  ∃ f : Val → Val, PolyOProg A f ∧ ∀ x : Val, L₁ x = L₂ (f x)

/-- Oracle-free polynomial-time many-one reducibility `L₁ ≤_m^p L₂`. -/
def PolyPureReduces (L₁ L₂ : Lang) : Prop :=
  ∃ f : Val → Val, PolyPureFn f ∧ ∀ x : Val, L₁ x = L₂ (f x)

/-- Every oracle-free `≤_m^p` reduction is a `≤_m^{p,A}` reduction for every oracle `A`. -/
theorem PolyPureReduces.toPolyReduces {L₁ L₂ : Lang} (h : PolyPureReduces L₁ L₂) (A : Oracle) :
    PolyReduces A L₁ L₂ := by
  rcases h with ⟨f, hf, heq⟩
  exact ⟨f, hf.toPolyOProg A, heq⟩

/-- Extensionality for `InPA`. -/
theorem inPA_of_eq {A : Oracle} {L₁ L₂ : Lang} (h : InPA A L₁) (heq : ∀ x, L₁ x = L₂ x) :
    InPA A L₂ :=
  h.of_eq fun x => congrArg Val.bit (heq x)

/-- Constant languages belong to `InPA A`. -/
theorem inPA_const (A : Oracle) (b : Bool) : InPA A (fun _ => b) :=
  (polyPureFn_const (.bit b)).toPolyOProg A

/-- `InPA A` is closed under complement. -/
theorem inPA_not {A : Oracle} {L : Lang} (h : InPA A L) : InPA A (compLang L) :=
  h.notBit

/-- `InPA A` is closed under conjunction. -/
theorem inPA_and {A : Oracle} {L₁ L₂ : Lang} (h₁ : InPA A L₁) (h₂ : InPA A L₂) :
    InPA A (fun x => L₁ x && L₂ x) :=
  h₁.andBit h₂

/-- `InPA A` is closed under disjunction. -/
theorem inPA_or {A : Oracle} {L₁ L₂ : Lang} (h₁ : InPA A L₁) (h₂ : InPA A L₂) :
    InPA A (fun x => L₁ x || L₂ x) :=
  h₁.orBit h₂

/-- `InPA A` is closed under precomposition by any `PolyOProg A`. -/
theorem inPA_comp {A : Oracle} {L : Lang} {f : Val → Val}
    (hL : InPA A L) (hf : PolyOProg A f) : InPA A (fun x => L (f x)) :=
  hL.comp hf

/-- Relativized `Σ_j^{P,A}` hierarchy defined recursively over `InPA A` with explicit polynomial
witness-size bounds. -/
def InSigmaP (A : Oracle) : ℕ → Lang → Prop
  | 0, L => InPA A L
  | j + 1, L =>
    ∃ (R : Lang) (c d : ℕ), InSigmaP A j (compLang R) ∧
      ∀ x : Val, L x = true ↔ ∃ w : Val, w.size ≤ c * (x.size + 1) ^ d ∧ R (.pair x w) = true

/-- Relativized `Π_j^{P,A}` hierarchy, dual to `Σ_j^{P,A}` via `compLang`. -/
def InPiP (A : Oracle) (j : ℕ) (L : Lang) : Prop :=
  InSigmaP A j (compLang L)

/-- Relativized `NP^A := Σ_1^{P,A}`. -/
abbrev InNPA (A : Oracle) (L : Lang) : Prop := InSigmaP A 1 L

/-- Relativized `co-NP^A := Π_1^{P,A}`. -/
abbrev InCoNPA (A : Oracle) (L : Lang) : Prop := InPiP A 1 L

/-- Relativized Polynomial Hierarchy `PH^A := ⋃_j Σ_j^{P,A}`. -/
def InPH (A : Oracle) (L : Lang) : Prop :=
  ∃ j : ℕ, InSigmaP A j L

/-- Double-complement identity for `compLang`. -/
@[simp] theorem compLang_compLang (L : Lang) : compLang (compLang L) = L := by funext x; simp [compLang]

/-- Complement duality `InPiP A j L ↔ InSigmaP A j (compLang L)`. -/
theorem inPiP_iff_compl_inSigmaP (A : Oracle) (j : ℕ) (L : Lang) :
    InPiP A j L ↔ InSigmaP A j (compLang L) := Iff.rfl

/-- Complement duality `InSigmaP A j L ↔ InPiP A j (compLang L)`. -/
theorem inSigmaP_iff_compl_inPiP (A : Oracle) (j : ℕ) (L : Lang) :
    InSigmaP A j L ↔ InPiP A j (compLang L) := by
  simp [InPiP]

/-- Extensionality for `InSigmaP`. -/
theorem inSigmaP_of_eq {A : Oracle} {j : ℕ} {L₁ L₂ : Lang}
    (h : InSigmaP A j L₁) (heq : ∀ x, L₁ x = L₂ x) : InSigmaP A j L₂ := by
  have hfun : L₁ = L₂ := funext heq
  rwa [← hfun]

/-- Extensionality for `InPiP`. -/
theorem inPiP_of_eq {A : Oracle} {j : ℕ} {L₁ L₂ : Lang}
    (h : InPiP A j L₁) (heq : ∀ x, L₁ x = L₂ x) : InPiP A j L₂ :=
  inSigmaP_of_eq h fun x => congrArg (!·) (heq x)

/-- Universal quantifier characterization of `Π_{j+1}^{P,A}`. -/
theorem inPiP_succ_iff (A : Oracle) (j : ℕ) (L : Lang) :
    InPiP A (j + 1) L ↔
      ∃ (S : Lang) (c d : ℕ), InSigmaP A j S ∧
        ∀ x : Val, L x = true ↔ ∀ w : Val, w.size ≤ c * (x.size + 1) ^ d → S (.pair x w) = true := by
  change InSigmaP A (j + 1) (compLang L) ↔ _; rw [InSigmaP]
  constructor
  · rintro ⟨R, c, d, hR, hspec⟩
    refine ⟨compLang R, c, d, hR, fun x => ?_⟩
    have hx := hspec x; simp only [compLang, Bool.not_eq_true'] at hx ⊢
    constructor
    · intro hLt w hw; by_contra hne
      have hRt : R (.pair x w) = true := by cases h : R (.pair x w) <;> simp_all
      have := hx.mpr ⟨w, hw, hRt⟩; rw [hLt] at this; exact Bool.noConfusion this
    · intro hall; by_contra hne
      have hLf : L x = false := by cases h : L x <;> simp_all
      obtain ⟨w, hw, hRt⟩ := hx.mp hLf; have := hall w hw; rw [hRt] at this; exact Bool.noConfusion this
  · rintro ⟨S, c, d, hS, hspec⟩
    refine ⟨compLang S, c, d, by simpa using hS, fun x => ?_⟩
    have hx := hspec x; simp only [compLang, Bool.not_eq_true'] at hx ⊢
    constructor
    · intro hLf; by_contra hne; push Not at hne
      have hall : ∀ w, w.size ≤ c * (x.size + 1) ^ d → S (.pair x w) = true := fun w hw => by
        have := hne w hw; cases h : S (.pair x w) <;> simp_all
      have := hx.mpr hall; rw [hLf] at this; exact Bool.noConfusion this
    · rintro ⟨w, hw, hSf⟩; by_contra hne
      have hLt : L x = true := by cases h : L x <;> simp_all
      have := hx.mp hLt w hw; rw [hSf] at this; exact Bool.noConfusion this

/-- Constant languages belong to `InSigmaP A j` for every `j`. -/
theorem inSigmaP_const (A : Oracle) (j : ℕ) (b : Bool) : InSigmaP A j (fun _ => b) := by
  induction j generalizing b with
  | zero => exact inPA_const A b
  | succ j ih =>
    refine ⟨fun _ => b, 1, 0, ?_, fun x => ?_⟩
    · exact inSigmaP_of_eq (ih (!b)) fun _ => rfl
    · cases b
      · simp
      · exact ⟨fun _ => ⟨.nil, by simp [Val.size], rfl⟩, fun _ => rfl⟩

/-- Simultaneous closure of `InSigmaP A j` under `PolyOProg A` precomposition, conjunction, and
disjunction for all levels `j : ℕ`. -/
theorem inSigmaP_closures (A : Oracle) :
    ∀ j : ℕ,
      (∀ {L : Lang} {f : Val → Val}, InSigmaP A j L → PolyOProg A f → InSigmaP A j (fun x => L (f x))) ∧
      (∀ {L₁ L₂ : Lang}, InSigmaP A j L₁ → InSigmaP A j L₂ → InSigmaP A j (fun x => L₁ x && L₂ x)) ∧
      (∀ {L₁ L₂ : Lang}, InSigmaP A j L₁ → InSigmaP A j L₂ → InSigmaP A j (fun x => L₁ x || L₂ x)) := by
  intro j
  induction j with
  | zero => exact ⟨fun hL hf => inPA_comp hL hf, fun h₁ h₂ => inPA_and h₁ h₂, fun h₁ h₂ => inPA_or h₁ h₂⟩
  | succ j ih =>
    have hPiComp : ∀ {R : Lang} {f : Val → Val},
        InSigmaP A j (compLang R) → PolyOProg A f → InSigmaP A j (compLang (fun x => R (f x))) :=
      fun hR hf => inSigmaP_of_eq (ih.1 hR hf) fun _ => rfl
    have hPiAnd : ∀ {R₁ R₂ : Lang},
        InSigmaP A j (compLang R₁) → InSigmaP A j (compLang R₂) →
        InSigmaP A j (compLang (fun x => R₁ x && R₂ x)) := fun h₁ h₂ =>
      inSigmaP_of_eq (ih.2.2 h₁ h₂) fun x => by simp [compLang, Bool.not_and]
    have hPiOr : ∀ {R₁ R₂ : Lang},
        InSigmaP A j (compLang R₁) → InSigmaP A j (compLang R₂) →
        InSigmaP A j (compLang (fun x => R₁ x || R₂ x)) := fun h₁ h₂ =>
      inSigmaP_of_eq (ih.2.1 h₁ h₂) fun x => by simp [compLang, Bool.not_or]
    have hPA_in_Pi : ∀ {P : Lang}, InPA A P → InSigmaP A j (compLang P) := by
      intro P hP; have hP' : InPA A (compLang P) := inPA_not hP; clear hPiComp hPiAnd hPiOr ih
      induction j generalizing P with
      | zero => exact hP'
      | succ k ihk =>
        refine ⟨fun z => compLang P z.fstVal, 1, 0, ?_, fun x => ?_⟩
        · have h1 : InPA A (fun z => compLang P z.fstVal) :=
            inPA_comp hP' (polyPureFn_fst.toPolyOProg A)
          exact ihk h1 (inPA_not h1)
        · constructor
          · intro h; exact ⟨.nil, by simp [Val.size], by simpa [Val.fstVal] using h⟩
          · rintro ⟨_, _, h⟩; simpa [Val.fstVal] using h
    refine ⟨?_, ?_, ?_⟩
    · intro L f hL hf; rcases hL with ⟨R, c, d, hR, hspec⟩
      obtain ⟨cf, df, hfsz⟩ := hf.size_bound
      let R' : Lang := fun z =>
        decide (z.sndVal.size ≤ c * ((f z.fstVal).size + 1) ^ d) && R (.pair (f z.fstVal) z.sndVal)
      have hchk : InPA A (fun z => decide (z.sndVal.size ≤ c * ((f z.fstVal).size + 1) ^ d)) :=
        (((polyPureFn_sizeLePoly c d).toPolyOProg A).comp
          ((polyPureFn_snd.toPolyOProg A).pair (hf.comp (polyPureFn_fst.toPolyOProg A)))).of_eq
          fun _ => rfl
      have hR' : InSigmaP A j (compLang R') :=
        hPiAnd (hPA_in_Pi hchk) (hPiComp hR ((hf.comp (polyPureFn_fst.toPolyOProg A)).pair
          (polyPureFn_snd.toPolyOProg A)))
      refine ⟨R', c * (cf + 1) ^ d, df * d, hR', fun x => ?_⟩
      rw [hspec (f x)]
      constructor
      · rintro ⟨w, hw, hRw⟩
        have hN : 1 ≤ x.size + 1 := by omega
        have hfb : ((f x).size + 1) ^ d ≤ (cf + 1) ^ d * (x.size + 1) ^ (df * d) :=
          le_trans (Nat.pow_le_pow_left (by have := hfsz x; omega) d) (poly_comp_pow_le hN)
        have hwb : w.size ≤ c * (cf + 1) ^ d * (x.size + 1) ^ (df * d) := by
          have := Nat.mul_le_mul_left c hfb; rw [← Nat.mul_assoc] at this; exact le_trans hw this
        exact ⟨w, hwb, by simp [R', Val.fstVal, Val.sndVal, hw, hRw]⟩
      · rintro ⟨w, _, hR'w⟩; simp only [R', Val.fstVal, Val.sndVal, Bool.and_eq_true] at hR'w
        exact ⟨w, of_decide_eq_true hR'w.1, hR'w.2⟩
    · intro L₁ L₂ h₁ h₂; rcases h₁ with ⟨R₁, c₁, d₁, hR₁, hs₁⟩; rcases h₂ with ⟨R₂, c₂, d₂, hR₂, hs₂⟩
      let R' : Lang := fun z =>
        (decide (z.sndVal.fstVal.size ≤ c₁ * (z.fstVal.size + 1) ^ d₁) &&
          R₁ (.pair z.fstVal z.sndVal.fstVal)) &&
        (decide (z.sndVal.sndVal.size ≤ c₂ * (z.fstVal.size + 1) ^ d₂) &&
          R₂ (.pair z.fstVal z.sndVal.sndVal))
      have hfst := polyPureFn_fst.toPolyOProg A; have hsnd := polyPureFn_snd.toPolyOProg A
      have hc1 : InPA A (fun z => decide (z.sndVal.fstVal.size ≤ c₁ * (z.fstVal.size + 1) ^ d₁)) :=
        (((polyPureFn_sizeLePoly c₁ d₁).toPolyOProg A).comp ((hfst.comp hsnd).pair hfst)).of_eq
          fun _ => rfl
      have hc2 : InPA A (fun z => decide (z.sndVal.sndVal.size ≤ c₂ * (z.fstVal.size + 1) ^ d₂)) :=
        (((polyPureFn_sizeLePoly c₂ d₂).toPolyOProg A).comp ((hsnd.comp hsnd).pair hfst)).of_eq
          fun _ => rfl
      have hR' : InSigmaP A j (compLang R') :=
        hPiAnd (hPiAnd (hPA_in_Pi hc1) (hPiComp hR₁ (hfst.pair (hfst.comp hsnd))))
          (hPiAnd (hPA_in_Pi hc2) (hPiComp hR₂ (hfst.pair (hsnd.comp hsnd))))
      refine ⟨R', c₁ + c₂ + 1, max d₁ d₂, hR', fun x => ?_⟩
      simp only [Bool.and_eq_true, hs₁ x, hs₂ x]
      constructor
      · rintro ⟨⟨w₁, hw₁, hr₁⟩, ⟨w₂, hw₂, hr₂⟩⟩
        have hN : 1 ≤ x.size + 1 := by omega
        have h1 := Nat.mul_le_mul_left c₁ (pow_le_pow_of_le hN (le_max_left d₁ d₂))
        have h2 := Nat.mul_le_mul_left c₂ (pow_le_pow_of_le hN (le_max_right d₁ d₂))
        have h1p : 1 ≤ (x.size + 1) ^ max d₁ d₂ := Nat.one_le_pow _ _ hN
        have hexp : (c₁ + c₂ + 1) * (x.size + 1) ^ max d₁ d₂ =
            c₁ * (x.size + 1) ^ max d₁ d₂ + c₂ * (x.size + 1) ^ max d₁ d₂ +
              (x.size + 1) ^ max d₁ d₂ := by ring
        exact ⟨.pair w₁ w₂, by simp only [Val.size]; omega,
          by simp [R', Val.fstVal, Val.sndVal, hw₁, hw₂, hr₁, hr₂]⟩
      · rintro ⟨w, _, h⟩; simp only [R', Val.fstVal, Val.sndVal, Bool.and_eq_true] at h
        exact ⟨⟨w.fstVal, of_decide_eq_true h.1.1, h.1.2⟩, ⟨w.sndVal, of_decide_eq_true h.2.1, h.2.2⟩⟩
    · intro L₁ L₂ h₁ h₂; rcases h₁ with ⟨R₁, c₁, d₁, hR₁, hs₁⟩; rcases h₂ with ⟨R₂, c₂, d₂, hR₂, hs₂⟩
      let R' : Lang := fun z =>
        (z.sndVal.fstVal.toBool &&
          (decide (z.sndVal.sndVal.size ≤ c₁ * (z.fstVal.size + 1) ^ d₁) &&
            R₁ (.pair z.fstVal z.sndVal.sndVal))) ||
        (!z.sndVal.fstVal.toBool &&
          (decide (z.sndVal.sndVal.size ≤ c₂ * (z.fstVal.size + 1) ^ d₂) &&
            R₂ (.pair z.fstVal z.sndVal.sndVal)))
      have hfst := polyPureFn_fst.toPolyOProg A; have hsnd := polyPureFn_snd.toPolyOProg A
      have htag : InPA A (fun z => z.sndVal.fstVal.toBool) :=
        ((hfst.comp hsnd).ite ((polyPureFn_const (.bit true)).toPolyOProg A)
          ((polyPureFn_const (.bit false)).toPolyOProg A)).of_eq fun z => by
            cases h : z.sndVal.fstVal.toBool <;> simp [h]
      have hc1 : InPA A (fun z => decide (z.sndVal.sndVal.size ≤ c₁ * (z.fstVal.size + 1) ^ d₁)) :=
        (((polyPureFn_sizeLePoly c₁ d₁).toPolyOProg A).comp ((hsnd.comp hsnd).pair hfst)).of_eq
          fun _ => rfl
      have hc2 : InPA A (fun z => decide (z.sndVal.sndVal.size ≤ c₂ * (z.fstVal.size + 1) ^ d₂)) :=
        (((polyPureFn_sizeLePoly c₂ d₂).toPolyOProg A).comp ((hsnd.comp hsnd).pair hfst)).of_eq
          fun _ => rfl
      have hR' : InSigmaP A j (compLang R') :=
        hPiOr (hPiAnd (hPA_in_Pi htag) (hPiAnd (hPA_in_Pi hc1) (hPiComp hR₁ (hfst.pair (hsnd.comp hsnd)))))
          (hPiAnd (hPA_in_Pi (inPA_not htag))
            (hPiAnd (hPA_in_Pi hc2) (hPiComp hR₂ (hfst.pair (hsnd.comp hsnd)))))
      refine ⟨R', c₁ + c₂ + 2, max d₁ d₂, hR', fun x => ?_⟩
      simp only [Bool.or_eq_true, hs₁ x, hs₂ x]
      constructor
      · rintro (⟨w₁, hw₁, hr₁⟩ | ⟨w₂, hw₂, hr₂⟩)
        · have hN : 1 ≤ x.size + 1 := by omega
          have h1 := Nat.mul_le_mul_left c₁ (pow_le_pow_of_le hN (le_max_left d₁ d₂))
          have h1p : 1 ≤ (x.size + 1) ^ max d₁ d₂ := Nat.one_le_pow _ _ hN
          have hexp : (c₁ + c₂ + 2) * (x.size + 1) ^ max d₁ d₂ =
              c₁ * (x.size + 1) ^ max d₁ d₂ + c₂ * (x.size + 1) ^ max d₁ d₂ +
                2 * (x.size + 1) ^ max d₁ d₂ := by ring
          exact ⟨.pair (.bit true) w₁, by simp only [Val.size]; omega,
            by simp [R', Val.fstVal, Val.sndVal, Val.toBool, hw₁, hr₁]⟩
        · have hN : 1 ≤ x.size + 1 := by omega
          have h2 := Nat.mul_le_mul_left c₂ (pow_le_pow_of_le hN (le_max_right d₁ d₂))
          have h1p : 1 ≤ (x.size + 1) ^ max d₁ d₂ := Nat.one_le_pow _ _ hN
          have hexp : (c₁ + c₂ + 2) * (x.size + 1) ^ max d₁ d₂ =
              c₁ * (x.size + 1) ^ max d₁ d₂ + c₂ * (x.size + 1) ^ max d₁ d₂ +
                2 * (x.size + 1) ^ max d₁ d₂ := by ring
          exact ⟨.pair (.bit false) w₂, by simp only [Val.size]; omega,
            by simp [R', Val.fstVal, Val.sndVal, Val.toBool, hw₂, hr₂]⟩
      · rintro ⟨w, _, h⟩; simp only [R', Val.fstVal, Val.sndVal, Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨_, hw₁, hr₁⟩ | ⟨_, hw₂, hr₂⟩
        · exact Or.inl ⟨w.sndVal, of_decide_eq_true hw₁, hr₁⟩
        · exact Or.inr ⟨w.sndVal, of_decide_eq_true hw₂, hr₂⟩

/-- `InSigmaP A j` is closed under `PolyOProg A` precomposition. -/
theorem inSigmaP_comp {A : Oracle} {j : ℕ} {L : Lang} {f : Val → Val}
    (hL : InSigmaP A j L) (hf : PolyOProg A f) : InSigmaP A j (fun x => L (f x)) :=
  (inSigmaP_closures A j).1 hL hf

/-- `InPiP A j` is closed under `PolyOProg A` precomposition. -/
theorem inPiP_comp {A : Oracle} {j : ℕ} {L : Lang} {f : Val → Val}
    (hL : InPiP A j L) (hf : PolyOProg A f) : InPiP A j (fun x => L (f x)) :=
  inSigmaP_of_eq ((inSigmaP_closures A j).1 hL hf) fun _ => rfl

/-- `InSigmaP A j` is closed under conjunction. -/
theorem inSigmaP_and {A : Oracle} {j : ℕ} {L₁ L₂ : Lang}
    (h₁ : InSigmaP A j L₁) (h₂ : InSigmaP A j L₂) : InSigmaP A j (fun x => L₁ x && L₂ x) :=
  (inSigmaP_closures A j).2.1 h₁ h₂

/-- `InSigmaP A j` is closed under disjunction. -/
theorem inSigmaP_or {A : Oracle} {j : ℕ} {L₁ L₂ : Lang}
    (h₁ : InSigmaP A j L₁) (h₂ : InSigmaP A j L₂) : InSigmaP A j (fun x => L₁ x || L₂ x) :=
  (inSigmaP_closures A j).2.2 h₁ h₂

/-- `InPiP A j` is closed under conjunction. -/
theorem inPiP_and {A : Oracle} {j : ℕ} {L₁ L₂ : Lang}
    (h₁ : InPiP A j L₁) (h₂ : InPiP A j L₂) : InPiP A j (fun x => L₁ x && L₂ x) :=
  inSigmaP_of_eq (inSigmaP_or h₁ h₂) fun x => by simp [compLang, Bool.not_and]

/-- `InPiP A j` is closed under disjunction. -/
theorem inPiP_or {A : Oracle} {j : ℕ} {L₁ L₂ : Lang}
    (h₁ : InPiP A j L₁) (h₂ : InPiP A j L₂) : InPiP A j (fun x => L₁ x || L₂ x) :=
  inSigmaP_of_eq (inSigmaP_and h₁ h₂) fun x => by simp [compLang, Bool.not_or]

/-- Monotonicity `Π_j^{P,A} ⊆ Σ_{j+1}^{P,A}`. -/
theorem inPiP_subset_inSigmaP_succ {A : Oracle} {j : ℕ} {L : Lang} (h : InPiP A j L) :
    InSigmaP A (j + 1) L := by
  refine ⟨fun z => L z.fstVal, 1, 0,
    inSigmaP_of_eq (inSigmaP_comp h (polyPureFn_fst.toPolyOProg A)) fun _ => rfl, fun x => ?_⟩
  constructor
  · intro hL; exact ⟨.nil, by simp [Val.size], by simpa [Val.fstVal] using hL⟩
  · rintro ⟨_, _, hL⟩; simpa [Val.fstVal] using hL

/-- Monotonicity `Σ_j^{P,A} ⊆ Π_{j+1}^{P,A}`. -/
theorem inSigmaP_subset_inPiP_succ {A : Oracle} {j : ℕ} {L : Lang} (h : InSigmaP A j L) :
    InPiP A (j + 1) L :=
  inPiP_subset_inSigmaP_succ (by simpa [InPiP] using h)

/-- Monotonicity `Σ_j^{P,A} ⊆ Σ_{j+1}^{P,A}` for all `j : ℕ`. -/
theorem inSigmaP_subset_succ {A : Oracle} {j : ℕ} {L : Lang} (h : InSigmaP A j L) :
    InSigmaP A (j + 1) L := by
  induction j generalizing L with
  | zero => exact inPiP_subset_inSigmaP_succ (inPA_not h)
  | succ j ih =>
    rcases h with ⟨R, c, d, hR, hspec⟩
    exact ⟨R, c, d, ih hR, hspec⟩

/-- Monotonicity `Σ_j^{P,A} ⊆ Σ_m^{P,A}` whenever `j ≤ m`. -/
theorem inSigmaP_mono {A : Oracle} {j m : ℕ} (hle : j ≤ m) {L : Lang}
    (h : InSigmaP A j L) : InSigmaP A m L := by
  induction hle with
  | refl => exact h
  | step _ ih => exact inSigmaP_subset_succ ih

/-- `InPA A` embeds into `Σ_j^{P,A}` and `Π_j^{P,A}` for every `j`. -/
theorem inPA_subset_inSigmaP {A : Oracle} (j : ℕ) {L : Lang} (h : InPA A L) :
    InSigmaP A j L :=
  inSigmaP_mono (Nat.zero_le j) h

/-- Existential polynomial-witness absorption for `Σ_{j+1}^{P,A}` (`∃ w₁, Σ_{j+1} = Σ_{j+1}`). -/
theorem inSigmaP_exists_absorb {A : Oracle} {j : ℕ} {L R : Lang} {c₁ d₁ : ℕ}
    (hR : InSigmaP A (j + 1) R)
    (hspec : ∀ x : Val, L x = true ↔ ∃ w₁ : Val, w₁.size ≤ c₁ * (x.size + 1) ^ d₁ ∧ R (.pair x w₁) = true) :
    InSigmaP A (j + 1) L := by
  rcases hR with ⟨S, c₂, d₂, hS, hSspec⟩
  let S' : Lang := fun z =>
    decide (z.sndVal.fstVal.size ≤ c₁ * (z.fstVal.size + 1) ^ d₁) &&
    (decide (z.sndVal.sndVal.size ≤ c₂ * ((Val.pair z.fstVal z.sndVal.fstVal).size + 1) ^ d₂) &&
      S (.pair (.pair z.fstVal z.sndVal.fstVal) z.sndVal.sndVal))
  have hfst := polyPureFn_fst.toPolyOProg A; have hsnd := polyPureFn_snd.toPolyOProg A
  have hchk1 : InPA A (fun z => decide (z.sndVal.fstVal.size ≤ c₁ * (z.fstVal.size + 1) ^ d₁)) :=
    (((polyPureFn_sizeLePoly c₁ d₁).toPolyOProg A).comp ((hfst.comp hsnd).pair hfst)).of_eq fun _ => rfl
  have hchk2 : InPA A (fun z =>
      decide (z.sndVal.sndVal.size ≤ c₂ * ((Val.pair z.fstVal z.sndVal.fstVal).size + 1) ^ d₂)) :=
    (((polyPureFn_sizeLePoly c₂ d₂).toPolyOProg A).comp
      ((hsnd.comp hsnd).pair (hfst.pair (hfst.comp hsnd)))).of_eq fun _ => rfl
  have hS' : InSigmaP A j (compLang S') := by
    have hpi : InPiP A j S' :=
      inPiP_and (inPA_subset_inSigmaP j (inPA_not hchk1))
        (inPiP_and (inPA_subset_inSigmaP j (inPA_not hchk2))
          (inPiP_comp hS ((hfst.pair (hfst.comp hsnd)).pair (hsnd.comp hsnd))))
    exact hpi
  let D1 := max d₁ 1; let D := max D1 (D1 * d₂); let C := c₁ + c₂ * (c₁ + 3) ^ d₂ + 2
  refine ⟨S', C, D, hS', fun x => ?_⟩
  rw [hspec x]
  constructor
  · rintro ⟨w₁, hw₁, hRw₁⟩; obtain ⟨w₂, hw₂, hSw₂⟩ := (hSspec (.pair x w₁)).mp hRw₁
    have hN : 1 ≤ x.size + 1 := by omega
    have hpowD1 : (x.size + 1) ^ d₁ ≤ (x.size + 1) ^ D1 := pow_le_pow_of_le hN (le_max_left _ _)
    have hpowx : x.size + 1 ≤ (x.size + 1) ^ D1 := by simpa [pow_one] using pow_le_pow_of_le hN (le_max_right d₁ 1)
    have hpair_sz : (Val.pair x w₁).size + 1 ≤ (c₁ + 1) * (x.size + 1) ^ D1 + 2 := by
      have : c₁ * (x.size + 1) ^ d₁ ≤ c₁ * (x.size + 1) ^ D1 := Nat.mul_le_mul_left _ hpowD1
      simp only [Val.size]; rw [Nat.add_mul, Nat.one_mul]; omega
    have hw2_pow : ((Val.pair x w₁).size + 1) ^ d₂ ≤ (c₁ + 3) ^ d₂ * (x.size + 1) ^ (D1 * d₂) := by
      calc ((Val.pair x w₁).size + 1) ^ d₂
          ≤ ((c₁ + 1) * (x.size + 1) ^ D1 + 2) ^ d₂ := Nat.pow_le_pow_left hpair_sz d₂
        _ ≤ (c₁ + 1 + 2) ^ d₂ * (x.size + 1) ^ (D1 * d₂) := poly_comp_pow_le hN
        _ = (c₁ + 3) ^ d₂ * (x.size + 1) ^ (D1 * d₂) := rfl
    have h1 : c₁ * (x.size + 1) ^ d₁ ≤ c₁ * (x.size + 1) ^ D :=
      Nat.mul_le_mul_left _ (le_trans hpowD1 (pow_le_pow_of_le hN (le_max_left _ _)))
    have h2 : c₂ * ((Val.pair x w₁).size + 1) ^ d₂ ≤ c₂ * (c₁ + 3) ^ d₂ * (x.size + 1) ^ D := by
      calc c₂ * ((Val.pair x w₁).size + 1) ^ d₂
          ≤ c₂ * ((c₁ + 3) ^ d₂ * (x.size + 1) ^ (D1 * d₂)) := Nat.mul_le_mul_left _ hw2_pow
        _ = c₂ * (c₁ + 3) ^ d₂ * (x.size + 1) ^ (D1 * d₂) := by rw [Nat.mul_assoc]
        _ ≤ c₂ * (c₁ + 3) ^ d₂ * (x.size + 1) ^ D :=
            Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_max_right _ _))
    have h1p : 1 ≤ (x.size + 1) ^ D := Nat.one_le_pow _ _ hN; have hexp : C * (x.size + 1) ^ D =
        c₁ * (x.size + 1) ^ D + c₂ * (c₁ + 3) ^ d₂ * (x.size + 1) ^ D + 2 * (x.size + 1) ^ D := by
      dsimp [C]; ring
    exact ⟨.pair w₁ w₂, by simp only [Val.size]; omega,
      by simp [S', Val.fstVal, Val.sndVal, hw₁, hw₂, hSw₂]⟩
  · rintro ⟨w, _, h⟩; simp only [S', Val.fstVal, Val.sndVal, Bool.and_eq_true] at h
    exact ⟨w.fstVal, of_decide_eq_true h.1, (hSspec (.pair x w.fstVal)).mpr
      ⟨w.sndVal, of_decide_eq_true h.2.1, h.2.2⟩⟩

/-- Universal polynomial-witness absorption for `Π_{j+1}^{P,A}` (`∀ w₁, Π_{j+1} = Π_{j+1}`). -/
theorem inPiP_forall_absorb {A : Oracle} {j : ℕ} {L S : Lang} {c₁ d₁ : ℕ}
    (hS : InPiP A (j + 1) S)
    (hspec : ∀ x : Val, L x = true ↔ ∀ w₁ : Val, w₁.size ≤ c₁ * (x.size + 1) ^ d₁ → S (.pair x w₁) = true) :
    InPiP A (j + 1) L := by
  refine inSigmaP_exists_absorb (R := compLang S) (c₁ := c₁) (d₁ := d₁) hS fun x => ?_
  have hx := hspec x; simp only [compLang, Bool.not_eq_true'] at hx ⊢
  constructor
  · intro hLf
    by_contra hne
    push Not at hne
    have hall : ∀ w₁, w₁.size ≤ c₁ * (x.size + 1) ^ d₁ → S (.pair x w₁) = true := fun w₁ hw₁ => by
      have h := hne w₁ hw₁; cases hs : S (.pair x w₁) <;> simp_all
    have := hx.mpr hall; rw [hLf] at this; exact Bool.noConfusion this
  · rintro ⟨w₁, hw₁, hSf⟩
    by_contra hne
    have hLt : L x = true := by cases hl : L x <;> simp_all
    have := hx.mp hLt w₁ hw₁; rw [hSf] at this; exact Bool.noConfusion this

/-- **Upward Polynomial-Hierarchy Collapse (`ph_upward_collapse`):** for any level `j ≥ 1`, if
`Σ_j^{P,A} = Π_j^{P,A}`, then for every `m ≥ j`, `Σ_m^{P,A} = Π_m^{P,A} = Σ_j^{P,A}` and
`PH^A = Σ_j^{P,A}`. -/
theorem ph_upward_collapse {A : Oracle} {j : ℕ} (hj : 1 ≤ j)
    (hcol : ∀ L : Lang, InSigmaP A j L ↔ InPiP A j L) :
    (∀ m : ℕ, j ≤ m → ∀ L : Lang,
      (InSigmaP A m L ↔ InSigmaP A j L) ∧ (InPiP A m L ↔ InSigmaP A j L)) ∧
    (∀ L : Lang, InPH A L ↔ InSigmaP A j L) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hstep : ∀ m : ℕ, j' + 1 ≤ m → ∀ L : Lang,
      (InSigmaP A m L ↔ InSigmaP A (j' + 1) L) ∧ (InPiP A m L ↔ InSigmaP A (j' + 1) L) := by
    intro m hm
    induction hm with
    | refl => intro L; exact ⟨Iff.rfl, (hcol L).symm⟩
    | @step m hjm ih =>
      have hSig : ∀ L : Lang, InSigmaP A (m + 1) L → InSigmaP A (j' + 1) L := by
        intro L hL; rcases hL with ⟨R, c, d, hR, hspec⟩
        have hRj : InSigmaP A (j' + 1) (compLang R) := (ih (compLang R)).1.mp hR
        have hR_sig : InSigmaP A (j' + 1) R := by simpa [InPiP] using (hcol _).mp hRj
        exact inSigmaP_exists_absorb hR_sig hspec
      intro L
      refine ⟨⟨hSig L, fun h => inSigmaP_mono (Nat.le_succ_of_le hjm) h⟩,
        ⟨fun h => (hcol L).mpr (hSig (compLang L) h),
         fun h => inSigmaP_mono (Nat.le_succ_of_le hjm) ((hcol L).mp h)⟩⟩
  refine ⟨hstep, fun L => ⟨?_, fun h => ⟨j' + 1, h⟩⟩⟩
  rintro ⟨m, hm⟩
  by_cases hle : j' + 1 ≤ m
  · exact (hstep m hle L).1.mp hm
  · exact inSigmaP_mono (by omega) hm

/-- Tagged disjoint union of two oracles `A` and `B`: bit `true` queries `A`, bit `false` queries `B`. -/
def pairOracle (A B : Oracle) : Oracle :=
  fun z => if z.fstVal.toBool then A z.sndVal else B z.sndVal

/-- Lift an `OExpr` running with oracle `A` to an `OExpr` running with `pairOracle A B`. -/
def liftOExprToLeft : OExpr → OExpr
  | .oracle => .comp .oracle (.pair (.const (.bit true)) .id)
  | .pair e₁ e₂ => .pair (liftOExprToLeft e₁) (liftOExprToLeft e₂)
  | .ite c t f => .ite (liftOExprToLeft c) (liftOExprToLeft t) (liftOExprToLeft f)
  | .comp f g => .comp (liftOExprToLeft f) (liftOExprToLeft g)
  | .iter b => .iter (liftOExprToLeft b)
  | e => e

/-- Every `PolyOProg A f` lifts cleanly to `PolyOProg (pairOracle A B) f`. -/
theorem PolyOProg.liftToPairOracle {A B : Oracle} {f : Val → Val} (hf : PolyOProg A f) :
    PolyOProg (pairOracle A B) f := by
  have hsim : ∀ (fuel : ℕ) (e : OExpr) (x v : Val) (s : ℕ),
      execFuel fuel e A x = some (v, s) →
      ∃ s', s' ≤ 12 * s ∧
        execFuel (12 * s) (liftOExprToLeft e) (pairOracle A B) x = some (v, s') := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro e x v s heq
      cases fuel with
      | zero => simp [execFuel] at heq
      | succ f =>
        cases e with
        | id | fst | snd =>
          simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          exact ⟨1, by omega, by simp [liftOExprToLeft, execFuel]⟩
        | const c =>
          simp only [execFuel] at heq; split_ifs at heq with hc
          injection heq with hp; injection hp with hv hs; subst hv hs
          obtain ⟨f', hf'⟩ := exists_succ_of_pos (n := 12 * (c.size + 1)) (by omega)
          exact ⟨c.size + 1, by omega, by
            rw [hf']; simp [liftOExprToLeft, execFuel, show c.size + 1 ≤ f' + 1 by omega]⟩
        | eqVal =>
          cases x with
          | nil | bit _ =>
            simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
            exact ⟨1, by omega, by simp [liftOExprToLeft, execFuel]⟩
          | pair a b =>
            simp only [execFuel] at heq; split_ifs at heq with hc
            injection heq with hp; injection hp with hv hs; subst hv hs
            obtain ⟨f', hf'⟩ := exists_succ_of_pos (n := 12 * (a.size + b.size + 1)) (by omega)
            exact ⟨a.size + b.size + 1, by omega, by
              rw [hf']; simp [liftOExprToLeft, execFuel, show a.size + b.size + 1 ≤ f' + 1 by omega]⟩
        | size =>
          simp only [execFuel] at heq; split_ifs at heq with hc
          injection heq with hp; injection hp with hv hs; subst hv hs
          obtain ⟨f', hf'⟩ := exists_succ_of_pos (n := 12 * (x.size + 1)) (by omega)
          exact ⟨x.size + 1, by omega, by
            rw [hf']; simp [liftOExprToLeft, execFuel, show x.size + 1 ≤ f' + 1 by omega]⟩
        | oracle =>
          simp only [execFuel] at heq; split_ifs at heq with hc
          injection heq with hp; injection hp with hv hs; subst hv hs
          have hx := x.size_pos; set F := 12 * (x.size + 1)
          obtain ⟨f1, hf1⟩ := exists_succ_of_pos (n := F) (by dsimp [F]; omega)
          obtain ⟨f2, hf2⟩ := exists_succ_of_pos (n := f1) (by dsimp [F] at hf1; omega)
          have hc1 : execFuel f2 (.const (.bit true)) (pairOracle A B) x = some (.bit true, 2) := by
            obtain ⟨f3, hf3⟩ := exists_succ_of_pos (n := f2) (by dsimp [F] at hf1; omega)
            rw [hf3]; simp [execFuel, Val.size, show 2 ≤ f3 + 1 by dsimp [F] at hf1; omega]
          have hid : execFuel (f2 - 2) .id (pairOracle A B) x = some (x, 1) := by
            obtain ⟨f3, hf3⟩ := exists_succ_of_pos (n := f2 - 2) (by dsimp [F] at hf1; omega)
            rw [hf3]; simp [execFuel]
          have hpr : execFuel f1 (.pair (.const (.bit true)) .id) (pairOracle A B) x =
              some (.pair (.bit true) x, 2 + 1 + (1 + x.size + 1)) := by
            rw [hf2]; simp only [execFuel, hc1, hid, Val.size]
            simp [show 2 + 1 + (1 + x.size + 1) ≤ f2 + 1 by dsimp [F] at hf1; omega]
          have hor : execFuel (f1 - (2 + 1 + (1 + x.size + 1))) .oracle (pairOracle A B)
              (.pair (.bit true) x) = some (.bit (A x), x.size + 3) := by
            obtain ⟨f3, hf3⟩ := exists_succ_of_pos
              (n := f1 - (2 + 1 + (1 + x.size + 1))) (by dsimp [F] at hf1; omega)
            rw [hf3]
            have hsz : (Val.pair (.bit true) x).size + 1 = x.size + 3 := by simp [Val.size]; omega
            simp [execFuel, hsz, show x.size + 3 ≤ f3 + 1 by dsimp [F] at hf1; omega,
              pairOracle, Val.fstVal, Val.sndVal, Val.toBool]
          refine ⟨(2 + 1 + (1 + x.size + 1)) + (x.size + 3) + 1, by omega, ?_⟩
          rw [hf1]; simp only [liftOExprToLeft, execFuel, hpr, hor]
        | pair e₁ e₂ =>
          simp only [execFuel] at heq; cases h1 : execFuel f e₁ A x with
          | none => rw [h1] at heq; cases heq
          | some p1 =>
            rcases p1 with ⟨v₁, s₁⟩; rw [h1] at heq; dsimp only at heq; have hs1p := execFuel_steps_pos h1
            cases h2 : execFuel (f - s₁) e₂ A x with
            | none => rw [h2] at heq; cases heq
            | some p2 =>
              rcases p2 with ⟨v₂, s₂⟩; rw [h2] at heq; dsimp only at heq
              split_ifs at heq with hc; injection heq with hp; injection hp with hv hs; subst hv hs
              obtain ⟨s₁', hs₁'le, h1'⟩ := ih f (Nat.lt_succ_self f) e₁ x v₁ s₁ h1
              obtain ⟨s₂', hs₂'le, h2'⟩ := ih (f - s₁) (by omega) e₂ x v₂ s₂ h2
              have := v₁.size_pos; have := v₂.size_pos
              obtain ⟨F', hF'⟩ := exists_succ_of_pos (n := 12 * (s₁ + s₂ + (v₁.size + v₂.size + 1))) (by omega)
              have hm1 := execFuel_mono h1' (fuel' := F') (by omega)
              have hm2 := execFuel_mono h2' (fuel' := F' - s₁') (by omega)
              have hcost : s₁' + s₂' + (v₁.size + v₂.size + 1) ≤ F' + 1 := by omega
              exact ⟨s₁' + s₂' + (v₁.size + v₂.size + 1), by omega, by
                rw [hF']; simp only [liftOExprToLeft, execFuel, hm1, hm2, hcost, ↓reduceIte]⟩
        | ite c t fa =>
          simp only [execFuel] at heq; cases h1 : execFuel f c A x with
          | none => rw [h1] at heq; cases heq
          | some p1 =>
            rcases p1 with ⟨vc, sc⟩; rw [h1] at heq; dsimp only at heq; have hscp := execFuel_steps_pos h1
            cases h2 : execFuel (f - sc) (if vc.toBool then t else fa) A x with
            | none => rw [h2] at heq; cases heq
            | some p2 =>
              rcases p2 with ⟨vb, sb⟩; rw [h2] at heq; dsimp only at heq
              injection heq with hp; injection hp with hv hs; subst hv hs
              obtain ⟨sc', hsc'le, h1'⟩ := ih f (Nat.lt_succ_self f) c x vc sc h1
              obtain ⟨sb', hsb'le, h2'⟩ := ih (f - sc) (by omega) _ x vb sb h2
              have hlift : liftOExprToLeft (if vc.toBool then t else fa) =
                  if vc.toBool then liftOExprToLeft t else liftOExprToLeft fa := by cases vc.toBool <;> rfl
              rw [hlift] at h2'; obtain ⟨F', hF'⟩ := exists_succ_of_pos (n := 12 * (sc + sb + 1)) (by omega)
              have hm1 := execFuel_mono h1' (fuel' := F') (by omega)
              have hm2 := execFuel_mono h2' (fuel' := F' - sc') (by omega)
              exact ⟨sc' + sb' + 1, by omega, by rw [hF']; simp only [liftOExprToLeft, execFuel, hm1, hm2]⟩
        | comp fa g =>
          simp only [execFuel] at heq; cases h1 : execFuel f g A x with
          | none => rw [h1] at heq; cases heq
          | some p1 =>
            rcases p1 with ⟨vg, sg⟩; rw [h1] at heq; dsimp only at heq; have hsgp := execFuel_steps_pos h1
            cases h2 : execFuel (f - sg) fa A vg with
            | none => rw [h2] at heq; cases heq
            | some p2 =>
              rcases p2 with ⟨vf, sf⟩; rw [h2] at heq; dsimp only at heq
              injection heq with hp; injection hp with hv hs; subst hv hs
              obtain ⟨sg', hsg'le, h1'⟩ := ih f (Nat.lt_succ_self f) g x vg sg h1
              obtain ⟨sf', hsf'le, h2'⟩ := ih (f - sg) (by omega) fa vg vf sf h2
              obtain ⟨F', hF'⟩ := exists_succ_of_pos (n := 12 * (sg + sf + 1)) (by omega)
              have hm1 := execFuel_mono h1' (fuel' := F') (by omega)
              have hm2 := execFuel_mono h2' (fuel' := F' - sg') (by omega)
              exact ⟨sg' + sf' + 1, by omega, by rw [hF']; simp only [liftOExprToLeft, execFuel, hm1, hm2]⟩
        | iter body =>
          cases x with
          | nil | bit _ =>
            simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
            exact ⟨1, by omega, by simp [liftOExprToLeft, execFuel]⟩
          | pair n init =>
            cases n with
            | nil | bit _ =>
              simp only [execFuel, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
              exact ⟨1, by omega, by simp [liftOExprToLeft, execFuel]⟩
            | pair a n' =>
              simp only [execFuel] at heq; cases h1 : execFuel f body A init with
              | none => rw [h1] at heq; cases heq
              | some p1 =>
                rcases p1 with ⟨st', s₁⟩; rw [h1] at heq; dsimp only at heq; have hs1p := execFuel_steps_pos h1
                cases h2 : execFuel (f - s₁) (.iter body) A (.pair n' st') with
                | none => rw [h2] at heq; cases heq
                | some p2 =>
                  rcases p2 with ⟨res', s₂⟩; rw [h2] at heq; dsimp only at heq
                  injection heq with hp; injection hp with hv hs; subst hv hs
                  obtain ⟨s₁', hs₁'le, h1'⟩ := ih f (Nat.lt_succ_self f) body init st' s₁ h1
                  obtain ⟨s₂', hs₂'le, h2'⟩ := ih (f - s₁) (by omega) (.iter body) (.pair n' st') res' s₂ h2
                  obtain ⟨F', hF'⟩ := exists_succ_of_pos (n := 12 * (1 + s₁ + s₂)) (by omega)
                  have hm1 := execFuel_mono h1' (fuel' := F') (by omega)
                  have hm2 := execFuel_mono h2' (fuel' := F' - s₁') (by omega); simp only [liftOExprToLeft] at hm2
                  exact ⟨1 + s₁' + s₂', by omega, by rw [hF']; simp only [liftOExprToLeft, execFuel, hm1, hm2]⟩
  rcases hf with ⟨e, c, d, _, he⟩
  refine ⟨liftOExprToLeft e, 12 * c, d, (fun h => by cases h), fun x => ?_⟩
  obtain ⟨s, hs⟩ := he x; obtain ⟨s', _, hs'⟩ := hsim _ e x (f x) s hs; exact ⟨s', execFuel_mono hs'
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 12 (execFuel_steps_le hs))⟩

/-- Relativized `Δ_{j+1}^{P,A} := P^{A ⊕ B}` for some oracle `B ∈ Σ_j^{P,A}`. -/
def InDeltaP (A : Oracle) : ℕ → Lang → Prop
  | 0, L => InPA A L
  | j + 1, L => ∃ B : Lang, InSigmaP A j B ∧ InPA (pairOracle A B) L

/-- Fixed-query adaptive oracle class `P^{A, B[q]}`: deterministic `PolyOProg A` decision tree
making at most `q` adaptive queries to oracle `B`. -/
def InPQueryFixed (A B : Oracle) : ℕ → Lang → Prop
  | 0, L => InPA A L
  | q + 1, L =>
    ∃ (qry : Val → Val) (Lt Lf : Lang),
      PolyOProg A qry ∧ InPQueryFixed A B q Lt ∧ InPQueryFixed A B q Lf ∧
      ∀ x : Val, L x = if B (qry x) then Lt x else Lf x

/-- Class-parameterized `q`-query adaptive class `P^{𝒞[q]}` relative to `A`. -/
def InPQueryConst (A : Oracle) (C : Lang → Prop) (q : ℕ) (L : Lang) : Prop :=
  ∃ B : Lang, C B ∧ InPQueryFixed A B q L

/-- Monotonicity of `InPQueryFixed` in the query count `q`. -/
theorem inPQueryFixed_mono {A B : Oracle} {q₁ q₂ : ℕ} (hle : q₁ ≤ q₂) {L : Lang}
    (h : InPQueryFixed A B q₁ L) : InPQueryFixed A B q₂ L := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ⟨fun x => x, L, L, polyPureFn_id.toPolyOProg A, ih, ih, fun x => by cases B x <;> rfl⟩

/-- Every `P^{A, B[q]}` language lies in `P^{A ⊕ B}` (`InPA (pairOracle A B)`). -/
theorem inPQueryFixed_subset_inPA_pair {A B : Oracle} {q : ℕ} {L : Lang}
    (h : InPQueryFixed A B q L) : InPA (pairOracle A B) L := by
  induction q generalizing L with
  | zero => exact h.liftToPairOracle
  | succ q ih =>
    rcases h with ⟨qry, Lt, Lf, hqry, hLt, hLf, hspec⟩
    have hq' : PolyOProg (pairOracle A B) qry := hqry.liftToPairOracle
    have hB : PolyOProg (pairOracle A B) (fun x => .bit (B (qry x))) := by
      have h1 := (polyOProg_oracle (pairOracle A B)).comp
        (((polyPureFn_const (.bit false)).toPolyOProg (pairOracle A B)).pair hq')
      exact h1.of_eq fun x => by simp [pairOracle, Val.fstVal, Val.sndVal, Val.toBool]
    exact (hB.ite (ih hLt) (ih hLf)).of_eq fun x => by
      rw [hspec x]; cases B (qry x) <;> simp [Val.toBool]

/-- Every `P^{Σ_j^{P,A}[q]}` language lies in `Δ_{j+1}^{P,A}`. -/
theorem inPQueryConst_subset_inDeltaP {A : Oracle} {j q : ℕ} {L : Lang}
    (h : InPQueryConst A (InSigmaP A j) q L) : InDeltaP A (j + 1) L := by
  rcases h with ⟨B, hB, hq⟩
  exact ⟨B, hB, inPQueryFixed_subset_inPA_pair hq⟩

/-- Every `P^{Σ_j^{P,A}[q]}` language lies in `Σ_{j+1}^{P,A} ∩ Π_{j+1}^{P,A}`. -/
theorem inPQueryConst_subset_sigma_pi_succ {A : Oracle} {j q : ℕ} {L : Lang}
    (h : InPQueryConst A (InSigmaP A j) q L) :
    InSigmaP A (j + 1) L ∧ InPiP A (j + 1) L := by
  rcases h with ⟨B, hB, hq⟩
  have hBsig : InSigmaP A (j + 1) B := inSigmaP_subset_succ hB
  have hBpi : InPiP A (j + 1) B := inSigmaP_subset_inPiP_succ hB
  have hBcsig : InSigmaP A (j + 1) (compLang B) := hBpi
  have hBcpi : InPiP A (j + 1) (compLang B) := by simpa [InPiP] using hBsig
  induction q generalizing L with
  | zero => exact ⟨inPA_subset_inSigmaP (j + 1) hq, inPA_subset_inSigmaP (j + 1) (inPA_not hq)⟩
  | succ q ih =>
    rcases hq with ⟨qry, Lt, Lf, hqry, hLt, hLf, hspec⟩
    obtain ⟨hLtS, hLtP⟩ := ih hLt; obtain ⟨hLfS, hLfP⟩ := ih hLf
    have h1 : ∀ x, L x = ((B (qry x) && Lt x) || (!B (qry x) && Lf x)) := fun x => by
      rw [hspec x]; cases B (qry x) <;> simp
    refine ⟨inSigmaP_of_eq (inSigmaP_or (inSigmaP_and (inSigmaP_comp hBsig hqry) hLtS)
        (inSigmaP_and (inSigmaP_comp hBcsig hqry) hLfS)) (fun x => (h1 x).symm),
      inPiP_of_eq (inPiP_or (inPiP_and (inPiP_comp hBpi hqry) hLtP)
        (inPiP_and (inPiP_comp hBcpi hqry) hLfP)) (fun x => (h1 x).symm)⟩

/-- `j`-alternating bounded-witness predicate over a base Boolean matrix `base`. -/
def altQuantPred (base : Val → Bool) : ℕ → ℕ → Val → Prop
  | 0, _, x => base x = true
  | j + 1, wb, x => ∃ w : Val, w.size ≤ wb ∧ ¬ altQuantPred base j wb (.pair x w)

/-- Extracting the `j`-th iterated left projection (recovering `x` from `(...((x, w₁), ...), w_j)`). -/
def nestedFst : ℕ → Val → Val
  | 0, y => y
  | j + 1, y => nestedFst j y.fstVal

/-- `nestedFst j` is in `PolyPureFn`. -/
theorem polyPureFn_nestedFst (j : ℕ) : PolyPureFn (nestedFst j) := by
  induction j with
  | zero => exact polyPureFn_id
  | succ j ih => exact ih.comp polyPureFn_fst

/-- `nestedFst (j + 1) v = (nestedFst j v).fstVal`. -/
theorem nestedFst_succ_eq_fst (j : ℕ) : ∀ v : Val, nestedFst (j + 1) v = (nestedFst j v).fstVal := by
  induction j with
  | zero => intro _; rfl
  | succ j ih => intro v; exact ih v.fstVal

/-- Guarding the base predicate of `altQuantPred` by a condition depending only on the outer `x`. -/
theorem altQuantPred_guard {B : Val → Bool} {b₀ : Bool} {j wb : ℕ} (hwb : 1 ≤ wb) :
    ∀ (g : Val → Bool) (x : Val),
      altQuantPred (fun y => if g (nestedFst j y) then B y else b₀) j wb x ↔
        if g x = true then altQuantPred B j wb x
        else (if j % 2 = 0 then b₀ = true else b₀ = false) := by
  induction j with
  | zero => intro g x; cases hg : g x <;> simp [altQuantPred, nestedFst, hg]
  | succ j ih =>
    intro g x; have hfun : (fun y => if g (nestedFst (j + 1) y) then B y else b₀) =
        (fun y => if (fun z => g z.fstVal) (nestedFst j y) then B y else b₀) := by
      funext y; rw [nestedFst_succ_eq_fst]
    cases hg : g x
    · simp only [Bool.false_eq_true, ↓reduceIte, altQuantPred, hfun]
      have heq : ∀ w, altQuantPred (fun y => if (fun z => g z.fstVal) (nestedFst j y) then B y else b₀)
          j wb (.pair x w) ↔ (if j % 2 = 0 then b₀ = true else b₀ = false) := fun w => by
        have h := ih (fun z => g z.fstVal) (.pair x w)
        simp only [Val.fstVal, hg, Bool.false_eq_true, ↓reduceIte] at h; exact h
      simp only [heq]; rcases Nat.mod_two_eq_zero_or_one j with hev | hodd
      · have h1 : (j + 1) % 2 = 1 := by omega
        simp only [hev, ↓reduceIte, h1, one_ne_zero]
        exact ⟨fun ⟨_, _, h⟩ => by cases b₀ <;> simp at h ⊢,
          fun hb => ⟨.nil, by simpa [Val.size] using hwb, by cases b₀ <;> simp at hb ⊢⟩⟩
      · have h1 : (j + 1) % 2 = 0 := by omega
        simp only [hodd, one_ne_zero, ↓reduceIte, h1]
        exact ⟨fun ⟨_, _, h⟩ => by cases b₀ <;> simp at h ⊢,
          fun hb => ⟨.nil, by simpa [Val.size] using hwb, by cases b₀ <;> simp at hb ⊢⟩⟩
    · simp only [↓reduceIte, altQuantPred, hfun]
      refine exists_congr fun w => and_congr_right fun _ => not_congr ?_
      have h := ih (fun z => g z.fstVal) (.pair x w)
      simp only [Val.fstVal, hg, ↓reduceIte] at h; exact h

/-- Enlarging the uniform witness bound of `altQuantPred` from any polynomial `fb z` to any larger `W`. -/
theorem altQuantPred_enlarge_poly (A : Oracle) :
    ∀ (k : ℕ) (B : Lang) (fb : Val → ℕ),
      InPA A B → PolyPureFn (fun v => natToVal (fb v)) →
      ∃ B' : Lang, InPA A B' ∧
        ∀ (z : Val) (W : ℕ), 1 ≤ fb z → fb z ≤ W →
          (altQuantPred B k (fb z) z ↔ altQuantPred B' k W z) := by
  intro k
  induction k with
  | zero => intro B _ hB _; exact ⟨B, hB, fun _ _ _ _ => Iff.rfl⟩
  | succ k ih =>
    intro B fb hB hfb; obtain ⟨B₁, hB₁, hB₁spec⟩ := ih B (fun z' => fb z'.fstVal) hB (hfb.comp polyPureFn_fst)
    let g : Val → Bool := fun z' => decide (z'.sndVal.size ≤ fb z'.fstVal)
    let B' : Lang := fun y => if g (nestedFst k y) then B₁ y else decide (k % 2 = 0)
    have hg : PolyPureFn (fun z' => .bit (g z')) := by
      refine (polyPureFn_unaryLe.comp
        ((polyPureFn_size.comp polyPureFn_snd).pair (hfb.comp polyPureFn_fst))).of_eq fun z' => ?_
      change Val.bit (decide (valToNat (natToVal z'.sndVal.size) ≤ valToNat (natToVal (fb z'.fstVal)))) = _
      rw [valToNat_natToVal, valToNat_natToVal]
    have hB' : InPA A B' := by
      have hcond : PolyOProg A (fun y => .bit (g (nestedFst k y))) :=
        PolyPureFn.toPolyOProg (hg.comp (polyPureFn_nestedFst k)) A
      refine (hcond.ite hB₁ (inPA_const A (decide (k % 2 = 0)))).of_eq fun y => ?_
      cases h : g (nestedFst k y) <;> simp [B', h, Val.toBool]
    refine ⟨B', hB', fun z W hpos hle => ?_⟩
    have hW : 1 ≤ W := le_trans hpos hle
    have htriv : (if k % 2 = 0 then decide (k % 2 = 0) = true else decide (k % 2 = 0) = false) := by
      split_ifs <;> simp_all
    simp only [altQuantPred]
    constructor
    · rintro ⟨w, hw, hnot⟩
      refine ⟨w, le_trans hw hle, fun h => hnot ?_⟩
      have hgd := (altQuantPred_guard hW g (.pair z w)).mp h
      have hgt : g (.pair z w) = true := by simp [g, Val.fstVal, Val.sndVal, hw]
      simp only [hgt, ↓reduceIte] at hgd; exact (hB₁spec (.pair z w) W hpos hle).mpr hgd
    · rintro ⟨w, _, hnot⟩
      have hgd := altQuantPred_guard (B := B₁) (b₀ := decide (k % 2 = 0)) (j := k) hW g (.pair z w)
      by_cases hgw : g (.pair z w) = true
      · have hw : w.size ≤ fb z := of_decide_eq_true (show decide (w.size ≤ fb z) = true from hgw)
        refine ⟨w, hw, fun h => hnot (hgd.mpr ?_)⟩
        simp only [hgw, ↓reduceIte]; exact (hB₁spec (.pair z w) W hpos hle).mp h
      · exfalso; apply hnot; rw [hgd]; simp only [hgw, ↓reduceIte]; exact htriv

/-- Uniform witness-bound normal form for `InSigmaP A j`: every `L ∈ Σ_j^{P,A}` is expressed by
`altQuantPred B j (cw * (x.size + 1) ^ dw) x` for a single base predicate `B ∈ InPA A` and uniform
polynomial bound `1 ≤ cw`. -/
theorem inSigmaP_uniform_bound (A : Oracle) :
    ∀ (j : ℕ) (L : Lang), InSigmaP A j L →
      ∃ (B : Lang) (cw dw : ℕ), 1 ≤ cw ∧ InPA A B ∧
        ∀ x : Val, L x = true ↔ altQuantPred B j (cw * (x.size + 1) ^ dw) x := by
  intro j
  induction j with
  | zero => intro L hL; exact ⟨L, 1, 0, le_rfl, hL, fun x => by simp [altQuantPred]⟩
  | succ j ih =>
    intro L ⟨R, c₁, d₁, hR, hRspec⟩; obtain ⟨B, cw, dw, hcw, hB, hBspec⟩ := ih (compLang R) hR
    have hfb : PolyPureFn (fun z => natToVal (cw * (z.size + 1) ^ dw)) :=
      ((polyPureFn_unaryPoly cw dw).comp polyPureFn_size).of_eq fun z => by rw [valToNat_natToVal]
    obtain ⟨B₁, hB₁, hB₁spec⟩ := altQuantPred_enlarge_poly A j B (fun z => cw * (z.size + 1) ^ dw) hB hfb
    let g : Val → Bool := fun z => decide (z.sndVal.size ≤ c₁ * (z.fstVal.size + 1) ^ d₁)
    let B' : Lang := fun y => if g (nestedFst j y) then B₁ y else decide (j % 2 = 0)
    have hB' : InPA A B' := by
      have hg : PolyPureFn (fun z => .bit (g z)) :=
        ((polyPureFn_sizeLePoly c₁ d₁).comp (polyPureFn_snd.pair polyPureFn_fst)).of_eq fun _ => rfl
      refine ((PolyPureFn.toPolyOProg (hg.comp (polyPureFn_nestedFst j)) A).ite hB₁
        (inPA_const A (decide (j % 2 = 0)))).of_eq fun y => ?_
      cases h : g (nestedFst j y) <;> simp [B', h, Val.toBool]
    let c₁' := max 1 c₁; let D₁ := max d₁ 1; let C := max c₁' (cw * (c₁' + 3) ^ dw); let D := max D₁ (D₁ * dw)
    have hC1 : 1 ≤ C := le_trans (le_max_left 1 c₁) (le_max_left _ _)
    refine ⟨B', C, D, hC1, hB', fun x => ?_⟩
    have hN : 1 ≤ x.size + 1 := by omega
    have hW1 : 1 ≤ C * (x.size + 1) ^ D := Nat.mul_pos hC1 (Nat.one_le_pow D _ hN)
    have hc1le : c₁ * (x.size + 1) ^ d₁ ≤ C * (x.size + 1) ^ D :=
      Nat.mul_le_mul (le_trans (le_max_right 1 c₁) (le_max_left _ _))
        (pow_le_pow_of_le hN (le_trans (le_max_left d₁ 1) (le_max_left _ _)))
    have htriv : (if j % 2 = 0 then decide (j % 2 = 0) = true else decide (j % 2 = 0) = false) := by
      split_ifs <;> simp_all
    have hInnerLe : ∀ w : Val, w.size ≤ c₁ * (x.size + 1) ^ d₁ →
        cw * ((Val.pair x w).size + 1) ^ dw ≤ C * (x.size + 1) ^ D := by
      intro w hw; have hp1 : (x.size + 1) ^ d₁ ≤ (x.size + 1) ^ D₁ := pow_le_pow_of_le hN (le_max_left _ _)
      have hpx : x.size + 1 ≤ (x.size + 1) ^ D₁ := by simpa [pow_one] using pow_le_pow_of_le hN (le_max_right d₁ 1)
      have hsz : (Val.pair x w).size + 1 ≤ (c₁' + 1) * (x.size + 1) ^ D₁ + 2 := by
        have h1 : c₁ * (x.size + 1) ^ d₁ ≤ c₁' * (x.size + 1) ^ D₁ :=
          Nat.mul_le_mul (le_max_right 1 c₁) hp1
        simp only [Val.size]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hpow : ((Val.pair x w).size + 1) ^ dw ≤ (c₁' + 3) ^ dw * (x.size + 1) ^ (D₁ * dw) :=
        le_trans (Nat.pow_le_pow_left hsz dw) (poly_comp_pow_le hN)
      have hmul := Nat.mul_le_mul_left cw hpow; rw [← Nat.mul_assoc] at hmul
      exact le_trans hmul (Nat.mul_le_mul (le_max_right _ _) (pow_le_pow_of_le hN (le_max_right _ _)))
    rw [hRspec x]; simp only [altQuantPred]
    constructor
    · rintro ⟨w, hw, hRw⟩
      have hpos : 1 ≤ cw * ((Val.pair x w).size + 1) ^ dw :=
        Nat.mul_pos hcw (Nat.one_le_pow dw _ (by omega))
      refine ⟨w, le_trans hw hc1le, fun h => ?_⟩
      have hgd := (altQuantPred_guard hW1 g (.pair x w)).mp h
      have hgt : g (.pair x w) = true := by simp [g, Val.fstVal, Val.sndVal, hw]
      simp only [hgt, ↓reduceIte] at hgd
      have hcr : compLang R (.pair x w) = true :=
        (hBspec (.pair x w)).mpr ((hB₁spec (.pair x w) _ hpos (hInnerLe w hw)).mpr hgd)
      simp [compLang, hRw] at hcr
    · rintro ⟨w, _, hnot⟩
      have hgd := altQuantPred_guard (B := B₁) (b₀ := decide (j % 2 = 0)) (j := j) hW1 g (.pair x w)
      by_cases hgw : g (.pair x w) = true
      · have hw : w.size ≤ c₁ * (x.size + 1) ^ d₁ :=
          of_decide_eq_true (show decide (w.size ≤ c₁ * (x.size + 1) ^ d₁) = true from hgw)
        have hpos : 1 ≤ cw * ((Val.pair x w).size + 1) ^ dw :=
          Nat.mul_pos hcw (Nat.one_le_pow dw _ (by omega))
        refine ⟨w, hw, ?_⟩
        by_contra hRf
        have hcr : compLang R (.pair x w) = true := by cases h : R (.pair x w) <;> simp_all [compLang]
        apply hnot; rw [hgd]; simp only [hgw, ↓reduceIte]
        exact (hB₁spec (.pair x w) _ hpos (hInnerLe w hw)).mp ((hBspec (.pair x w)).mp hcr)
      · exfalso; apply hnot; rw [hgd]; simp only [hgw, ↓reduceIte]; exact htriv

/-- Replace the innermost left root of a `j`-nested witness tuple `(...(z, w₁)..., w_j)` with `r`. -/
def replaceRoot : ℕ → Val → Val → Val
  | 0, r, _ => r
  | j + 1, r, y => .pair (replaceRoot j r y.fstVal) y.sndVal

/-- `replaceRoot j` on pairs `(r, y)` is in `PolyPureFn`. -/
theorem polyPureFn_replaceRoot_pair (j : ℕ) :
    PolyPureFn (fun p => replaceRoot j p.fstVal p.sndVal) := by
  induction j with
  | zero => exact polyPureFn_fst
  | succ j ih =>
    exact (ih.comp (polyPureFn_fst.pair (polyPureFn_fst.comp polyPureFn_snd))).pair
      (polyPureFn_snd.comp polyPureFn_snd)

/-- `replaceRoot j` is in `PolyPureFn` when `r` is computed by a `PolyPureFn`. -/
theorem polyPureFn_replaceRoot (j : ℕ) {fr : Val → Val} (hfr : PolyPureFn fr) :
    PolyPureFn (fun y => replaceRoot j (fr y) y) :=
  (polyPureFn_replaceRoot_pair j).comp (hfr.pair polyPureFn_id)

/-- Step-peeling identity for `replaceRoot`. -/
theorem replaceRoot_succ_eq (j : ℕ) : ∀ (r z w y : Val),
    nestedFst j y = .pair z w → replaceRoot (j + 1) r y = replaceRoot j (.pair r w) y := by
  induction j with
  | zero => intro r z w y hy; subst hy; rfl
  | succ j ih =>
    intro r z w y hy; change Val.pair (replaceRoot (j + 1) r y.fstVal) y.sndVal =
      Val.pair (replaceRoot j (.pair r w) y.fstVal) y.sndVal
    rw [ih r z w y.fstVal hy]

/-- Congruence for `altQuantPred` under replacing the root `z` with `r` while tracking sizes. -/
theorem altQuantPred_congr_root :
    ∀ (k : ℕ) (B₁ B₂ : Lang) (wb : ℕ) (z r : Val),
      (∀ y : Val, nestedFst k y = z → (replaceRoot k r y).size ≤ r.size + k * (wb + 1) →
        B₁ y = B₂ (replaceRoot k r y)) →
      (altQuantPred B₁ k wb z ↔ altQuantPred B₂ k wb r) := by
  intro k
  induction k with
  | zero =>
    intro B₁ B₂ wb z r h; simp only [altQuantPred]
    have h0 := h z rfl (by simp [replaceRoot]); simp only [replaceRoot] at h0; rw [h0]
  | succ k ih =>
    intro B₁ B₂ wb z r h; simp only [altQuantPred]
    refine exists_congr fun w => and_congr_right fun hw => not_congr ?_
    refine ih B₁ B₂ wb (.pair z w) (.pair r w) fun y hy hsz => ?_
    have hroot : nestedFst (k + 1) y = z := by rw [nestedFst_succ_eq_fst, hy]; rfl
    have hrep := replaceRoot_succ_eq k r z w y hy
    have hsz' : (replaceRoot (k + 1) r y).size ≤ r.size + (k + 1) * (wb + 1) := by
      rw [hrep]; simp only [Val.size] at hsz; rw [Nat.add_mul, Nat.one_mul]; omega
    rw [← hrep]; exact h y hroot hsz'

/-- Any language characterized by `altQuantPred B k (fb z) z` with `B ∈ InPA A` and `PolyPureFn fb`
satisfies `InSigmaP A k`. -/
theorem altQuantPred_inSigmaP (A : Oracle) :
    ∀ (k : ℕ) (B : Lang) (fb : Val → ℕ),
      InPA A B → PolyPureFn (fun v => natToVal (fb v)) → (∀ z, 1 ≤ fb z) →
      ∀ L : Lang, (∀ z, L z = true ↔ altQuantPred B k (fb z) z) →
      InSigmaP A k L := by
  intro k
  induction k with
  | zero => intro B _ hB _ _ L hL; exact inPA_of_eq hB fun z => Bool.eq_iff_iff.mpr (hL z).symm
  | succ k ih =>
    intro B fb hB hfb hpos L hL; obtain ⟨C, D, hC⟩ := hfb.size_bound
    let g : Val → Bool := fun p => decide (p.sndVal.size ≤ fb p.fstVal)
    let B' : Lang := fun y => if g (nestedFst k y) then B y else decide (k % 2 = 0)
    have hg : PolyPureFn (fun p => .bit (g p)) := by
      refine (polyPureFn_unaryLe.comp
        ((polyPureFn_size.comp polyPureFn_snd).pair (hfb.comp polyPureFn_fst))).of_eq fun p => ?_
      change Val.bit (decide (valToNat (natToVal p.sndVal.size) ≤ valToNat (natToVal (fb p.fstVal)))) = _
      rw [valToNat_natToVal, valToNat_natToVal]
    have hB' : InPA A B' := by
      refine ((PolyPureFn.toPolyOProg (hg.comp (polyPureFn_nestedFst k)) A).ite hB
        (inPA_const A (decide (k % 2 = 0)))).of_eq fun y => ?_
      cases h : g (nestedFst k y) <;> simp [B', h, Val.toBool]
    classical
    let R : Lang := fun p => !decide (altQuantPred B' k (fb p.fstVal) p)
    have hRcomp : InSigmaP A k (compLang R) :=
      ih B' (fun p => fb p.fstVal) hB' (hfb.comp polyPureFn_fst) (fun p => hpos p.fstVal)
        (compLang R) fun p => by simp [R, compLang]
    have htriv : (if k % 2 = 0 then decide (k % 2 = 0) = true else decide (k % 2 = 0) = false) := by
      split_ifs <;> simp_all
    refine ⟨R, C, D, hRcomp, fun z => ?_⟩
    rw [hL z]; simp only [altQuantPred]
    have hfbLe : fb z ≤ C * (z.size + 1) ^ D := by have := hC z; simp only [natToVal_size] at this; omega
    constructor
    · rintro ⟨w, hw, hnot⟩
      refine ⟨w, le_trans hw hfbLe, ?_⟩
      change (!decide (altQuantPred B' k (fb z) (.pair z w))) = true; rw [Bool.not_eq_true', decide_eq_false_iff_not]
      intro h; have hgd := (altQuantPred_guard (hpos z) g (.pair z w)).mp h
      have hgt : g (.pair z w) = true := by simp [g, Val.fstVal, Val.sndVal, hw]
      simp only [hgt, ↓reduceIte] at hgd; exact hnot hgd
    · rintro ⟨w, _, hRw⟩; change (!decide (altQuantPred B' k (fb z) (.pair z w))) = true at hRw
      rw [Bool.not_eq_true', decide_eq_false_iff_not] at hRw
      have hgd := altQuantPred_guard (B := B) (b₀ := decide (k % 2 = 0)) (j := k) (hpos z) g (.pair z w)
      by_cases hgw : g (.pair z w) = true
      · have hw : w.size ≤ fb z := of_decide_eq_true (show decide (w.size ≤ fb z) = true from hgw)
        exact ⟨w, hw, fun h => hRw (hgd.mpr (by simp only [hgw, ↓reduceIte]; exact h))⟩
      · exfalso; apply hRw; rw [hgd]; simp only [hgw, ↓reduceIte]; exact htriv

/-- Universal base predicate for `univSigmaLang A j`: unpacks `z = ((code, x), ((padT, padCap), padW))`
from `nestedFst j y`, replaces the root with `x`, and runs `univEvalBool A`. -/
def univBasePred (A : Oracle) (j : ℕ) (y : Val) : Bool :=
  let z := nestedFst j y; let code := z.fstVal.fstVal
  let input := z.fstVal.sndVal; let padT := z.sndVal.fstVal.fstVal; let padCap := z.sndVal.fstVal.sndVal
  univEvalBool A (.pair code (.pair (replaceRoot j input y) (.pair padT padCap)))

/-- `univBasePred A j` belongs to `InPA A`. -/
theorem univBasePred_inPA (A : Oracle) (j : ℕ) : InPA A (univBasePred A j) := by
  have hz : PolyPureFn (nestedFst j) := polyPureFn_nestedFst j
  have hcode := polyPureFn_fst.comp (polyPureFn_fst.comp hz)
  have hinp := polyPureFn_snd.comp (polyPureFn_fst.comp hz); have hrep := polyPureFn_replaceRoot j hinp
  have ht := polyPureFn_fst.comp (polyPureFn_fst.comp (polyPureFn_snd.comp hz))
  have hcap := polyPureFn_snd.comp (polyPureFn_fst.comp (polyPureFn_snd.comp hz))
  exact (univEvalBool_polyOProg A).comp
    (PolyPureFn.toPolyOProg (hcode.pair (hrep.pair (ht.pair hcap))) A)

/-- Canonical `≤_m^p`-complete universal language `U_j^A` for `Σ_j^{P,A}` at any level `j` and oracle `A`. -/
noncomputable def univSigmaLang (A : Oracle) (j : ℕ) (z : Val) : Bool := by
  classical exact decide (altQuantPred (univBasePred A j) j z.sndVal.sndVal.size z)

/-- Membership: `univSigmaLang A j ∈ Σ_j^{P,A}` for every `j` and every oracle `A`. -/
theorem univSigmaLang_mem (A : Oracle) (j : ℕ) : InSigmaP A j (univSigmaLang A j) :=
  altQuantPred_inSigmaP A j (univBasePred A j) (fun z => z.sndVal.sndVal.size)
    (univBasePred_inPA A j) (polyPureFn_size.comp (polyPureFn_snd.comp polyPureFn_snd))
    (fun z => z.sndVal.sndVal.size_pos) (univSigmaLang A j)
    fun z => by classical simp [univSigmaLang]

/-- Oracle-free `≤_m^p`-hardness: every `L ∈ Σ_j^{P,A}` reduces to `univSigmaLang A j` via a single
`PolyPureFn`. -/
theorem univSigmaLang_hard (A : Oracle) (j : ℕ) {L : Lang} (hL : InSigmaP A j L) :
    PolyPureReduces L (univSigmaLang A j) := by
  obtain ⟨B, cw, dw, hcw, hB, hBspec⟩ := inSigmaP_uniform_bound A j L hL
  have hfb : PolyPureFn (fun x => natToVal (cw * (x.size + 1) ^ dw)) :=
    ((polyPureFn_unaryPoly cw dw).comp polyPureFn_size).of_eq fun x => by rw [valToNat_natToVal]
  obtain ⟨B₁, hB₁, hB₁spec⟩ := altQuantPred_enlarge_poly A j B (fun x => cw * (x.size + 1) ^ dw) hB hfb
  rcases hB₁ with ⟨e, ce, de, _, he⟩
  let W : Val → ℕ := fun x => (natToVal (cw * (x.size + 1) ^ dw)).size
  let Ymax : Val → ℕ := fun x => x.size + j * (W x + 1)
  let Smax : Val → ℕ := fun x => ce * (Ymax x + 1) ^ de
  let Tmax : Val → ℕ := fun x => 4 * Smax x
  let Cap : Val → ℕ := fun x =>
    2 + 40 * e.depth * ((encodeOExpr e).size + Ymax x + Smax x + 10)
  let red : Val → Val := fun x =>
    .pair (.pair (encodeOExpr e) x)
      (.pair (.pair (natToVal (Tmax x)) (natToVal (Cap x)))
        (natToVal (cw * (x.size + 1) ^ dw)))
  have hPolyNat : ∀ {g : Val → ℕ}, PolyPureFn (fun x => natToVal (g x)) →
      ∀ (k : ℕ), PolyPureFn (fun x => natToVal (k * g x)) := fun hg k =>
    (polyPureFn_unaryMul.comp ((polyPureFn_const (natToVal k)).pair hg)).of_eq fun x => by
      simp [Val.fstVal, Val.sndVal]
  have hPolyAdd : ∀ {g₁ g₂ : Val → ℕ},
      PolyPureFn (fun x => natToVal (g₁ x)) → PolyPureFn (fun x => natToVal (g₂ x)) →
      PolyPureFn (fun x => natToVal (g₁ x + g₂ x)) := fun {g₁ g₂} h₁ h₂ =>
    (polyPureFn_unaryAdd.comp (h₁.pair h₂)).of_eq fun x => by
      simpa [Val.fstVal, Val.sndVal] using iter_cons_bit_natToVal (g₁ x) (g₂ x)
  have hW : PolyPureFn (fun x => natToVal (W x)) := polyPureFn_size.comp hfb
  have hYmax : PolyPureFn (fun x => natToVal (Ymax x)) :=
    hPolyAdd polyPureFn_size (hPolyNat (hPolyAdd hW (polyPureFn_const (natToVal 1))) j)
  have hSmax : PolyPureFn (fun x => natToVal (Smax x)) :=
    ((polyPureFn_unaryPoly ce de).comp hYmax).of_eq fun x => by simp [Smax]
  have hTmax : PolyPureFn (fun x => natToVal (Tmax x)) := hPolyNat hSmax 4
  have hCap : PolyPureFn (fun x => natToVal (Cap x)) :=
    hPolyAdd (polyPureFn_const (natToVal 2))
      (hPolyNat (hPolyAdd (hPolyAdd (hPolyAdd (polyPureFn_const (natToVal (encodeOExpr e).size))
        hYmax) hSmax) (polyPureFn_const (natToVal 10))) (40 * e.depth))
  have hred : PolyPureFn red :=
    ((polyPureFn_const (encodeOExpr e)).pair polyPureFn_id).pair ((hTmax.pair hCap).pair hfb)
  refine ⟨red, hred, fun x => Bool.eq_iff_iff.mpr ?_⟩
  have huniv : univSigmaLang A j (red x) = true ↔
      altQuantPred (univBasePred A j) j (W x) (red x) := by
    classical simp [univSigmaLang, red, W, Val.sndVal]
  rw [huniv]; have hpos : 1 ≤ cw * (x.size + 1) ^ dw := Nat.mul_pos hcw (Nat.one_le_pow dw _ (by omega))
  have hWge : cw * (x.size + 1) ^ dw ≤ W x := by simp [W, natToVal_size]; omega
  rw [hBspec x, hB₁spec x (W x) hpos hWge]
  exact (altQuantPred_congr_root j (univBasePred A j) B₁ (W x) (red x) x fun y hy hsz => by
    have hsim : univBasePred A j y = B₁ (replaceRoot j x y) := by
      unfold univBasePred; rw [hy]; simp only [red, Val.fstVal, Val.sndVal]; obtain ⟨s, hs⟩ := he (replaceRoot j x y)
      have hsle : s ≤ Smax x := le_trans (execFuel_steps_le hs)
        (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by dsimp [Ymax]; omega) de))
      have hcaple : 2 + 40 * e.depth * ((encodeOExpr e).size + (replaceRoot j x y).size + s + 10) ≤
          Cap x := by
        have h1 : (encodeOExpr e).size + (replaceRoot j x y).size + s + 10 ≤
            (encodeOExpr e).size + Ymax x + Smax x + 10 := by dsimp [Ymax]; omega
        have h2 := Nat.mul_le_mul_left (40 * e.depth) h1; dsimp [Cap]; omega
      have hTle : 4 * s ≤ Tmax x := by change 4 * s ≤ 4 * Smax x; omega
      have huv := univEvalVal_simulates hs hTle hcaple; simp only [univEvalBool, huv, Val.toBool]
      cases B₁ (replaceRoot j x y) <;> rfl
    exact hsim).symm

/-! ## Section 5: Generalized Difference Hierarchies (`DIFF_k`, Hausdorff Normal Form, Complete Languages) -/

/-- Generalized `k`-th level of the Difference Hierarchy `DIFF_k(𝒞)` over an arbitrary language class `𝒞`:
`DIFF_0(𝒞) = {∅}` and `DIFF_{k+1}(𝒞) = { L₁ \ L₂ | L₁ ∈ 𝒞, L₂ ∈ DIFF_k(𝒞) }`. -/
def InDiffK (𝒞 : Lang → Prop) : ℕ → Lang → Prop
  | 0, L => ∀ x : Val, L x = false
  | k + 1, L => ∃ L₁ L₂ : Lang, 𝒞 L₁ ∧ InDiffK 𝒞 k L₂ ∧ ∀ x : Val, L x = (L₁ x && !L₂ x)

/-- Complementary `k`-th level `co-DIFF_k(𝒞)`. -/
def InCoDiffK (𝒞 : Lang → Prop) (k : ℕ) (L : Lang) : Prop :=
  InDiffK 𝒞 k (compLang L)

/-- Extensionality for `InDiffK`. -/
theorem inDiffK_of_eq {𝒞 : Lang → Prop} {k : ℕ} {L₁ L₂ : Lang}
    (h : InDiffK 𝒞 k L₁) (heq : ∀ x, L₁ x = L₂ x) : InDiffK 𝒞 k L₂ := by
  have hf : L₁ = L₂ := funext heq; rwa [← hf]

/-- Base level identity: `DIFF_1(𝒞) = 𝒞`. -/
theorem inDiffK_one_iff (𝒞 : Lang → Prop) (L : Lang) : InDiffK 𝒞 1 L ↔ 𝒞 L := by
  constructor
  · rintro ⟨L₁, L₂, h₁, h₂, heq⟩; have hf : L₁ = L := funext fun x => by simp [heq x, h₂ x]
    rwa [← hf]
  · intro hL; exact ⟨L, fun _ => false, hL, fun _ => rfl, fun x => by simp⟩

/-- Alternating Boolean difference evaluator `b₀ ∧ ¬(b₁ ∧ ¬(b₂ ∧ ...))`. -/
def altDiff : List Bool → Bool
  | [] => false
  | b :: bs => b && !altDiff bs

/-- Prefix-conjunction normalizer converting any Boolean list into a descending chain with identical `altDiff`. -/
def prefixAnds : List Bool → List Bool
  | [] => []
  | b :: bs => b :: (prefixAnds bs).map (b && ·)

/-- Suffix-disjunction normalizer converting any Boolean list into a descending chain `c_i = ⋁_{r ≥ i} bs[r]`. -/
def suffixOrs : List Bool → List Bool
  | [] => []
  | b :: bs =>
    match suffixOrs bs with
    | [] => [b]
    | c :: cs => (b || c) :: c :: cs

/-- Parity-uniform Boolean-hierarchy tuple evaluator `bhEval bs := altDiff (suffixOrs bs)`. -/
def bhEval (bs : List Bool) : Bool := altDiff (suffixOrs bs)

/-- `suffixOrs` preserves length. -/
@[simp] theorem suffixOrs_length (bs : List Bool) : (suffixOrs bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [suffixOrs]
    cases h : suffixOrs bs with
    | nil => rw [h] at ih; simp only [List.length_nil] at ih; simp [← ih]
    | cons c cs => rw [h] at ih; simpa using ih

/-- `altDiff` is invariant under `prefixAnds`. -/
theorem altDiff_prefixAnds (bs : List Bool) : altDiff (prefixAnds bs) = altDiff bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp [prefixAnds, altDiff]
    · have hmap : (prefixAnds bs).map (true && ·) = prefixAnds bs := by
        induction prefixAnds bs with
        | nil => rfl
        | cons x xs ihx => simp [ihx]
      simp [prefixAnds, altDiff, hmap, ih]

/-- Appending `false` to `altDiff` leaves its value unchanged. -/
theorem altDiff_append_false (cs : List Bool) : altDiff (cs ++ [false]) = altDiff cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [altDiff, ih]

/-- Evaluating `altDiff` on `n + 1` copies of `true` yields `decide (n % 2 = 0)`. -/
theorem altDiff_replicate_true (n : ℕ) :
    altDiff (List.replicate (n + 1) true) = decide (n % 2 = 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, altDiff, ih]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod]

/-- Appending `false` commutes with `suffixOrs`. -/
theorem suffixOrs_append_false (bs : List Bool) :
    suffixOrs (bs ++ [false]) = suffixOrs bs ++ [false] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, suffixOrs, ih]
    cases bs with
    | nil => simp [suffixOrs]
    | cons b' rest =>
      cases h : suffixOrs (b' :: rest) with
      | nil => have := suffixOrs_length (b' :: rest); rw [h] at this; simp at this
      | cons c cs => simp

/-- Appending `true` collapses `suffixOrs` to all-`true`. -/
theorem suffixOrs_append_true (bs : List Bool) :
    suffixOrs (bs ++ [true]) = List.replicate (bs.length + 1) true := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, suffixOrs, ih, List.replicate_succ, List.length_cons, Bool.or_true]

/-- **Parity-Uniform Peeling Identity 1:** `bhEval (bs ++ [false]) = bhEval bs`. -/
theorem bhEval_append_false (bs : List Bool) : bhEval (bs ++ [false]) = bhEval bs := by
  simp [bhEval, suffixOrs_append_false, altDiff_append_false]

/-- **Parity-Uniform Peeling Identity 2:** `bhEval (bs ++ [true]) = decide (bs.length % 2 = 0)`. -/
theorem bhEval_append_true (bs : List Bool) :
    bhEval (bs ++ [true]) = decide (bs.length % 2 = 0) := by
  simp [bhEval, suffixOrs_append_true, altDiff_replicate_true]

/-- `suffixOrs` is the identity on any descending Boolean chain (`b_{i+1} = true → b_i = true`). -/
theorem suffixOrs_eq_of_descending : ∀ (bs : List Bool),
    (∀ i, i + 1 < bs.length → bs.getD (i + 1) false = true → bs.getD i false = true) →
    suffixOrs bs = bs := by
  intro bs
  induction bs with
  | nil => intro _; rfl
  | cons b bs ih =>
    intro hdesc
    cases bs with
    | nil => rfl
    | cons b' rest =>
      have ih' : suffixOrs (b' :: rest) = b' :: rest := ih fun i hi hb =>
        hdesc (i + 1) (by simpa using hi) hb
      have h0 : b' = true → b = true := hdesc 0 (by simp)
      change (match suffixOrs (b' :: rest) with | [] => [b] | c :: cs => (b || c) :: c :: cs) = _
      rw [ih']
      cases hb' : b' with
      | false => simp
      | true => simp [h0 hb']

/-- `InDiffK 𝒞 k L` equals evaluating `altDiff` on a `k`-element list of languages in `𝒞`. -/
theorem inDiffK_iff_list (𝒞 : Lang → Prop) : ∀ (k : ℕ) (L : Lang),
    InDiffK 𝒞 k L ↔ ∃ Ls : List Lang, Ls.length = k ∧ (∀ M ∈ Ls, 𝒞 M) ∧
      ∀ x : Val, L x = altDiff (Ls.map (fun M => M x)) := by
  intro k
  induction k with
  | zero =>
    intro L; constructor
    · intro h; exact ⟨[], rfl, fun _ hm => by simp at hm, h⟩
    · rintro ⟨Ls, hlen, _, heq⟩ x
      cases Ls with
      | nil => exact heq x
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro L; constructor
    · rintro ⟨L₁, L₂, h₁, h₂, heq⟩; obtain ⟨Ls, hlen, hmem, hL₂⟩ := (ih L₂).mp h₂
      refine ⟨L₁ :: Ls, by simp [hlen], fun M hM => ?_, fun x => by simp [heq x, hL₂ x, altDiff]⟩
      simp only [List.mem_cons] at hM; rcases hM with rfl | hM; exact h₁; exact hmem M hM
    · rintro ⟨Ls, hlen, hmem, heq⟩
      cases Ls with
      | nil => simp at hlen
      | cons L₁ rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        refine ⟨L₁, fun x => altDiff (rest.map (fun M => M x)),
          hmem L₁ (by simp), (ih _).mpr ⟨rest, hlen, fun M hM => hmem M (by simp [hM]), fun _ => rfl⟩,
          fun x => by simpa [altDiff] using heq x⟩

/-- **Hausdorff Descending-Chain Normal Form (`inDiffK_iff_descending_chain`):** for any class `𝒞`
closed under conjunction, `InDiffK 𝒞 k L` holds iff `L` is the alternating difference of a descending
chain `L₀ ⊇ L₁ ⊇ ... ⊇ L_{k-1}` of `k` languages in `𝒞`. -/
theorem inDiffK_iff_descending_chain {𝒞 : Lang → Prop}
    (hand : ∀ {M₁ M₂}, 𝒞 M₁ → 𝒞 M₂ → 𝒞 (fun x => M₁ x && M₂ x)) (k : ℕ) (L : Lang) :
    InDiffK 𝒞 k L ↔
      ∃ Ls : List Lang, Ls.length = k ∧ (∀ M ∈ Ls, 𝒞 M) ∧
        (∀ i, i + 1 < k → ∀ x : Val,
          (Ls.getD (i + 1) (fun _ => false)) x = true → (Ls.getD i (fun _ => false)) x = true) ∧
        ∀ x : Val, L x = altDiff (Ls.map (fun M => M x)) := by
  rw [inDiffK_iff_list]
  constructor
  · rintro ⟨Ms, hlen, hmem, heq⟩
    have hbuild : ∀ (acc : Lang) (Ns : List Lang), 𝒞 acc → (∀ M ∈ Ns, 𝒞 M) →
        ∃ Ls : List Lang, Ls.length = Ns.length ∧ (∀ M ∈ Ls, 𝒞 M) ∧
          (∀ M ∈ Ls, ∀ x, M x = true → acc x = true) ∧
          (∀ i, i + 1 < Ls.length → ∀ x,
            (Ls.getD (i + 1) (fun _ => false)) x = true → (Ls.getD i (fun _ => false)) x = true) ∧
          ∀ x, Ls.map (fun M => M x) = (prefixAnds (Ns.map (fun M => M x))).map (acc x && ·) := by
      intro acc Ns
      induction Ns generalizing acc with
      | nil => intro _ _; exact ⟨[], rfl, fun _ h => by simp at h, fun _ h => by simp at h,
          fun _ h => by simp at h, fun _ => rfl⟩
      | cons N rest ihr =>
        intro hacc hNs; let acc' : Lang := fun x => acc x && N x
        have hacc' : 𝒞 acc' := hand hacc (hNs N (by simp))
        obtain ⟨Ls', hlen', hmem', hsub', hdesc', hmap'⟩ :=
          ihr acc' hacc' fun M hM => hNs M (by simp [hM])
        refine ⟨acc' :: Ls', by simp [hlen'], ?_, ?_, ?_, ?_⟩
        · intro M hM; simp only [List.mem_cons] at hM; rcases hM with rfl | hM; exact hacc'; exact hmem' M hM
        · intro M hM x hx; simp only [List.mem_cons] at hM; rcases hM with rfl | hM
          · simp [acc'] at hx; exact hx.1
          · have h1 := hsub' M hM x hx; simp [acc'] at h1; exact h1.1
        · intro i hi x hx
          cases i with
          | zero =>
            cases Ls' with
            | nil => simp at hi
            | cons M₀ rest' => exact hsub' M₀ (by simp) x hx
          | succ i => exact hdesc' i (by simpa using hi) x hx
        · intro x; simp only [List.map_cons, prefixAnds, hmap' x, List.map_map]
          congr 1; apply List.map_congr_left; intro b _; simp [acc', Bool.and_assoc]
    cases Ms with
    | nil => simp only [List.length_nil] at hlen; exact ⟨[], hlen, fun _ h => by simp at h, fun _ hi => by omega, heq⟩
    | cons M₀ rest =>
      obtain ⟨Ls', hlen', hmem', hsub', hdesc', hmap'⟩ :=
        hbuild M₀ rest (hmem M₀ (by simp)) (fun M hM => hmem M (by simp [hM]))
      refine ⟨M₀ :: Ls', by simpa [hlen'] using hlen, ?_, ?_, ?_⟩
      · intro M hM; simp only [List.mem_cons] at hM; rcases hM with rfl | hM
        · exact hmem M (by simp)
        · exact hmem' M hM
      · intro i hi x hx
        cases i with
        | zero =>
          cases Ls' with
          | nil => simp at hlen hlen'; omega
          | cons M₁ _ => exact hsub' M₁ (by simp) x hx
        | succ i => exact hdesc' i (by simp only [List.length_cons] at hlen; omega) x hx
      · intro x; rw [heq x, ← altDiff_prefixAnds]; simp [prefixAnds, hmap' x]
  · rintro ⟨Ls, hlen, hmem, _, heq⟩; exact ⟨Ls, hlen, hmem, heq⟩

/-- Canonical `≤_m^p`-complete `k`-tuple language `L_{k,j}^A` for `DIFF_k(Σ_j^{P,A})`. -/
noncomputable def diffCompleteLang (A : Oracle) (j k : ℕ) (x : Val) : Bool :=
  bhEval ((valToTuple k x).map (univSigmaLang A j))

/-- Canonical `≤_m^p`-complete `k`-tuple language `co-L_{k,j}^A` for `co-DIFF_k(Σ_j^{P,A})`. -/
noncomputable def coDiffCompleteLang (A : Oracle) (j k : ℕ) : Lang :=
  compLang (diffCompleteLang A j k)

/-- Membership: `diffCompleteLang A j k ∈ DIFF_k(Σ_j^{P,A})`. -/
theorem diffCompleteLang_mem (A : Oracle) (j k : ℕ) :
    InDiffK (InSigmaP A j) k (diffCompleteLang A j k) := by
  let S : ℕ → Lang := fun r x =>
    ((valToTuple k x).drop r).any (univSigmaLang A j)
  have hS : ∀ r, InSigmaP A j (S r) := by
    intro r
    have hgen : ∀ (m : ℕ) (f : Val → Val), PolyPureFn f →
        InSigmaP A j (fun x => (valToTuple m (f x)).any (univSigmaLang A j)) := by
      intro m
      induction m with
      | zero => intro f _; exact inSigmaP_const A j false
      | succ m ih =>
        intro f hf
        have h1 : InSigmaP A j (fun x => univSigmaLang A j (f x).fstVal) :=
          inSigmaP_comp (univSigmaLang_mem A j) (PolyPureFn.toPolyOProg (polyPureFn_fst.comp hf) A)
        have h2 := ih (fun x => (f x).sndVal) (polyPureFn_snd.comp hf)
        exact inSigmaP_of_eq (inSigmaP_or h1 h2) fun x => by simp [valToTuple]
    have hdrop : ∀ (k r : ℕ) (v : Val),
        (valToTuple k v).drop r = valToTuple (k - r) (Val.sndVal^[r] v) := by
      intro k r
      induction r generalizing k with
      | zero => intro v; simp
      | succ r ih =>
        intro v; cases k with
        | zero => simp [valToTuple]
        | succ k =>
          simp only [valToTuple, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub,
            Function.iterate_succ_apply]
          exact ih k v.sndVal
    have hsndIter : PolyPureFn (Val.sndVal^[r]) := by
      induction r with
      | zero => exact polyPureFn_id
      | succ r ih => exact ih.comp polyPureFn_snd
    exact inSigmaP_of_eq (hgen (k - r) (Val.sndVal^[r]) hsndIter) fun x => by simp [S, hdrop]
  have hsuf : ∀ (bs : List Bool),
      suffixOrs bs = (List.range bs.length).map (fun r => (bs.drop r).any id) := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      have htail : (List.range bs.length).map ((fun r => ((b :: bs).drop r).any id) ∘ Nat.succ) =
          suffixOrs bs := by rw [ih]; rfl
      rw [htail]
      cases h : suffixOrs bs with
      | nil => have := suffixOrs_length bs; rw [h] at this; cases bs <;> simp_all [suffixOrs]
      | cons c cs =>
        have hc : c = bs.any id := by
          have h0 := congrArg List.head? h; rw [ih] at h0
          cases bs with
          | nil => simp at h0
          | cons b' bs' =>
            simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.head?_cons,
              Option.some.injEq, List.drop_zero, List.any_cons, id_eq] at h0
            exact h0.symm
        simp [suffixOrs, h, hc]
  rw [inDiffK_iff_list]
  refine ⟨(List.range k).map S, by simp, fun M hM => ?_, fun x => ?_⟩
  · simp only [List.mem_map] at hM; rcases hM with ⟨r, _, rfl⟩; exact hS r
  · simp only [diffCompleteLang, bhEval, hsuf, List.length_map, valToTuple_length, List.map_map]
    congr 1; apply List.map_congr_left; intro r _
    simp [S, Function.comp_def, ← List.map_drop, List.any_map]

/-- Hardness: every `L ∈ DIFF_k(Σ_j^{P,A})` reduces to `diffCompleteLang A j k` via a `PolyPureFn`. -/
theorem diffCompleteLang_hard (A : Oracle) (j k : ℕ) {L : Lang}
    (hL : InDiffK (InSigmaP A j) k L) :
    PolyPureReduces L (diffCompleteLang A j k) := by
  obtain ⟨Ls, hlen, hmem, hdesc, heq⟩ :=
    (inDiffK_iff_descending_chain (fun h₁ h₂ => inSigmaP_and h₁ h₂) k L).mp hL
  have hreds : ∀ Ms : List Lang, (∀ M ∈ Ms, InSigmaP A j M) →
      ∃ fs : List (Val → Val), fs.length = Ms.length ∧
        PolyPureFn (fun x => listToVal (fs.map (· x))) ∧
        ∀ x, (fs.map (fun f => univSigmaLang A j (f x))) = Ms.map (· x) := by
    intro Ms
    induction Ms with
    | nil => intro _; exact ⟨[], rfl, polyPureFn_const .nil, fun _ => rfl⟩
    | cons M rest ih =>
      intro hMs; obtain ⟨f, hf, hfeq⟩ := univSigmaLang_hard A j (hMs M (by simp))
      obtain ⟨fs, hflen, hfp, hfseq⟩ := ih fun N hN => hMs N (by simp [hN])
      exact ⟨f :: fs, by simp [hflen], hf.pair hfp, fun x => by simp [hfeq x, hfseq x]⟩
  obtain ⟨fs, hflen, hfp, hfeq⟩ := hreds Ls hmem
  refine ⟨fun x => listToVal (fs.map (· x)), hfp, fun x => ?_⟩
  rw [heq x]
  have hv : valToTuple k (listToVal (fs.map (· x))) = fs.map (· x) :=
    valToTuple_listToVal (k := k) (by simp [hflen, hlen])
  have hm : (fs.map (· x)).map (univSigmaLang A j) = Ls.map (· x) := by rw [List.map_map]; exact hfeq x
  simp only [diffCompleteLang, bhEval, hv, hm]; rw [suffixOrs_eq_of_descending (Ls.map (· x))]
  intro i hi hbi
  have hi' : i + 1 < k := by simpa [hlen] using hi
  have hg : ∀ (r : ℕ), r < Ls.length →
      (Ls.map (· x)).getD r false = (Ls.getD r (fun _ => false)) x := by
    intro r hr; simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr]
  rw [hg (i + 1) (by omega)] at hbi; rw [hg i (by omega)]; exact hdesc i hi' x hbi

/-- `coDiffCompleteLang A j k` is `≤_m^p`-complete for `co-DIFF_k(Σ_j^{P,A})`. -/
theorem coDiffCompleteLang_complete (A : Oracle) (j k : ℕ) :
    InCoDiffK (InSigmaP A j) k (coDiffCompleteLang A j k) ∧
    ∀ L : Lang, InCoDiffK (InSigmaP A j) k L → PolyPureReduces L (coDiffCompleteLang A j k) := by
  refine ⟨by simpa [InCoDiffK, coDiffCompleteLang] using diffCompleteLang_mem A j k, fun L hL => ?_⟩
  obtain ⟨f, hf, hfeq⟩ := diffCompleteLang_hard A j k hL
  refine ⟨f, hf, fun x => ?_⟩
  have h := hfeq x; simp only [compLang, coDiffCompleteLang] at h ⊢
  cases h1 : L x <;> cases h2 : diffCompleteLang A j k (f x) <;> simp_all

/-- `InDiffK 𝒞 k` is closed under conjunction with a single base language in `𝒞`. -/
theorem inDiffK_and_base {𝒞 : Lang → Prop}
    (hand : ∀ {M₁ M₂}, 𝒞 M₁ → 𝒞 M₂ → 𝒞 (fun x => M₁ x && M₂ x))
    {k : ℕ} {L₁ M : Lang} (h₁ : 𝒞 L₁) (hM : InDiffK 𝒞 k M) :
    InDiffK 𝒞 k (fun x => L₁ x && M x) := by
  cases k with
  | zero => intro x; simp [hM x]
  | succ k =>
    rcases hM with ⟨M₁, M₂, hM₁, hM₂, heq⟩
    exact ⟨fun x => L₁ x && M₁ x, M₂, hand h₁ hM₁, hM₂, fun x => by simp [heq x, Bool.and_assoc]⟩

/-- Monotonicity: `DIFF_k(𝒞) ⊆ DIFF_{k+1}(𝒞)` whenever `(fun _ => false) ∈ 𝒞`. -/
theorem inDiffK_mono_succ {𝒞 : Lang → Prop} (hf : 𝒞 (fun _ => false)) :
    ∀ {k : ℕ} {L : Lang}, InDiffK 𝒞 k L → InDiffK 𝒞 (k + 1) L := by
  intro k
  induction k with
  | zero => intro L hL; exact ⟨fun _ => false, fun _ => false, hf, fun _ => rfl, fun x => by simp [hL x]⟩
  | succ k ih => intro L ⟨L₁, L₂, h₁, h₂, heq⟩; exact ⟨L₁, L₂, h₁, ih h₂, heq⟩

/-- Cross-inclusion: `co-DIFF_k(𝒞) ⊆ DIFF_{k+1}(𝒞)` whenever `(fun _ => true) ∈ 𝒞`. -/
theorem inCoDiffK_subset_inDiffK_succ {𝒞 : Lang → Prop} (ht : 𝒞 (fun _ => true))
    {k : ℕ} {L : Lang} (hL : InCoDiffK 𝒞 k L) : InDiffK 𝒞 (k + 1) L :=
  ⟨fun _ => true, compLang L, ht, hL, fun x => by simp [compLang]⟩

/-- `InPQueryFixed A B k` is closed under complement. -/
theorem inPQueryFixed_not {A B : Oracle} :
    ∀ {k : ℕ} {L : Lang}, InPQueryFixed A B k L → InPQueryFixed A B k (compLang L) := by
  intro k
  induction k with
  | zero => intro L hL; exact inPA_not hL
  | succ k ih =>
    intro L ⟨qry, Lt, Lf, hq, ht, hf, heq⟩
    refine ⟨qry, compLang Lt, compLang Lf, hq, ih ht, ih hf, fun x => ?_⟩
    simp only [compLang, heq x]; cases B (qry x) <;> rfl

/-- Constant languages belong to `InPQueryFixed A B k`. -/
theorem inPQueryFixed_const (A B : Oracle) (b : Bool) :
    ∀ k : ℕ, InPQueryFixed A B k (fun _ => b) := by
  intro k
  induction k with
  | zero => exact inPA_const A b
  | succ k ih =>
    exact ⟨fun _ => .nil, fun _ => b, fun _ => b, (polyPureFn_const .nil).toPolyOProg A, ih, ih,
      fun _ => by cases B .nil <;> rfl⟩

/-- Every language in `DIFF_k(Σ_j^{P,A})` is decided with at most `k` queries to `univSigmaLang A j`. -/
theorem inDiffK_subset_inPQueryFixed (A : Oracle) (j : ℕ) :
    ∀ {k : ℕ} {L : Lang}, InDiffK (InSigmaP A j) k L →
      InPQueryFixed A (univSigmaLang A j) k L := by
  intro k
  induction k with
  | zero => intro L hL; exact inPA_of_eq (inPA_const A false) fun x => (hL x).symm
  | succ k ih =>
    intro L ⟨L₁, L₂, h₁, h₂, heq⟩; obtain ⟨f, hf, hfeq⟩ := univSigmaLang_hard A j h₁
    refine ⟨f, compLang L₂, fun _ => false, hf.toPolyOProg A,
      inPQueryFixed_not (ih h₂), inPQueryFixed_const A _ false k, fun x => ?_⟩
    rw [heq x, ← hfeq x]; cases L₁ x <;> simp [compLang]

/-- **Difference-Hierarchy Inclusion Chain (`diff_hierarchy_inclusion_chain`):**
`DIFF_k(Σ_j^{P,A}) ∪ co-DIFF_k(Σ_j^{P,A}) ⊆ DIFF_{k+1}(Σ_j^{P,A}) ∩ co-DIFF_{k+1}(Σ_j^{P,A})`
and `DIFF_k(Σ_j^{P,A}) ∪ co-DIFF_k(Σ_j^{P,A}) ⊆ P^{Σ_j^{P,A}[k]} ⊆ Δ_{j+1}^{P,A}`. -/
theorem diff_hierarchy_inclusion_chain (A : Oracle) (j k : ℕ) (L : Lang)
    (hL : InDiffK (InSigmaP A j) k L ∨ InCoDiffK (InSigmaP A j) k L) :
    (InDiffK (InSigmaP A j) (k + 1) L ∧ InCoDiffK (InSigmaP A j) (k + 1) L) ∧
    InPQueryConst A (InSigmaP A j) k L ∧
    InDeltaP A (j + 1) L := by
  have ht := inSigmaP_const A j true; have hf := inSigmaP_const A j false
  have h1 : InDiffK (InSigmaP A j) (k + 1) L ∧ InCoDiffK (InSigmaP A j) (k + 1) L := by
    rcases hL with h | h
    · exact ⟨inDiffK_mono_succ hf h,
        inCoDiffK_subset_inDiffK_succ ht (by simpa [InCoDiffK] using h)⟩
    · exact ⟨inCoDiffK_subset_inDiffK_succ ht h, inDiffK_mono_succ hf h⟩
  have h2 : InPQueryConst A (InSigmaP A j) k L := by
    refine ⟨univSigmaLang A j, univSigmaLang_mem A j, ?_⟩
    rcases hL with h | h
    · exact inDiffK_subset_inPQueryFixed A j h
    · simpa [compLang_compLang] using inPQueryFixed_not (inDiffK_subset_inPQueryFixed A j h)
  exact ⟨h1, h2, inPQueryConst_subset_inDeltaP h2⟩

/-- **Upward Difference-Hierarchy Collapse (`diff_hierarchy_upward_collapse`):** for any class `𝒞`
closed under `fun _ => false`, `fun _ => true`, and `&&`, if `DIFF_k(𝒞) = co-DIFF_k(𝒞)`, then for
every `m ≥ k`, `DIFF_m(𝒞) = co-DIFF_m(𝒞) = DIFF_k(𝒞)`. -/
theorem diff_hierarchy_upward_collapse {𝒞 : Lang → Prop}
    (hf : 𝒞 (fun _ => false)) (ht : 𝒞 (fun _ => true))
    (hand : ∀ {M₁ M₂}, 𝒞 M₁ → 𝒞 M₂ → 𝒞 (fun x => M₁ x && M₂ x))
    {k : ℕ} (hcol : ∀ L : Lang, InDiffK 𝒞 k L ↔ InCoDiffK 𝒞 k L) :
    ∀ m : ℕ, k ≤ m → ∀ L : Lang,
      (InDiffK 𝒞 m L ↔ InDiffK 𝒞 k L) ∧ (InCoDiffK 𝒞 m L ↔ InDiffK 𝒞 k L) := by
  intro m hm
  induction hm with
  | refl => intro L; exact ⟨Iff.rfl, (hcol L).symm⟩
  | @step m hkm ih =>
    have hstep : ∀ L : Lang, InDiffK 𝒞 (m + 1) L → InDiffK 𝒞 k L := by
      rintro L ⟨L₁, L₂, h₁, h₂, heq⟩; have h₂c : InDiffK 𝒞 k (compLang L₂) := (hcol L₂).mp ((ih L₂).1.mp h₂)
      exact inDiffK_of_eq (inDiffK_and_base hand h₁ h₂c) fun x => by simp [heq x, compLang]
    have hmono : ∀ L : Lang, InDiffK 𝒞 k L → InDiffK 𝒞 (m + 1) L := fun L h =>
      inDiffK_mono_succ hf ((ih L).1.mpr h)
    intro L
    refine ⟨⟨hstep L, hmono L⟩, ⟨fun h => (hcol L).mpr (hstep (compLang L) h),
      fun h => inCoDiffK_subset_inDiffK_succ ht (by simpa [InCoDiffK] using (ih L).1.mpr h)⟩⟩

end PNP.BCO93DiffHierarchyOverPHCore




