/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stockmeyer (1976) Concrete Three-Way Polynomial-Time Hierarchy (`Δ_k^P`, `Σ_k^P`, `Π_k^P`)

This module establishes the concrete clocked oracle-transducer foundation and the complete
three-way inclusion and closure lattice from Larry J. Stockmeyer, *"The polynomial-time
hierarchy"*, *Theoretical Computer Science* **3**(1):1–22 (October 1976),
`doi:10.1016/0304-3975(76)90061-x`, Section 3 (Theorem 3.1).

## Architecture

1. **Words, Languages, Self-Delimiting Pairing, and Polynomial Bounds (Section 1):**
   - Binary words `Word := List Bool`, oracles `Oracle := Word → Bool`, languages
     `Lang := Word → Bool`, Boolean operations (`compLang`, `unionLang`, `interLang`, `diffLang`),
     and tagged disjoint union `disjointUnionLang`.
   - 2-bit-escaped self-delimiting pairing `pairWord x w := escapeWord x ++ [true, true] ++ w`
     with exact linear-scan inverse `unpairWord` (`unpairWord_pairWord`, `unpairWord_sound`,
     `pairWord_injective`) and fixed-arity tuple packing `packTuple` / `unpackTuple`.
   - Explicit polynomial bounds `PolyBound` (`coeff * (n + 1) ^ deg`), closed under addition,
     multiplication, and composition (`PolyBound.eval_comp_le`).
2. **Concrete Clocked Oracle Transducers (`OracleProg`, `runProg`) (Section 2):**
   - Countable syntactic oracle-program AST `OracleProg` (`DecidableEq`, `Repr`) with explicit
     total operational semantics `runProg` recording output word `val`, step count `steps`, peak
     intermediate word width `maxSpace`, and ordered query trace `queries`.
   - Core resource invariants: `runProg_steps_pos`, `runProg_val_length_le`, `runProg_maxSpace_le`,
     `runProg_query_length_le`, `runProg_maxQueryLen_le`, `runProg_queryCount_le`,
     `runProg_oracleFree_eq`, and `runProg_oracle_congr`.
   - Countability of `OracleProg` (`encodeProgNat_injective`) and diagonalization non-vacuity
     (`exists_lang_not_inPOracle`, `exists_lang_not_inP`).
3. **Complexity Classes (`P^A`, `NP^A`, `co-NP^A`) and Reducibilities (`≤_m^p`, `≤_{tt}^p`,
   `≤_T^p`) (Section 3):**
   - `PolyTimeFn`, `InPOracle`, `InP`, `InNPOracle`, `InNP`, `InCoNPOracle`, `InCoNP`.
   - Reusable polynomial-time unary-clock builder `polyUnaryProg` and word-reversal program
     `wordRevProg`.
   - Many-one (`PolyManyOneRed`), non-adaptive truth-table (`PolyTruthTableRed`), and adaptive
     Turing (`PolyTuringRed`) polynomial-time reducibilities with `≤_m^p ⇒ ≤_{tt}^p ⇒ ≤_T^p`.
4. **Syntactic Oracle Transformations (`inlineOracle`, `negateOracle`) & Closure (Section 4):**
   - Exact syntactic oracle inlining (`runProg_inlineOracle`), establishing `P^{P^A} = P^A`
     (`inPOracle_trans`) and `NP^{P^A} = NP^A` (`inNPOracle_of_inPOracle`).
   - Oracle-negation invariance (`inPOracle_comp_iff`, `inNPOracle_comp_iff`).
   - Full closure of `P^A` under `¬`, `∪`, `∩`, `\`, `⊕`, `≤_m^p`, `≤_{tt}^p`, `≤_T^p`, and of
     `NP^A` under `∪`, `∩`, `⊕`, `≤_m^p`.
5. **Stockmeyer's Three-Way Inductive Hierarchy & Theorem 3.1 Lattice (Section 5):**
   - Exact inductive definitions `InSigmaP`, `InPiP`, `InDeltaP`, and `InPH`.
   - Complete lattice `Σ_k^P ∪ Π_k^P ⊆ Δ_{k+1}^P ⊆ Σ_{k+1}^P ∩ Π_{k+1}^P`, base identities
     `Σ_0^P = Π_0^P = Δ_0^P = Δ_1^P = P`, `Σ_1^P = NP`, `Π_1^P = co-NP`, oracle-negation
     invariance `P^{Σ_k^P} = P^{Π_k^P}` and `NP^{Σ_k^P} = NP^{Π_k^P}`, `Δ_k^P` closure under
     `¬`, `∪`, `∩`, `≤_m^p`, `≤_{tt}^p`, `≤_T^p`, `Σ_k^P`/`Π_k^P` closure under `∪`, `∩`, `⊕`,
     `≤_m^p`, and `PH` closure under all Boolean operations and `≤_T^p`.
-/

set_option autoImplicit false

namespace PNP.Stockmeyer76ThreeWayPHCore

/-! ## Section 1: Words, Languages, Self-Delimiting Pairing, and Polynomial Bounds -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- An oracle is a total Boolean predicate on binary words. -/
abbrev Oracle := Word → Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang := Word → Bool

/-- The constant-`false` empty oracle. -/
def emptyOracle : Oracle := fun _ => false

/-- Decodes the Boolean truth value of a word by reading its leading bit (`false` on `[]`). -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `wordToBool` recovers the Boolean of any singleton word `[b]`. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- Pointwise Boolean complement of a language. -/
def compLang (L : Lang) : Lang := fun x => !L x

/-- Pointwise Boolean union of two languages. -/
def unionLang (L₁ L₂ : Lang) : Lang := fun x => L₁ x || L₂ x

/-- Pointwise Boolean intersection of two languages. -/
def interLang (L₁ L₂ : Lang) : Lang := fun x => L₁ x && L₂ x

/-- Pointwise set difference `L₁ \ L₂`. -/
def diffLang (L₁ L₂ : Lang) : Lang := fun x => L₁ x && !L₂ x

/-- Tagged disjoint union `L₁ ⊕ L₂`: `false :: x` queries `L₁ x`, `true :: x` queries `L₂ x`. -/
def disjointUnionLang (L₁ L₂ : Lang) : Lang
  | [] => false
  | false :: x => L₁ x
  | true :: x => L₂ x

/-- Double complement recovers the original language. -/
@[simp] theorem compLang_compLang (L : Lang) : compLang (compLang L) = L := by
  funext x
  simp [compLang]

/-- Left injection into `disjointUnionLang`. -/
@[simp] theorem disjointUnionLang_left (L₁ L₂ : Lang) (x : Word) :
    disjointUnionLang L₁ L₂ (false :: x) = L₁ x := rfl

/-- Right injection into `disjointUnionLang`. -/
@[simp] theorem disjointUnionLang_right (L₁ L₂ : Lang) (x : Word) :
    disjointUnionLang L₁ L₂ (true :: x) = L₂ x := rfl

/-- De Morgan law for `compLang` over `unionLang`. -/
theorem compLang_unionLang (L₁ L₂ : Lang) :
    compLang (unionLang L₁ L₂) = interLang (compLang L₁) (compLang L₂) := by
  funext x
  simp [compLang, unionLang, interLang]

/-- De Morgan law for `compLang` over `interLang`. -/
theorem compLang_interLang (L₁ L₂ : Lang) :
    compLang (interLang L₁ L₂) = unionLang (compLang L₁) (compLang L₂) := by
  funext x
  simp [compLang, unionLang, interLang]

/-- 2-bit escaping of a word (`false ↦ [false, false]`, `true ↦ [false, true]`), reserving
`[true, true]` as an unambiguous self-delimiting pair separator. -/
def escapeWord : Word → Word
  | [] => []
  | b :: bs => false :: b :: escapeWord bs

/-- `escapeWord w` has exact bit-length `2 * w.length`. -/
@[simp] theorem escapeWord_length (w : Word) : (escapeWord w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [escapeWord, List.length_cons, ih]
      omega

/-- Self-delimiting pairing of two binary words: `escapeWord x ++ [true, true] ++ w`. -/
def pairWord (x w : Word) : Word := escapeWord x ++ [true, true] ++ w

/-- Exact bit-length of `pairWord x w`: `2 * x.length + w.length + 2`. -/
@[simp] theorem pairWord_length (x w : Word) :
    (pairWord x w).length = 2 * x.length + w.length + 2 := by
  simp only [pairWord, List.length_append, escapeWord_length, List.length_cons, List.length_nil]
  omega

/-- Exact inverse parser for `pairWord`, reading 2-bit escaped pairs until `[true, true]`. -/
def unpairWord : Word → Option (Word × Word)
  | false :: b :: rest =>
      (unpairWord rest).map fun p => (b :: p.1, p.2)
  | true :: true :: rest => some ([], rest)
  | _ => none

/-- Round-trip law: `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x w : Word) :
    unpairWord (pairWord x w) = some (x, w) := by
  induction x with
  | nil => simp [pairWord, escapeWord, unpairWord]
  | cons b bs ih =>
      simp only [pairWord, escapeWord, List.cons_append, unpairWord] at ih ⊢
      rw [ih]
      rfl

/-- Soundness of `unpairWord`: `unpairWord xs = some (x, w)` implies `xs = pairWord x w`. -/
theorem unpairWord_sound {xs x w : Word} (h : unpairWord xs = some (x, w)) :
    xs = pairWord x w := by
  match xs with
  | [] => simp [unpairWord] at h
  | [b] => cases b <;> simp [unpairWord] at h
  | false :: b :: rest =>
      simp only [unpairWord] at h
      rcases hu : unpairWord rest with _ | ⟨a, r⟩
      · simp [hu] at h
      · simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hr := unpairWord_sound hu
        simp only [pairWord, escapeWord, List.cons_append]
        rw [hr]
        rfl
  | true :: false :: rest => simp [unpairWord] at h
  | true :: true :: rest =>
      simp only [unpairWord, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- Characterization of `unpairWord`: `unpairWord xs = some (x, w) ↔ xs = pairWord x w`. -/
theorem unpairWord_eq_some_iff (xs x w : Word) :
    unpairWord xs = some (x, w) ↔ xs = pairWord x w :=
  ⟨unpairWord_sound, fun h => h ▸ unpairWord_pairWord x w⟩

/-- Injectivity of `pairWord` in both coordinates. -/
theorem pairWord_injective {x₁ w₁ x₂ w₂ : Word}
    (h : pairWord x₁ w₁ = pairWord x₂ w₂) : x₁ = x₂ ∧ w₁ = w₂ := by
  have hu := congrArg unpairWord h
  simpa only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] using hu

/-- First projection of `unpairWord` (defaulting to `[]` on malformed inputs). -/
def fstWord (w : Word) : Word :=
  match unpairWord w with
  | some (a, _) => a
  | none => []

/-- Second projection of `unpairWord` (defaulting to `[]` on malformed inputs). -/
def sndWord (w : Word) : Word :=
  match unpairWord w with
  | some (_, b) => b
  | none => []

/-- `fstWord (pairWord x w) = x`. -/
@[simp] theorem fstWord_pairWord (x w : Word) : fstWord (pairWord x w) = x := by
  simp [fstWord]

/-- `sndWord (pairWord x w) = w`. -/
@[simp] theorem sndWord_pairWord (x w : Word) : sndWord (pairWord x w) = w := by
  simp [sndWord]

/-- Length of `fstWord w` never exceeds `w.length`. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  unfold fstWord
  cases hu : unpairWord w with
  | none => simp
  | some p =>
      rcases p with ⟨a, b⟩
      have hs := unpairWord_sound hu
      have hl := congrArg List.length hs
      simp only [pairWord_length] at hl
      dsimp only
      omega

/-- Length of `sndWord w` never exceeds `w.length`. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  unfold sndWord
  cases hu : unpairWord w with
  | none => simp
  | some p =>
      rcases p with ⟨a, b⟩
      have hs := unpairWord_sound hu
      have hl := congrArg List.length hs
      simp only [pairWord_length] at hl
      dsimp only
      omega

/-- Right-nested self-delimiting encoding of a list of words. -/
def packTuple : List Word → Word
  | [] => []
  | w :: ws => pairWord w (packTuple ws)

/-- Exact inverse decoder for a fixed-length `k`-tuple packed with `packTuple`. -/
def unpackTuple : Nat → Word → Option (List Word)
  | 0, [] => some []
  | 0, _ :: _ => none
  | k + 1, w =>
      (unpairWord w).bind fun p =>
        (unpackTuple k p.2).map fun rest => p.1 :: rest

/-- Round-trip law for `unpackTuple` on `packTuple`. -/
@[simp] theorem unpackTuple_packTuple (ws : List Word) :
    unpackTuple ws.length (packTuple ws) = some ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.length_cons, packTuple, unpackTuple, unpairWord_pairWord, Option.bind_some,
        ih, Option.map_some]

/-- Explicit monotone polynomial upper bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading multiplicative coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear bound `n ↦ n + 1`. -/
def PolyBound.lin : PolyBound := ⟨1, 1⟩

/-- Pointwise upper-bounding sum of two `PolyBound`s. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Exact product of two `PolyBound`s. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Upper-bounding composition of two `PolyBound`s (`p.eval (q.eval n) ≤ (p.comp q).eval n`). -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, q.deg * p.deg⟩

/-- Monotonicity of `PolyBound.eval` in the input length `n`. -/
theorem PolyBound.mono (p : PolyBound) {m n : Nat} (h : m ≤ n) :
    p.eval m ≤ p.eval n := by
  unfold PolyBound.eval
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) p.deg)

/-- Evaluation of `PolyBound.const c`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.const, PolyBound.eval]

/-- Evaluation of `PolyBound.lin`. -/
@[simp] theorem PolyBound.eval_lin (n : Nat) : PolyBound.lin.eval n = n + 1 := by
  simp [PolyBound.lin, PolyBound.eval]

/-- `p.eval n + q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_add (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.add PolyBound.eval
  have hp : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have hq : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  have h1 := Nat.mul_le_mul_left p.coeff hp
  have h2 := Nat.mul_le_mul_left q.coeff hq
  rw [Nat.add_mul]
  exact Nat.add_le_add h1 h2

/-- `p.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_add_left (p q : PolyBound) (n : Nat) :
    p.eval n ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.le_add_right _ _) (PolyBound.le_add p q n)

/-- `q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_add_right (p q : PolyBound) (n : Nat) :
    q.eval n ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.le_add_left _ _) (PolyBound.le_add p q n)

/-- Exact product formula `(p.mul q).eval n = p.eval n * q.eval n`. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  unfold PolyBound.mul PolyBound.eval
  rw [Nat.pow_add]
  ring

/-- Composition upper bound `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
theorem PolyBound.eval_comp_le (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.comp PolyBound.eval
  have hpow1 : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow q.deg (n + 1) (Nat.succ_pos n)
  have hbase : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hpow1 _
  have hpow := Nat.pow_le_pow_left hbase p.deg
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  calc p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
      ≤ p.coeff * ((q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg)) :=
        Nat.mul_le_mul_left _ hpow
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg) := by ring

/-! ## Section 2: Concrete Clocked Oracle Transducers (`OracleProg`, `runProg`) -/

/-- Countable syntactic language of clocked oracle word transducers.
Every constructor has explicit step cost, peak intermediate width (`maxSpace`), and query-trace
tracking under `runProg`. -/
inductive OracleProg : Type
  -- Emit a fixed literal word `w`.
  | const (w : Word)
  -- Return the input word unchanged.
  | id
  -- Prepend bit `b` to the output of `p`.
  | cons (b : Bool) (p : OracleProg)
  -- Return `[true]` if `p` outputs `[]`, else `[false]`.
  | isNil (p : OracleProg)
  -- Return the leading bit `[headD false]` of `p`'s output.
  | head (p : OracleProg)
  -- Drop the leading bit of `p`'s output.
  | tail (p : OracleProg)
  -- Boolean negation `[!(wordToBool (p x))]`.
  | notB (p : OracleProg)
  -- Boolean conjunction `[wordToBool (p x) && wordToBool (q x)]`.
  | andB (p q : OracleProg)
  -- 2-bit escape `escapeWord (p x)` for self-delimiting pairing.
  | escape (p : OracleProg)
  -- Word concatenation `(p x) ++ (q x)`.
  | append (p q : OracleProg)
  -- First component `fstWord (p x)` of a self-delimiting pair.
  | fst (p : OracleProg)
  -- Second component `sndWord (p x)` of a self-delimiting pair.
  | snd (p : OracleProg)
  -- Exact word equality test `[p x == q x]`.
  | eqWord (p q : OracleProg)
  -- Length comparison `[|(p x)| ≤ |(q x)|]`.
  | lenLe (p q : OracleProg)
  -- Sequential composition `g (f x)`.
  | comp (g f : OracleProg)
  -- Lazy conditional branch on `wordToBool (c x)`.
  | ite (c t e : OracleProg)
  -- Bounded loop: iterate `step` on `pairWord x acc` exactly `|(bound x)|` times from `init x`.
  | iter (bound init step : OracleProg)
  -- Adaptive oracle query `[A (arg x)]`.
  | query (arg : OracleProg)
  deriving DecidableEq, Repr

/-- Boolean disjunction derived from `notB` and `andB`. -/
def OracleProg.orB (p q : OracleProg) : OracleProg :=
  .notB (.andB (.notB p) (.notB q))

/-- Self-delimiting pair constructor `pairWord (p x) (q x)` derived from `escape`, `cons`,
and `append`. -/
def OracleProg.pair (p q : OracleProg) : OracleProg :=
  .append (.escape p) (.cons true (.cons true q))

/-- Syntactic predicate certifying that an `OracleProg` contains no `.query` nodes. -/
def OracleProg.isOracleFree : OracleProg → Bool
  | .const _ => true
  | .id => true
  | .cons _ p => p.isOracleFree
  | .isNil p => p.isOracleFree
  | .head p => p.isOracleFree
  | .tail p => p.isOracleFree
  | .notB p => p.isOracleFree
  | .andB p q => p.isOracleFree && q.isOracleFree
  | .escape p => p.isOracleFree
  | .append p q => p.isOracleFree && q.isOracleFree
  | .fst p => p.isOracleFree
  | .snd p => p.isOracleFree
  | .eqWord p q => p.isOracleFree && q.isOracleFree
  | .lenLe p q => p.isOracleFree && q.isOracleFree
  | .comp g f => g.isOracleFree && f.isOracleFree
  | .ite c t e => c.isOracleFree && t.isOracleFree && e.isOracleFree
  | .iter b i s => b.isOracleFree && i.isOracleFree && s.isOracleFree
  | .query _ => false

/-- `orB` preserves oracle-freeness. -/
@[simp] theorem OracleProg.isOracleFree_orB (p q : OracleProg) :
    (OracleProg.orB p q).isOracleFree = (p.isOracleFree && q.isOracleFree) := rfl

/-- `pair` preserves oracle-freeness. -/
@[simp] theorem OracleProg.isOracleFree_pair (p q : OracleProg) :
    (OracleProg.pair p q).isOracleFree = (p.isOracleFree && q.isOracleFree) := rfl

/-- Complete execution record of an `OracleProg` on a given input and oracle. -/
structure ProgResult where
  -- Output word.
  val : Word
  -- Total elementary step count.
  steps : Nat
  -- Peak intermediate word bit-width observed during execution.
  maxSpace : Nat
  -- Ordered list of oracle queries issued during execution.
  queries : List Word
  deriving DecidableEq, Repr

/-- Number of oracle queries issued during an execution. -/
def ProgResult.queryCount (r : ProgResult) : Nat := r.queries.length

/-- Maximum bit-length among all queries issued during an execution (`0` if none). -/
def ProgResult.maxQueryLen (r : ProgResult) : Nat :=
  r.queries.foldl (fun m q => max m q.length) 0

private theorem foldl_max_le {qs : List Word} {init B : Nat}
    (hi : init ≤ B) (hq : ∀ q ∈ qs, q.length ≤ B) :
    qs.foldl (fun m q => max m q.length) init ≤ B := by
  induction qs generalizing init with
  | nil => exact hi
  | cons q qs ih =>
      simp only [List.foldl_cons]
      exact ih (max_le hi (hq q (List.mem_cons_self ..)))
        (fun u hu => hq u (List.mem_cons_of_mem q hu))

private theorem le_foldl_max {qs : List Word} {init : Nat} :
    init ≤ qs.foldl (fun m q => max m q.length) init := by
  induction qs generalizing init with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left _ _) ih

private theorem mem_queries_le_foldl {qs : List Word} {q : Word} (hq : q ∈ qs) (init : Nat) :
    q.length ≤ qs.foldl (fun m u => max m u.length) init := by
  induction qs generalizing init with
  | nil => cases hq
  | cons u us ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) le_foldl_max
      · exact ih hmem (max init u.length)

/-- Every query in `r.queries` has length at most `r.maxQueryLen`. -/
theorem mem_queries_length_le_maxQueryLen {r : ProgResult} {q : Word} (hq : q ∈ r.queries) :
    q.length ≤ r.maxQueryLen :=
  mem_queries_le_foldl hq 0

/-- Characterization of `r.maxQueryLen ≤ B`: every issued query has length at most `B`. -/
theorem maxQueryLen_le_iff {r : ProgResult} {B : Nat} :
    r.maxQueryLen ≤ B ↔ ∀ q ∈ r.queries, q.length ≤ B :=
  ⟨fun h _ hq => Nat.le_trans (mem_queries_length_le_maxQueryLen hq) h,
   fun h => foldl_max_le (Nat.zero_le B) h⟩

/-- Bounded loop helper iterating `f` on `pairWord x acc.val` for `n` steps. -/
def runRepeat (f : Word → ProgResult) (x : Word) : Nat → ProgResult → ProgResult
  | 0, acc => acc
  | n + 1, acc =>
      let arg := pairWord x acc.val
      let r := f arg
      runRepeat f x n
        { val := r.val
          steps := acc.steps + r.steps + 2 * x.length + acc.val.length + 2
          maxSpace := max (max acc.maxSpace arg.length) r.maxSpace
          queries := acc.queries ++ r.queries }

/-- Total, explicitly step-, space-, and query-tracked evaluator for `OracleProg`. -/
def runProg (A : Oracle) : OracleProg → Word → ProgResult
  | .const w, x => ⟨w, w.length + 1, max x.length w.length, []⟩
  | .id, x => ⟨x, 1, x.length, []⟩
  | .cons b p, x =>
      let rp := runProg A p x
      ⟨b :: rp.val, rp.steps + 1, max rp.maxSpace (rp.val.length + 1), rp.queries⟩
  | .isNil p, x =>
      let rp := runProg A p x
      ⟨[rp.val.isEmpty], rp.steps + 1, max rp.maxSpace 1, rp.queries⟩
  | .head p, x =>
      let rp := runProg A p x
      ⟨[rp.val.headD false], rp.steps + 1, max rp.maxSpace 1, rp.queries⟩
  | .tail p, x =>
      let rp := runProg A p x
      ⟨rp.val.tail, rp.steps + 1, rp.maxSpace, rp.queries⟩
  | .notB p, x =>
      let rp := runProg A p x
      ⟨[!(wordToBool rp.val)], rp.steps + 1, max rp.maxSpace 1, rp.queries⟩
  | .andB p q, x =>
      let rp := runProg A p x
      let rq := runProg A q x
      ⟨[wordToBool rp.val && wordToBool rq.val], rp.steps + rq.steps + 1,
        max (max rp.maxSpace rq.maxSpace) 1, rp.queries ++ rq.queries⟩
  | .escape p, x =>
      let rp := runProg A p x
      let out := escapeWord rp.val
      ⟨out, rp.steps + 2 * rp.val.length + 1, max rp.maxSpace out.length, rp.queries⟩
  | .append p q, x =>
      let rp := runProg A p x
      let rq := runProg A q x
      let out := rp.val ++ rq.val
      ⟨out, rp.steps + rq.steps + rp.val.length + rq.val.length + 1,
        max (max rp.maxSpace rq.maxSpace) out.length, rp.queries ++ rq.queries⟩
  | .fst p, x =>
      let rp := runProg A p x
      let out := fstWord rp.val
      ⟨out, rp.steps + rp.val.length + 1, max rp.maxSpace out.length, rp.queries⟩
  | .snd p, x =>
      let rp := runProg A p x
      let out := sndWord rp.val
      ⟨out, rp.steps + rp.val.length + 1, max rp.maxSpace out.length, rp.queries⟩
  | .eqWord p q, x =>
      let rp := runProg A p x
      let rq := runProg A q x
      ⟨[rp.val == rq.val], rp.steps + rq.steps + rp.val.length + rq.val.length + 1,
        max (max rp.maxSpace rq.maxSpace) 1, rp.queries ++ rq.queries⟩
  | .lenLe p q, x =>
      let rp := runProg A p x
      let rq := runProg A q x
      ⟨[decide (rp.val.length ≤ rq.val.length)],
        rp.steps + rq.steps + rp.val.length + rq.val.length + 1,
        max (max rp.maxSpace rq.maxSpace) 1, rp.queries ++ rq.queries⟩
  | .comp g f, x =>
      let rf := runProg A f x
      let rg := runProg A g rf.val
      ⟨rg.val, rf.steps + rg.steps + 1, max rf.maxSpace rg.maxSpace, rf.queries ++ rg.queries⟩
  | .ite c t e, x =>
      let rc := runProg A c x
      if wordToBool rc.val then
        let rt := runProg A t x
        ⟨rt.val, rc.steps + rt.steps + 1, max rc.maxSpace rt.maxSpace, rc.queries ++ rt.queries⟩
      else
        let re := runProg A e x
        ⟨re.val, rc.steps + re.steps + 1, max rc.maxSpace re.maxSpace, rc.queries ++ re.queries⟩
  | .iter bound init step, x =>
      let rb := runProg A bound x
      let ri := runProg A init x
      let initAcc : ProgResult :=
        ⟨ri.val, rb.steps + ri.steps + 1, max rb.maxSpace ri.maxSpace, rb.queries ++ ri.queries⟩
      runRepeat (runProg A step) x rb.val.length initAcc
  | .query arg, x =>
      let ra := runProg A arg x
      ⟨[A ra.val], ra.steps + ra.val.length + 1, max ra.maxSpace 1, ra.queries ++ [ra.val]⟩

/-- Semantic evaluation of derived `OracleProg.orB`. -/
theorem runProg_orB_val (A : Oracle) (p q : OracleProg) (x : Word) :
    (runProg A (OracleProg.orB p q) x).val = [wordToBool (runProg A p x).val ||
      wordToBool (runProg A q x).val] := by
  simp [OracleProg.orB, runProg]

/-- Semantic evaluation of derived `OracleProg.pair`. -/
theorem runProg_pair_val (A : Oracle) (p q : OracleProg) (x : Word) :
    (runProg A (OracleProg.pair p q) x).val = pairWord (runProg A p x).val (runProg A q x).val := by
  simp [OracleProg.pair, runProg, pairWord, List.append_assoc]

private theorem runRepeat_steps_ge (f : Word → ProgResult) (x : Word) :
    ∀ (n : Nat) (acc : ProgResult), acc.steps ≤ (runRepeat f x n acc).steps
  | 0, _ => Nat.le_refl _
  | n + 1, acc => by
      simp only [runRepeat]
      have h1 : acc.steps ≤
          ({ val := (f (pairWord x acc.val)).val
             steps := acc.steps + (f (pairWord x acc.val)).steps + 2 * x.length + acc.val.length + 2
             maxSpace := max (max acc.maxSpace (pairWord x acc.val).length)
               (f (pairWord x acc.val)).maxSpace
             queries := acc.queries ++ (f (pairWord x acc.val)).queries } : ProgResult).steps := by
        dsimp only; omega
      exact Nat.le_trans h1 (runRepeat_steps_ge f x n _)

/-- Every `OracleProg` execution takes at least `1` step. -/
theorem runProg_steps_pos (A : Oracle) (p : OracleProg) (x : Word) :
    1 ≤ (runProg A p x).steps := by
  cases p with
  | iter b i s =>
      simp only [runProg]
      have h0 : 1 ≤
          ({ val := (runProg A i x).val
             steps := (runProg A b x).steps + (runProg A i x).steps + 1
             maxSpace := max (runProg A b x).maxSpace (runProg A i x).maxSpace
             queries := (runProg A b x).queries ++ (runProg A i x).queries } : ProgResult).steps := by
        dsimp only; omega
      exact Nat.le_trans h0 (runRepeat_steps_ge (runProg A s) x _ _)
  | ite c t e =>
      simp only [runProg]
      split <;> dsimp only <;> omega
  | _ => simp only [runProg]; omega

private theorem runRepeat_invariants (A : Oracle) (step : OracleProg)
    (ihStep : ∀ z, (runProg A step z).val.length ≤ z.length + (runProg A step z).steps ∧
      (runProg A step z).maxSpace ≤ z.length + (runProg A step z).steps ∧
      (∀ q ∈ (runProg A step z).queries, q.length ≤ z.length + (runProg A step z).steps) ∧
      (runProg A step z).queries.length ≤ (runProg A step z).steps)
    (x : Word) :
    ∀ (n : Nat) (acc : ProgResult),
      acc.val.length ≤ x.length + acc.steps →
      acc.maxSpace ≤ x.length + acc.steps →
      (∀ q ∈ acc.queries, q.length ≤ x.length + acc.steps) →
      acc.queries.length ≤ acc.steps →
      let r := runRepeat (runProg A step) x n acc
      r.val.length ≤ x.length + r.steps ∧
      r.maxSpace ≤ x.length + r.steps ∧
      (∀ q ∈ r.queries, q.length ≤ x.length + r.steps) ∧
      r.queries.length ≤ r.steps
  | 0, acc, hv, hm, hq, hqc => ⟨hv, hm, hq, hqc⟩
  | n + 1, acc, hv, hm, hq, hqc => by
      simp only [runRepeat]
      have harg : (pairWord x acc.val).length = 2 * x.length + acc.val.length + 2 :=
        pairWord_length x acc.val
      obtain ⟨hrv, hrm, hrq, hrqc⟩ := ihStep (pairWord x acc.val)
      apply runRepeat_invariants A step ihStep x n
      · dsimp only; omega
      · dsimp only
        exact max_le (max_le (by omega) (by omega)) (by omega)
      · intro q hmem
        dsimp only at hmem ⊢
        simp only [List.mem_append] at hmem
        rcases hmem with h1 | h2
        · have := hq q h1; omega
        · have := hrq q h2; omega
      · dsimp only
        simp only [List.length_append]
        omega

/-- Simultaneous resource invariants for `runProg`: output length, peak space, every query
length, and total query count are all bounded by `|x| + steps` (resp. `steps`). -/
theorem runProg_invariants (A : Oracle) (p : OracleProg) :
    ∀ x : Word,
      (runProg A p x).val.length ≤ x.length + (runProg A p x).steps ∧
      (runProg A p x).maxSpace ≤ x.length + (runProg A p x).steps ∧
      (∀ q ∈ (runProg A p x).queries, q.length ≤ x.length + (runProg A p x).steps) ∧
      (runProg A p x).queries.length ≤ (runProg A p x).steps := by
  induction p with
  | const w =>
      intro x
      simp only [runProg, List.not_mem_nil, false_implies, implies_true, List.length_nil,
        Nat.zero_le, and_true]
      exact ⟨by omega, max_le (by omega) (by omega)⟩
  | id =>
      intro x
      simp only [runProg, List.not_mem_nil, false_implies, implies_true, List.length_nil,
        Nat.zero_le, and_true]
      omega
  | cons b p ih =>
      intro x
      obtain ⟨hv, hm, hq, hqc⟩ := ih x
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [runProg, List.length_cons]; omega
      · simp only [runProg]; exact max_le (by omega) (by omega)
      · intro q hmem; simp only [runProg] at hmem ⊢; have := hq q hmem; omega
      · simp only [runProg]; omega
  | isNil p ih =>
      intro x
      obtain ⟨_, hm, hq, hqc⟩ := ih x
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [runProg, List.length_singleton]; omega
      · simp only [runProg]; exact max_le (by omega) (by omega)
      · intro q hmem; simp only [runProg] at hmem ⊢; have := hq q hmem; omega
      · simp only [runProg]; omega
  | head p ih =>
      intro x
      obtain ⟨_, hm, hq, hqc⟩ := ih x
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [runProg, List.length_singleton]; omega
      · simp only [runProg]; exact max_le (by omega) (by omega)
      · intro q hmem; simp only [runProg] at hmem ⊢; have := hq q hmem; omega
      · simp only [runProg]; omega
  | tail p ih =>
      intro x
      obtain ⟨hv, hm, hq, hqc⟩ := ih x
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [runProg, List.length_tail]; omega
      · simp only [runProg]; omega
      · intro q hmem; simp only [runProg] at hmem ⊢; have := hq q hmem; omega
      · simp only [runProg]; omega
  | notB p ih =>
      intro x
      obtain ⟨_, hm, hq, hqc⟩ := ih x
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [runProg, List.length_singleton]; omega
      · simp only [runProg]; exact max_le (by omega) (by omega)
      · intro q hmem; simp only [runProg] at hmem ⊢; have := hq q hmem; omega
      · simp only [runProg]; omega
  | andB p q ihp ihq =>
      intro x
      obtain ⟨_, hmp, hqp, hqcp⟩ := ihp x
      obtain ⟨_, hmq, hqq, hqcq⟩ := ihq x
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [runProg, List.length_singleton]; omega
      · simp only [runProg]; exact max_le (max_le (by omega) (by omega)) (by omega)
      · intro u hmem; simp only [runProg, List.mem_append] at hmem ⊢
        rcases hmem with h1 | h2
        · have := hqp u h1; omega
        · have := hqq u h2; omega
      · simp only [runProg, List.length_append]; omega
  | escape p ih =>
      intro x
      obtain ⟨hv, hm, hq, hqc⟩ := ih x
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [runProg, escapeWord_length]; omega
      · simp only [runProg, escapeWord_length]; exact max_le (by omega) (by omega)
      · intro u hmem; simp only [runProg] at hmem ⊢; have := hq u hmem; omega
      · simp only [runProg]; omega
  | append p q ihp ihq =>
      intro x
      obtain ⟨hvp, hmp, hqp, hqcp⟩ := ihp x
      obtain ⟨hvq, hmq, hqq, hqcq⟩ := ihq x
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [runProg, List.length_append]; omega
      · simp only [runProg, List.length_append]
        exact max_le (max_le (by omega) (by omega)) (by omega)
      · intro u hmem; simp only [runProg, List.mem_append] at hmem ⊢
        rcases hmem with h1 | h2
        · have := hqp u h1; omega
        · have := hqq u h2; omega
      · simp only [runProg, List.length_append]; omega
  | fst p ih =>
      intro x
      obtain ⟨hv, hm, hq, hqc⟩ := ih x
      have hf := fstWord_length_le (runProg A p x).val
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [runProg]; omega
      · simp only [runProg]; exact max_le (by omega) (by omega)
      · intro u hmem; simp only [runProg] at hmem ⊢; have := hq u hmem; omega
      · simp only [runProg]; omega
  | snd p ih =>
      intro x
      obtain ⟨hv, hm, hq, hqc⟩ := ih x
      have hs := sndWord_length_le (runProg A p x).val
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [runProg]; omega
      · simp only [runProg]; exact max_le (by omega) (by omega)
      · intro u hmem; simp only [runProg] at hmem ⊢; have := hq u hmem; omega
      · simp only [runProg]; omega
  | eqWord p q ihp ihq =>
      intro x
      obtain ⟨_, hmp, hqp, hqcp⟩ := ihp x
      obtain ⟨_, hmq, hqq, hqcq⟩ := ihq x
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [runProg, List.length_singleton]; omega
      · simp only [runProg]; exact max_le (max_le (by omega) (by omega)) (by omega)
      · intro u hmem; simp only [runProg, List.mem_append] at hmem ⊢
        rcases hmem with h1 | h2
        · have := hqp u h1; omega
        · have := hqq u h2; omega
      · simp only [runProg, List.length_append]; omega
  | lenLe p q ihp ihq =>
      intro x
      obtain ⟨_, hmp, hqp, hqcp⟩ := ihp x
      obtain ⟨_, hmq, hqq, hqcq⟩ := ihq x
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [runProg, List.length_singleton]; omega
      · simp only [runProg]; exact max_le (max_le (by omega) (by omega)) (by omega)
      · intro u hmem; simp only [runProg, List.mem_append] at hmem ⊢
        rcases hmem with h1 | h2
        · have := hqp u h1; omega
        · have := hqq u h2; omega
      · simp only [runProg, List.length_append]; omega
  | comp g f ihg ihf =>
      intro x
      obtain ⟨hvf, hmf, hqf, hqcf⟩ := ihf x
      obtain ⟨hvg, hmg, hqg, hqcg⟩ := ihg (runProg A f x).val
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [runProg]; omega
      · simp only [runProg]; exact max_le (by omega) (by omega)
      · intro u hmem; simp only [runProg, List.mem_append] at hmem ⊢
        rcases hmem with h1 | h2
        · have := hqf u h1; omega
        · have := hqg u h2; omega
      · simp only [runProg, List.length_append]; omega
  | ite c t e ihc iht ihe =>
      intro x
      obtain ⟨_, hmc, hqc, hqcc⟩ := ihc x
      simp only [runProg]
      split
      · obtain ⟨hvt, hmt, hqt, hqct⟩ := iht x
        refine ⟨by dsimp only; omega, by dsimp only; exact max_le (by omega) (by omega),
          fun u hmem => ?_, ?_⟩
        · dsimp only at hmem ⊢
          simp only [List.mem_append] at hmem
          rcases hmem with h1 | h2
          · have := hqc u h1; omega
          · have := hqt u h2; omega
        · dsimp only; simp only [List.length_append]; omega
      · obtain ⟨hve, hme, hqe, hqce⟩ := ihe x
        refine ⟨by dsimp only; omega, by dsimp only; exact max_le (by omega) (by omega),
          fun u hmem => ?_, ?_⟩
        · dsimp only at hmem ⊢
          simp only [List.mem_append] at hmem
          rcases hmem with h1 | h2
          · have := hqc u h1; omega
          · have := hqe u h2; omega
        · dsimp only; simp only [List.length_append]; omega
  | iter b i s ihb ihi ihs =>
      intro x
      obtain ⟨_, hmb, hqb, hqcb⟩ := ihb x
      obtain ⟨hvi, hmi, hqi, hqci⟩ := ihi x
      simp only [runProg]
      apply runRepeat_invariants A s ihs x
      · dsimp only; omega
      · dsimp only; exact max_le (by omega) (by omega)
      · intro u hmem
        dsimp only at hmem ⊢
        simp only [List.mem_append] at hmem
        rcases hmem with h1 | h2
        · have := hqb u h1; omega
        · have := hqi u h2; omega
      · dsimp only; simp only [List.length_append]; omega
  | query arg iha =>
      intro x
      obtain ⟨hva, hma, hqa, hqca⟩ := iha x
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [runProg, List.length_singleton]; omega
      · simp only [runProg]; exact max_le (by omega) (by omega)
      · intro u hmem
        simp only [runProg, List.mem_append, List.mem_singleton] at hmem ⊢
        rcases hmem with h1 | rfl
        · have := hqa u h1; omega
        · omega
      · simp only [runProg, List.length_append, List.length_singleton]; omega

/-- Output bit-length is bounded by `|x| + steps`. -/
theorem runProg_val_length_le (A : Oracle) (p : OracleProg) (x : Word) :
    (runProg A p x).val.length ≤ x.length + (runProg A p x).steps :=
  (runProg_invariants A p x).1

/-- Peak intermediate word width is bounded by `|x| + steps`. -/
theorem runProg_maxSpace_le (A : Oracle) (p : OracleProg) (x : Word) :
    (runProg A p x).maxSpace ≤ x.length + (runProg A p x).steps :=
  (runProg_invariants A p x).2.1

/-- Every issued oracle query has bit-length bounded by `|x| + steps`. -/
theorem runProg_query_length_le (A : Oracle) (p : OracleProg) (x : Word)
    {q : Word} (hq : q ∈ (runProg A p x).queries) :
    q.length ≤ x.length + (runProg A p x).steps :=
  (runProg_invariants A p x).2.2.1 q hq

/-- Maximum query bit-length is bounded by `|x| + steps`. -/
theorem runProg_maxQueryLen_le (A : Oracle) (p : OracleProg) (x : Word) :
    (runProg A p x).maxQueryLen ≤ x.length + (runProg A p x).steps :=
  maxQueryLen_le_iff.mpr (fun _ hq => runProg_query_length_le A p x hq)

/-- Total number of issued oracle queries is bounded by `steps`. -/
theorem runProg_queryCount_le (A : Oracle) (p : OracleProg) (x : Word) :
    (runProg A p x).queryCount ≤ (runProg A p x).steps :=
  (runProg_invariants A p x).2.2.2

private theorem runRepeat_oracleFree {A B : Oracle} {step : OracleProg}
    (ihs : ∀ z, runProg A step z = runProg B step z ∧ (runProg A step z).queries = [])
    (x : Word) :
    ∀ (n : Nat) (acc : ProgResult), acc.queries = [] →
      runRepeat (runProg A step) x n acc = runRepeat (runProg B step) x n acc ∧
      (runRepeat (runProg A step) x n acc).queries = []
  | 0, acc, hq => ⟨rfl, hq⟩
  | n + 1, acc, hq => by
      simp only [runRepeat]
      obtain ⟨heq, hqs⟩ := ihs (pairWord x acc.val)
      rw [heq]
      have hq' : acc.queries ++ (runProg B step (pairWord x acc.val)).queries = [] := by
        rw [hq, ← heq, hqs]; rfl
      exact runRepeat_oracleFree ihs x n _ hq'

/-- Oracle-free programs have identical results on every oracle and issue zero queries. -/
theorem runProg_oracleFree_eq (A B : Oracle) (p : OracleProg) (hp : p.isOracleFree = true) :
    ∀ x : Word, runProg A p x = runProg B p x ∧ (runProg A p x).queries = [] := by
  induction p with
  | const _ => intro x; exact ⟨rfl, rfl⟩
  | id => intro x; exact ⟨rfl, rfl⟩
  | cons b p ih =>
      intro x; obtain ⟨heq, hq⟩ := ih hp x; exact ⟨by simp [runProg, heq], hq⟩
  | isNil p ih =>
      intro x; obtain ⟨heq, hq⟩ := ih hp x; exact ⟨by simp [runProg, heq], hq⟩
  | head p ih =>
      intro x; obtain ⟨heq, hq⟩ := ih hp x; exact ⟨by simp [runProg, heq], hq⟩
  | tail p ih =>
      intro x; obtain ⟨heq, hq⟩ := ih hp x; exact ⟨by simp [runProg, heq], hq⟩
  | notB p ih =>
      intro x; obtain ⟨heq, hq⟩ := ih hp x; exact ⟨by simp [runProg, heq], hq⟩
  | andB p q ihp ihq =>
      intro x
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨hp1, hp2⟩ := ihp hp.1 x
      obtain ⟨hq1, hq2⟩ := ihq hp.2 x
      exact ⟨by simp [runProg, hp1, hq1], by simp [runProg, hp2, hq2]⟩
  | escape p ih =>
      intro x; obtain ⟨heq, hq⟩ := ih hp x; exact ⟨by simp [runProg, heq], hq⟩
  | append p q ihp ihq =>
      intro x
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨hp1, hp2⟩ := ihp hp.1 x
      obtain ⟨hq1, hq2⟩ := ihq hp.2 x
      exact ⟨by simp [runProg, hp1, hq1], by simp [runProg, hp2, hq2]⟩
  | fst p ih =>
      intro x; obtain ⟨heq, hq⟩ := ih hp x; exact ⟨by simp [runProg, heq], hq⟩
  | snd p ih =>
      intro x; obtain ⟨heq, hq⟩ := ih hp x; exact ⟨by simp [runProg, heq], hq⟩
  | eqWord p q ihp ihq =>
      intro x
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨hp1, hp2⟩ := ihp hp.1 x
      obtain ⟨hq1, hq2⟩ := ihq hp.2 x
      exact ⟨by simp [runProg, hp1, hq1], by simp [runProg, hp2, hq2]⟩
  | lenLe p q ihp ihq =>
      intro x
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨hp1, hp2⟩ := ihp hp.1 x
      obtain ⟨hq1, hq2⟩ := ihq hp.2 x
      exact ⟨by simp [runProg, hp1, hq1], by simp [runProg, hp2, hq2]⟩
  | comp g f ihg ihf =>
      intro x
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨hf1, hf2⟩ := ihf hp.2 x
      obtain ⟨hg1, hg2⟩ := ihg hp.1 (runProg A f x).val
      exact ⟨by simp only [runProg]; rw [hg1, hf1], by simp [runProg, hf2, hg2]⟩
  | ite c t e ihc iht ihe =>
      intro x
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨hc1, hc2⟩ := ihc hp.1.1 x
      simp only [runProg, hc1]
      split
      · obtain ⟨ht1, ht2⟩ := iht hp.1.2 x
        exact ⟨by simp [ht1], by simp [← hc1, hc2, ht2]⟩
      · obtain ⟨he1, he2⟩ := ihe hp.2 x
        exact ⟨by simp [he1], by simp [← hc1, hc2, he2]⟩
  | iter b i s ihb ihi ihs =>
      intro x
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨hb1, hb2⟩ := ihb hp.1.1 x
      obtain ⟨hi1, hi2⟩ := ihi hp.1.2 x
      simp only [runProg, hb1, hi1]
      exact runRepeat_oracleFree (ihs hp.2) x _ _ (by simp [← hb1, hb2, ← hi1, hi2])
  | query _ => simp [OracleProg.isOracleFree] at hp

private theorem runRepeat_queries_subset (f : Word → ProgResult) (x : Word) :
    ∀ (n : Nat) (acc : ProgResult) (q : Word),
      q ∈ acc.queries → q ∈ (runRepeat f x n acc).queries
  | 0, _, _, hq => hq
  | n + 1, _, q, hq =>
      runRepeat_queries_subset f x n _ q (List.mem_append_left _ hq)

private theorem runRepeat_oracle_congr {A B : Oracle} {step : OracleProg}
    (ihs : ∀ z, (∀ q ∈ (runProg A step z).queries, A q = B q) →
      runProg A step z = runProg B step z)
    (x : Word) :
    ∀ (n : Nat) (acc : ProgResult),
      (∀ q ∈ (runRepeat (runProg A step) x n acc).queries, A q = B q) →
      runRepeat (runProg A step) x n acc = runRepeat (runProg B step) x n acc
  | 0, _, _ => rfl
  | n + 1, acc, hagree => by
      simp only [runRepeat] at hagree ⊢
      have hstep_sub : ∀ q ∈ (runProg A step (pairWord x acc.val)).queries, A q = B q := by
        intro q hq
        exact hagree q (runRepeat_queries_subset (runProg A step) x n _ q
          (List.mem_append_right _ hq))
      have heq := ihs (pairWord x acc.val) hstep_sub
      rw [heq]
      rw [heq] at hagree
      exact runRepeat_oracle_congr ihs x n _ hagree

/-- Oracle-agreement theorem: if oracles `A` and `B` agree on every query issued by
`runProg A p x`, then `runProg A p x = runProg B p x`. -/
theorem runProg_oracle_congr (A B : Oracle) (p : OracleProg) :
    ∀ x : Word, (∀ q ∈ (runProg A p x).queries, A q = B q) →
      runProg A p x = runProg B p x := by
  induction p with
  | const _ => intro _ _; rfl
  | id => intro _ _; rfl
  | cons b p ih => intro x h; simp [runProg, ih x h]
  | isNil p ih => intro x h; simp [runProg, ih x h]
  | head p ih => intro x h; simp [runProg, ih x h]
  | tail p ih => intro x h; simp [runProg, ih x h]
  | notB p ih => intro x h; simp [runProg, ih x h]
  | andB p q ihp ihq =>
      intro x h
      have hp := ihp x (fun u hu => h u (List.mem_append_left _ hu))
      have hq := ihq x (fun u hu => h u (List.mem_append_right _ hu))
      simp [runProg, hp, hq]
  | escape p ih => intro x h; simp [runProg, ih x h]
  | append p q ihp ihq =>
      intro x h
      have hp := ihp x (fun u hu => h u (List.mem_append_left _ hu))
      have hq := ihq x (fun u hu => h u (List.mem_append_right _ hu))
      simp [runProg, hp, hq]
  | fst p ih => intro x h; simp [runProg, ih x h]
  | snd p ih => intro x h; simp [runProg, ih x h]
  | eqWord p q ihp ihq =>
      intro x h
      have hp := ihp x (fun u hu => h u (List.mem_append_left _ hu))
      have hq := ihq x (fun u hu => h u (List.mem_append_right _ hu))
      simp [runProg, hp, hq]
  | lenLe p q ihp ihq =>
      intro x h
      have hp := ihp x (fun u hu => h u (List.mem_append_left _ hu))
      have hq := ihq x (fun u hu => h u (List.mem_append_right _ hu))
      simp [runProg, hp, hq]
  | comp g f ihg ihf =>
      intro x h
      have hf := ihf x (fun u hu => h u (List.mem_append_left _ hu))
      have hg := ihg (runProg A f x).val (fun u hu => h u (List.mem_append_right _ hu))
      simp only [runProg]
      rw [hg, hf]
  | ite c t e ihc iht ihe =>
      intro x h
      simp only [runProg] at h ⊢
      split at h
      · next hct =>
          have hc := ihc x (fun u hu => h u (List.mem_append_left _ hu))
          have ht := iht x (fun u hu => h u (List.mem_append_right _ hu))
          rw [hc] at hct
          simp [hc, hct, ht]
      · next hcf =>
          have hc := ihc x (fun u hu => h u (List.mem_append_left _ hu))
          have he := ihe x (fun u hu => h u (List.mem_append_right _ hu))
          rw [hc] at hcf
          simp [hc, hcf, he]
  | iter b i s ihb ihi ihs =>
      intro x h
      simp only [runProg] at h ⊢
      have hb : runProg A b x = runProg B b x :=
        ihb x (fun u hu => h u (runRepeat_queries_subset (runProg A s) x _ _ u
          (List.mem_append_left _ hu)))
      have hi : runProg A i x = runProg B i x :=
        ihi x (fun u hu => h u (runRepeat_queries_subset (runProg A s) x _ _ u
          (List.mem_append_right _ hu)))
      rw [hb, hi] at h ⊢
      exact runRepeat_oracle_congr ihs x _ _ h
  | query arg iha =>
      intro x h
      have ha := iha x (fun u hu => h u (List.mem_append_left _ hu))
      have hq : A (runProg A arg x).val = B (runProg A arg x).val :=
        h _ (List.mem_append_right _ (List.mem_singleton_self _))
      simp only [runProg]
      rw [hq, ha]

/-- Bijective encoding of binary words as natural numbers via `Nat.pair`. -/
def encodeWordNat : Word → Nat
  | [] => 0
  | b :: bs => Nat.pair (if b then 1 else 0) (encodeWordNat bs) + 1

/-- Injectivity of `encodeWordNat`. -/
theorem encodeWordNat_injective : Function.Injective encodeWordNat := by
  intro w₁ w₂
  induction w₁ generalizing w₂ with
  | nil =>
      cases w₂ with
      | nil => intro _; rfl
      | cons _ _ => intro h; simp [encodeWordNat] at h
  | cons b₁ bs₁ ih =>
      cases w₂ with
      | nil => intro h; simp [encodeWordNat] at h
      | cons b₂ bs₂ =>
          intro h
          simp only [encodeWordNat, Nat.add_right_cancel_iff] at h
          have hp := congrArg Nat.unpair h
          simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
          have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
          exact congrArg₂ List.cons hb (ih hp.2)

/-- Injective Gödel numbering of `OracleProg` into `Nat`. -/
def encodeProgNat : OracleProg → Nat
  | .const w => Nat.pair 0 (encodeWordNat w)
  | .id => Nat.pair 1 0
  | .cons b p => Nat.pair 2 (Nat.pair (if b then 1 else 0) (encodeProgNat p))
  | .isNil p => Nat.pair 3 (encodeProgNat p)
  | .head p => Nat.pair 4 (encodeProgNat p)
  | .tail p => Nat.pair 5 (encodeProgNat p)
  | .notB p => Nat.pair 6 (encodeProgNat p)
  | .andB p q => Nat.pair 7 (Nat.pair (encodeProgNat p) (encodeProgNat q))
  | .escape p => Nat.pair 8 (encodeProgNat p)
  | .append p q => Nat.pair 9 (Nat.pair (encodeProgNat p) (encodeProgNat q))
  | .fst p => Nat.pair 10 (encodeProgNat p)
  | .snd p => Nat.pair 11 (encodeProgNat p)
  | .eqWord p q => Nat.pair 12 (Nat.pair (encodeProgNat p) (encodeProgNat q))
  | .lenLe p q => Nat.pair 13 (Nat.pair (encodeProgNat p) (encodeProgNat q))
  | .comp g f => Nat.pair 14 (Nat.pair (encodeProgNat g) (encodeProgNat f))
  | .ite c t e =>
      Nat.pair 15 (Nat.pair (encodeProgNat c) (Nat.pair (encodeProgNat t) (encodeProgNat e)))
  | .iter b i s =>
      Nat.pair 16 (Nat.pair (encodeProgNat b) (Nat.pair (encodeProgNat i) (encodeProgNat s)))
  | .query a => Nat.pair 17 (encodeProgNat a)

private theorem nat_pair_inj {a₁ b₁ a₂ b₂ : Nat}
    (h : Nat.pair a₁ b₁ = Nat.pair a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hu := congrArg Nat.unpair h
  simpa only [Nat.unpair_pair, Prod.mk.injEq] using hu

/-- `encodeProgNat` is injective, proving that `OracleProg` is genuinely countable. -/
theorem encodeProgNat_injective : Function.Injective encodeProgNat := by
  intro p₁
  induction p₁ with
  | const w₁ =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      · exact congrArg OracleProg.const (encodeWordNat_injective hb)
      all_goals omega
  | id =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h
      case id => rfl
      all_goals (have ⟨ht, _⟩ := nat_pair_inj h; omega)
  | cons b₁ p₁ ih =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case cons b₂ p₂ =>
        have ⟨h1, h2⟩ := nat_pair_inj hb
        have hbb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
        exact congrArg₂ OracleProg.cons hbb (ih h2)
      all_goals omega
  | isNil p₁ ih =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case isNil => exact congrArg OracleProg.isNil (ih hb)
      all_goals omega
  | head p₁ ih =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case head => exact congrArg OracleProg.head (ih hb)
      all_goals omega
  | tail p₁ ih =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case tail => exact congrArg OracleProg.tail (ih hb)
      all_goals omega
  | notB p₁ ih =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case notB => exact congrArg OracleProg.notB (ih hb)
      all_goals omega
  | andB p₁ q₁ ihp ihq =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case andB =>
        have ⟨h1, h2⟩ := nat_pair_inj hb
        exact congrArg₂ OracleProg.andB (ihp h1) (ihq h2)
      all_goals omega
  | escape p₁ ih =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case escape => exact congrArg OracleProg.escape (ih hb)
      all_goals omega
  | append p₁ q₁ ihp ihq =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case append =>
        have ⟨h1, h2⟩ := nat_pair_inj hb
        exact congrArg₂ OracleProg.append (ihp h1) (ihq h2)
      all_goals omega
  | fst p₁ ih =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case fst => exact congrArg OracleProg.fst (ih hb)
      all_goals omega
  | snd p₁ ih =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case snd => exact congrArg OracleProg.snd (ih hb)
      all_goals omega
  | eqWord p₁ q₁ ihp ihq =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case eqWord =>
        have ⟨h1, h2⟩ := nat_pair_inj hb
        exact congrArg₂ OracleProg.eqWord (ihp h1) (ihq h2)
      all_goals omega
  | lenLe p₁ q₁ ihp ihq =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case lenLe =>
        have ⟨h1, h2⟩ := nat_pair_inj hb
        exact congrArg₂ OracleProg.lenLe (ihp h1) (ihq h2)
      all_goals omega
  | comp g₁ f₁ ihg ihf =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case comp =>
        have ⟨h1, h2⟩ := nat_pair_inj hb
        exact congrArg₂ OracleProg.comp (ihg h1) (ihf h2)
      all_goals omega
  | ite c₁ t₁ e₁ ihc iht ihe =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case ite =>
        have ⟨h1, h23⟩ := nat_pair_inj hb
        have ⟨h2, h3⟩ := nat_pair_inj h23
        rw [ihc h1, iht h2, ihe h3]
      all_goals omega
  | iter b₁ i₁ s₁ ihb ihi ihs =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case iter =>
        have ⟨h1, h23⟩ := nat_pair_inj hb
        have ⟨h2, h3⟩ := nat_pair_inj h23
        rw [ihb h1, ihi h2, ihs h3]
      all_goals omega
  | query a₁ iha =>
      intro p₂ h; cases p₂ <;> simp only [encodeProgNat] at h <;>
        have ⟨ht, hb⟩ := nat_pair_inj h
      case query => exact congrArg OracleProg.query (iha hb)
      all_goals omega

/-! ## Section 3: Reusable Polynomial-Time Combinators, Complexity Classes, & Reducibilities -/

/-- A program `p` runs in polynomial time bounded by `T` relative to oracle `A`. -/
def PolyTimeProg (A : Oracle) (p : OracleProg) (T : PolyBound) : Prop :=
  ∀ x : Word, (runProg A p x).steps ≤ T.eval x.length

/-- Polynomial-time computable function `f : Word → Word` realized by an oracle-free `OracleProg`. -/
def PolyTimeFn (f : Word → Word) : Prop :=
  ∃ (p : OracleProg) (T : PolyBound),
    p.isOracleFree = true ∧
    PolyTimeProg emptyOracle p T ∧
    ∀ x : Word, (runProg emptyOracle p x).val = f x

/-- Relativized deterministic polynomial time `P^A` grounded on clocked `OracleProg`. -/
def InPOracle (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (T : PolyBound),
    PolyTimeProg A p T ∧
    ∀ x : Word, wordToBool (runProg A p x).val = L x

/-- Unrelativized deterministic polynomial time `P` (oracle-free clocked `OracleProg`). -/
def InP (L : Lang) : Prop :=
  ∃ (p : OracleProg) (T : PolyBound),
    p.isOracleFree = true ∧
    PolyTimeProg emptyOracle p T ∧
    ∀ x : Word, wordToBool (runProg emptyOracle p x).val = L x

/-- Relativized nondeterministic polynomial time `NP^A`: polynomial-length certificate `w` checked
by a polynomial-time clocked oracle transducer on `pairWord x w`. -/
def InNPOracle (A : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleProg) (T Tw : PolyBound),
    PolyTimeProg A p T ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ Tw.eval x.length ∧
        wordToBool (runProg A p (pairWord x w)).val = true

/-- Unrelativized nondeterministic polynomial time `NP := NP^{emptyOracle}`. -/
def InNP (L : Lang) : Prop := InNPOracle emptyOracle L

/-- Relativized `co-NP^A`: complement lies in `NP^A`. -/
def InCoNPOracle (A : Oracle) (L : Lang) : Prop := InNPOracle A (compLang L)

/-- Unrelativized `co-NP := co-NP^{emptyOracle}`. -/
def InCoNP (L : Lang) : Prop := InCoNPOracle emptyOracle L

/-- Non-vacuity of `InPOracle A`: by diagonalizing over the countable enumeration of `OracleProg`,
there exists a language `L` outside `P^A` for every oracle `A`. -/
theorem exists_lang_not_inPOracle (A : Oracle) : ∃ L : Lang, ¬ InPOracle A L := by
  classical
  let diag : Lang := fun x =>
    if h : ∃ p : OracleProg, encodeProgNat p = x.length then
      !(wordToBool (runProg A (Classical.choose h) x).val)
    else false
  refine ⟨diag, ?_⟩
  rintro ⟨p, _, _, hp⟩
  let x : Word := List.replicate (encodeProgNat p) true
  have hex : ∃ q : OracleProg, encodeProgNat q = x.length := ⟨p, by simp [x]⟩
  have hch : Classical.choose hex = p :=
    encodeProgNat_injective ((Classical.choose_spec hex).trans (by simp [x]))
  have hval := hp x
  simp only [diag, hex, ↓reduceDIte, hch] at hval
  cases h : wordToBool (runProg A p x).val <;> simp [h] at hval

/-- Non-vacuity of `InP`: there exists a language not in `InP`. -/
theorem exists_lang_not_inP : ∃ L : Lang, ¬ InP L := by
  obtain ⟨L, hL⟩ := exists_lang_not_inPOracle emptyOracle
  exact ⟨L, fun ⟨p, T, _, hT, hval⟩ => hL ⟨p, T, hT, hval⟩⟩

/-- Oracle-free program producing `List.replicate (x.length + 1) true`. -/
def unarySuccProg : OracleProg :=
  .cons true (.iter .id (.const []) (.cons true (.snd .id)))

/-- `unarySuccProg` is oracle-free. -/
@[simp] theorem unarySuccProg_isOracleFree : unarySuccProg.isOracleFree = true := rfl

/-- Exact value and quadratic step bound of `unarySuccProg`. -/
theorem runProg_unarySuccProg (A : Oracle) (x : Word) :
    (runProg A unarySuccProg x).val = List.replicate (x.length + 1) true ∧
    (runProg A unarySuccProg x).steps ≤ 12 * (x.length + 1) ^ 2 := by
  have hloop : ∀ (n : Nat) (acc : ProgResult),
      (runRepeat (runProg A (.cons true (.snd .id))) x n acc).val =
        List.replicate n true ++ acc.val ∧
      (runRepeat (runProg A (.cons true (.snd .id))) x n acc).steps ≤
        acc.steps + n * (4 * x.length + 2 * (acc.val.length + n) + 8) := by
    intro n
    induction n with
    | zero => intro acc; simp [runRepeat]
    | succ k ih =>
        intro acc
        simp only [runRepeat]
        let nextAcc : ProgResult :=
          { val := (runProg A (.cons true (.snd .id)) (pairWord x acc.val)).val
            steps := acc.steps + (runProg A (.cons true (.snd .id)) (pairWord x acc.val)).steps +
              2 * x.length + acc.val.length + 2
            maxSpace := max (max acc.maxSpace (pairWord x acc.val).length)
              (runProg A (.cons true (.snd .id)) (pairWord x acc.val)).maxSpace
            queries := acc.queries ++ (runProg A (.cons true (.snd .id)) (pairWord x acc.val)).queries }
        obtain ⟨hv, hs⟩ := ih nextAcc
        have hstep_v : nextAcc.val = true :: acc.val := by
          simp [nextAcc, runProg, sndWord_pairWord]
        have hstep_s : nextAcc.steps = acc.steps + 4 * x.length + 2 * acc.val.length + 7 := by
          simp only [nextAcc, runProg, pairWord_length]
          omega
        refine ⟨?_, ?_⟩
        · rw [hv, hstep_v, List.replicate_succ']
          simp [List.append_assoc]
        · rw [hstep_v, hstep_s, List.length_cons] at hs
          nlinarith
  simp only [unarySuccProg, runProg]
  let initAcc : ProgResult := ⟨[], 1 + (0 + 1) + 1, max x.length (max x.length 0), []⟩
  obtain ⟨hv, hs⟩ := hloop x.length initAcc
  refine ⟨?_, ?_⟩
  · change true :: (runRepeat (runProg A (.cons true (.snd .id))) x x.length initAcc).val = _
    rw [hv]; simp [initAcc, List.replicate_succ]
  · change (runRepeat (runProg A (.cons true (.snd .id))) x x.length initAcc).steps + 1 ≤ _
    simp only [initAcc, List.length_nil] at hs
    nlinarith

/-- Oracle-free program producing `List.replicate ((x.length + 1) ^ d) true`. -/
def powUnaryProg : Nat → OracleProg
  | 0 => .const [true]
  | d + 1 =>
      .iter (powUnaryProg d) (.const []) (.append (.comp unarySuccProg (.fst .id)) (.snd .id))

/-- `powUnaryProg d` is oracle-free for every `d`. -/
@[simp] theorem powUnaryProg_isOracleFree (d : Nat) : (powUnaryProg d).isOracleFree = true := by
  induction d with
  | zero => rfl
  | succ k ih => simp [powUnaryProg, OracleProg.isOracleFree, ih]

/-- Exact value and polynomial step bound of `powUnaryProg d`. -/
theorem runProg_powUnaryProg (A : Oracle) (d : Nat) :
    ∃ T : PolyBound, ∀ x : Word,
      (runProg A (powUnaryProg d) x).val = List.replicate ((x.length + 1) ^ d) true ∧
      (runProg A (powUnaryProg d) x).steps ≤ T.eval x.length := by
  induction d with
  | zero =>
      refine ⟨PolyBound.const 4, fun x => ⟨by simp [powUnaryProg, runProg], ?_⟩⟩
      simp [powUnaryProg, runProg]
  | succ k ih =>
      obtain ⟨Tk, hTk⟩ := ih
      have hstep : ∀ (x acc : Word),
          (runProg A (.append (.comp unarySuccProg (.fst .id)) (.snd .id))
            (pairWord x acc)).val = List.replicate (x.length + 1) true ++ acc ∧
          (runProg A (.append (.comp unarySuccProg (.fst .id)) (.snd .id))
            (pairWord x acc)).steps ≤
            12 * (x.length + 1) ^ 2 + 6 * x.length + 4 * acc.length + 20 := by
        intro x acc
        obtain ⟨huv, hus⟩ := runProg_unarySuccProg A x
        refine ⟨by simp [runProg, fstWord_pairWord, sndWord_pairWord, huv], ?_⟩
        simp only [runProg, fstWord_pairWord, sndWord_pairWord, huv, pairWord_length,
          List.length_replicate]
        nlinarith
      have hloop : ∀ (x : Word) (n : Nat) (acc : ProgResult),
          (runRepeat (runProg A (.append (.comp unarySuccProg (.fst .id)) (.snd .id))) x n acc).val =
            List.replicate (n * (x.length + 1)) true ++ acc.val ∧
          (runRepeat (runProg A (.append (.comp unarySuccProg (.fst .id)) (.snd .id))) x n acc).steps ≤
            acc.steps + n * (12 * (x.length + 1) ^ 2 + 8 * x.length +
              5 * (acc.val.length + n * (x.length + 1)) + 25) := by
        intro x n
        induction n with
        | zero => intro acc; simp [runRepeat]
        | succ m ihm =>
            intro acc
            simp only [runRepeat]
            let sProg : OracleProg := .append (.comp unarySuccProg (.fst .id)) (.snd .id)
            let nextAcc : ProgResult :=
              { val := (runProg A sProg (pairWord x acc.val)).val
                steps := acc.steps + (runProg A sProg (pairWord x acc.val)).steps +
                  2 * x.length + acc.val.length + 2
                maxSpace := max (max acc.maxSpace (pairWord x acc.val).length)
                  (runProg A sProg (pairWord x acc.val)).maxSpace
                queries := acc.queries ++ (runProg A sProg (pairWord x acc.val)).queries }
            obtain ⟨hsv, hss⟩ := hstep x acc.val
            obtain ⟨hlv, hls⟩ := ihm nextAcc
            have hnv : nextAcc.val = List.replicate (x.length + 1) true ++ acc.val := hsv
            have hns : nextAcc.steps ≤ acc.steps +
                (12 * (x.length + 1) ^ 2 + 8 * x.length + 5 * acc.val.length + 22) := by
              dsimp only [nextAcc, sProg]; omega
            refine ⟨?_, ?_⟩
            · change (runRepeat (runProg A sProg) x m nextAcc).val = _
              rw [hlv, hnv, ← List.append_assoc, ← List.replicate_add]
              congr 2; ring
            · change (runRepeat (runProg A sProg) x m nextAcc).steps ≤ _
              rw [hnv, List.length_append, List.length_replicate] at hls
              nlinarith
      refine ⟨Tk.add ⟨100, 2 * k + 4⟩, fun x => ?_⟩
      obtain ⟨hkv, hks⟩ := hTk x
      unfold powUnaryProg
      rw [runProg]
      rw [hkv, List.length_replicate]
      let initAcc : ProgResult :=
        ⟨(runProg A (.const []) x).val,
          (runProg A (powUnaryProg k) x).steps + (runProg A (.const []) x).steps + 1,
          max (runProg A (powUnaryProg k) x).maxSpace (runProg A (.const []) x).maxSpace,
          (runProg A (powUnaryProg k) x).queries ++ (runProg A (.const []) x).queries⟩
      obtain ⟨hlv, hls⟩ := hloop x ((x.length + 1) ^ k) initAcc
      refine ⟨?_, ?_⟩
      · simpa [initAcc, runProg, Nat.pow_succ] using hlv
      · have hls' : (runRepeat (runProg A (.append (.comp unarySuccProg (.fst .id)) (.snd .id)))
            x ((x.length + 1) ^ k) initAcc).steps ≤
            (runProg A (powUnaryProg k) x).steps + 2 + (x.length + 1) ^ k *
              (12 * (x.length + 1) ^ 2 + 8 * x.length +
                5 * ((x.length + 1) ^ k * (x.length + 1)) + 25) := by
          simpa [initAcc, runProg] using hls
        have hpos : 1 ≤ x.length + 1 := Nat.succ_pos _
        have h1 : (x.length + 1) ^ k * ((x.length + 1) ^ k * (x.length + 1)) ≤
            (x.length + 1) ^ (2 * k + 4) := by
          have heq : (x.length + 1) ^ k * ((x.length + 1) ^ k * (x.length + 1)) =
              (x.length + 1) ^ (2 * k + 1) := by
            rw [show 2 * k + 1 = k + (k + 1) by omega, Nat.pow_add, Nat.pow_succ]
          rw [heq]; exact Nat.pow_le_pow_right hpos (by omega)
        have h2 : (x.length + 1) ^ k * (x.length + 1) ^ 2 ≤ (x.length + 1) ^ (2 * k + 4) := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hpos (by omega)
        have h3 : (x.length + 1) ^ k * (x.length + 1) ≤ (x.length + 1) ^ (2 * k + 4) := by
          rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right hpos (by omega)
        have h4 : (x.length + 1) ^ k ≤ (x.length + 1) ^ (2 * k + 4) :=
          Nat.pow_le_pow_right hpos (by omega)
        have h5 : 1 ≤ (x.length + 1) ^ (2 * k + 4) := Nat.one_le_pow _ _ hpos
        have hadd := PolyBound.le_add Tk ⟨100, 2 * k + 4⟩ x.length
        have hrhs : (⟨100, 2 * k + 4⟩ : PolyBound).eval x.length = 100 * (x.length + 1) ^ (2 * k + 4) := rfl
        rw [hrhs] at hadd
        change (runRepeat _ x _ initAcc).steps ≤ _
        nlinarith

/-- Oracle-free program producing `List.replicate (P.eval x.length) true` for any `PolyBound` `P`. -/
def polyUnaryProg (P : PolyBound) : OracleProg :=
  .iter (.const (List.replicate P.coeff true)) (.const [])
    (.append (.comp (powUnaryProg P.deg) (.fst .id)) (.snd .id))

/-- `polyUnaryProg P` is oracle-free for every `PolyBound` `P`. -/
@[simp] theorem polyUnaryProg_isOracleFree (P : PolyBound) :
    (polyUnaryProg P).isOracleFree = true := by
  simp [polyUnaryProg, OracleProg.isOracleFree]

/-- Exact value and polynomial step bound of `polyUnaryProg P`. -/
theorem runProg_polyUnaryProg (A : Oracle) (P : PolyBound) :
    ∃ T : PolyBound, ∀ x : Word,
      (runProg A (polyUnaryProg P) x).val = List.replicate (P.eval x.length) true ∧
      (runProg A (polyUnaryProg P) x).steps ≤ T.eval x.length := by
  obtain ⟨Td, hTd⟩ := runProg_powUnaryProg A P.deg
  have hloop : ∀ (x : Word) (n : Nat) (acc : ProgResult),
      (runRepeat (runProg A (.append (.comp (powUnaryProg P.deg) (.fst .id)) (.snd .id)))
        x n acc).val = List.replicate (n * (x.length + 1) ^ P.deg) true ++ acc.val ∧
      (runRepeat (runProg A (.append (.comp (powUnaryProg P.deg) (.fst .id)) (.snd .id)))
        x n acc).steps ≤
        acc.steps + n * (Td.eval x.length + 8 * x.length +
          4 * (acc.val.length + n * (x.length + 1) ^ P.deg) + (x.length + 1) ^ P.deg + 20) := by
    intro x n
    induction n with
    | zero => intro acc; simp [runRepeat]
    | succ m ihm =>
        intro acc
        simp only [runRepeat]
        obtain ⟨hdv, hds⟩ := hTd x
        have hstep_v : (runProg A (.append (.comp (powUnaryProg P.deg) (.fst .id)) (.snd .id))
            (pairWord x acc.val)).val = List.replicate ((x.length + 1) ^ P.deg) true ++ acc.val := by
          simp [runProg, fstWord_pairWord, sndWord_pairWord, hdv]
        have hstep_s : (runProg A (.append (.comp (powUnaryProg P.deg) (.fst .id)) (.snd .id))
            (pairWord x acc.val)).steps ≤
            Td.eval x.length + 5 * x.length + 3 * acc.val.length + (x.length + 1) ^ P.deg + 15 := by
          simp only [runProg, fstWord_pairWord, sndWord_pairWord, hdv, pairWord_length,
            List.length_replicate]
          omega
        let sProg : OracleProg := .append (.comp (powUnaryProg P.deg) (.fst .id)) (.snd .id)
        let nextAcc : ProgResult :=
          { val := (runProg A sProg (pairWord x acc.val)).val
            steps := acc.steps + (runProg A sProg (pairWord x acc.val)).steps +
              2 * x.length + acc.val.length + 2
            maxSpace := max (max acc.maxSpace (pairWord x acc.val).length)
              (runProg A sProg (pairWord x acc.val)).maxSpace
            queries := acc.queries ++ (runProg A sProg (pairWord x acc.val)).queries }
        obtain ⟨hlv, hls⟩ := ihm nextAcc
        have hnv : nextAcc.val = List.replicate ((x.length + 1) ^ P.deg) true ++ acc.val := hstep_v
        have hns : nextAcc.steps ≤ acc.steps +
            (Td.eval x.length + 7 * x.length + 4 * acc.val.length + (x.length + 1) ^ P.deg + 17) := by
          dsimp only [nextAcc, sProg]; omega
        refine ⟨?_, ?_⟩
        · change (runRepeat (runProg A sProg) x m nextAcc).val = _
          rw [hlv, hnv, ← List.append_assoc, ← List.replicate_add]
          congr 2; ring
        · change (runRepeat (runProg A sProg) x m nextAcc).steps ≤ _
          rw [hnv, List.length_append, List.length_replicate] at hls
          have hEq : (x.length + 1) ^ P.deg + acc.val.length + m * (x.length + 1) ^ P.deg =
              acc.val.length + (m + 1) * (x.length + 1) ^ P.deg := by ring
          rw [hEq] at hls
          dsimp only [sProg]
          have hle1 : Td.eval x.length + 7 * x.length + 4 * acc.val.length +
              (x.length + 1) ^ P.deg + 17 ≤
              Td.eval x.length + 8 * x.length +
              4 * (acc.val.length + (m + 1) * (x.length + 1) ^ P.deg) +
              (x.length + 1) ^ P.deg + 20 := by omega
          rw [Nat.add_mul, Nat.one_mul]
          omega
  let c := P.coeff
  let B : PolyBound :=
    ((PolyBound.const c).mul Td).add ⟨c * (4 * c + 1) + 8 * c + 25 * c + 10, max P.deg 1⟩
  refine ⟨B, fun x => ?_⟩
  unfold polyUnaryProg
  rw [runProg]
  have hclen : (runProg A (.const (List.replicate P.coeff true)) x).val.length = c := by
    simp [runProg, c]
  rw [hclen]
  let initAcc : ProgResult :=
    ⟨(runProg A (.const []) x).val,
      (runProg A (.const (List.replicate P.coeff true)) x).steps +
        (runProg A (.const []) x).steps + 1,
      max (runProg A (.const (List.replicate P.coeff true)) x).maxSpace
        (runProg A (.const []) x).maxSpace,
      (runProg A (.const (List.replicate P.coeff true)) x).queries ++
        (runProg A (.const []) x).queries⟩
  obtain ⟨hlv, hls⟩ := hloop x c initAcc
  refine ⟨?_, ?_⟩
  · simpa [initAcc, runProg, c, PolyBound.eval] using hlv
  · have hls' : (runRepeat (runProg A (.append (.comp (powUnaryProg P.deg) (.fst .id)) (.snd .id)))
        x c initAcc).steps ≤
        c + 3 + c * (Td.eval x.length + 8 * x.length +
          4 * (c * (x.length + 1) ^ P.deg) + (x.length + 1) ^ P.deg + 20) := by
      simpa [initAcc, runProg, c] using hls
    have hpos : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hp1 : (x.length + 1) ^ P.deg ≤ (x.length + 1) ^ max P.deg 1 :=
      Nat.pow_le_pow_right hpos (Nat.le_max_left _ _)
    have hp2 : x.length + 1 ≤ (x.length + 1) ^ max P.deg 1 := by
      simpa using Nat.pow_le_pow_right hpos (Nat.le_max_right P.deg 1)
    have hp3 : 1 ≤ (x.length + 1) ^ max P.deg 1 := Nat.one_le_pow _ _ hpos
    have hadd := PolyBound.le_add ((PolyBound.const c).mul Td)
      ⟨c * (4 * c + 1) + 8 * c + 25 * c + 10, max P.deg 1⟩ x.length
    have hmul := PolyBound.eval_mul (PolyBound.const c) Td x.length
    simp only [PolyBound.eval_const] at hmul
    have hrhs : (⟨c * (4 * c + 1) + 8 * c + 25 * c + 10, max P.deg 1⟩ : PolyBound).eval x.length =
        (c * (4 * c + 1) + 8 * c + 25 * c + 10) * (x.length + 1) ^ max P.deg 1 := rfl
    rw [hmul, hrhs] at hadd
    have hc1 : c * (4 * (c * (x.length + 1) ^ P.deg) + (x.length + 1) ^ P.deg) ≤
        c * (4 * c + 1) * (x.length + 1) ^ max P.deg 1 := by
      have h1 : 4 * (c * (x.length + 1) ^ P.deg) + (x.length + 1) ^ P.deg =
          (4 * c + 1) * (x.length + 1) ^ P.deg := by ring
      rw [h1, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hp1
    have hc2 : c * (8 * x.length) ≤ 8 * c * (x.length + 1) ^ max P.deg 1 := by
      have : c * (8 * x.length) = 8 * c * x.length := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (by omega)
    have hc3 : c + 3 + c * 20 ≤ (25 * c + 10) * (x.length + 1) ^ max P.deg 1 := by
      nlinarith
    change (runRepeat _ x c initAcc).steps ≤ B.eval x.length
    dsimp only [B]
    nlinarith

/-- Oracle-free program reversing a binary word in quadratic time. -/
def wordRevProg : OracleProg :=
  let step : OracleProg :=
    .ite (.isNil (.fst (.snd .id)))
      (.snd .id)
      (OracleProg.pair (.tail (.fst (.snd .id)))
        (.ite (.head (.fst (.snd .id)))
          (.cons true (.snd (.snd .id)))
          (.cons false (.snd (.snd .id)))))
  .snd (.iter .id (OracleProg.pair .id (.const [])) step)

/-- `wordRevProg` is oracle-free. -/
@[simp] theorem wordRevProg_isOracleFree : wordRevProg.isOracleFree = true := rfl

/-- Exact reversal semantics and quadratic step bound of `wordRevProg`. -/
theorem runProg_wordRevProg (A : Oracle) (x : Word) :
    (runProg A wordRevProg x).val = x.reverse ∧
    (runProg A wordRevProg x).steps ≤ 60 * (x.length + 1) ^ 2 := by
  let step : OracleProg :=
    .ite (.isNil (.fst (.snd .id)))
      (.snd .id)
      (OracleProg.pair (.tail (.fst (.snd .id)))
        (.ite (.head (.fst (.snd .id)))
          (.cons true (.snd (.snd .id)))
          (.cons false (.snd (.snd .id)))))
  have hstep_cons : ∀ (b : Bool) (rem out : Word),
      (runProg A step (pairWord x (pairWord (b :: rem) out))).val = pairWord rem (b :: out) ∧
      (runProg A step (pairWord x (pairWord (b :: rem) out))).steps ≤
        20 * x.length + 30 * (rem.length + out.length) + 80 := by
    intro b rem out
    cases b with
    | false =>
        refine ⟨by simp [step, runProg, runProg_pair_val, sndWord_pairWord, fstWord_pairWord], ?_⟩
        simp only [step, OracleProg.pair, runProg, sndWord_pairWord, fstWord_pairWord,
          List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, List.tail_cons, pairWord_length, escapeWord_length, List.length_cons]
        omega
    | true =>
        refine ⟨by simp [step, runProg, runProg_pair_val, sndWord_pairWord, fstWord_pairWord], ?_⟩
        simp only [step, OracleProg.pair, runProg, sndWord_pairWord, fstWord_pairWord,
          List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, List.tail_cons, pairWord_length, escapeWord_length, List.length_cons]
        omega
  have hloop : ∀ (rem out : Word) (acc : ProgResult),
      acc.val = pairWord rem out →
      (runRepeat (runProg A step) x rem.length acc).val = pairWord [] (rem.reverse ++ out) ∧
      (runRepeat (runProg A step) x rem.length acc).steps ≤
        acc.steps + rem.length * (24 * x.length + 35 * (rem.length + out.length) + 90) := by
    intro rem
    induction rem with
    | nil =>
        intro out acc hacc
        simp [runRepeat, hacc]
    | cons b bs ih =>
        intro out acc hacc
        simp only [List.length_cons, runRepeat, hacc]
        let nextAcc : ProgResult :=
          { val := (runProg A step (pairWord x (pairWord (b :: bs) out))).val
            steps := acc.steps + (runProg A step (pairWord x (pairWord (b :: bs) out))).steps +
              2 * x.length + (pairWord (b :: bs) out).length + 2
            maxSpace := max (max acc.maxSpace (pairWord x (pairWord (b :: bs) out)).length)
              (runProg A step (pairWord x (pairWord (b :: bs) out))).maxSpace
            queries := acc.queries ++ (runProg A step (pairWord x (pairWord (b :: bs) out))).queries }
        obtain ⟨hsv, hss⟩ := hstep_cons b bs out
        obtain ⟨hlv, hls⟩ := ih (b :: out) nextAcc hsv
        refine ⟨?_, ?_⟩
        · change (runRepeat (runProg A step) x bs.length nextAcc).val = _
          rw [hlv, List.reverse_cons, List.append_assoc]; rfl
        · change (runRepeat (runProg A step) x bs.length nextAcc).steps ≤ _
          have hns : nextAcc.steps ≤
              acc.steps + (22 * x.length + 32 * (bs.length + out.length) + 86) := by
            dsimp only [nextAcc]
            simp only [pairWord_length, List.length_cons]
            omega
          simp only [List.length_cons] at hls
          have hEq : bs.length + (out.length + 1) = bs.length + 1 + out.length := by omega
          rw [hEq] at hls
          nlinarith
  simp only [wordRevProg]
  change (runProg A (.snd (.iter .id (OracleProg.pair .id (.const [])) step)) x).val = x.reverse ∧
    (runProg A (.snd (.iter .id (OracleProg.pair .id (.const [])) step)) x).steps ≤
      60 * (x.length + 1) ^ 2
  simp only [runProg]
  let initAcc : ProgResult :=
    ⟨(runProg A (OracleProg.pair .id (.const [])) x).val,
      1 + (runProg A (OracleProg.pair .id (.const [])) x).steps + 1,
      max x.length (runProg A (OracleProg.pair .id (.const [])) x).maxSpace,
      [] ++ (runProg A (OracleProg.pair .id (.const [])) x).queries⟩
  have hinit : initAcc.val = pairWord x [] := by
    dsimp only [initAcc]; rw [runProg_pair_val]; rfl
  obtain ⟨hlv, hls⟩ := hloop x [] initAcc hinit
  refine ⟨?_, ?_⟩
  · change sndWord (runRepeat (runProg A step) x x.length initAcc).val = _
    rw [hlv, sndWord_pairWord, List.append_nil]
  · change (runRepeat (runProg A step) x x.length initAcc).steps +
      (runRepeat (runProg A step) x x.length initAcc).val.length + 1 ≤ _
    rw [hlv, pairWord_length, List.length_nil, List.length_append, List.length_reverse,
      List.length_nil]
    have his : initAcc.steps ≤ 5 * x.length + 15 := by
      simp only [initAcc, OracleProg.pair, runProg, escapeWord_length, List.length_cons,
        List.length_nil]
      omega
    simp only [List.length_nil, Nat.add_zero] at hls
    nlinarith

/-- Every `PolyTimeFn` has polynomial output length. -/
theorem polyTimeFn_length_bound {f : Word → Word} (hf : PolyTimeFn f) :
    ∃ T : PolyBound, ∀ x : Word, (f x).length ≤ T.eval x.length := by
  obtain ⟨p, T, _, hT, hval⟩ := hf
  refine ⟨PolyBound.lin.add T, fun x => ?_⟩
  rw [← hval x]
  have h1 := runProg_val_length_le emptyOracle p x
  have h2 := hT x
  have h3 := PolyBound.le_add PolyBound.lin T x.length
  simp only [PolyBound.eval_lin] at h3
  omega

/-- The identity function is `PolyTimeFn`. -/
theorem polyTimeFn_id : PolyTimeFn id :=
  ⟨.id, PolyBound.const 1, rfl, fun _ => by simp [runProg], fun _ => rfl⟩

/-- Every constant function is `PolyTimeFn`. -/
theorem polyTimeFn_const (w : Word) : PolyTimeFn (fun _ => w) :=
  ⟨.const w, PolyBound.const (w.length + 1), rfl, fun _ => by simp [runProg], fun _ => rfl⟩

/-- Composition of two `PolyTimeFn`s is `PolyTimeFn`. -/
theorem polyTimeFn_comp {g f : Word → Word} (hg : PolyTimeFn g) (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => g (f x)) := by
  obtain ⟨pg, Tg, hgf, hTg, hvg⟩ := hg
  obtain ⟨pf, Tf, hff, hTf, hvf⟩ := hf
  let lenF := PolyBound.lin.add Tf
  refine ⟨.comp pg pf, (Tf.add (Tg.comp lenF)).add (PolyBound.const 1),
    by simp [OracleProg.isOracleFree, hgf, hff], fun x => ?_, fun x => by simp [runProg, hvf, hvg]⟩
  simp only [runProg]
  have h1 := hTf x
  have hflen : (runProg emptyOracle pf x).val.length ≤ lenF.eval x.length := by
    have hvl := runProg_val_length_le emptyOracle pf x
    have hadd := PolyBound.le_add PolyBound.lin Tf x.length
    simp only [PolyBound.eval_lin] at hadd
    dsimp only [lenF]
    omega
  have h2 := Nat.le_trans (hTg _) (Nat.le_trans (Tg.mono hflen) (Tg.eval_comp_le lenF x.length))
  have h3 := PolyBound.le_add (Tf.add (Tg.comp lenF)) (PolyBound.const 1) x.length
  have h4 := PolyBound.le_add Tf (Tg.comp lenF) x.length
  simp only [PolyBound.eval_const] at h3
  omega

/-- Prepending a constant bit to a `PolyTimeFn` is `PolyTimeFn`. -/
theorem polyTimeFn_cons (b : Bool) {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => b :: f x) := by
  obtain ⟨p, T, hfree, hT, hv⟩ := hf
  refine ⟨.cons b p, T.add (PolyBound.const 1), hfree, fun x => ?_, fun x => by simp [runProg, hv]⟩
  simp only [runProg]
  have h1 := hT x
  have h2 := PolyBound.le_add T (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at h2
  omega

/-- Pairing two `PolyTimeFn`s via `pairWord` is `PolyTimeFn`. -/
theorem polyTimeFn_pair {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => pairWord (f x) (g x)) := by
  obtain ⟨pf, Tf, hff, hTf, hvf⟩ := hf
  obtain ⟨pg, Tg, hgf, hTg, hvg⟩ := hg
  let Lf := PolyBound.lin.add Tf
  let Lg := PolyBound.lin.add Tg
  let B := ((Tf.add Tg).add ((PolyBound.const 4).mul Lf)).add (Lg.add (PolyBound.const 10))
  refine ⟨OracleProg.pair pf pg, B, by simp [hff, hgf], fun x => ?_, fun x => ?_⟩
  · simp only [OracleProg.pair, runProg, escapeWord_length, List.length_cons]
    have h1 := hTf x
    have h2 := hTg x
    have hlf : (runProg emptyOracle pf x).val.length ≤ Lf.eval x.length := by
      have hv := runProg_val_length_le emptyOracle pf x
      have ha := PolyBound.le_add PolyBound.lin Tf x.length
      simp only [PolyBound.eval_lin] at ha; dsimp only [Lf]; omega
    have hlg : (runProg emptyOracle pg x).val.length ≤ Lg.eval x.length := by
      have hv := runProg_val_length_le emptyOracle pg x
      have ha := PolyBound.le_add PolyBound.lin Tg x.length
      simp only [PolyBound.eval_lin] at ha; dsimp only [Lg]; omega
    have hb1 := PolyBound.le_add ((Tf.add Tg).add ((PolyBound.const 4).mul Lf))
      (Lg.add (PolyBound.const 10)) x.length
    have hb2 := PolyBound.le_add (Tf.add Tg) ((PolyBound.const 4).mul Lf) x.length
    have hb3 := PolyBound.le_add Tf Tg x.length
    have hb4 := PolyBound.le_add Lg (PolyBound.const 10) x.length
    have hb5 := PolyBound.eval_mul (PolyBound.const 4) Lf x.length
    simp only [PolyBound.eval_const] at hb4 hb5
    dsimp only [B]
    omega
  · rw [runProg_pair_val, hvf, hvg]

/-- `fstWord` is `PolyTimeFn`. -/
theorem polyTimeFn_fst : PolyTimeFn fstWord := by
  refine ⟨.fst .id, PolyBound.lin.add (PolyBound.const 2), rfl, fun x => ?_, fun _ => rfl⟩
  simp only [runProg]
  have h := PolyBound.le_add PolyBound.lin (PolyBound.const 2) x.length
  simp only [PolyBound.eval_lin, PolyBound.eval_const] at h
  omega

/-- `sndWord` is `PolyTimeFn`. -/
theorem polyTimeFn_snd : PolyTimeFn sndWord := by
  refine ⟨.snd .id, PolyBound.lin.add (PolyBound.const 2), rfl, fun x => ?_, fun _ => rfl⟩
  simp only [runProg]
  have h := PolyBound.le_add PolyBound.lin (PolyBound.const 2) x.length
  simp only [PolyBound.eval_lin, PolyBound.eval_const] at h
  omega

/-- Polynomial-time many-one (Karp) reducibility `L₁ ≤_m^p L₂`. -/
def PolyManyOneRed (L₁ L₂ : Lang) : Prop :=
  ∃ f : Word → Word, PolyTimeFn f ∧ ∀ x : Word, L₁ x = L₂ (f x)

/-- Reflexivity of `≤_m^p`. -/
theorem polyManyOneRed_refl (L : Lang) : PolyManyOneRed L L :=
  ⟨id, polyTimeFn_id, fun _ => rfl⟩

/-- Transitivity of `≤_m^p`. -/
theorem polyManyOneRed_trans {L₁ L₂ L₃ : Lang}
    (h12 : PolyManyOneRed L₁ L₂) (h23 : PolyManyOneRed L₂ L₃) :
    PolyManyOneRed L₁ L₃ := by
  obtain ⟨f, hf, h1⟩ := h12
  obtain ⟨g, hg, h2⟩ := h23
  exact ⟨fun x => g (f x), polyTimeFn_comp hg hf, fun x => (h1 x).trans (h2 (f x))⟩

/-- Evaluates oracle `B` non-adaptively on a `pairWord`-linked list of queries (stopping on `[]`
or after `fuel` queries), returning the answer bit-list. -/
def evalQueryList (B : Oracle) : Nat → Word → Word
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, w@(_ :: _) => B (fstWord w) :: evalQueryList B fuel (sndWord w)

/-- Polynomial-time non-adaptive truth-table reducibility `L₁ ≤_{tt}^p L₂`: a polynomial-time
generator produces a packed list of queries, oracle `L₂` answers up to `Tq(|x|)` queries in
parallel, and a polynomial-time evaluator decides `L₁ x` from `(x, answers)`. -/
def PolyTruthTableRed (L₁ L₂ : Lang) : Prop :=
  ∃ (gen eval : Word → Word) (Tq : PolyBound),
    PolyTimeFn gen ∧
    PolyTimeFn eval ∧
    ∀ x : Word,
      wordToBool (eval (pairWord x (evalQueryList L₂ (Tq.eval x.length) (gen x)))) = L₁ x

/-- Polynomial-time adaptive Turing (Cook) reducibility `L₁ ≤_T^p L₂ := L₁ ∈ P^{L₂}`. -/
def PolyTuringRed (L₁ L₂ : Lang) : Prop := InPOracle L₂ L₁

/-- Every `≤_m^p` reduction is a `≤_{tt}^p` reduction (issuing 1 non-adaptive query). -/
theorem polyManyOne_imp_polyTruthTable {L₁ L₂ : Lang} (h : PolyManyOneRed L₁ L₂) :
    PolyTruthTableRed L₁ L₂ := by
  obtain ⟨f, hf, hred⟩ := h
  refine ⟨fun x => pairWord (f x) [], sndWord, PolyBound.const 1,
    polyTimeFn_pair hf (polyTimeFn_const []), polyTimeFn_snd, fun x => ?_⟩
  cases hp : pairWord (f x) [] with
  | nil =>
      have hl := congrArg List.length hp
      simp at hl
  | cons b bs =>
      have heq : evalQueryList L₂ 1 (b :: bs) = [L₂ (f x)] := by
        simp only [evalQueryList, ← hp, fstWord_pairWord]
      simp only [PolyBound.eval_const, hp, heq, sndWord_pairWord, wordToBool_singleton]
      exact (hred x).symm

/-- Every `≤_{tt}^p` reduction is a `≤_T^p` reduction. -/
theorem polyTruthTable_imp_polyTuring {L₁ L₂ : Lang} (h : PolyTruthTableRed L₁ L₂) :
    PolyTuringRed L₁ L₂ := by
  obtain ⟨gen, eval, Tq, ⟨pg, Tg, hgf, hTg, hvg⟩, ⟨pe, Te, hef, hTe, hve⟩, hspec⟩ := h
  obtain ⟨Tones, hTones⟩ := runProg_polyUnaryProg L₂ Tq
  let qStep : OracleProg :=
    .ite (.isNil (.fst (.snd .id)))
      (.snd .id)
      (OracleProg.pair (.snd (.fst (.snd .id)))
        (.ite (.query (.fst (.fst (.snd .id))))
          (.cons true (.snd (.snd .id)))
          (.cons false (.snd (.snd .id)))))
  let runQ : OracleProg :=
    .snd (.iter (polyUnaryProg Tq) (OracleProg.pair pg (.const [])) qStep)
  let fullProg : OracleProg :=
    .comp pe (OracleProg.pair .id (.comp wordRevProg runQ))
  have hqStep_nil : ∀ (x out : Word),
      (runProg L₂ qStep (pairWord x (pairWord [] out))).val = pairWord [] out ∧
      (runProg L₂ qStep (pairWord x (pairWord [] out))).steps ≤
        12 * x.length + 12 * out.length + 40 := by
    intro x out
    refine ⟨by simp [qStep, runProg, sndWord_pairWord, fstWord_pairWord], ?_⟩
    simp only [qStep, runProg, sndWord_pairWord, fstWord_pairWord, List.isEmpty_nil,
      wordToBool_singleton, ↓reduceIte, pairWord_length, List.length_nil]
    omega
  have hqStep_cons : ∀ (x : Word) (b_hd : Bool) (bs out : Word),
      let w := b_hd :: bs
      (runProg L₂ qStep (pairWord x (pairWord w out))).val =
        pairWord (sndWord w) (L₂ (fstWord w) :: out) ∧
      (runProg L₂ qStep (pairWord x (pairWord w out))).steps ≤
        20 * x.length + 40 * w.length + 30 * out.length + 100 := by
    intro x b_hd bs out
    let w := b_hd :: bs
    have hfl := fstWord_length_le w
    have hsl := sndWord_length_le w
    have hw_ne : w.isEmpty = false := rfl
    cases hL : L₂ (fstWord w) with
    | false =>
        refine ⟨by simp [qStep, runProg, runProg_pair_val, sndWord_pairWord, fstWord_pairWord,
          show b_hd :: bs = w from rfl, hL, hw_ne], ?_⟩
        simp only [qStep, OracleProg.pair, runProg, sndWord_pairWord, fstWord_pairWord,
          show b_hd :: bs = w from rfl, hw_ne, wordToBool_singleton, Bool.false_eq_true,
          ↓reduceIte, hL, pairWord_length, escapeWord_length, List.length_cons]
        omega
    | true =>
        refine ⟨by simp [qStep, runProg, runProg_pair_val, sndWord_pairWord, fstWord_pairWord,
          show b_hd :: bs = w from rfl, hL, hw_ne], ?_⟩
        simp only [qStep, OracleProg.pair, runProg, sndWord_pairWord, fstWord_pairWord,
          show b_hd :: bs = w from rfl, hw_ne, wordToBool_singleton, Bool.false_eq_true,
          ↓reduceIte, hL, pairWord_length, escapeWord_length, List.length_cons]
        omega
  have hloop : ∀ (x : Word) (n : Nat) (rem out : Word) (acc : ProgResult),
      acc.val = pairWord rem out →
      (∃ rem' : Word, rem'.length ≤ rem.length ∧
        (runRepeat (runProg L₂ qStep) x n acc).val =
          pairWord rem' ((evalQueryList L₂ n rem).reverse ++ out)) ∧
      (runRepeat (runProg L₂ qStep) x n acc).steps ≤
        acc.steps + n * (25 * x.length + 45 * rem.length + 35 * (out.length + n) + 120) := by
    intro x n
    induction n with
    | zero =>
        intro rem out acc hacc
        exact ⟨⟨rem, Nat.le_refl _, by simp [runRepeat, evalQueryList, hacc]⟩, by simp [runRepeat]⟩
    | succ k ih =>
        intro rem out acc hacc
        simp only [runRepeat, hacc]
        let nextAcc : ProgResult :=
          { val := (runProg L₂ qStep (pairWord x (pairWord rem out))).val
            steps := acc.steps + (runProg L₂ qStep (pairWord x (pairWord rem out))).steps +
              2 * x.length + (pairWord rem out).length + 2
            maxSpace := max (max acc.maxSpace (pairWord x (pairWord rem out)).length)
              (runProg L₂ qStep (pairWord x (pairWord rem out))).maxSpace
            queries := acc.queries ++ (runProg L₂ qStep (pairWord x (pairWord rem out))).queries }
        cases rem with
        | nil =>
            obtain ⟨hsv, hss⟩ := hqStep_nil x out
            obtain ⟨⟨rem', hrem', hlv⟩, hls⟩ := ih [] out nextAcc hsv
            refine ⟨⟨rem', hrem', ?_⟩, ?_⟩
            · change (runRepeat (runProg L₂ qStep) x k nextAcc).val = _
              rw [hlv]
              have hnil_q : evalQueryList L₂ k [] = [] := by cases k <;> rfl
              simp [evalQueryList, hnil_q]
            · change (runRepeat (runProg L₂ qStep) x k nextAcc).steps ≤ _
              have hns : nextAcc.steps ≤ acc.steps + (14 * x.length + 13 * out.length + 44) := by
                dsimp only [nextAcc]; simp only [pairWord_length, List.length_nil]; omega
              simp only [List.length_nil] at hls ⊢
              nlinarith
        | cons b bs =>
            obtain ⟨hsv, hss⟩ := hqStep_cons x b bs out
            obtain ⟨⟨rem', hrem', hlv⟩, hls⟩ :=
              ih (sndWord (b :: bs)) (L₂ (fstWord (b :: bs)) :: out) nextAcc hsv
            have hsl := sndWord_length_le (b :: bs)
            refine ⟨⟨rem', Nat.le_trans hrem' hsl, ?_⟩, ?_⟩
            · change (runRepeat (runProg L₂ qStep) x k nextAcc).val = _
              rw [hlv]
              simp only [evalQueryList, List.reverse_cons, List.append_assoc, List.singleton_append]
            · change (runRepeat (runProg L₂ qStep) x k nextAcc).steps ≤ _
              have hns : nextAcc.steps ≤
                  acc.steps + (22 * x.length + 42 * (b :: bs).length + 31 * out.length + 104) := by
                dsimp only [nextAcc]; simp only [pairWord_length]; omega
              simp only [List.length_cons] at hls hns hsl ⊢
              nlinarith
  have hrunQ : ∀ x : Word,
      (runProg L₂ runQ x).val = (evalQueryList L₂ (Tq.eval x.length) (gen x)).reverse ∧
      (runProg L₂ runQ x).steps ≤
        Tones.eval x.length + Tg.eval x.length +
        Tq.eval x.length * (25 * x.length + 45 * (x.length + Tg.eval x.length) +
          35 * Tq.eval x.length + 125) + 10 * (x.length + Tg.eval x.length) + 50 := by
    intro x
    obtain ⟨hov, hos⟩ := hTones x
    have hge := (runProg_oracleFree_eq L₂ emptyOracle pg hgf x).1
    have hgv : (runProg L₂ pg x).val = gen x := by rw [hge, hvg x]
    have hgs : (runProg L₂ pg x).steps ≤ Tg.eval x.length := by rw [hge]; exact hTg x
    have hgl : (gen x).length ≤ x.length + Tg.eval x.length := by
      rw [← hgv]; exact Nat.le_trans (runProg_val_length_le L₂ pg x) (Nat.add_le_add_left hgs _)
    let initAcc : ProgResult :=
      ⟨(runProg L₂ (OracleProg.pair pg (.const [])) x).val,
        (runProg L₂ (polyUnaryProg Tq) x).steps +
          (runProg L₂ (OracleProg.pair pg (.const [])) x).steps + 1,
        max (runProg L₂ (polyUnaryProg Tq) x).maxSpace
          (runProg L₂ (OracleProg.pair pg (.const [])) x).maxSpace,
        (runProg L₂ (polyUnaryProg Tq) x).queries ++
          (runProg L₂ (OracleProg.pair pg (.const [])) x).queries⟩
    have hinit : initAcc.val = pairWord (gen x) [] := by
      dsimp only [initAcc]; rw [runProg_pair_val, hgv]; rfl
    simp only [runQ, runProg, hov, List.length_replicate]
    obtain ⟨⟨rem', hrem', hlv⟩, hls⟩ := hloop x (Tq.eval x.length) (gen x) [] initAcc hinit
    refine ⟨?_, ?_⟩
    · change sndWord (runRepeat (runProg L₂ qStep) x (Tq.eval x.length) initAcc).val = _
      rw [hlv, sndWord_pairWord, List.append_nil]
    · change (runRepeat (runProg L₂ qStep) x (Tq.eval x.length) initAcc).steps +
        (runRepeat (runProg L₂ qStep) x (Tq.eval x.length) initAcc).val.length + 1 ≤ _
      have hpair_steps : (runProg L₂ (OracleProg.pair pg (.const [])) x).steps ≤
          Tg.eval x.length + 4 * (x.length + Tg.eval x.length) + 15 := by
        simp only [OracleProg.pair, runProg, escapeWord_length, List.length_cons, List.length_nil]
        rw [hgv]; omega
      have hres_len : (runRepeat (runProg L₂ qStep) x (Tq.eval x.length) initAcc).val.length ≤
          2 * (x.length + Tg.eval x.length) + Tq.eval x.length + 2 := by
        rw [hlv, pairWord_length, List.length_append, List.length_nil, List.length_reverse]
        have heql : (evalQueryList L₂ (Tq.eval x.length) (gen x)).length ≤ Tq.eval x.length := by
          clear * -
          generalize Tq.eval x.length = m
          generalize gen x = w
          induction m generalizing w with
          | zero => simp [evalQueryList]
          | succ m ihm =>
              cases w with
              | nil => simp [evalQueryList]
              | cons b bs =>
                  simp only [evalQueryList, List.length_cons]
                  exact Nat.succ_le_succ (ihm _)
        omega
      have his : initAcc.steps ≤ Tones.eval x.length + Tg.eval x.length +
          4 * (x.length + Tg.eval x.length) + 16 := by
        dsimp only [initAcc]; omega
      simp only [List.length_nil, Nat.zero_add] at hls
      nlinarith
  have heql_len : ∀ x : Word,
      (evalQueryList L₂ (Tq.eval x.length) (gen x)).length ≤ Tq.eval x.length := by
    intro x
    generalize Tq.eval x.length = m
    generalize gen x = w
    induction m generalizing w with
    | zero => simp [evalQueryList]
    | succ m ihm =>
        cases w with
        | nil => simp [evalQueryList]
        | cons b bs =>
            simp only [evalQueryList, List.length_cons]
            exact Nat.succ_le_succ (ihm _)
  let QBound : PolyBound :=
    ((Tones.add Tg).add (Tq.mul (((PolyBound.const 70).mul PolyBound.lin).add
      (((PolyBound.const 45).mul Tg).add (((PolyBound.const 35).mul Tq).add
        (PolyBound.const 125)))))).add
      (((PolyBound.const 10).mul (PolyBound.lin.add Tg)).add (PolyBound.const 50))
  let RevBound : PolyBound := (PolyBound.const 60).mul ((Tq.add (PolyBound.const 1)).mul
    (Tq.add (PolyBound.const 1)))
  let PairLen : PolyBound := ((PolyBound.const 2).mul PolyBound.lin).add
    (Tq.add (PolyBound.const 2))
  let TotalBound : PolyBound :=
    (QBound.add RevBound).add ((Te.comp PairLen).add
      (((PolyBound.const 6).mul PolyBound.lin).add (Tq.add (PolyBound.const 30))))
  refine ⟨fullProg, TotalBound, fun x => ?_, fun x => ?_⟩
  · obtain ⟨hqv, hqs⟩ := hrunQ x
    obtain ⟨hrv, hrs⟩ := runProg_wordRevProg L₂ (runProg L₂ runQ x).val
    have hpe := (runProg_oracleFree_eq L₂ emptyOracle pe hef
      (pairWord x (evalQueryList L₂ (Tq.eval x.length) (gen x)))).1
    have hrev_len : (runProg L₂ runQ x).val.length ≤ Tq.eval x.length := by
      rw [hqv, List.length_reverse]; exact heql_len x
    have hrev_val : (runProg L₂ (.comp wordRevProg runQ) x).val =
        evalQueryList L₂ (Tq.eval x.length) (gen x) := by
      simp only [runProg]
      rw [hrv, hqv, List.reverse_reverse]
    have hpair_val : (runProg L₂ (OracleProg.pair .id (.comp wordRevProg runQ)) x).val =
        pairWord x (evalQueryList L₂ (Tq.eval x.length) (gen x)) := by
      rw [runProg_pair_val, hrev_val]; rfl
    have hplen : (pairWord x (evalQueryList L₂ (Tq.eval x.length) (gen x))).length ≤
        PairLen.eval x.length := by
      rw [pairWord_length]
      have h1 := heql_len x
      have h2 := PolyBound.le_add ((PolyBound.const 2).mul PolyBound.lin)
        (Tq.add (PolyBound.const 2)) x.length
      have h3 := PolyBound.eval_mul (PolyBound.const 2) PolyBound.lin x.length
      have h4 := PolyBound.le_add Tq (PolyBound.const 2) x.length
      simp only [PolyBound.eval_const, PolyBound.eval_lin] at h3 h4
      dsimp only [PairLen]
      omega
    have hqB : (runProg L₂ runQ x).steps ≤ QBound.eval x.length := by
      have ha1 := PolyBound.le_add ((Tones.add Tg).add (Tq.mul (((PolyBound.const 70).mul PolyBound.lin).add
        (((PolyBound.const 45).mul Tg).add (((PolyBound.const 35).mul Tq).add
          (PolyBound.const 125))))))
        (((PolyBound.const 10).mul (PolyBound.lin.add Tg)).add (PolyBound.const 50)) x.length
      have ha2 := PolyBound.le_add (Tones.add Tg) (Tq.mul (((PolyBound.const 70).mul PolyBound.lin).add
        (((PolyBound.const 45).mul Tg).add (((PolyBound.const 35).mul Tq).add
          (PolyBound.const 125))))) x.length
      have ha3 := PolyBound.le_add Tones Tg x.length
      have hm1 := PolyBound.eval_mul Tq (((PolyBound.const 70).mul PolyBound.lin).add
        (((PolyBound.const 45).mul Tg).add (((PolyBound.const 35).mul Tq).add
          (PolyBound.const 125)))) x.length
      have ha4 := PolyBound.le_add ((PolyBound.const 70).mul PolyBound.lin)
        (((PolyBound.const 45).mul Tg).add (((PolyBound.const 35).mul Tq).add
          (PolyBound.const 125))) x.length
      have ha5 := PolyBound.le_add ((PolyBound.const 45).mul Tg)
        (((PolyBound.const 35).mul Tq).add (PolyBound.const 125)) x.length
      have ha6 := PolyBound.le_add ((PolyBound.const 35).mul Tq) (PolyBound.const 125) x.length
      have hm2 := PolyBound.eval_mul (PolyBound.const 70) PolyBound.lin x.length
      have hm3 := PolyBound.eval_mul (PolyBound.const 45) Tg x.length
      have hm4 := PolyBound.eval_mul (PolyBound.const 35) Tq x.length
      have ha7 := PolyBound.le_add ((PolyBound.const 10).mul (PolyBound.lin.add Tg))
        (PolyBound.const 50) x.length
      have hm5 := PolyBound.eval_mul (PolyBound.const 10) (PolyBound.lin.add Tg) x.length
      have ha8 := PolyBound.le_add PolyBound.lin Tg x.length
      simp only [PolyBound.eval_const, PolyBound.eval_lin] at ha6 hm2 hm3 hm4 ha7 hm5 ha8
      have hmid : 25 * x.length + 45 * (x.length + Tg.eval x.length) +
          35 * Tq.eval x.length + 125 ≤
          (((PolyBound.const 70).mul PolyBound.lin).add
            (((PolyBound.const 45).mul Tg).add (((PolyBound.const 35).mul Tq).add
              (PolyBound.const 125)))).eval x.length := by omega
      have hmul_le := Nat.mul_le_mul_left (Tq.eval x.length) hmid
      dsimp only [QBound]
      nlinarith
    have hrB : (runProg L₂ wordRevProg (runProg L₂ runQ x).val).steps ≤ RevBound.eval x.length := by
      have ha := PolyBound.le_add Tq (PolyBound.const 1) x.length
      have hm1 := PolyBound.eval_mul (PolyBound.const 60)
        ((Tq.add (PolyBound.const 1)).mul (Tq.add (PolyBound.const 1))) x.length
      have hm2 := PolyBound.eval_mul (Tq.add (PolyBound.const 1)) (Tq.add (PolyBound.const 1)) x.length
      simp only [PolyBound.eval_const] at ha hm1
      dsimp only [RevBound]
      nlinarith
    have heS : (runProg L₂ pe (pairWord x (evalQueryList L₂ (Tq.eval x.length) (gen x)))).steps ≤
        (Te.comp PairLen).eval x.length := by
      rw [hpe]
      exact Nat.le_trans (hTe _) (Nat.le_trans (Te.mono hplen) (Te.eval_comp_le PairLen x.length))
    simp only [fullProg, runProg, hpair_val]
    have hcomp_s : (runProg L₂ (OracleProg.pair .id (.comp wordRevProg runQ)) x).steps ≤
        QBound.eval x.length + RevBound.eval x.length + 4 * x.length + Tq.eval x.length + 20 := by
      have hrv_len : (runProg L₂ wordRevProg (runProg L₂ runQ x).val).val.length =
          (evalQueryList L₂ (Tq.eval x.length) (gen x)).length := by
        rw [hrv, hqv, List.reverse_reverse]
      simp only [OracleProg.pair, runProg, escapeWord_length, List.length_cons, hrv_len]
      have hl := heql_len x
      omega
    have ht1 := PolyBound.le_add (QBound.add RevBound)
      ((Te.comp PairLen).add (((PolyBound.const 6).mul PolyBound.lin).add
        (Tq.add (PolyBound.const 30)))) x.length
    have ht2 := PolyBound.le_add QBound RevBound x.length
    have ht3 := PolyBound.le_add (Te.comp PairLen)
      (((PolyBound.const 6).mul PolyBound.lin).add (Tq.add (PolyBound.const 30))) x.length
    have ht4 := PolyBound.le_add ((PolyBound.const 6).mul PolyBound.lin)
      (Tq.add (PolyBound.const 30)) x.length
    have ht5 := PolyBound.eval_mul (PolyBound.const 6) PolyBound.lin x.length
    have ht6 := PolyBound.le_add Tq (PolyBound.const 30) x.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at ht5 ht6
    dsimp only [TotalBound]
    omega
  · obtain ⟨hqv, _⟩ := hrunQ x
    obtain ⟨hrv, _⟩ := runProg_wordRevProg L₂ (runProg L₂ runQ x).val
    have hpe := (runProg_oracleFree_eq L₂ emptyOracle pe hef
      (pairWord x (evalQueryList L₂ (Tq.eval x.length) (gen x)))).1
    simp only [fullProg, runProg, runProg_pair_val]
    rw [hrv, hqv, List.reverse_reverse, hpe, hve, hspec x]

/-! ## Section 4: Syntactic Oracle Transformations (`inlineOracle`) & Closure of `P^A`, `NP^A` -/

/-- Syntactically replaces every `.query arg` node by `.notB (.notB (.comp pInner arg))`,
inlining an oracle-deciding program `pInner` directly into `pOuter`. -/
def inlineOracle (pOuter pInner : OracleProg) : OracleProg :=
  match pOuter with
  | .const w => .const w
  | .id => .id
  | .cons b p => .cons b (inlineOracle p pInner)
  | .isNil p => .isNil (inlineOracle p pInner)
  | .head p => .head (inlineOracle p pInner)
  | .tail p => .tail (inlineOracle p pInner)
  | .notB p => .notB (inlineOracle p pInner)
  | .andB p q => .andB (inlineOracle p pInner) (inlineOracle q pInner)
  | .escape p => .escape (inlineOracle p pInner)
  | .append p q => .append (inlineOracle p pInner) (inlineOracle q pInner)
  | .fst p => .fst (inlineOracle p pInner)
  | .snd p => .snd (inlineOracle p pInner)
  | .eqWord p q => .eqWord (inlineOracle p pInner) (inlineOracle q pInner)
  | .lenLe p q => .lenLe (inlineOracle p pInner) (inlineOracle q pInner)
  | .comp g f => .comp (inlineOracle g pInner) (inlineOracle f pInner)
  | .ite c t e =>
      .ite (inlineOracle c pInner) (inlineOracle t pInner) (inlineOracle e pInner)
  | .iter b i s =>
      .iter (inlineOracle b pInner) (inlineOracle i pInner) (inlineOracle s pInner)
  | .query arg => .notB (.notB (.comp pInner (inlineOracle arg pInner)))

/-- Inlining an oracle-free program yields an oracle-free program. -/
theorem inlineOracle_isOracleFree (pOuter pInner : OracleProg) (hi : pInner.isOracleFree = true) :
    (inlineOracle pOuter pInner).isOracleFree = true := by
  induction pOuter <;> simp [inlineOracle, OracleProg.isOracleFree, *]

/-- Exact semantic preservation and multiplicative step bound for syntactic oracle inlining
`inlineOracle`. -/
theorem runProg_inlineOracle (A B : Oracle) (pOuter pInner : OracleProg)
    (T_in : PolyBound) (hInner : PolyTimeProg A pInner T_in)
    (hB : ∀ q, wordToBool (runProg A pInner q).val = B q)
    (K : Nat) :
    ∀ x : Word, (runProg B pOuter x).maxQueryLen ≤ K →
      (runProg A (inlineOracle pOuter pInner) x).val = (runProg B pOuter x).val ∧
      (runProg A (inlineOracle pOuter pInner) x).steps ≤
        (runProg B pOuter x).steps * (T_in.eval K + 4) := by
  let M := T_in.eval K + 4
  have hM : 1 ≤ M := by omega
  have hle : ∀ a : Nat, a ≤ a * M := fun a => Nat.le_mul_of_pos_right a hM
  induction pOuter with
  | const w => intro x _; exact ⟨rfl, hle _⟩
  | id => intro x _; exact ⟨rfl, hle _⟩
  | cons b p ih =>
      intro x hq; obtain ⟨hv, hs⟩ := ih x hq
      exact ⟨by simp [inlineOracle, runProg, hv], by simp only [inlineOracle, runProg]; nlinarith⟩
  | isNil p ih =>
      intro x hq; obtain ⟨hv, hs⟩ := ih x hq
      exact ⟨by simp [inlineOracle, runProg, hv], by simp only [inlineOracle, runProg]; nlinarith⟩
  | head p ih =>
      intro x hq; obtain ⟨hv, hs⟩ := ih x hq
      exact ⟨by simp [inlineOracle, runProg, hv], by simp only [inlineOracle, runProg]; nlinarith⟩
  | tail p ih =>
      intro x hq; obtain ⟨hv, hs⟩ := ih x hq
      exact ⟨by simp [inlineOracle, runProg, hv], by simp only [inlineOracle, runProg]; nlinarith⟩
  | notB p ih =>
      intro x hq; obtain ⟨hv, hs⟩ := ih x hq
      exact ⟨by simp [inlineOracle, runProg, hv], by simp only [inlineOracle, runProg]; nlinarith⟩
  | andB p q ihp ihq =>
      intro x hq; rw [maxQueryLen_le_iff] at hq
      obtain ⟨hvp, hsp⟩ := ihp x (maxQueryLen_le_iff.mpr fun u hu => hq u (List.mem_append_left _ hu))
      obtain ⟨hvq, hsq⟩ := ihq x (maxQueryLen_le_iff.mpr fun u hu => hq u (List.mem_append_right _ hu))
      exact ⟨by simp [inlineOracle, runProg, hvp, hvq], by simp only [inlineOracle, runProg]; nlinarith⟩
  | escape p ih =>
      intro x hq; obtain ⟨hv, hs⟩ := ih x hq
      exact ⟨by simp [inlineOracle, runProg, hv],
        by simp only [inlineOracle, runProg, hv]; nlinarith⟩
  | append p q ihp ihq =>
      intro x hq; rw [maxQueryLen_le_iff] at hq
      obtain ⟨hvp, hsp⟩ := ihp x (maxQueryLen_le_iff.mpr fun u hu => hq u (List.mem_append_left _ hu))
      obtain ⟨hvq, hsq⟩ := ihq x (maxQueryLen_le_iff.mpr fun u hu => hq u (List.mem_append_right _ hu))
      exact ⟨by simp [inlineOracle, runProg, hvp, hvq],
        by simp only [inlineOracle, runProg, hvp, hvq]; nlinarith⟩
  | fst p ih =>
      intro x hq; obtain ⟨hv, hs⟩ := ih x hq
      exact ⟨by simp [inlineOracle, runProg, hv],
        by simp only [inlineOracle, runProg, hv]; nlinarith⟩
  | snd p ih =>
      intro x hq; obtain ⟨hv, hs⟩ := ih x hq
      exact ⟨by simp [inlineOracle, runProg, hv],
        by simp only [inlineOracle, runProg, hv]; nlinarith⟩
  | eqWord p q ihp ihq =>
      intro x hq; rw [maxQueryLen_le_iff] at hq
      obtain ⟨hvp, hsp⟩ := ihp x (maxQueryLen_le_iff.mpr fun u hu => hq u (List.mem_append_left _ hu))
      obtain ⟨hvq, hsq⟩ := ihq x (maxQueryLen_le_iff.mpr fun u hu => hq u (List.mem_append_right _ hu))
      exact ⟨by simp [inlineOracle, runProg, hvp, hvq],
        by simp only [inlineOracle, runProg, hvp, hvq]; nlinarith⟩
  | lenLe p q ihp ihq =>
      intro x hq; rw [maxQueryLen_le_iff] at hq
      obtain ⟨hvp, hsp⟩ := ihp x (maxQueryLen_le_iff.mpr fun u hu => hq u (List.mem_append_left _ hu))
      obtain ⟨hvq, hsq⟩ := ihq x (maxQueryLen_le_iff.mpr fun u hu => hq u (List.mem_append_right _ hu))
      exact ⟨by simp [inlineOracle, runProg, hvp, hvq],
        by simp only [inlineOracle, runProg, hvp, hvq]; nlinarith⟩
  | comp g f ihg ihf =>
      intro x hq; rw [maxQueryLen_le_iff] at hq
      obtain ⟨hvf, hsf⟩ := ihf x (maxQueryLen_le_iff.mpr fun u hu => hq u (List.mem_append_left _ hu))
      obtain ⟨hvg, hsg⟩ := ihg (runProg B f x).val
        (maxQueryLen_le_iff.mpr fun u hu => hq u (List.mem_append_right _ hu))
      exact ⟨by simp [inlineOracle, runProg, hvf, hvg],
        by simp only [inlineOracle, runProg, hvf]; nlinarith⟩
  | ite c t e ihc iht ihe =>
      intro x hq
      simp only [inlineOracle, runProg] at hq ⊢
      split at hq
      · next hct =>
          rw [maxQueryLen_le_iff] at hq
          obtain ⟨hvc, hsc⟩ := ihc x (maxQueryLen_le_iff.mpr fun u hu => hq u (List.mem_append_left _ hu))
          obtain ⟨hvt, hst⟩ := iht x (maxQueryLen_le_iff.mpr fun u hu => hq u (List.mem_append_right _ hu))
          simp only [hvc, hct, ↓reduceIte]
          exact ⟨hvt, by nlinarith⟩
      · next hcf =>
          rw [maxQueryLen_le_iff] at hq
          obtain ⟨hvc, hsc⟩ := ihc x (maxQueryLen_le_iff.mpr fun u hu => hq u (List.mem_append_left _ hu))
          obtain ⟨hve, hse⟩ := ihe x (maxQueryLen_le_iff.mpr fun u hu => hq u (List.mem_append_right _ hu))
          have hcf' : wordToBool (runProg B c x).val = false := Bool.eq_false_iff.mpr hcf
          simp only [hvc, hcf', Bool.false_eq_true, ↓reduceIte]
          exact ⟨hve, by nlinarith⟩
  | iter b i s ihb ihi ihs =>
      intro x hq
      simp only [inlineOracle, runProg] at hq ⊢
      have hqb : (runProg B b x).maxQueryLen ≤ K := by
        rw [maxQueryLen_le_iff] at hq ⊢
        intro u hu
        exact hq u (runRepeat_queries_subset (runProg B s) x _ _ u (List.mem_append_left _ hu))
      have hqi : (runProg B i x).maxQueryLen ≤ K := by
        rw [maxQueryLen_le_iff] at hq ⊢
        intro u hu
        exact hq u (runRepeat_queries_subset (runProg B s) x _ _ u (List.mem_append_right _ hu))
      obtain ⟨hvb, hsb⟩ := ihb x hqb
      obtain ⟨hvi, hsi⟩ := ihi x hqi
      rw [hvb]
      have aux : ∀ (n : Nat) (acc1 acc2 : ProgResult),
          acc1.val = acc2.val →
          acc1.steps ≤ acc2.steps * M →
          (runRepeat (runProg B s) x n acc2).maxQueryLen ≤ K →
          (runRepeat (runProg A (inlineOracle s pInner)) x n acc1).val =
            (runRepeat (runProg B s) x n acc2).val ∧
          (runRepeat (runProg A (inlineOracle s pInner)) x n acc1).steps ≤
            (runRepeat (runProg B s) x n acc2).steps * M := by
        intro n
        induction n with
        | zero => intro a1 a2 hv' hs' _; exact ⟨hv', hs'⟩
        | succ m ihm =>
            intro a1 a2 hv' hs' hqm
            simp only [runRepeat, hv'] at hqm ⊢
            have hqs : (runProg B s (pairWord x a2.val)).maxQueryLen ≤ K := by
              rw [maxQueryLen_le_iff] at hqm ⊢
              intro u hu
              exact hqm u (runRepeat_queries_subset (runProg B s) x m _ u (List.mem_append_right _ hu))
            obtain ⟨hvs, hss⟩ := ihs (pairWord x a2.val) hqs
            have hlin := hle (2 * x.length + a2.val.length + 2)
            exact ihm _ _ hvs (by dsimp only [M] at *; nlinarith) hqm
      have h1 := hle 1
      exact aux (runProg B b x).val.length _ _ hvi (by dsimp only [M] at *; nlinarith) hq
  | query arg iha =>
      intro x hq
      rw [maxQueryLen_le_iff] at hq
      have hqa : (runProg B arg x).maxQueryLen ≤ K :=
        maxQueryLen_le_iff.mpr fun u hu => hq u (List.mem_append_left _ hu)
      have hqlen : (runProg B arg x).val.length ≤ K :=
        hq (runProg B arg x).val (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨hva, hsa⟩ := iha x hqa
      have hin := Nat.le_trans (hInner (runProg B arg x).val) (T_in.mono hqlen)
      refine ⟨?_, ?_⟩
      · simp [inlineOracle, runProg, hva, hB]
      · simp only [inlineOracle, runProg, hva]
        nlinarith

/-- Equivalence of `InP L` (oracle-free) and `InPOracle emptyOracle L`. -/
theorem inP_iff_inPOracle_empty (L : Lang) : InP L ↔ InPOracle emptyOracle L := by
  constructor
  · rintro ⟨p, T, _, hT, hv⟩
    exact ⟨p, T, hT, hv⟩
  · rintro ⟨p, T, hT, hv⟩
    let pIn : OracleProg := .const [false]
    have hInFree : pIn.isOracleFree = true := rfl
    have hInTime : PolyTimeProg emptyOracle pIn (PolyBound.const 2) := fun _ => by
      simp [pIn, runProg]
    have hInEq : ∀ q, wordToBool (runProg emptyOracle pIn q).val = emptyOracle q := fun _ => rfl
    refine ⟨inlineOracle p pIn, T.mul (PolyBound.const 6),
      inlineOracle_isOracleFree p pIn hInFree, fun x => ?_, fun x => ?_⟩
    · obtain ⟨_, hs⟩ := runProg_inlineOracle emptyOracle emptyOracle p pIn (PolyBound.const 2)
        hInTime hInEq (x.length + T.eval x.length) x
        (Nat.le_trans (runProg_maxQueryLen_le emptyOracle p x) (Nat.add_le_add_left (hT x) _))
      simp only [PolyBound.eval_const] at hs
      rw [PolyBound.eval_mul, PolyBound.eval_const]
      exact Nat.le_trans hs (Nat.mul_le_mul_right 6 (hT x))
    · obtain ⟨hval, _⟩ := runProg_inlineOracle emptyOracle emptyOracle p pIn (PolyBound.const 2)
        hInTime hInEq (x.length + T.eval x.length) x
        (Nat.le_trans (runProg_maxQueryLen_le emptyOracle p x) (Nat.add_le_add_left (hT x) _))
      rw [hval, hv x]

/-- Every `InP` language lies in `InPOracle A` for every oracle `A`. -/
theorem inP_subset_inPOracle (A : Oracle) {L : Lang} (hL : InP L) : InPOracle A L := by
  obtain ⟨p, T, hfree, hT, hv⟩ := hL
  refine ⟨p, T, fun x => ?_, fun x => ?_⟩
  · rw [(runProg_oracleFree_eq A emptyOracle p hfree x).1]; exact hT x
  · rw [(runProg_oracleFree_eq A emptyOracle p hfree x).1]; exact hv x

/-- Every oracle `A` is decided in `P^A` with a single query. -/
theorem inPOracle_self (A : Oracle) : InPOracle A A := by
  refine ⟨.query .id, PolyBound.lin.add (PolyBound.const 2), fun x => ?_, fun x => ?_⟩
  · simp only [runProg]
    have h := PolyBound.le_add PolyBound.lin (PolyBound.const 2) x.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at h
    omega
  · simp [runProg]

/-- **Transitivity of `≤_T^p` (`P^{P^A} = P^A`):** if `L ∈ P^B` and `B ∈ P^A`, then `L ∈ P^A`. -/
theorem inPOracle_trans {A B L : Lang} (hLB : InPOracle B L) (hBA : InPOracle A B) :
    InPOracle A L := by
  obtain ⟨pOut, Tout, hTout, hvOut⟩ := hLB
  obtain ⟨pIn, Tin, hTin, hvIn⟩ := hBA
  let Kbound := PolyBound.lin.add Tout
  let Ttotal := Tout.mul ((Tin.comp Kbound).add (PolyBound.const 4))
  refine ⟨inlineOracle pOut pIn, Ttotal, fun x => ?_, fun x => ?_⟩
  · have hK : (runProg B pOut x).maxQueryLen ≤ Kbound.eval x.length := by
      have h1 := runProg_maxQueryLen_le B pOut x
      have h2 := hTout x
      have h3 := PolyBound.le_add PolyBound.lin Tout x.length
      simp only [PolyBound.eval_lin] at h3
      dsimp only [Kbound]
      omega
    obtain ⟨_, hs⟩ := runProg_inlineOracle A B pOut pIn Tin hTin hvIn (Kbound.eval x.length) x hK
    have h1 : Tin.eval (Kbound.eval x.length) + 4 ≤
        ((Tin.comp Kbound).add (PolyBound.const 4)).eval x.length := by
      have hc := Tin.eval_comp_le Kbound x.length
      have ha := PolyBound.le_add (Tin.comp Kbound) (PolyBound.const 4) x.length
      simp only [PolyBound.eval_const] at ha
      omega
    rw [show Ttotal.eval x.length = Tout.eval x.length *
      ((Tin.comp Kbound).add (PolyBound.const 4)).eval x.length from PolyBound.eval_mul _ _ _]
    exact Nat.le_trans hs (Nat.mul_le_mul (hTout x) h1)
  · have hK : (runProg B pOut x).maxQueryLen ≤ Kbound.eval x.length := by
      have h1 := runProg_maxQueryLen_le B pOut x
      have h2 := hTout x
      have h3 := PolyBound.le_add PolyBound.lin Tout x.length
      simp only [PolyBound.eval_lin] at h3
      dsimp only [Kbound]
      omega
    obtain ⟨hv, _⟩ := runProg_inlineOracle A B pOut pIn Tin hTin hvIn (Kbound.eval x.length) x hK
    rw [hv, hvOut x]

/-- **`NP^{P^A} = NP^A`:** inlining a `P^A` oracle into an `NP^B` verifier yields an `NP^A`
verifier. -/
theorem inNPOracle_of_inPOracle {A B L : Lang} (hLB : InNPOracle B L) (hBA : InPOracle A B) :
    InNPOracle A L := by
  obtain ⟨pOut, Tout, Tw, hTout, hvOut⟩ := hLB
  obtain ⟨pIn, Tin, hTin, hvIn⟩ := hBA
  let Kbound := PolyBound.lin.add Tout
  let Ttotal := Tout.mul ((Tin.comp Kbound).add (PolyBound.const 4))
  refine ⟨inlineOracle pOut pIn, Ttotal, Tw, fun z => ?_, fun x => ?_⟩
  · have hK : (runProg B pOut z).maxQueryLen ≤ Kbound.eval z.length := by
      have h1 := runProg_maxQueryLen_le B pOut z
      have h2 := hTout z
      have h3 := PolyBound.le_add PolyBound.lin Tout z.length
      simp only [PolyBound.eval_lin] at h3
      dsimp only [Kbound]
      omega
    obtain ⟨_, hs⟩ := runProg_inlineOracle A B pOut pIn Tin hTin hvIn (Kbound.eval z.length) z hK
    have h1 : Tin.eval (Kbound.eval z.length) + 4 ≤
        ((Tin.comp Kbound).add (PolyBound.const 4)).eval z.length := by
      have hc := Tin.eval_comp_le Kbound z.length
      have ha := PolyBound.le_add (Tin.comp Kbound) (PolyBound.const 4) z.length
      simp only [PolyBound.eval_const] at ha
      omega
    rw [show Ttotal.eval z.length = Tout.eval z.length *
      ((Tin.comp Kbound).add (PolyBound.const 4)).eval z.length from PolyBound.eval_mul _ _ _]
    exact Nat.le_trans hs (Nat.mul_le_mul (hTout z) h1)
  · rw [hvOut x]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    let z := pairWord x w
    have hK : (runProg B pOut z).maxQueryLen ≤ Kbound.eval z.length := by
      have h1 := runProg_maxQueryLen_le B pOut z
      have h2 := hTout z
      have h3 := PolyBound.le_add PolyBound.lin Tout z.length
      simp only [PolyBound.eval_lin] at h3
      dsimp only [Kbound]
      omega
    obtain ⟨hv, _⟩ := runProg_inlineOracle A B pOut pIn Tin hTin hvIn (Kbound.eval z.length) z hK
    rw [hv]

/-- Every `InNP` language admits an oracle-free polynomial-time verifier. -/
theorem inNP_iff_oracleFree (L : Lang) :
    InNP L ↔ ∃ (p : OracleProg) (T Tw : PolyBound),
      p.isOracleFree = true ∧ PolyTimeProg emptyOracle p T ∧
      ∀ x : Word, L x = true ↔
        ∃ w : Word, w.length ≤ Tw.eval x.length ∧
          wordToBool (runProg emptyOracle p (pairWord x w)).val = true := by
  constructor
  · rintro ⟨p, T, Tw, hT, hv⟩
    let pIn : OracleProg := .const [false]
    have hInTime : PolyTimeProg emptyOracle pIn (PolyBound.const 2) := fun _ => by
      simp [pIn, runProg]
    refine ⟨inlineOracle p pIn, T.mul (PolyBound.const 6), Tw,
      inlineOracle_isOracleFree p pIn rfl, fun z => ?_, fun x => ?_⟩
    · obtain ⟨_, hs⟩ := runProg_inlineOracle emptyOracle emptyOracle p pIn (PolyBound.const 2)
        hInTime (fun _ => rfl) (z.length + T.eval z.length) z
        (Nat.le_trans (runProg_maxQueryLen_le emptyOracle p z) (Nat.add_le_add_left (hT z) _))
      simp only [PolyBound.eval_const] at hs
      rw [PolyBound.eval_mul, PolyBound.eval_const]
      exact Nat.le_trans hs (Nat.mul_le_mul_right 6 (hT z))
    · rw [hv x]
      refine exists_congr fun w => and_congr_right fun _ => ?_
      let z := pairWord x w
      obtain ⟨hval, _⟩ := runProg_inlineOracle emptyOracle emptyOracle p pIn (PolyBound.const 2)
        hInTime (fun _ => rfl) (z.length + T.eval z.length) z
        (Nat.le_trans (runProg_maxQueryLen_le emptyOracle p z) (Nat.add_le_add_left (hT z) _))
      rw [hval]
  · rintro ⟨p, T, Tw, _, hT, hv⟩
    exact ⟨p, T, Tw, hT, hv⟩

/-- `P^A` is closed under complement. -/
theorem inPOracle_comp {A L : Lang} (hL : InPOracle A L) : InPOracle A (compLang L) := by
  obtain ⟨p, T, hT, hv⟩ := hL
  refine ⟨.notB p, T.add (PolyBound.const 1), fun x => ?_, fun x => ?_⟩
  · simp only [runProg]
    have h1 := hT x
    have h2 := PolyBound.le_add T (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at h2
    omega
  · simp [runProg, compLang, hv x]

/-- `P` is closed under complement. -/
theorem inP_comp {L : Lang} (hL : InP L) : InP (compLang L) :=
  (inP_iff_inPOracle_empty _).mpr (inPOracle_comp ((inP_iff_inPOracle_empty _).mp hL))

/-- `P^A` is closed under intersection. -/
theorem inPOracle_inter {A L₁ L₂ : Lang} (h1 : InPOracle A L₁) (h2 : InPOracle A L₂) :
    InPOracle A (interLang L₁ L₂) := by
  obtain ⟨p1, T1, hT1, hv1⟩ := h1
  obtain ⟨p2, T2, hT2, hv2⟩ := h2
  refine ⟨.andB p1 p2, (T1.add T2).add (PolyBound.const 1), fun x => ?_, fun x => ?_⟩
  · simp only [runProg]
    have s1 := hT1 x
    have s2 := hT2 x
    have ha1 := PolyBound.le_add (T1.add T2) (PolyBound.const 1) x.length
    have ha2 := PolyBound.le_add T1 T2 x.length
    simp only [PolyBound.eval_const] at ha1
    omega
  · simp [runProg, interLang, hv1 x, hv2 x]

/-- `P^A` is closed under union. -/
theorem inPOracle_union {A L₁ L₂ : Lang} (h1 : InPOracle A L₁) (h2 : InPOracle A L₂) :
    InPOracle A (unionLang L₁ L₂) := by
  have hc := inPOracle_comp (inPOracle_inter (inPOracle_comp h1) (inPOracle_comp h2))
  have heq : compLang (interLang (compLang L₁) (compLang L₂)) = unionLang L₁ L₂ := by
    funext x; simp [compLang, interLang, unionLang]
  exact heq ▸ hc

/-- `P^A` is closed under set difference `L₁ \ L₂`. -/
theorem inPOracle_diff {A L₁ L₂ : Lang} (h1 : InPOracle A L₁) (h2 : InPOracle A L₂) :
    InPOracle A (diffLang L₁ L₂) :=
  inPOracle_inter h1 (inPOracle_comp h2)

/-- `P^A` is closed under tagged disjoint union `L₁ ⊕ L₂`. -/
theorem inPOracle_disjointUnion {A L₁ L₂ : Lang} (h1 : InPOracle A L₁) (h2 : InPOracle A L₂) :
    InPOracle A (disjointUnionLang L₁ L₂) := by
  obtain ⟨p1, T1, hT1, hv1⟩ := h1
  obtain ⟨p2, T2, hT2, hv2⟩ := h2
  let prog : OracleProg :=
    .ite (.isNil .id) (.const [false])
      (.ite (.head .id) (.comp p2 (.tail .id)) (.comp p1 (.tail .id)))
  refine ⟨prog, (T1.add T2).add (PolyBound.const 15), fun x => ?_, fun x => ?_⟩
  · cases x with
    | nil =>
        simp only [prog, runProg, List.isEmpty_nil, wordToBool_singleton, ↓reduceIte,
          List.length_nil, List.length_singleton]
        have ha := PolyBound.le_add (T1.add T2) (PolyBound.const 15) 0
        simp only [PolyBound.eval_const] at ha
        omega
    | cons b xs =>
        cases b with
        | false =>
            simp only [prog, runProg, List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true,
              ↓reduceIte, List.headD_cons, List.tail_cons, List.length_cons]
            have s1 : (runProg A p1 xs).steps ≤ T1.eval (xs.length + 1) :=
              Nat.le_trans (hT1 xs) (T1.mono (Nat.le_succ xs.length))
            have ha1 := PolyBound.le_add (T1.add T2) (PolyBound.const 15) (xs.length + 1)
            have ha2 := PolyBound.le_add T1 T2 (xs.length + 1)
            simp only [PolyBound.eval_const] at ha1
            change _ ≤ ((T1.add T2).add (PolyBound.const 15)).eval (xs.length + 1)
            omega
        | true =>
            simp only [prog, runProg, List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true,
              ↓reduceIte, List.headD_cons, List.tail_cons, List.length_cons]
            have s2 : (runProg A p2 xs).steps ≤ T2.eval (xs.length + 1) :=
              Nat.le_trans (hT2 xs) (T2.mono (Nat.le_succ xs.length))
            have ha1 := PolyBound.le_add (T1.add T2) (PolyBound.const 15) (xs.length + 1)
            have ha2 := PolyBound.le_add T1 T2 (xs.length + 1)
            simp only [PolyBound.eval_const] at ha1
            change _ ≤ ((T1.add T2).add (PolyBound.const 15)).eval (xs.length + 1)
            omega
  · cases x with
    | nil => simp [prog, runProg, disjointUnionLang]
    | cons b xs =>
        cases b <;> simp [prog, runProg, disjointUnionLang, hv1 xs, hv2 xs]

/-- `P` is closed under union. -/
theorem inP_union {L₁ L₂ : Lang} (h1 : InP L₁) (h2 : InP L₂) : InP (unionLang L₁ L₂) :=
  (inP_iff_inPOracle_empty _).mpr
    (inPOracle_union ((inP_iff_inPOracle_empty _).mp h1) ((inP_iff_inPOracle_empty _).mp h2))

/-- `P` is closed under intersection. -/
theorem inP_inter {L₁ L₂ : Lang} (h1 : InP L₁) (h2 : InP L₂) : InP (interLang L₁ L₂) :=
  (inP_iff_inPOracle_empty _).mpr
    (inPOracle_inter ((inP_iff_inPOracle_empty _).mp h1) ((inP_iff_inPOracle_empty _).mp h2))

/-- `P` is closed under disjoint union. -/
theorem inP_disjointUnion {L₁ L₂ : Lang} (h1 : InP L₁) (h2 : InP L₂) :
    InP (disjointUnionLang L₁ L₂) :=
  (inP_iff_inPOracle_empty _).mpr
    (inPOracle_disjointUnion ((inP_iff_inPOracle_empty _).mp h1) ((inP_iff_inPOracle_empty _).mp h2))

/-- `P^A` is closed downward under `≤_m^p`. -/
theorem inPOracle_of_polyManyOne {A L₁ L₂ : Lang} (hred : PolyManyOneRed L₁ L₂)
    (h2 : InPOracle A L₂) : InPOracle A L₁ := by
  obtain ⟨f, ⟨pf, Tf, hff, hTf, hvf⟩, heq⟩ := hred
  obtain ⟨p2, T2, hT2, hv2⟩ := h2
  let Lf := PolyBound.lin.add Tf
  refine ⟨.comp p2 pf, (Tf.add (T2.comp Lf)).add (PolyBound.const 1), fun x => ?_, fun x => ?_⟩
  · simp only [runProg]
    have hfe := (runProg_oracleFree_eq A emptyOracle pf hff x).1
    rw [hfe]
    have h1 := hTf x
    have hflen : (runProg emptyOracle pf x).val.length ≤ Lf.eval x.length := by
      have hv := runProg_val_length_le emptyOracle pf x
      have ha := PolyBound.le_add PolyBound.lin Tf x.length
      simp only [PolyBound.eval_lin] at ha; dsimp only [Lf]; omega
    have h2' := Nat.le_trans (hT2 _) (Nat.le_trans (T2.mono hflen) (T2.eval_comp_le Lf x.length))
    have h3 := PolyBound.le_add (Tf.add (T2.comp Lf)) (PolyBound.const 1) x.length
    have h4 := PolyBound.le_add Tf (T2.comp Lf) x.length
    simp only [PolyBound.eval_const] at h3
    omega
  · simp only [runProg]
    rw [(runProg_oracleFree_eq A emptyOracle pf hff x).1, hvf x, hv2 (f x), ← heq x]

/-- Every `≤_m^p` reduction is a `≤_T^p` reduction. -/
theorem polyManyOne_imp_polyTuring {L₁ L₂ : Lang} (h : PolyManyOneRed L₁ L₂) :
    PolyTuringRed L₁ L₂ :=
  inPOracle_of_polyManyOne h (inPOracle_self L₂)

/-- `P` is closed downward under `≤_m^p`. -/
theorem inP_of_polyManyOne {L₁ L₂ : Lang} (hred : PolyManyOneRed L₁ L₂) (h2 : InP L₂) :
    InP L₁ :=
  (inP_iff_inPOracle_empty _).mpr (inPOracle_of_polyManyOne hred ((inP_iff_inPOracle_empty _).mp h2))

/-- `P^A` is closed downward under `≤_{tt}^p`. -/
theorem inPOracle_of_polyTruthTable {A L₁ L₂ : Lang} (hred : PolyTruthTableRed L₁ L₂)
    (h2 : InPOracle A L₂) : InPOracle A L₁ :=
  inPOracle_trans (polyTruthTable_imp_polyTuring hred) h2

/-- **`P^A = P^{¬A}` (oracle-negation invariance):** complementing an oracle does not change
`P^A`. -/
theorem inPOracle_comp_iff (A L : Lang) : InPOracle (compLang A) L ↔ InPOracle A L := by
  constructor
  · intro h
    exact inPOracle_trans h (inPOracle_comp (inPOracle_self A))
  · intro h
    have hA : InPOracle (compLang A) A := by
      have h1 := inPOracle_comp (inPOracle_self (compLang A))
      rwa [compLang_compLang] at h1
    exact inPOracle_trans h hA

/-- **`NP^A = NP^{¬A}` (oracle-negation invariance for `NP`):** complementing an oracle does not
change `NP^A`. -/
theorem inNPOracle_comp_iff (A L : Lang) : InNPOracle (compLang A) L ↔ InNPOracle A L := by
  constructor
  · intro h
    exact inNPOracle_of_inPOracle h (inPOracle_comp (inPOracle_self A))
  · intro h
    have hA : InPOracle (compLang A) A := by
      have h1 := inPOracle_comp (inPOracle_self (compLang A))
      rwa [compLang_compLang] at h1
    exact inNPOracle_of_inPOracle h hA

/-- Every `P^A` language belongs to `NP^A` (ignoring the empty witness). -/
theorem inPOracle_subset_inNPOracle {A L : Lang} (hL : InPOracle A L) : InNPOracle A L := by
  obtain ⟨p, T, hT, hv⟩ := hL
  refine ⟨.comp p (.fst .id), (PolyBound.lin.add T).add (PolyBound.const 5), PolyBound.const 0,
    fun z => ?_, fun x => ?_⟩
  · simp only [runProg]
    have hf := fstWord_length_le z
    have h1 := Nat.le_trans (hT (fstWord z)) (T.mono hf)
    have ha1 := PolyBound.le_add (PolyBound.lin.add T) (PolyBound.const 5) z.length
    have ha2 := PolyBound.le_add PolyBound.lin T z.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at ha1 ha2
    omega
  · constructor
    · intro hLx
      refine ⟨[], by simp, ?_⟩
      simp only [runProg, fstWord_pairWord, hv x, hLx]
    · rintro ⟨w, _, hw⟩
      simp only [runProg, fstWord_pairWord, hv x] at hw
      exact hw

/-- Every `P^A` language belongs to `co-NP^A`. -/
theorem inPOracle_subset_inCoNPOracle {A L : Lang} (hL : InPOracle A L) : InCoNPOracle A L :=
  inPOracle_subset_inNPOracle (inPOracle_comp hL)

/-- Every oracle `A` lies in `NP^A`. -/
theorem inNPOracle_self (A : Oracle) : InNPOracle A A :=
  inPOracle_subset_inNPOracle (inPOracle_self A)

/-- Every oracle `A` lies in `co-NP^A`. -/
theorem inCoNPOracle_self (A : Oracle) : InCoNPOracle A A :=
  inPOracle_subset_inCoNPOracle (inPOracle_self A)

/-- `NP^A` is closed downward under `≤_m^p`. -/
theorem inNPOracle_of_polyManyOne {A L₁ L₂ : Lang} (hred : PolyManyOneRed L₁ L₂)
    (h2 : InNPOracle A L₂) : InNPOracle A L₁ := by
  obtain ⟨f, hf, hfeq⟩ := hred
  obtain ⟨pf, Tf, hff, hTf, hvf⟩ := hf
  obtain ⟨p, T, Tw, hT, hv⟩ := h2
  obtain ⟨Tu, hTu⟩ := runProg_polyUnaryProg A Tw
  have hlenf : ∀ x : Word, (f x).length ≤ (PolyBound.lin.add Tf).eval x.length := by
    intro x
    rw [← hvf x]
    have h1 := runProg_val_length_le emptyOracle pf x
    have h2' := hTf x
    have h3 := PolyBound.le_add PolyBound.lin Tf x.length
    simp only [PolyBound.eval_lin] at h3; omega
  let Lf := PolyBound.lin.add Tf
  let pmap : OracleProg := OracleProg.pair (.comp pf (.fst .id)) (.snd .id)
  let pcheck : OracleProg :=
    .andB (.lenLe (.snd .id) (.comp (polyUnaryProg Tw) (.comp pf (.fst .id)))) (.comp p pmap)
  let MapLen : PolyBound := ((PolyBound.const 2).mul Lf).add (PolyBound.lin.add (PolyBound.const 2))
  let Ttotal : PolyBound :=
    ((Tu.comp Lf).add (T.comp MapLen)).add
      ((((PolyBound.const 2).mul Tf).add ((PolyBound.const 6).mul Lf)).add
        (((PolyBound.const 8).mul PolyBound.lin).add ((Tw.comp Lf).add (PolyBound.const 40))))
  refine ⟨pcheck, Ttotal, Tw.comp Lf, fun z => ?_, fun x => ?_⟩
  · have hfl := fstWord_length_le z
    have hsl := sndWord_length_le z
    have hpfe := (runProg_oracleFree_eq A emptyOracle pf hff (fstWord z)).1
    have hpfv : (runProg A pf (fstWord z)).val = f (fstWord z) := by rw [hpfe, hvf]
    have hpfs : (runProg A pf (fstWord z)).steps ≤ Tf.eval z.length := by
      rw [hpfe]; exact Nat.le_trans (hTf _) (Tf.mono hfl)
    have hflz : (f (fstWord z)).length ≤ Lf.eval z.length :=
      Nat.le_trans (hlenf (fstWord z)) (Lf.mono hfl)
    obtain ⟨huv, hus⟩ := hTu (f (fstWord z))
    have hus' : (runProg A (polyUnaryProg Tw) (f (fstWord z))).steps ≤ (Tu.comp Lf).eval z.length :=
      Nat.le_trans hus (Nat.le_trans (Tu.mono hflz) (Tu.eval_comp_le Lf z.length))
    have htw' : Tw.eval (f (fstWord z)).length ≤ (Tw.comp Lf).eval z.length :=
      Nat.le_trans (Tw.mono hflz) (Tw.eval_comp_le Lf z.length)
    have hpmap_val : (runProg A pmap z).val = pairWord (f (fstWord z)) (sndWord z) := by
      simp only [pmap, runProg_pair_val, runProg, hpfv]
    have hpmap_len : (pairWord (f (fstWord z)) (sndWord z)).length ≤ MapLen.eval z.length := by
      rw [pairWord_length]
      have h1 := PolyBound.le_add ((PolyBound.const 2).mul Lf)
        (PolyBound.lin.add (PolyBound.const 2)) z.length
      have h2 := PolyBound.eval_mul (PolyBound.const 2) Lf z.length
      have h3 := PolyBound.le_add PolyBound.lin (PolyBound.const 2) z.length
      simp only [PolyBound.eval_const, PolyBound.eval_lin] at h2 h3
      dsimp only [MapLen]
      omega
    have hps : (runProg A p (pairWord (f (fstWord z)) (sndWord z))).steps ≤
        (T.comp MapLen).eval z.length :=
      Nat.le_trans (hT _) (Nat.le_trans (T.mono hpmap_len) (T.eval_comp_le MapLen z.length))
    have hstep_check : (runProg A pcheck z).steps ≤
        (Tu.comp Lf).eval z.length + (T.comp MapLen).eval z.length +
        2 * Tf.eval z.length + 6 * Lf.eval z.length + 8 * (z.length + 1) +
        (Tw.comp Lf).eval z.length + 40 := by
      have hp_eq : (runProg A p (escapeWord (f (fstWord z)) ++ true :: true :: sndWord z)).steps =
          (runProg A p (pairWord (f (fstWord z)) (sndWord z))).steps := by
        simp [pairWord, List.append_assoc]
      simp only [pcheck, pmap, OracleProg.pair, runProg, hpfv, huv, escapeWord_length,
        List.length_cons, List.length_replicate, hp_eq]
      omega
    have ht1 := PolyBound.le_add ((Tu.comp Lf).add (T.comp MapLen))
      ((((PolyBound.const 2).mul Tf).add ((PolyBound.const 6).mul Lf)).add
        (((PolyBound.const 8).mul PolyBound.lin).add ((Tw.comp Lf).add (PolyBound.const 40)))) z.length
    have ht2 := PolyBound.le_add (Tu.comp Lf) (T.comp MapLen) z.length
    have ht3 := PolyBound.le_add (((PolyBound.const 2).mul Tf).add ((PolyBound.const 6).mul Lf))
      (((PolyBound.const 8).mul PolyBound.lin).add ((Tw.comp Lf).add (PolyBound.const 40))) z.length
    have ht4 := PolyBound.le_add ((PolyBound.const 2).mul Tf) ((PolyBound.const 6).mul Lf) z.length
    have ht5 := PolyBound.le_add ((PolyBound.const 8).mul PolyBound.lin)
      ((Tw.comp Lf).add (PolyBound.const 40)) z.length
    have ht6 := PolyBound.le_add (Tw.comp Lf) (PolyBound.const 40) z.length
    have hm1 := PolyBound.eval_mul (PolyBound.const 2) Tf z.length
    have hm2 := PolyBound.eval_mul (PolyBound.const 6) Lf z.length
    have hm3 := PolyBound.eval_mul (PolyBound.const 8) PolyBound.lin z.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at ht6 hm1 hm2 hm3
    dsimp only [Ttotal]
    omega
  · rw [hfeq x, hv (f x)]
    have hval_eq : ∀ w : Word,
        wordToBool (runProg A pcheck (pairWord x w)).val = true ↔
          w.length ≤ Tw.eval (f x).length ∧
          wordToBool (runProg A p (pairWord (f x) w)).val = true := by
      intro w
      have hpfe := (runProg_oracleFree_eq A emptyOracle pf hff x).1
      have hpfv : (runProg A pf x).val = f x := by rw [hpfe, hvf]
      obtain ⟨huv, _⟩ := hTu (f x)
      simp only [pcheck, pmap, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
        hpfv, huv, List.length_replicate, wordToBool_singleton, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hwlen, hacc⟩
      refine ⟨w, Nat.le_trans hwlen (Nat.le_trans (Tw.mono (hlenf x)) (Tw.eval_comp_le Lf x.length)),
        (hval_eq w).mpr ⟨hwlen, hacc⟩⟩
    · rintro ⟨w, _, hacc⟩
      obtain ⟨hwlen, hacc'⟩ := (hval_eq w).mp hacc
      exact ⟨w, hwlen, hacc'⟩

/-- `NP^A` is closed under union. -/
theorem inNPOracle_union {A L₁ L₂ : Lang} (h1 : InNPOracle A L₁) (h2 : InNPOracle A L₂) :
    InNPOracle A (unionLang L₁ L₂) := by
  obtain ⟨p1, T1, Tw1, hT1, hv1⟩ := h1
  obtain ⟨p2, T2, Tw2, hT2, hv2⟩ := h2
  obtain ⟨Tu1, hTu1⟩ := runProg_polyUnaryProg A Tw1
  obtain ⟨Tu2, hTu2⟩ := runProg_polyUnaryProg A Tw2
  let sub1 : OracleProg :=
    .andB (.lenLe (.tail (.snd .id)) (.comp (polyUnaryProg Tw1) (.fst .id)))
      (.comp p1 (OracleProg.pair (.fst .id) (.tail (.snd .id))))
  let sub2 : OracleProg :=
    .andB (.lenLe (.tail (.snd .id)) (.comp (polyUnaryProg Tw2) (.fst .id)))
      (.comp p2 (OracleProg.pair (.fst .id) (.tail (.snd .id))))
  let prog : OracleProg :=
    .ite (.isNil (.snd .id)) (.const [false]) (.ite (.head (.snd .id)) sub2 sub1)
  let PairB : PolyBound := ((PolyBound.const 3).mul PolyBound.lin).add (PolyBound.const 2)
  let Ttotal : PolyBound :=
    ((Tu1.add Tu2).add ((T1.add T2).comp PairB)).add
      ((Tw1.add Tw2).add (((PolyBound.const 20).mul PolyBound.lin).add (PolyBound.const 60)))
  refine ⟨prog, Ttotal, (Tw1.add Tw2).add (PolyBound.const 1), fun z => ?_, fun x => ?_⟩
  · have hfl := fstWord_length_le z
    have hsl := sndWord_length_le z
    have htl : (sndWord z).tail.length ≤ z.length := by
      have : (sndWord z).tail.length ≤ (sndWord z).length := by simp
      omega
    have hpl : (pairWord (fstWord z) (sndWord z).tail).length ≤ PairB.eval z.length := by
      rw [pairWord_length]
      have h1' := PolyBound.le_add ((PolyBound.const 3).mul PolyBound.lin) (PolyBound.const 2) z.length
      have h2' := PolyBound.eval_mul (PolyBound.const 3) PolyBound.lin z.length
      simp only [PolyBound.eval_const, PolyBound.eval_lin] at h1' h2'
      dsimp only [PairB]
      omega
    obtain ⟨hu1v, hu1s⟩ := hTu1 (fstWord z)
    obtain ⟨hu2v, hu2s⟩ := hTu2 (fstWord z)
    have hs1 : (runProg A sub1 z).steps ≤
        Tu1.eval z.length + (T1.comp PairB).eval z.length + Tw1.eval z.length +
        12 * (z.length + 1) + 40 := by
      simp only [sub1, OracleProg.pair, runProg, hu1v, escapeWord_length, List.length_cons,
        List.length_replicate, List.length_tail]
      have hu1' := Nat.le_trans hu1s (Tu1.mono hfl)
      have htw1' := Tw1.mono hfl
      have ht1' : (runProg A p1 (escapeWord (fstWord z) ++ true :: true :: (sndWord z).tail)).steps ≤
          (T1.comp PairB).eval z.length := by
        have heq : escapeWord (fstWord z) ++ true :: true :: (sndWord z).tail =
            pairWord (fstWord z) (sndWord z).tail := by simp [pairWord, List.append_assoc]
        rw [heq]
        exact Nat.le_trans (hT1 _) (Nat.le_trans (T1.mono hpl) (T1.eval_comp_le PairB z.length))
      omega
    have hs2 : (runProg A sub2 z).steps ≤
        Tu2.eval z.length + (T2.comp PairB).eval z.length + Tw2.eval z.length +
        12 * (z.length + 1) + 40 := by
      simp only [sub2, OracleProg.pair, runProg, hu2v, escapeWord_length, List.length_cons,
        List.length_replicate, List.length_tail]
      have hu2' := Nat.le_trans hu2s (Tu2.mono hfl)
      have htw2' := Tw2.mono hfl
      have ht2' : (runProg A p2 (escapeWord (fstWord z) ++ true :: true :: (sndWord z).tail)).steps ≤
          (T2.comp PairB).eval z.length := by
        have heq : escapeWord (fstWord z) ++ true :: true :: (sndWord z).tail =
            pairWord (fstWord z) (sndWord z).tail := by simp [pairWord, List.append_assoc]
        rw [heq]
        exact Nat.le_trans (hT2 _) (Nat.le_trans (T2.mono hpl) (T2.eval_comp_le PairB z.length))
      omega
    have hcomp_add1 : (T1.comp PairB).eval z.length ≤ ((T1.add T2).comp PairB).eval z.length := by
      unfold PolyBound.comp PolyBound.add PolyBound.eval
      have h1' : T1.coeff ≤ T1.coeff + T2.coeff := Nat.le_add_right _ _
      have h2' : (PairB.coeff + 1) ^ T1.deg ≤ (PairB.coeff + 1) ^ max T1.deg T2.deg :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
      have h3' : (z.length + 1) ^ (PairB.deg * T1.deg) ≤
          (z.length + 1) ^ (PairB.deg * max T1.deg T2.deg) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
      exact Nat.mul_le_mul (Nat.mul_le_mul h1' h2') h3'
    have hcomp_add2 : (T2.comp PairB).eval z.length ≤ ((T1.add T2).comp PairB).eval z.length := by
      unfold PolyBound.comp PolyBound.add PolyBound.eval
      have h1' : T2.coeff ≤ T1.coeff + T2.coeff := Nat.le_add_left _ _
      have h2' : (PairB.coeff + 1) ^ T2.deg ≤ (PairB.coeff + 1) ^ max T1.deg T2.deg :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)
      have h3' : (z.length + 1) ^ (PairB.deg * T2.deg) ≤
          (z.length + 1) ^ (PairB.deg * max T1.deg T2.deg) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
      exact Nat.mul_le_mul (Nat.mul_le_mul h1' h2') h3'
    have ha1 := PolyBound.le_add ((Tu1.add Tu2).add ((T1.add T2).comp PairB))
      ((Tw1.add Tw2).add (((PolyBound.const 20).mul PolyBound.lin).add (PolyBound.const 60))) z.length
    have ha2 := PolyBound.le_add (Tu1.add Tu2) ((T1.add T2).comp PairB) z.length
    have ha3 := PolyBound.le_add Tu1 Tu2 z.length
    have ha4 := PolyBound.le_add (Tw1.add Tw2)
      (((PolyBound.const 20).mul PolyBound.lin).add (PolyBound.const 60)) z.length
    have ha5 := PolyBound.le_add Tw1 Tw2 z.length
    have ha6 := PolyBound.le_add ((PolyBound.const 20).mul PolyBound.lin) (PolyBound.const 60) z.length
    have hm1 := PolyBound.eval_mul (PolyBound.const 20) PolyBound.lin z.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at ha6 hm1
    simp only [prog, runProg, wordToBool_singleton]
    dsimp only [Ttotal]
    cases hnil : (sndWord z).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hhd : (sndWord z).headD false <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · simp only [↓reduceIte, List.length_singleton]
      omega
  · simp only [unionLang, Bool.or_eq_true, hv1 x, hv2 x]
    constructor
    · rintro (⟨w, hw, hacc⟩ | ⟨w, hw, hacc⟩)
      · refine ⟨false :: w, ?_, ?_⟩
        · simp only [List.length_cons]
          have h1' := PolyBound.le_add (Tw1.add Tw2) (PolyBound.const 1) x.length
          have h2' := PolyBound.le_add_left Tw1 Tw2 x.length
          simp only [PolyBound.eval_const] at h1'; omega
        · obtain ⟨hu1v, _⟩ := hTu1 x
          simp only [prog, sub1, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
            List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
            List.headD_cons, List.tail_cons, hu1v, List.length_replicate, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨hw, hacc⟩
      · refine ⟨true :: w, ?_, ?_⟩
        · simp only [List.length_cons]
          have h1' := PolyBound.le_add (Tw1.add Tw2) (PolyBound.const 1) x.length
          have h2' := PolyBound.le_add_right Tw1 Tw2 x.length
          simp only [PolyBound.eval_const] at h1'; omega
        · obtain ⟨hu2v, _⟩ := hTu2 x
          simp only [prog, sub2, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
            List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
            List.headD_cons, List.tail_cons, hu2v, List.length_replicate, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨hw, hacc⟩
    · rintro ⟨w, _, hacc⟩
      cases w with
      | nil =>
          simp [prog, runProg, sndWord_pairWord] at hacc
      | cons b ws =>
          cases b with
          | false =>
              obtain ⟨hu1v, _⟩ := hTu1 x
              simp only [prog, sub1, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
                List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
                List.headD_cons, List.tail_cons, hu1v, List.length_replicate, Bool.and_eq_true,
                decide_eq_true_eq] at hacc
              exact Or.inl ⟨ws, hacc.1, hacc.2⟩
          | true =>
              obtain ⟨hu2v, _⟩ := hTu2 x
              simp only [prog, sub2, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
                List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
                List.headD_cons, List.tail_cons, hu2v, List.length_replicate, Bool.and_eq_true,
                decide_eq_true_eq] at hacc
              exact Or.inr ⟨ws, hacc.1, hacc.2⟩

/-- `NP^A` is closed under intersection. -/
theorem inNPOracle_inter {A L₁ L₂ : Lang} (h1 : InNPOracle A L₁) (h2 : InNPOracle A L₂) :
    InNPOracle A (interLang L₁ L₂) := by
  obtain ⟨p1, T1, Tw1, hT1, hv1⟩ := h1
  obtain ⟨p2, T2, Tw2, hT2, hv2⟩ := h2
  obtain ⟨Tu1, hTu1⟩ := runProg_polyUnaryProg A Tw1
  obtain ⟨Tu2, hTu2⟩ := runProg_polyUnaryProg A Tw2
  let sub1 : OracleProg :=
    .andB (.lenLe (.fst (.snd .id)) (.comp (polyUnaryProg Tw1) (.fst .id)))
      (.comp p1 (OracleProg.pair (.fst .id) (.fst (.snd .id))))
  let sub2 : OracleProg :=
    .andB (.lenLe (.snd (.snd .id)) (.comp (polyUnaryProg Tw2) (.fst .id)))
      (.comp p2 (OracleProg.pair (.fst .id) (.snd (.snd .id))))
  let prog : OracleProg := .andB sub1 sub2
  let PairB : PolyBound := ((PolyBound.const 3).mul PolyBound.lin).add (PolyBound.const 2)
  let Ttotal : PolyBound :=
    ((Tu1.add Tu2).add ((T1.comp PairB).add (T2.comp PairB))).add
      ((Tw1.add Tw2).add (((PolyBound.const 30).mul PolyBound.lin).add (PolyBound.const 90)))
  let TwBoth : PolyBound := ((PolyBound.const 2).mul Tw1).add (Tw2.add (PolyBound.const 2))
  refine ⟨prog, Ttotal, TwBoth, fun z => ?_, fun x => ?_⟩
  · have hfl := fstWord_length_le z
    have hsl := sndWord_length_le z
    have hfsl : (fstWord (sndWord z)).length ≤ z.length :=
      Nat.le_trans (fstWord_length_le _) hsl
    have hssl : (sndWord (sndWord z)).length ≤ z.length :=
      Nat.le_trans (sndWord_length_le _) hsl
    have hpl1 : (pairWord (fstWord z) (fstWord (sndWord z))).length ≤ PairB.eval z.length := by
      rw [pairWord_length]
      have h1' := PolyBound.le_add ((PolyBound.const 3).mul PolyBound.lin) (PolyBound.const 2) z.length
      have h2' := PolyBound.eval_mul (PolyBound.const 3) PolyBound.lin z.length
      simp only [PolyBound.eval_const, PolyBound.eval_lin] at h1' h2'; dsimp only [PairB]; omega
    have hpl2 : (pairWord (fstWord z) (sndWord (sndWord z))).length ≤ PairB.eval z.length := by
      rw [pairWord_length]
      have h1' := PolyBound.le_add ((PolyBound.const 3).mul PolyBound.lin) (PolyBound.const 2) z.length
      have h2' := PolyBound.eval_mul (PolyBound.const 3) PolyBound.lin z.length
      simp only [PolyBound.eval_const, PolyBound.eval_lin] at h1' h2'; dsimp only [PairB]; omega
    obtain ⟨hu1v, hu1s⟩ := hTu1 (fstWord z)
    obtain ⟨hu2v, hu2s⟩ := hTu2 (fstWord z)
    have ht1' : (runProg A p1 (escapeWord (fstWord z) ++ true :: true :: fstWord (sndWord z))).steps ≤
        (T1.comp PairB).eval z.length := by
      have heq : escapeWord (fstWord z) ++ true :: true :: fstWord (sndWord z) =
          pairWord (fstWord z) (fstWord (sndWord z)) := by simp [pairWord, List.append_assoc]
      rw [heq]; exact Nat.le_trans (hT1 _) (Nat.le_trans (T1.mono hpl1) (T1.eval_comp_le PairB z.length))
    have ht2' : (runProg A p2 (escapeWord (fstWord z) ++ true :: true :: sndWord (sndWord z))).steps ≤
        (T2.comp PairB).eval z.length := by
      have heq : escapeWord (fstWord z) ++ true :: true :: sndWord (sndWord z) =
          pairWord (fstWord z) (sndWord (sndWord z)) := by simp [pairWord, List.append_assoc]
      rw [heq]; exact Nat.le_trans (hT2 _) (Nat.le_trans (T2.mono hpl2) (T2.eval_comp_le PairB z.length))
    have hu1' := Nat.le_trans hu1s (Tu1.mono hfl)
    have hu2' := Nat.le_trans hu2s (Tu2.mono hfl)
    have htw1' := Tw1.mono hfl
    have htw2' := Tw2.mono hfl
    have ha1 := PolyBound.le_add ((Tu1.add Tu2).add ((T1.comp PairB).add (T2.comp PairB)))
      ((Tw1.add Tw2).add (((PolyBound.const 30).mul PolyBound.lin).add (PolyBound.const 90))) z.length
    have ha2 := PolyBound.le_add (Tu1.add Tu2) ((T1.comp PairB).add (T2.comp PairB)) z.length
    have ha3 := PolyBound.le_add Tu1 Tu2 z.length
    have ha4 := PolyBound.le_add (T1.comp PairB) (T2.comp PairB) z.length
    have ha5 := PolyBound.le_add (Tw1.add Tw2)
      (((PolyBound.const 30).mul PolyBound.lin).add (PolyBound.const 90)) z.length
    have ha6 := PolyBound.le_add Tw1 Tw2 z.length
    have ha7 := PolyBound.le_add ((PolyBound.const 30).mul PolyBound.lin) (PolyBound.const 90) z.length
    have hm1 := PolyBound.eval_mul (PolyBound.const 30) PolyBound.lin z.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at ha7 hm1
    simp only [prog, sub1, sub2, OracleProg.pair, runProg, hu1v, hu2v, escapeWord_length,
      List.length_cons, List.length_replicate]
    dsimp only [Ttotal]
    omega
  · simp only [interLang, Bool.and_eq_true, hv1 x, hv2 x]
    obtain ⟨hu1v, _⟩ := hTu1 x
    obtain ⟨hu2v, _⟩ := hTu2 x
    constructor
    · rintro ⟨⟨w1, hw1, hacc1⟩, ⟨w2, hw2, hacc2⟩⟩
      refine ⟨pairWord w1 w2, ?_, ?_⟩
      · rw [pairWord_length]
        have ha1 := PolyBound.le_add ((PolyBound.const 2).mul Tw1) (Tw2.add (PolyBound.const 2)) x.length
        have hm1 := PolyBound.eval_mul (PolyBound.const 2) Tw1 x.length
        have ha2 := PolyBound.le_add Tw2 (PolyBound.const 2) x.length
        simp only [PolyBound.eval_const] at hm1 ha2
        dsimp only [TwBoth]
        omega
      · simp only [prog, sub1, sub2, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
          hu1v, hu2v, List.length_replicate, wordToBool_singleton, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨hw1, hacc1⟩, ⟨hw2, hacc2⟩⟩
    · rintro ⟨w, _, hacc⟩
      simp only [prog, sub1, sub2, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
        hu1v, hu2v, List.length_replicate, wordToBool_singleton, Bool.and_eq_true,
        decide_eq_true_eq] at hacc
      exact ⟨⟨fstWord w, hacc.1.1, hacc.1.2⟩, ⟨sndWord w, hacc.2.1, hacc.2.2⟩⟩

/-- `NP^A` is closed under tagged disjoint union `L₁ ⊕ L₂`. -/
theorem inNPOracle_disjointUnion {A L₁ L₂ : Lang} (h1 : InNPOracle A L₁) (h2 : InNPOracle A L₂) :
    InNPOracle A (disjointUnionLang L₁ L₂) := by
  obtain ⟨p1, T1, Tw1, hT1, hv1⟩ := h1
  obtain ⟨p2, T2, Tw2, hT2, hv2⟩ := h2
  obtain ⟨Tu1, hTu1⟩ := runProg_polyUnaryProg A Tw1
  obtain ⟨Tu2, hTu2⟩ := runProg_polyUnaryProg A Tw2
  let sub1 : OracleProg :=
    .andB (.lenLe (.snd .id) (.comp (polyUnaryProg Tw1) (.tail (.fst .id))))
      (.comp p1 (OracleProg.pair (.tail (.fst .id)) (.snd .id)))
  let sub2 : OracleProg :=
    .andB (.lenLe (.snd .id) (.comp (polyUnaryProg Tw2) (.tail (.fst .id))))
      (.comp p2 (OracleProg.pair (.tail (.fst .id)) (.snd .id)))
  let prog : OracleProg :=
    .ite (.isNil (.fst .id)) (.const [false]) (.ite (.head (.fst .id)) sub2 sub1)
  let PairB : PolyBound := ((PolyBound.const 3).mul PolyBound.lin).add (PolyBound.const 2)
  let Ttotal : PolyBound :=
    ((Tu1.add Tu2).add ((T1.comp PairB).add (T2.comp PairB))).add
      ((Tw1.add Tw2).add (((PolyBound.const 20).mul PolyBound.lin).add (PolyBound.const 60)))
  refine ⟨prog, Ttotal, Tw1.add Tw2, fun z => ?_, fun x => ?_⟩
  · have hfl := fstWord_length_le z
    have hsl := sndWord_length_le z
    have htfl : (fstWord z).tail.length ≤ z.length := by
      have : (fstWord z).tail.length ≤ (fstWord z).length := by simp
      omega
    have hpl : (pairWord (fstWord z).tail (sndWord z)).length ≤ PairB.eval z.length := by
      rw [pairWord_length]
      have h1' := PolyBound.le_add ((PolyBound.const 3).mul PolyBound.lin) (PolyBound.const 2) z.length
      have h2' := PolyBound.eval_mul (PolyBound.const 3) PolyBound.lin z.length
      simp only [PolyBound.eval_const, PolyBound.eval_lin] at h1' h2'; dsimp only [PairB]; omega
    obtain ⟨hu1v, hu1s⟩ := hTu1 (fstWord z).tail
    obtain ⟨hu2v, hu2s⟩ := hTu2 (fstWord z).tail
    have ht1' : (runProg A p1 (escapeWord (fstWord z).tail ++ true :: true :: sndWord z)).steps ≤
        (T1.comp PairB).eval z.length := by
      have heq : escapeWord (fstWord z).tail ++ true :: true :: sndWord z =
          pairWord (fstWord z).tail (sndWord z) := by simp [pairWord, List.append_assoc]
      rw [heq]; exact Nat.le_trans (hT1 _) (Nat.le_trans (T1.mono hpl) (T1.eval_comp_le PairB z.length))
    have ht2' : (runProg A p2 (escapeWord (fstWord z).tail ++ true :: true :: sndWord z)).steps ≤
        (T2.comp PairB).eval z.length := by
      have heq : escapeWord (fstWord z).tail ++ true :: true :: sndWord z =
          pairWord (fstWord z).tail (sndWord z) := by simp [pairWord, List.append_assoc]
      rw [heq]; exact Nat.le_trans (hT2 _) (Nat.le_trans (T2.mono hpl) (T2.eval_comp_le PairB z.length))
    have hu1' := Nat.le_trans hu1s (Tu1.mono htfl)
    have hu2' := Nat.le_trans hu2s (Tu2.mono htfl)
    have htw1' := Tw1.mono htfl
    have htw2' := Tw2.mono htfl
    have ha1 := PolyBound.le_add ((Tu1.add Tu2).add ((T1.comp PairB).add (T2.comp PairB)))
      ((Tw1.add Tw2).add (((PolyBound.const 20).mul PolyBound.lin).add (PolyBound.const 60))) z.length
    have ha2 := PolyBound.le_add (Tu1.add Tu2) ((T1.comp PairB).add (T2.comp PairB)) z.length
    have ha3 := PolyBound.le_add Tu1 Tu2 z.length
    have ha4 := PolyBound.le_add (T1.comp PairB) (T2.comp PairB) z.length
    have ha5 := PolyBound.le_add (Tw1.add Tw2)
      (((PolyBound.const 20).mul PolyBound.lin).add (PolyBound.const 60)) z.length
    have ha6 := PolyBound.le_add Tw1 Tw2 z.length
    have ha7 := PolyBound.le_add ((PolyBound.const 20).mul PolyBound.lin) (PolyBound.const 60) z.length
    have hm1 := PolyBound.eval_mul (PolyBound.const 20) PolyBound.lin z.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at ha7 hm1
    have hs1 : (runProg A sub1 z).steps ≤
        Tu1.eval z.length + (T1.comp PairB).eval z.length + Tw1.eval z.length +
        12 * (z.length + 1) + 40 := by
      simp only [sub1, OracleProg.pair, runProg, hu1v, escapeWord_length, List.length_cons,
        List.length_replicate]
      omega
    have hs2 : (runProg A sub2 z).steps ≤
        Tu2.eval z.length + (T2.comp PairB).eval z.length + Tw2.eval z.length +
        12 * (z.length + 1) + 40 := by
      simp only [sub2, OracleProg.pair, runProg, hu2v, escapeWord_length, List.length_cons,
        List.length_replicate]
      omega
    simp only [prog, runProg, wordToBool_singleton]
    dsimp only [Ttotal]
    cases hnil : (fstWord z).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hhd : (fstWord z).headD false <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · simp only [↓reduceIte, List.length_singleton]
      omega
  · cases x with
    | nil =>
        simp [disjointUnionLang, prog, runProg, fstWord_pairWord]
    | cons b xs =>
        cases b with
        | false =>
            simp only [disjointUnionLang_left, hv1 xs]
            obtain ⟨hu1v, _⟩ := hTu1 xs
            constructor
            · rintro ⟨w, hw, hacc⟩
              refine ⟨w, Nat.le_trans hw (Nat.le_trans (Tw1.mono (Nat.le_succ xs.length))
                (PolyBound.le_add_left Tw1 Tw2 (xs.length + 1))), ?_⟩
              simp only [prog, sub1, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
                List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
                List.headD_cons, List.tail_cons, hu1v, List.length_replicate, Bool.and_eq_true,
                decide_eq_true_eq]
              exact ⟨hw, hacc⟩
            · rintro ⟨w, _, hacc⟩
              simp only [prog, sub1, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
                List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
                List.headD_cons, List.tail_cons, hu1v, List.length_replicate, Bool.and_eq_true,
                decide_eq_true_eq] at hacc
              exact ⟨w, hacc.1, hacc.2⟩
        | true =>
            simp only [disjointUnionLang_right, hv2 xs]
            obtain ⟨hu2v, _⟩ := hTu2 xs
            constructor
            · rintro ⟨w, hw, hacc⟩
              refine ⟨w, Nat.le_trans hw (Nat.le_trans (Tw2.mono (Nat.le_succ xs.length))
                (PolyBound.le_add_right Tw1 Tw2 (xs.length + 1))), ?_⟩
              simp only [prog, sub2, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
                List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
                List.headD_cons, List.tail_cons, hu2v, List.length_replicate, Bool.and_eq_true,
                decide_eq_true_eq]
              exact ⟨hw, hacc⟩
            · rintro ⟨w, _, hacc⟩
              simp only [prog, sub2, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
                List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
                List.headD_cons, List.tail_cons, hu2v, List.length_replicate, Bool.and_eq_true,
                decide_eq_true_eq] at hacc
              exact ⟨w, hacc.1, hacc.2⟩

/-- Left and right components reduce `≤_m^p` to their tagged disjoint union `L₁ ⊕ L₂`. -/
theorem polyManyOne_disjointUnion_left (L₁ L₂ : Lang) :
    PolyManyOneRed L₁ (disjointUnionLang L₁ L₂) :=
  ⟨fun x => false :: x, polyTimeFn_cons false polyTimeFn_id, fun _ => rfl⟩

/-- Right component reduces `≤_m^p` to `disjointUnionLang L₁ L₂`. -/
theorem polyManyOne_disjointUnion_right (L₁ L₂ : Lang) :
    PolyManyOneRed L₂ (disjointUnionLang L₁ L₂) :=
  ⟨fun x => true :: x, polyTimeFn_cons true polyTimeFn_id, fun _ => rfl⟩

/-! ## Section 5: Stockmeyer's Exact Three-Way Inductive Hierarchy & Theorem 3.1 Lattice -/

/-- Stockmeyer's existential levels `Σ_k^P`: `Σ_0^P = P` and `Σ_{k+1}^P = NP^{Σ_k^P}`. -/
def InSigmaP : Nat → Lang → Prop
  | 0, L => InP L
  | k + 1, L => ∃ A : Lang, InSigmaP k A ∧ InNPOracle A L

/-- Stockmeyer's universal levels `Π_k^P := co-Σ_k^P`. -/
def InPiP (k : Nat) (L : Lang) : Prop := InSigmaP k (compLang L)

/-- Stockmeyer's deterministic oracle levels `Δ_k^P`: `Δ_0^P = P` and `Δ_{k+1}^P = P^{Σ_k^P}`. -/
def InDeltaP : Nat → Lang → Prop
  | 0, L => InP L
  | k + 1, L => ∃ A : Lang, InSigmaP k A ∧ InPOracle A L

/-- The polynomial-time hierarchy `PH := ⋃_k Σ_k^P`. -/
def InPH (L : Lang) : Prop := ∃ k : Nat, InSigmaP k L

/-- `Σ_0^P = P`. -/
theorem inSigmaP_zero_iff (L : Lang) : InSigmaP 0 L ↔ InP L := Iff.rfl

/-- `Δ_0^P = P`. -/
theorem inDeltaP_zero_iff (L : Lang) : InDeltaP 0 L ↔ InP L := Iff.rfl

/-- `Π_0^P = P`. -/
theorem inPiP_zero_iff (L : Lang) : InPiP 0 L ↔ InP L :=
  ⟨fun h => compLang_compLang L ▸ inP_comp h, fun h => inP_comp h⟩

/-- `Δ_1^P = P^{Σ_0^P} = P^P = P`. -/
theorem inDeltaP_one_iff (L : Lang) : InDeltaP 1 L ↔ InP L := by
  constructor
  · rintro ⟨A, hA, hLA⟩
    exact (inP_iff_inPOracle_empty L).mpr
      (inPOracle_trans hLA ((inP_iff_inPOracle_empty A).mp hA))
  · intro hL
    exact ⟨emptyOracle, ⟨.const [false], PolyBound.const 2, rfl,
      fun _ => by simp [runProg], fun _ => rfl⟩, (inP_iff_inPOracle_empty L).mp hL⟩

/-- `Σ_1^P = NP^{Σ_0^P} = NP^P = NP`. -/
theorem inSigmaP_one_iff (L : Lang) : InSigmaP 1 L ↔ InNP L := by
  constructor
  · rintro ⟨A, hA, hLA⟩
    exact inNPOracle_of_inPOracle hLA ((inP_iff_inPOracle_empty A).mp hA)
  · intro hL
    exact ⟨emptyOracle, ⟨.const [false], PolyBound.const 2, rfl,
      fun _ => by simp [runProg], fun _ => rfl⟩, hL⟩

/-- `Π_1^P = co-NP`. -/
theorem inPiP_one_iff (L : Lang) : InPiP 1 L ↔ InCoNP L :=
  inSigmaP_one_iff (compLang L)

/-- Complement duality `Σ_k^P = co-Π_k^P`. -/
theorem inSigmaP_iff_inPiP_comp (k : Nat) (L : Lang) :
    InSigmaP k L ↔ InPiP k (compLang L) := by
  simp [InPiP]

/-- Complement duality `Π_k^P = co-Σ_k^P`. -/
theorem inPiP_iff_inSigmaP_comp (k : Nat) (L : Lang) :
    InPiP k L ↔ InSigmaP k (compLang L) := Iff.rfl

/-- **`P^{Σ_k^P} = P^{Π_k^P}` (Stockmeyer oracle-negation invariance for `Δ_{k+1}^P`).** -/
theorem inDeltaP_succ_iff_pOracle_pi (k : Nat) (L : Lang) :
    InDeltaP (k + 1) L ↔ ∃ A : Lang, InPiP k A ∧ InPOracle A L := by
  constructor
  · rintro ⟨A, hA, hLA⟩
    refine ⟨compLang A, ?_, (inPOracle_comp_iff A L).mpr hLA⟩
    simpa [InPiP] using hA
  · rintro ⟨A, hA, hLA⟩
    exact ⟨compLang A, hA, (inPOracle_comp_iff A L).mpr hLA⟩

/-- **`NP^{Σ_k^P} = NP^{Π_k^P}` (Stockmeyer oracle-negation invariance for `Σ_{k+1}^P`).** -/
theorem inSigmaP_succ_iff_npOracle_pi (k : Nat) (L : Lang) :
    InSigmaP (k + 1) L ↔ ∃ A : Lang, InPiP k A ∧ InNPOracle A L := by
  constructor
  · rintro ⟨A, hA, hLA⟩
    refine ⟨compLang A, ?_, (inNPOracle_comp_iff A L).mpr hLA⟩
    simpa [InPiP] using hA
  · rintro ⟨A, hA, hLA⟩
    exact ⟨compLang A, hA, (inNPOracle_comp_iff A L).mpr hLA⟩

/-- `Σ_k^P ⊆ Δ_{k+1}^P` for every `k`. -/
theorem inSigmaP_subset_inDeltaP_succ {k : Nat} {L : Lang} (h : InSigmaP k L) :
    InDeltaP (k + 1) L :=
  ⟨L, h, inPOracle_self L⟩

/-- `Π_k^P ⊆ Δ_{k+1}^P` for every `k`. -/
theorem inPiP_subset_inDeltaP_succ {k : Nat} {L : Lang} (h : InPiP k L) :
    InDeltaP (k + 1) L :=
  (inDeltaP_succ_iff_pOracle_pi k L).mpr ⟨L, h, inPOracle_self L⟩

/-- `Δ_{k+1}^P ⊆ Σ_{k+1}^P` for every `k`. -/
theorem inDeltaP_succ_subset_inSigmaP_succ {k : Nat} {L : Lang} (h : InDeltaP (k + 1) L) :
    InSigmaP (k + 1) L := by
  obtain ⟨A, hA, hLA⟩ := h
  exact ⟨A, hA, inPOracle_subset_inNPOracle hLA⟩

/-- `Δ_k^P` is closed under complement for every `k`. -/
theorem inDeltaP_comp {k : Nat} {L : Lang} (h : InDeltaP k L) : InDeltaP k (compLang L) := by
  cases k with
  | zero => exact inP_comp h
  | succ k =>
      obtain ⟨A, hA, hLA⟩ := h
      exact ⟨A, hA, inPOracle_comp hLA⟩

/-- `Δ_{k+1}^P ⊆ Π_{k+1}^P` for every `k`. -/
theorem inDeltaP_succ_subset_inPiP_succ {k : Nat} {L : Lang} (h : InDeltaP (k + 1) L) :
    InPiP (k + 1) L :=
  inDeltaP_succ_subset_inSigmaP_succ (inDeltaP_comp h)

/-- `Δ_k^P ⊆ Σ_k^P ∩ Π_k^P` for every `k` (including `k = 0`). -/
theorem inDeltaP_subset_inSigmaP_inter_inPiP {k : Nat} {L : Lang} (h : InDeltaP k L) :
    InSigmaP k L ∧ InPiP k L := by
  cases k with
  | zero => exact ⟨h, (inPiP_zero_iff L).mpr h⟩
  | succ k => exact ⟨inDeltaP_succ_subset_inSigmaP_succ h, inDeltaP_succ_subset_inPiP_succ h⟩

/-- `Σ_k^P ⊆ Σ_{k+1}^P` for every `k`. -/
theorem inSigmaP_subset_succ {k : Nat} {L : Lang} (h : InSigmaP k L) : InSigmaP (k + 1) L :=
  inDeltaP_succ_subset_inSigmaP_succ (inSigmaP_subset_inDeltaP_succ h)

/-- `Π_k^P ⊆ Π_{k+1}^P` for every `k`. -/
theorem inPiP_subset_succ {k : Nat} {L : Lang} (h : InPiP k L) : InPiP (k + 1) L :=
  inDeltaP_succ_subset_inPiP_succ (inPiP_subset_inDeltaP_succ h)

/-- `Δ_k^P ⊆ Δ_{k+1}^P` for every `k`. -/
theorem inDeltaP_subset_succ {k : Nat} {L : Lang} (h : InDeltaP k L) : InDeltaP (k + 1) L :=
  inSigmaP_subset_inDeltaP_succ (inDeltaP_subset_inSigmaP_inter_inPiP h).1

/-- Level monotonicity of `Σ_k^P`: `j ≤ k → Σ_j^P ⊆ Σ_k^P`. -/
theorem inSigmaP_mono {j k : Nat} (hjk : j ≤ k) {L : Lang} (h : InSigmaP j L) : InSigmaP k L := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact inSigmaP_subset_succ ih

/-- Level monotonicity of `Π_k^P`: `j ≤ k → Π_j^P ⊆ Π_k^P`. -/
theorem inPiP_mono {j k : Nat} (hjk : j ≤ k) {L : Lang} (h : InPiP j L) : InPiP k L :=
  inSigmaP_mono hjk h

/-- Level monotonicity of `Δ_k^P`: `j ≤ k → Δ_j^P ⊆ Δ_k^P`. -/
theorem inDeltaP_mono {j k : Nat} (hjk : j ≤ k) {L : Lang} (h : InDeltaP j L) : InDeltaP k L := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact inDeltaP_subset_succ ih

/-- `Σ_k^P` is closed under tagged disjoint union `L₁ ⊕ L₂` for every `k`. -/
theorem inSigmaP_disjointUnion {k : Nat} {L₁ L₂ : Lang}
    (h1 : InSigmaP k L₁) (h2 : InSigmaP k L₂) : InSigmaP k (disjointUnionLang L₁ L₂) := by
  induction k generalizing L₁ L₂ with
  | zero => exact inP_disjointUnion h1 h2
  | succ k ih =>
      obtain ⟨A₁, hA₁, hL₁⟩ := h1
      obtain ⟨A₂, hA₂, hL₂⟩ := h2
      have hA : InSigmaP k (disjointUnionLang A₁ A₂) := ih hA₁ hA₂
      have hL₁' : InNPOracle (disjointUnionLang A₁ A₂) L₁ :=
        inNPOracle_of_inPOracle hL₁ (polyManyOne_imp_polyTuring (polyManyOne_disjointUnion_left A₁ A₂))
      have hL₂' : InNPOracle (disjointUnionLang A₁ A₂) L₂ :=
        inNPOracle_of_inPOracle hL₂ (polyManyOne_imp_polyTuring (polyManyOne_disjointUnion_right A₁ A₂))
      exact ⟨disjointUnionLang A₁ A₂, hA, inNPOracle_disjointUnion hL₁' hL₂'⟩

/-- `Σ_k^P` is closed under union for every `k`. -/
theorem inSigmaP_union {k : Nat} {L₁ L₂ : Lang}
    (h1 : InSigmaP k L₁) (h2 : InSigmaP k L₂) : InSigmaP k (unionLang L₁ L₂) := by
  cases k with
  | zero => exact inP_union h1 h2
  | succ k =>
      obtain ⟨A₁, hA₁, hL₁⟩ := h1
      obtain ⟨A₂, hA₂, hL₂⟩ := h2
      have hA := inSigmaP_disjointUnion hA₁ hA₂
      have hL₁' := inNPOracle_of_inPOracle hL₁
        (polyManyOne_imp_polyTuring (polyManyOne_disjointUnion_left A₁ A₂))
      have hL₂' := inNPOracle_of_inPOracle hL₂
        (polyManyOne_imp_polyTuring (polyManyOne_disjointUnion_right A₁ A₂))
      exact ⟨disjointUnionLang A₁ A₂, hA, inNPOracle_union hL₁' hL₂'⟩

/-- `Σ_k^P` is closed under intersection for every `k`. -/
theorem inSigmaP_inter {k : Nat} {L₁ L₂ : Lang}
    (h1 : InSigmaP k L₁) (h2 : InSigmaP k L₂) : InSigmaP k (interLang L₁ L₂) := by
  cases k with
  | zero => exact inP_inter h1 h2
  | succ k =>
      obtain ⟨A₁, hA₁, hL₁⟩ := h1
      obtain ⟨A₂, hA₂, hL₂⟩ := h2
      have hA := inSigmaP_disjointUnion hA₁ hA₂
      have hL₁' := inNPOracle_of_inPOracle hL₁
        (polyManyOne_imp_polyTuring (polyManyOne_disjointUnion_left A₁ A₂))
      have hL₂' := inNPOracle_of_inPOracle hL₂
        (polyManyOne_imp_polyTuring (polyManyOne_disjointUnion_right A₁ A₂))
      exact ⟨disjointUnionLang A₁ A₂, hA, inNPOracle_inter hL₁' hL₂'⟩

/-- `Σ_k^P` is closed downward under `≤_m^p` for every `k`. -/
theorem inSigmaP_of_polyManyOne {k : Nat} {L₁ L₂ : Lang}
    (hred : PolyManyOneRed L₁ L₂) (h2 : InSigmaP k L₂) : InSigmaP k L₁ := by
  cases k with
  | zero => exact inP_of_polyManyOne hred h2
  | succ k =>
      obtain ⟨A, hA, hL₂⟩ := h2
      exact ⟨A, hA, inNPOracle_of_polyManyOne hred hL₂⟩

/-- `Π_k^P` is closed under union for every `k`. -/
theorem inPiP_union {k : Nat} {L₁ L₂ : Lang}
    (h1 : InPiP k L₁) (h2 : InPiP k L₂) : InPiP k (unionLang L₁ L₂) := by
  unfold InPiP
  rw [compLang_unionLang]
  exact inSigmaP_inter h1 h2

/-- `Π_k^P` is closed under intersection for every `k`. -/
theorem inPiP_inter {k : Nat} {L₁ L₂ : Lang}
    (h1 : InPiP k L₁) (h2 : InPiP k L₂) : InPiP k (interLang L₁ L₂) := by
  unfold InPiP
  rw [compLang_interLang]
  exact inSigmaP_union h1 h2

/-- `Π_k^P` is closed downward under `≤_m^p` for every `k`. -/
theorem inPiP_of_polyManyOne {k : Nat} {L₁ L₂ : Lang}
    (hred : PolyManyOneRed L₁ L₂) (h2 : InPiP k L₂) : InPiP k L₁ := by
  obtain ⟨f, hf, heq⟩ := hred
  exact inSigmaP_of_polyManyOne ⟨f, hf, fun x => by simp [compLang, heq x]⟩ h2

/-- `Δ_k^P` is closed under union for every `k`. -/
theorem inDeltaP_union {k : Nat} {L₁ L₂ : Lang}
    (h1 : InDeltaP k L₁) (h2 : InDeltaP k L₂) : InDeltaP k (unionLang L₁ L₂) := by
  cases k with
  | zero => exact inP_union h1 h2
  | succ k =>
      obtain ⟨A₁, hA₁, hL₁⟩ := h1
      obtain ⟨A₂, hA₂, hL₂⟩ := h2
      have hA := inSigmaP_disjointUnion hA₁ hA₂
      have hL₁' := inPOracle_trans hL₁ (polyManyOne_imp_polyTuring (polyManyOne_disjointUnion_left A₁ A₂))
      have hL₂' := inPOracle_trans hL₂ (polyManyOne_imp_polyTuring (polyManyOne_disjointUnion_right A₁ A₂))
      exact ⟨disjointUnionLang A₁ A₂, hA, inPOracle_union hL₁' hL₂'⟩

/-- `Δ_k^P` is closed under intersection for every `k`. -/
theorem inDeltaP_inter {k : Nat} {L₁ L₂ : Lang}
    (h1 : InDeltaP k L₁) (h2 : InDeltaP k L₂) : InDeltaP k (interLang L₁ L₂) := by
  cases k with
  | zero => exact inP_inter h1 h2
  | succ k =>
      obtain ⟨A₁, hA₁, hL₁⟩ := h1
      obtain ⟨A₂, hA₂, hL₂⟩ := h2
      have hA := inSigmaP_disjointUnion hA₁ hA₂
      have hL₁' := inPOracle_trans hL₁ (polyManyOne_imp_polyTuring (polyManyOne_disjointUnion_left A₁ A₂))
      have hL₂' := inPOracle_trans hL₂ (polyManyOne_imp_polyTuring (polyManyOne_disjointUnion_right A₁ A₂))
      exact ⟨disjointUnionLang A₁ A₂, hA, inPOracle_inter hL₁' hL₂'⟩

/-- **`Δ_k^P` is closed downward under `≤_T^p` (`P^{Δ_k^P} = Δ_k^P`) via direct oracle-call
composition (`inlineOracle`).** -/
theorem inDeltaP_of_polyTuring {k : Nat} {L₁ L₂ : Lang}
    (hred : PolyTuringRed L₁ L₂) (h2 : InDeltaP k L₂) : InDeltaP k L₁ := by
  cases k with
  | zero =>
      exact (inP_iff_inPOracle_empty L₁).mpr
        (inPOracle_trans hred ((inP_iff_inPOracle_empty L₂).mp h2))
  | succ k =>
      obtain ⟨A, hA, hL₂⟩ := h2
      exact ⟨A, hA, inPOracle_trans hred hL₂⟩

/-- `Δ_k^P` is closed downward under `≤_{tt}^p`. -/
theorem inDeltaP_of_polyTruthTable {k : Nat} {L₁ L₂ : Lang}
    (hred : PolyTruthTableRed L₁ L₂) (h2 : InDeltaP k L₂) : InDeltaP k L₁ :=
  inDeltaP_of_polyTuring (polyTruthTable_imp_polyTuring hred) h2

/-- `Δ_k^P` is closed downward under `≤_m^p`. -/
theorem inDeltaP_of_polyManyOne {k : Nat} {L₁ L₂ : Lang}
    (hred : PolyManyOneRed L₁ L₂) (h2 : InDeltaP k L₂) : InDeltaP k L₁ :=
  inDeltaP_of_polyTuring (polyManyOne_imp_polyTuring hred) h2

/-- Equivalent characterizations of `PH`: `⋃_k Σ_k^P = ⋃_k Π_k^P = ⋃_k Δ_k^P`. -/
theorem inPH_iff_exists_inPiP (L : Lang) : InPH L ↔ ∃ k : Nat, InPiP k L := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, inDeltaP_succ_subset_inPiP_succ (inSigmaP_subset_inDeltaP_succ hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, inDeltaP_succ_subset_inSigmaP_succ (inPiP_subset_inDeltaP_succ hk)⟩

/-- `InPH L ↔ ∃ k, InDeltaP k L`. -/
theorem inPH_iff_exists_inDeltaP (L : Lang) : InPH L ↔ ∃ k : Nat, InDeltaP k L := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k + 1, inSigmaP_subset_inDeltaP_succ hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k, (inDeltaP_subset_inSigmaP_inter_inPiP hk).1⟩

/-- `PH` is closed under complement. -/
theorem inPH_comp {L : Lang} (h : InPH L) : InPH (compLang L) := by
  obtain ⟨k, hk⟩ := h
  exact (inPH_iff_exists_inPiP _).mpr ⟨k, by simpa [InPiP] using hk⟩

/-- `PH` is closed under union. -/
theorem inPH_union {L₁ L₂ : Lang} (h1 : InPH L₁) (h2 : InPH L₂) : InPH (unionLang L₁ L₂) := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨max k1 k2, inSigmaP_union (inSigmaP_mono (Nat.le_max_left _ _) hk1)
    (inSigmaP_mono (Nat.le_max_right _ _) hk2)⟩

/-- `PH` is closed under intersection. -/
theorem inPH_inter {L₁ L₂ : Lang} (h1 : InPH L₁) (h2 : InPH L₂) : InPH (interLang L₁ L₂) := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨max k1 k2, inSigmaP_inter (inSigmaP_mono (Nat.le_max_left _ _) hk1)
    (inSigmaP_mono (Nat.le_max_right _ _) hk2)⟩

/-- `PH` is closed downward under `≤_T^p` (hence also `≤_{tt}^p` and `≤_m^p`). -/
theorem inPH_of_polyTuring {L₁ L₂ : Lang} (hred : PolyTuringRed L₁ L₂) (h2 : InPH L₂) :
    InPH L₁ := by
  obtain ⟨k, hk⟩ := (inPH_iff_exists_inDeltaP L₂).mp h2
  exact (inPH_iff_exists_inDeltaP L₁).mpr ⟨k, inDeltaP_of_polyTuring hred hk⟩

/-- `PH` is closed downward under `≤_m^p`. -/
theorem inPH_of_polyManyOne {L₁ L₂ : Lang} (hred : PolyManyOneRed L₁ L₂) (h2 : InPH L₂) :
    InPH L₁ :=
  inPH_of_polyTuring (polyManyOne_imp_polyTuring hred) h2

/-- **Stockmeyer (1976) Theorem 3.1 — Complete Three-Way Lattice and Closure Synthesis:**
Packages the full inclusion chain `Σ_k^P ∪ Π_k^P ⊆ Δ_{k+1}^P ⊆ Σ_{k+1}^P ∩ Π_{k+1}^P`,
base-level identifications `Σ_0^P = Π_0^P = Δ_0^P = Δ_1^P = P`, `Σ_1^P = NP`, `Π_1^P = co-NP`,
oracle-negation invariance `P^{Σ_k^P} = P^{Π_k^P}` and `NP^{Σ_k^P} = NP^{Π_k^P}`, and all
Boolean and reducibility closures (`≤_m^p`, `≤_{tt}^p`, `≤_T^p`). -/
theorem stockmeyer76_theorem_3_1_lattice :
    (∀ L, InSigmaP 0 L ↔ InP L) ∧
    (∀ L, InPiP 0 L ↔ InP L) ∧
    (∀ L, InDeltaP 0 L ↔ InP L) ∧
    (∀ L, InDeltaP 1 L ↔ InP L) ∧
    (∀ L, InSigmaP 1 L ↔ InNP L) ∧
    (∀ L, InPiP 1 L ↔ InCoNP L) ∧
    (∀ k L, (InSigmaP k L ∨ InPiP k L) → InDeltaP (k + 1) L) ∧
    (∀ k L, InDeltaP (k + 1) L → InSigmaP (k + 1) L ∧ InPiP (k + 1) L) ∧
    (∀ k L, InDeltaP (k + 1) L ↔ ∃ A, InPiP k A ∧ InPOracle A L) ∧
    (∀ k L, InSigmaP (k + 1) L ↔ ∃ A, InPiP k A ∧ InNPOracle A L) ∧
    (∀ k L₁ L₂, PolyTuringRed L₁ L₂ → InDeltaP k L₂ → InDeltaP k L₁) ∧
    (∀ k L₁ L₂, PolyManyOneRed L₁ L₂ → InSigmaP k L₂ → InSigmaP k L₁) ∧
    (∀ k L₁ L₂, PolyManyOneRed L₁ L₂ → InPiP k L₂ → InPiP k L₁) :=
  ⟨inSigmaP_zero_iff, inPiP_zero_iff, inDeltaP_zero_iff, inDeltaP_one_iff,
   inSigmaP_one_iff, inPiP_one_iff,
   fun _ _ h => h.elim inSigmaP_subset_inDeltaP_succ inPiP_subset_inDeltaP_succ,
   fun _ _ h => ⟨inDeltaP_succ_subset_inSigmaP_succ h, inDeltaP_succ_subset_inPiP_succ h⟩,
   inDeltaP_succ_iff_pOracle_pi, inSigmaP_succ_iff_npOracle_pi,
   fun _ _ _ => inDeltaP_of_polyTuring,
   fun _ _ _ => inSigmaP_of_polyManyOne,
   fun _ _ _ => inPiP_of_polyManyOne⟩

end PNP.Stockmeyer76ThreeWayPHCore
