/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.HeytingRefutationLattice
import PNP.HeytingFPBinaryBridge
import PNP.PolyTimeTransducerBridge
import PNP.OgiwaraWatanabeLeftSetCore
import PNP.OgiwaraWatanabePeqNPTheorem
import PNP.YapThirdLevelCollapseCore

/-!
# Cai–Hemachandra (1989) Core: Clocked Counting Classes, `k(n)`-Enumerability, and `#P` Radix Packing

This module builds the concrete clocked computational model, counting classes, `k(n)`-enumerability
definition, downward self-reducible `#SAT` and `#P` prefix-tree machinery, and exact base-`B` radix
packing theorems underlying Jin-Yi Cai and Lane A. Hemachandra, *"Enumerative counting is hard"*,
*Information and Computation* **82**(1):34–44 (1989, `doi:10.1016/0890-5401(89)90063-1`;
3rd Annual IEEE Structure in Complexity Theory Conference (SCT '88), pp. 194–203,
`doi:10.1109/sct.1988.5279`).

## Contents

1. **Concrete Clocked Programs (`WordProg`), `PolyExpr`, and Counting Classes (`Section 1`):**
   - `WordProg` wraps the pure functional `WordExpr` fragment (`CorePolyTimeFn`), provably equivalent
     to physical clocked `BinaryMachine` polynomial time (`inP_iff_inBM_P`).
   - Defines `InP`, `InFP`, `InNP`, `InUP`, `InSharpP`, `InPP`, `InModP`, and `InParityP`, with
     standard inclusions (`InP ⊆ InUP ⊆ InNP ⊆ InPP`, `InP ⊆ InModP m`) and basic `#P` closures.
2. **Binary Word-Arithmetic & List Combinators (`Section 2`):**
   - Canonical LSB-first `Nat ↔ Word` codecs (`natToBin`, `wordToNat`, `natToWordLsb`), fixed-width
     binary addition (`binAddFixedW`), `b`-bit chunk slicing (`sliceChunksW`), `encodeNatList`, and
     `decodeNatList`, all certified in `CorePolyTimeFn`.
3. **Cai–Hemachandra `k(n)`-Enumerability (`Section 3`):**
   - `IsKEnumerable f k`: a `CorePolyTimeFn` enumerator outputting a list of at most `k x.length`
     candidate natural numbers containing `f x`.
   - Proves the exact `k = 1` equivalence `ch89_one_enumerable_iff_inFP`, monotonicity
     `isKEnumerable_mono`, and pullback closure `isKEnumerable_pullback`.
4. **Exact `#SAT` & General `#P` Prefix-Tree Self-Reducibility (`Section 4`):**
   - `countSat` and `sharpSAT` on `SATCertificate.encodeFormula`, proved to lie in `InSharpP`
     (`sharpSAT_inSharpP`), match `SATCertificate.satWord` (`satWord_eq_decide_sharpSAT_pos`), and
     satisfy downward self-reducibility (`sharpSAT_restrict_add`), plus a `CorePolyTimeFn` formula
     variable-restriction transducer `restrictFormulaWord`.
   - `prefixCount V x u m` counts `m`-bit witnesses extending prefix `u`, satisfying exact binary
     branching (`prefixCount_branch`) and exact leaf evaluation (`prefixCount_leaf`).
5. **Exact Base-`B` Radix Packing, Unique Decoding, and `#P`/`#SAT` Tuple Packing (`Section 5`):**
   - `radixPack` and `radixUnpack` satisfy exact unique decoding (`ch89_radix_unique_decode`) and
     align with `CorePolyTimeFn` bit-slicing when `B = 2 ^ b` (`ch89_radix_pow2_slice_eq`).
   - `ch89_sharpP_radix_tuple_pack` packs `r` prefix-count or `#SAT` queries into a single `#P`
     function (`packedPrefixCount`, `packedSharpSAT`) with input length linear in `r`.
   - `packSatFormulas` and `packSatFormulasWord` pack `r` `m`-variable formulas into a single
     Horner-chain `#SAT` formula whose exact satisfying-assignment count equals
     `radixPack (2 ^ (m + 1)) (fs.map countSat)`, computable in `CorePolyTimeFn`.
-/

set_option autoImplicit false

namespace PNP.CH89EnumerativeCountingAndSharpPCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingRefutationLattice (WordExpr IsClosed evalExpr evalExpr_length_le pairWord
  unpairWord fstWord sndWord isPairWord pairWord_length unpairWord_pairWord fstWord_pairWord
  sndWord_pairWord isPairWord_pairWord fstWord_length_le sndWord_length_le encodeWordList
  length_le_encodeWordList)
open PNP.HeytingFPBinaryBridge (IsCoreWordExpr CorePolyWitness CorePolyTimeFn BMPolyTimeFn
  corePolyTimeFn_iff_bmPolyTimeFn core_id core_const core_consBit core_headBit core_tailW
  core_isNil core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
  core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
  core_loopBits_bounded core_unaryLenMul core_polyBudget)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_corePolyTimeFn_singleton inBM_P_iff_clockedInBM_P)
open PNP.YapThirdLevelCollapseCore (wordToNat wordToNat_testBit evalFormulaWord
  core_evalFormulaWord evalFormulaWord_encodeFormula core_headD_false core_isPairWord)
open PNP.OgiwaraWatanabeLeftSetCore (natToWordLsb natToWordLsb_length wordToNat_natToWordLsb
  wordToNat_lt_two_pow natToWordLsb_wordToNat bvLe bvLe_iff core_bvLe bvSucc core_bvSucc
  leadingTrues core_leadingTrues)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length unaryWord_inj decodeWordList
  decodeWordList_nil decodeWordList_pairWord decodeWordList_encodeWordList length_decodeWordList_le
  encodeWordList_length_le_of_bound core_foldWordList core_foldWordList_add core_loopN_bounded
  core_revWordListW core_appendWordListW core_mapWordListW core_filterWordListW
  core_flatMapWordListW core_anyWordListW core_containsWordListW core_countWordListW
  core_takeWordListW core_findWordListW core_tailWordListW core_rangeUnaryW core_getElemUnaryW
  core_enumWordListW core_unaryMulNat core_unaryPowNat dropUnaryW dropUnaryW_eq
  dropUnaryW_length_le core_dropUnaryW takeUnaryW takeUnaryW_eq takeUnaryW_length_le
  core_takeUnaryW unaryLeW unaryLeW_eq core_unaryLeW)

/-- Binary word over `{0, 1}` represented as `List Bool`. -/
abbrev Word := List Bool

/-- Boolean decision language on binary words. -/
abbrev Lang := Word → Bool

/-- Counting function mapping binary words to natural numbers. -/
abbrev CountFn := Word → Nat

/-! ## Section 1: Concrete Clocked Programs (`WordProg`), `PolyExpr`, and Counting Classes -/

/-- Syntactic univariate polynomials over `Nat` built from constants, `n`, `+`, and `*`. -/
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

/-- Composes two syntactic polynomials so `(p.comp q).eval n = p.eval (q.eval n)`. -/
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

/-- Exact syntactic polynomial for `(pairWord x y).length` when `y.length = m.eval x.length`. -/
def PolyExpr.pairLen (m : PolyExpr) : PolyExpr :=
  .add (.add (.mul (.const 2) .var) m) (.const 1)

/-- Evaluation of `PolyExpr.pairLen m` matches `pairWord_length`. -/
@[simp]
theorem PolyExpr.eval_pairLen (m : PolyExpr) (n : Nat) :
    (PolyExpr.pairLen m).eval n = 2 * n + m.eval n + 1 := by
  simp [PolyExpr.pairLen, PolyExpr.eval]

/-- Standard `c * (n + 1) ^ d` syntactic polynomial. -/
def PolyExpr.stdBound (c d : Nat) : PolyExpr :=
  .mul (.const c) ((PolyExpr.add .var (.const 1)).pow d)

/-- Evaluation of `PolyExpr.stdBound c d`. -/
@[simp]
theorem PolyExpr.eval_stdBound (c d n : Nat) :
    (PolyExpr.stdBound c d).eval n = c * (n + 1) ^ d := by
  simp [PolyExpr.stdBound, PolyExpr.eval]

/-- Every `PolyExpr` is monotone in `n : Nat`. -/
theorem PolyExpr.eval_mono (p : PolyExpr) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p with
  | const k => exact Nat.le_refl k
  | var => exact h
  | add p₁ p₂ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂
  | mul p₁ p₂ ih₁ ih₂ => exact Nat.mul_le_mul ih₁ ih₂

/-- Every `PolyExpr` is dominated by a standard `c * (n + 1) ^ d` bound. -/
theorem PolyExpr.le_std (p : PolyExpr) :
    ∃ c d : Nat, ∀ n : Nat, p.eval n ≤ c * (n + 1) ^ d := by
  induction p with
  | const k => exact ⟨k, 0, fun _ => by simp [PolyExpr.eval]⟩
  | var => exact ⟨1, 1, fun _ => by simp [PolyExpr.eval]⟩
  | add p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, d₁, h₁⟩
      rcases ih₂ with ⟨c₂, d₂, h₂⟩
      refine ⟨c₁ + c₂, max d₁ d₂, fun n => ?_⟩
      have hpos : 1 ≤ n + 1 := Nat.succ_pos n
      have hp1 := Nat.pow_le_pow_right hpos (Nat.le_max_left d₁ d₂)
      have hp2 := Nat.pow_le_pow_right hpos (Nat.le_max_right d₁ d₂)
      calc
        p₁.eval n + p₂.eval n ≤ c₁ * (n + 1) ^ d₁ + c₂ * (n + 1) ^ d₂ :=
          Nat.add_le_add (h₁ n) (h₂ n)
        _ ≤ c₁ * (n + 1) ^ max d₁ d₂ + c₂ * (n + 1) ^ max d₁ d₂ :=
          Nat.add_le_add (Nat.mul_le_mul_left c₁ hp1) (Nat.mul_le_mul_left c₂ hp2)
        _ = (c₁ + c₂) * (n + 1) ^ max d₁ d₂ := (Nat.add_mul c₁ c₂ _).symm
  | mul p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, d₁, h₁⟩
      rcases ih₂ with ⟨c₂, d₂, h₂⟩
      refine ⟨c₁ * c₂, d₁ + d₂, fun n => ?_⟩
      calc
        p₁.eval n * p₂.eval n ≤ (c₁ * (n + 1) ^ d₁) * (c₂ * (n + 1) ^ d₂) :=
          Nat.mul_le_mul (h₁ n) (h₂ n)
        _ = (c₁ * c₂) * (n + 1) ^ (d₁ + d₂) := by rw [Nat.pow_add]; ring

/-- Concrete clocked syntactic word program in the pure functional fragment of `WordExpr`,
packaged with an explicit polynomial fuel bound `(coeff, deg)`. -/
structure WordProg where
  -- Syntactic pure functional word expression.
  prog : WordExpr
  -- Free-variable closure under a single input variable.
  closed : IsClosed 1 prog = true
  -- Purity check excluding external VM escape hatches.
  core : IsCoreWordExpr prog = true
  -- Polynomial fuel coefficient.
  coeff : Nat
  -- Polynomial fuel degree.
  deg : Nat
  -- Semantic function computed within the polynomial fuel clock.
  fn : Word → Word
  -- Exact clocked execution receipt on every input word.
  spec : ∀ x : Word, ∃ r, evalExpr (coeff * (x.length + 1) ^ deg) [x] prog = some (fn x, r)

/-- Every `WordProg` certifies `CorePolyTimeFn` for its computed function `fn`. -/
theorem WordProg.toCorePolyTimeFn (P : WordProg) : CorePolyTimeFn P.fn :=
  ⟨⟨⟨P.prog, P.closed, P.coeff, P.deg, P.spec⟩, P.core⟩⟩

/-- Every `CorePolyTimeFn` is realized by a concrete `WordProg`. -/
theorem exists_wordProg_of_corePolyTimeFn {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∃ P : WordProg, P.fn = f := by
  rcases hf with ⟨w⟩
  exact ⟨⟨w.prog, w.closed, w.core, w.coeff, w.deg, f, w.spec⟩, rfl⟩

/-- Output-length polynomial bound for any `WordProg`. -/
theorem WordProg.length_le (P : WordProg) (x : Word) :
    (P.fn x).length ≤ P.coeff * (x.length + 1) ^ P.deg := by
  rcases P.spec x with ⟨r, hr⟩
  exact le_trans (evalExpr_length_le hr) (Nat.sub_le _ _)

/-- Every `CorePolyTimeFn` has an explicit `PolyExpr` upper bound on its output length. -/
theorem corePolyTimeFn_length_polyExpr {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∃ p : PolyExpr, ∀ x : Word, (f x).length ≤ p.eval x.length := by
  rcases exists_wordProg_of_corePolyTimeFn hf with ⟨P, rfl⟩
  exact ⟨PolyExpr.stdBound P.coeff P.deg, fun x => by simpa using P.length_le x⟩

/-- Converts any `CorePolyTimeFn` output to its unary length `unaryWord (f x).length`. -/
theorem core_toUnaryLen {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => unaryWord (f x).length) :=
  (core_unaryLenMul hf (core_const [true])).of_eq fun x => by
    simp only [unaryWord, List.length_singleton, Nat.mul_one]

/-- Every syntactic polynomial `p : PolyExpr` produces `unaryWord (p.eval x.length)` in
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

/-- Deterministic polynomial time `P` realized by a concrete clocked `WordProg`. -/
def InP (L : Lang) : Prop :=
  ∃ P : WordProg, ∀ x : Word, P.fn x = [L x]

/-- Equivalence between `InP L` and `CorePolyTimeFn (fun x => [L x])`. -/
theorem inP_iff_corePolyTimeFn (L : Lang) :
    InP L ↔ CorePolyTimeFn (fun x => [L x]) := by
  constructor
  · rintro ⟨P, hP⟩
    exact P.toCorePolyTimeFn.of_eq hP
  · intro h
    rcases exists_wordProg_of_corePolyTimeFn h with ⟨P, hP⟩
    exact ⟨P, fun x => congrFun hP x⟩

/-- Physical equivalence between `InP L` and clocked `BinaryMachine` polynomial time `InBM_P`. -/
theorem inP_iff_inBM_P (L : Lang) :
    InP L ↔ PNP.SecondOrderBoundedArith.InBM_P L :=
  (inP_iff_corePolyTimeFn L).trans (inBM_P_iff_corePolyTimeFn_singleton L).symm

/-- Physical equivalence between `InP L` and `ClockedAlternationCore.InBM_P L`. -/
theorem inP_iff_clockedInBM_P (L : Lang) :
    InP L ↔ PNP.ClockedAlternationCore.InBM_P L :=
  (inP_iff_inBM_P L).trans (inBM_P_iff_clockedInBM_P L)

/-- Extensionality for `InP`. -/
theorem InP.of_eq {L₁ L₂ : Lang} (h : InP L₁) (heq : ∀ x, L₁ x = L₂ x) : InP L₂ :=
  (inP_iff_corePolyTimeFn L₂).mpr
    (((inP_iff_corePolyTimeFn L₁).mp h).of_eq fun x => congrArg (fun b => [b]) (heq x))

/-- Constant Boolean languages lie in `InP`. -/
theorem inP_const (b : Bool) : InP (fun _ => b) :=
  (inP_iff_corePolyTimeFn _).mpr (core_const [b])

/-- `InP` is closed under complement. -/
theorem inP_not {L : Lang} (hL : InP L) : InP (fun x => !L x) :=
  (inP_iff_corePolyTimeFn _).mpr (core_notBool ((inP_iff_corePolyTimeFn L).mp hL))

/-- `InP` is closed under conjunction. -/
theorem inP_and {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x && L₂ x) :=
  (inP_iff_corePolyTimeFn _).mpr
    (core_andBool ((inP_iff_corePolyTimeFn L₁).mp h₁) ((inP_iff_corePolyTimeFn L₂).mp h₂))

/-- `InP` is closed under disjunction. -/
theorem inP_or {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x || L₂ x) :=
  (inP_iff_corePolyTimeFn _).mpr
    (core_orBool ((inP_iff_corePolyTimeFn L₁).mp h₁) ((inP_iff_corePolyTimeFn L₂).mp h₂))

/-- `InP` is closed under precomposition with any `CorePolyTimeFn`. -/
theorem inP_comp {L : Lang} {g : Word → Word} (hL : InP L) (hg : CorePolyTimeFn g) :
    InP (fun x => L (g x)) :=
  (inP_iff_corePolyTimeFn _).mpr (core_comp ((inP_iff_corePolyTimeFn L).mp hL) hg)

/-- Polynomial-time computable counting functions `FP`: realized by a clocked `WordProg` outputting
an LSB-first binary word decoding via `wordToNat` to `f x`. -/
def InFP (f : CountFn) : Prop :=
  ∃ P : WordProg, ∀ x : Word, wordToNat (P.fn x) = f x

/-- Equivalence between `InFP f` and a `CorePolyTimeFn` binary transducer for `f`. -/
theorem inFP_iff_corePolyTimeFn (f : CountFn) :
    InFP f ↔ ∃ fW : Word → Word, CorePolyTimeFn fW ∧ ∀ x : Word, wordToNat (fW x) = f x := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P.fn, P.toCorePolyTimeFn, hP⟩
  · rintro ⟨fW, hfW, hspec⟩
    rcases exists_wordProg_of_corePolyTimeFn hfW with ⟨P, rfl⟩
    exact ⟨P, hspec⟩

/-- Extensionality for `InFP`. -/
theorem InFP.of_eq {f g : CountFn} (hf : InFP f) (heq : ∀ x, f x = g x) : InFP g := by
  rcases hf with ⟨P, hP⟩
  exact ⟨P, fun x => (hP x).trans (heq x)⟩

/-- Canonical LSB-first binary word representation of `n : Nat` (with `0 ↦ []`). -/
def natToBin : Nat → Word
  | 0 => []
  | n + 1 =>
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      decide ((n + 1) % 2 = 1) :: natToBin ((n + 1) / 2)

/-- `wordToNat (natToBin n) = n` for every natural number `n`. -/
@[simp]
theorem wordToNat_natToBin (n : Nat) : wordToNat (natToBin n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBin, wordToNat]
      | succ m =>
          have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
          rw [natToBin, wordToNat, ih _ hlt]
          by_cases hmod : (m + 1) % 2 = 1
          · simp [hmod]; omega
          · have h0 : (m + 1) % 2 = 0 := by omega
            simp [hmod]; omega

/-- Constant counting functions lie in `InFP`. -/
theorem inFP_const (c : Nat) : InFP (fun _ => c) :=
  (inFP_iff_corePolyTimeFn _).mpr ⟨fun _ => natToBin c, core_const (natToBin c),
    fun _ => wordToNat_natToBin c⟩

/-- Every `InP` language has its `0/1` indicator function in `InFP`. -/
theorem inP_indicator_inFP {L : Lang} (hL : InP L) :
    InFP (fun x => if L x then 1 else 0) := by
  rw [inFP_iff_corePolyTimeFn]
  refine ⟨fun x => [L x], (inP_iff_corePolyTimeFn L).mp hL, fun x => ?_⟩
  cases h : L x <;> simp [wordToNat, h]

/-- Canonical LSB-first bijection `Fin (2 ^ r) → Word` of exact length `r`. -/
def wordOfFin (r : Nat) (i : Fin (2 ^ r)) : Word :=
  natToWordLsb r i.val

/-- Exact length of `wordOfFin r i`. -/
@[simp]
theorem wordOfFin_length (r : Nat) (i : Fin (2 ^ r)) : (wordOfFin r i).length = r :=
  natToWordLsb_length r i.val

/-- `wordToNat (wordOfFin r i) = i.val`. -/
@[simp]
theorem wordToNat_wordOfFin (r : Nat) (i : Fin (2 ^ r)) : wordToNat (wordOfFin r i) = i.val :=
  wordToNat_natToWordLsb r i.val i.isLt

/-- Inverse map from `r`-bit words to `Fin (2 ^ r)`. -/
def finOfWord (r : Nat) (w : Word) (hw : w.length = r) : Fin (2 ^ r) :=
  ⟨wordToNat w, by rw [← hw]; exact wordToNat_lt_two_pow w⟩

/-- Left inverse `wordOfFin r (finOfWord r w hw) = w`. -/
@[simp]
theorem wordOfFin_finOfWord (r : Nat) (w : Word) (hw : w.length = r) :
    wordOfFin r (finOfWord r w hw) = w := by
  unfold wordOfFin finOfWord
  simpa [hw] using natToWordLsb_wordToNat w

/-- Right inverse `finOfWord r (wordOfFin r i) (wordOfFin_length r i) = i`. -/
@[simp]
theorem finOfWord_wordOfFin (r : Nat) (i : Fin (2 ^ r)) :
    finOfWord r (wordOfFin r i) (wordOfFin_length r i) = i := by
  apply Fin.ext
  exact wordToNat_wordOfFin r i

/-- Number of `r`-bit witnesses `w ∈ Fin (2 ^ r)` accepted by verifier `V` on `pairWord x w`. -/
def countWitnesses (V : Lang) (x : Word) (r : Nat) : Nat :=
  (Finset.univ.filter (fun i : Fin (2 ^ r) => V (pairWord x (wordOfFin r i)) = true)).card

/-- `countWitnesses V x r ≤ 2 ^ r`. -/
theorem countWitnesses_le (V : Lang) (x : Word) (r : Nat) :
    countWitnesses V x r ≤ 2 ^ r := by
  calc
    countWitnesses V x r ≤ (Finset.univ : Finset (Fin (2 ^ r))).card :=
      Finset.card_filter_le _ _
    _ = 2 ^ r := by simp

/-- Counting function `sharpCount V q x := countWitnesses V x (q.eval x.length)`. -/
def sharpCount (V : Lang) (q : PolyExpr) (x : Word) : Nat :=
  countWitnesses V x (q.eval x.length)

/-- Valiant's counting class `#P`: exact witness counts `sharpCount V q` for `V ∈ InP`. -/
def InSharpP (f : CountFn) : Prop :=
  ∃ (q : PolyExpr) (V : Lang), InP V ∧ ∀ x : Word, f x = sharpCount V q x

/-- Nondeterministic polynomial time `NP`: existence of a polynomial-length witness. -/
def InNP (L : Lang) : Prop :=
  ∃ (q : PolyExpr) (V : Lang), InP V ∧ ∀ x : Word, L x = true ↔ 0 < sharpCount V q x

/-- Unambiguous polynomial time `UP`: `NP` with at most one accepting witness per input. -/
def InUP (L : Lang) : Prop :=
  ∃ (q : PolyExpr) (V : Lang), InP V ∧
    (∀ x : Word, sharpCount V q x ≤ 1) ∧
    (∀ x : Word, L x = true ↔ sharpCount V q x = 1)

/-- Probabilistic polynomial time `PP`: strict majority of witnesses accept
(`2 * sharpCount V q x > 2 ^ q(|x|)`). -/
def InPP (L : Lang) : Prop :=
  ∃ (q : PolyExpr) (V : Lang), InP V ∧
    ∀ x : Word, L x = true ↔ 2 ^ q.eval x.length < 2 * sharpCount V q x

/-- Modular counting class `Mod_m P`: `L x = true ↔ f x % m ≠ 0` for some `f ∈ #P`. -/
def InModP (m : Nat) (L : Lang) : Prop :=
  ∃ f : CountFn, InSharpP f ∧ ∀ x : Word, L x = true ↔ f x % m ≠ 0

/-- Parity polynomial time `⊕P := Mod_2 P`. -/
abbrev InParityP (L : Lang) : Prop := InModP 2 L

/-- Every `InP` language lies in `InUP` (via empty witnesses `q = 0`). -/
theorem inP_subset_up {L : Lang} (hL : InP L) : InUP L := by
  refine ⟨.const 0, fun z => L (fstWord z), inP_comp hL core_fst, ?_, ?_⟩
  · intro x
    have hle := countWitnesses_le (fun z => L (fstWord z)) x 0
    simpa [sharpCount, PolyExpr.eval] using hle
  · intro x
    simp only [sharpCount, countWitnesses, PolyExpr.eval, Nat.pow_zero, fstWord_pairWord]
    cases hLx : L x with
    | true =>
        simp only [true_iff]
        change (Finset.univ.filter (fun _ : Fin 1 => true = true)).card = 1
        rw [Finset.filter_true_of_mem (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]
    | false => simp

/-- Every `InUP` language lies in `InNP`. -/
theorem inUP_subset_np {L : Lang} (hL : InUP L) : InNP L := by
  rcases hL with ⟨q, V, hV, hle, hspec⟩
  refine ⟨q, V, hV, fun x => ?_⟩
  rw [hspec x]
  have hx := hle x
  omega

/-- Every `InP` language lies in `InNP`. -/
theorem inP_subset_np {L : Lang} (hL : InP L) : InNP L :=
  inUP_subset_np (inP_subset_up hL)

/-- Every `InP` language lies in `InModP m` for every modulus `m ≥ 2`. -/
theorem inP_subset_modP {m : Nat} (hm : 2 ≤ m) {L : Lang} (hL : InP L) : InModP m L := by
  rcases inP_subset_up hL with ⟨q, V, hV, hle, hspec⟩
  refine ⟨sharpCount V q, ⟨q, V, hV, fun _ => rfl⟩, fun x => ?_⟩
  have h1 := hle x
  rw [hspec x]
  constructor
  · intro h
    rw [h, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro h
    have hpos : sharpCount V q x ≠ 0 := fun h0 => h (by simp [h0])
    omega

/-- Helper predicate checking that every bit of a word is `false`. -/
def allFalse (w : Word) : Bool := w.all (fun b => !b)

/-- `allFalse w = true ↔ w = List.replicate w.length false`. -/
theorem allFalse_eq_true_iff (w : Word) :
    allFalse w = true ↔ w = List.replicate w.length false := by
  induction w with
  | nil => simp [allFalse]
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [allFalse, List.all_cons, Bool.not_false, Bool.true_and,
            List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
          exact ih
      | true =>
          simp [allFalse, List.replicate_succ]

/-- `allFalse` is computable in `CorePolyTimeFn`. -/
theorem core_allFalse {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [allFalse (f u)]) := by
  let step : Bool → Word → Word → Word := fun b acc _ => [!b && acc.headD false]
  have hstep : CorePolyTimeFn (fun p : Word =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_andBool (core_notBool (core_headD_false core_fst))
      (core_headD_false (core_fst_of core_snd))
  have hloop := core_loopBits_bounded hf (core_const [true]) hstep
    (fun _ acc => acc.length = 1) 1 0
    (fun _ => rfl)
    (fun _ _ _ hlen => ⟨by simp [hlen], rfl⟩)
  refine hloop.of_eq fun u => ?_
  suffices h : ∀ (w : Word) (init : Bool),
      w.foldl (fun a b => step b a u) [init] = [init && allFalse w] by
    simpa using h (f u) true
  intro w
  induction w with
  | nil => intro init; simp [allFalse]
  | cons b bs ih =>
      intro init
      simp only [List.foldl_cons, step, List.headD_cons, allFalse, List.all_cons]
      rw [ih (!b && init)]
      cases init <;> cases b <;> rfl

/-- Every `InNP` language lies in `InPP` (standard padding with one dummy coin bit). -/
theorem inNP_subset_pp {L : Lang} (hL : InNP L) : InPP L := by
  rcases hL with ⟨q, V, hV, hspec⟩
  let q' : PolyExpr := .add q (.const 1)
  let V' : Lang := fun z =>
    let x := fstWord z
    let w := sndWord z
    if w.headD false then V (pairWord x w.tail)
    else true
  have hV' : InP V' := by
    rw [inP_iff_corePolyTimeFn]
    have hx := core_fst
    have hw := core_snd
    have hb := core_headD_false hw
    have ht := core_tailW_of hw
    have hVt := core_comp ((inP_iff_corePolyTimeFn V).mp hV) (core_pair hx ht)
    exact (core_iteBool hb hVt (core_const [true])).of_eq fun z => by
      dsimp only [V']
      cases (sndWord z).headD false <;> rfl
  refine ⟨q', V', hV', fun x => ?_⟩
  have hcnt : sharpCount V' q' x = sharpCount V q x + 2 ^ q.eval x.length := by
    set m := q.eval x.length
    change (Finset.univ.filter (fun i : Fin (2 ^ (m + 1)) =>
      V' (pairWord x (wordOfFin (m + 1) i)) = true)).card =
      (Finset.univ.filter (fun i : Fin (2 ^ m) =>
        V (pairWord x (wordOfFin m i)) = true)).card + 2 ^ m
    let e : Fin (2 ^ (m + 1)) ≃ Bool × Fin (2 ^ m) :=
      { toFun := fun i => (decide (i.val % 2 = 1), ⟨i.val / 2, by
          have hi : i.val < 2 ^ m * 2 := by simpa [Nat.pow_succ] using i.isLt
          omega⟩)
        invFun := fun p => ⟨(if p.1 then 1 else 0) + 2 * p.2.val, by
          have hp := p.2.isLt; rw [Nat.pow_succ]; cases p.1 <;> simp <;> omega⟩
        left_inv := fun i => by
          apply Fin.ext
          by_cases hmod : i.val % 2 = 1 <;> simp [hmod] <;> omega
        right_inv := fun ⟨b, j⟩ => by
          cases b with
          | false =>
              ext
              · simp
              · simp
          | true =>
              ext
              · simp
              · simp; omega }
    have hcard : (Finset.univ.filter (fun i : Fin (2 ^ (m + 1)) =>
        V' (pairWord x (wordOfFin (m + 1) i)) = true)).card =
      (Finset.univ.filter (fun p : Bool × Fin (2 ^ m) =>
        V' (pairWord x (p.1 :: wordOfFin m p.2)) = true)).card := by
      refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hw : wordOfFin (m + 1) i = (e i).1 :: wordOfFin m (e i).2 := rfl
        rw [← hw]; exact hi
      · intro i₁ _ i₂ _ heq; exact e.injective heq
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hw : wordOfFin (m + 1) (e.symm p) = p.1 :: wordOfFin m p.2 := by
          change (e (e.symm p)).1 :: wordOfFin m (e (e.symm p)).2 = _
          rw [e.apply_symm_apply]
        rw [hw]; exact hp
    rw [hcard]
    let embT : Fin (2 ^ m) ↪ Bool × Fin (2 ^ m) :=
      ⟨fun j => (true, j), fun _ _ h => (Prod.mk.inj h).2⟩
    let embF : Fin (2 ^ m) ↪ Bool × Fin (2 ^ m) :=
      ⟨fun j => (false, j), fun _ _ h => (Prod.mk.inj h).2⟩
    have hsplit : (Finset.univ.filter (fun p : Bool × Fin (2 ^ m) =>
        V' (pairWord x (p.1 :: wordOfFin m p.2)) = true)) =
      (Finset.univ.filter (fun j : Fin (2 ^ m) =>
        V (pairWord x (wordOfFin m j)) = true)).map embT ∪
      (Finset.univ : Finset (Fin (2 ^ m))).map embF := by
      ext ⟨b, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map]
      cases b with
      | true =>
          simp only [V', fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte,
            List.tail_cons]
          constructor
          · intro hv; exact Or.inl ⟨j, hv, rfl⟩
          · rintro (⟨j', hv, heq⟩ | ⟨_, heq⟩)
            · have hj' : j' = j := (Prod.mk.inj heq).2
              subst hj'; exact hv
            · cases heq
      | false =>
          simp only [V', sndWord_pairWord, List.headD_cons, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro _; exact Or.inr ⟨j, rfl⟩
          · intro _; trivial
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_map, embT, embF] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, heq⟩
    cases heq
  rw [hspec x, hcnt]
  have hpow : q'.eval x.length = q.eval x.length + 1 := rfl
  rw [hpow, Nat.pow_succ]
  omega

/-- Trailing `false` bits do not change `wordToNat`. -/
private theorem wordToNat_append_replicate_false (u : Word) (k : Nat) :
    wordToNat (u ++ List.replicate k false) = wordToNat u := by
  have hrep : ∀ j, wordToNat (List.replicate j false) = 0 := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, wordToNat, ih]
  induction u with
  | nil => simpa [wordToNat] using hrep k
  | cons b bs ih => simp [wordToNat, ih]

/-- Zero-extension law for `natToWordLsb`: for `v < 2 ^ a`,
`natToWordLsb (a + b) v = natToWordLsb a v ++ List.replicate b false`. -/
private theorem natToWordLsb_add_of_lt (a b v : Nat) (hv : v < 2 ^ a) :
    natToWordLsb (a + b) v = natToWordLsb a v ++ List.replicate b false := by
  induction a generalizing v with
  | zero =>
      have hv0 : v = 0 := by simpa using hv
      subst hv0
      simp only [Nat.zero_add, natToWordLsb, List.nil_append]
      induction b with
      | zero => rfl
      | succ b ih => simp [natToWordLsb, List.replicate_succ, ih]
  | succ a ih =>
      rw [Nat.pow_succ] at hv
      have hadd : a + 1 + b = (a + b) + 1 := by omega
      rw [hadd, natToWordLsb, natToWordLsb, List.cons_append, ih (v / 2) (by omega)]

/-- Every `InP` language lies in `InPP`. -/
theorem inP_subset_pp {L : Lang} (hL : InP L) : InPP L :=
  inNP_subset_pp (inP_subset_np hL)

/-- `#P` is closed under precomposition with any `CorePolyTimeFn` (`f ∘ g ∈ #P`). -/
theorem sharpP_pullback {f : CountFn} {g : Word → Word}
    (hf : InSharpP f) (hg : CorePolyTimeFn g) : InSharpP (fun x => f (g x)) := by
  rcases hf with ⟨q, V, hV, hspec⟩
  rcases corePolyTimeFn_length_polyExpr hg with ⟨p, hp⟩
  let q' : PolyExpr := q.comp p
  let V' : Lang := fun z =>
    let x := fstWord z
    let w := sndWord z
    let m := q.eval (g x).length
    V (pairWord (g x) (w.take m)) && allFalse (w.drop m)
  have hV' : InP V' := by
    rw [inP_iff_corePolyTimeFn]
    have hx := core_fst
    have hw := core_snd
    have hgx := core_comp hg hx
    have hm := core_comp (core_polyExpr_unary q) hgx
    have htk := core_takeUnaryW hm hw
    have hdr := core_dropUnaryW hm hw
    have h1 := core_comp ((inP_iff_corePolyTimeFn V).mp hV) (core_pair hgx htk)
    have h2 := core_allFalse hdr
    exact (core_andBool h1 h2).of_eq fun z => by
      simp [V', takeUnaryW_eq, dropUnaryW_eq]
  refine ⟨q', V', hV', fun x => ?_⟩
  dsimp only
  rw [hspec (g x)]
  set m := q.eval (g x).length
  set M := q'.eval x.length
  have hm_le : m ≤ M := by
    change q.eval (g x).length ≤ (q.comp p).eval x.length
    rw [PolyExpr.eval_comp]
    exact q.eval_mono (hp x)
  change (Finset.univ.filter (fun i : Fin (2 ^ m) => V (pairWord (g x) (wordOfFin m i)) = true)).card =
    (Finset.univ.filter (fun j : Fin (2 ^ M) => V' (pairWord x (wordOfFin M j)) = true)).card
  refine Finset.card_bij (fun i _ => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) hm_le)⟩)
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hsplit : wordOfFin M ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) hm_le)⟩ =
        wordOfFin m i ++ List.replicate (M - m) false := by
      have hsub : m + (M - m) = M := Nat.add_sub_of_le hm_le
      have h := natToWordLsb_add_of_lt m (M - m) i.val i.isLt
      simpa [wordOfFin, hsub] using h
    dsimp only [V']
    rw [fstWord_pairWord, sndWord_pairWord, hsplit,
      List.take_left' (wordOfFin_length m i), List.drop_left' (wordOfFin_length m i)]
    have haf : allFalse (List.replicate (M - m) false) = true :=
      (allFalse_eq_true_iff _).mpr (by simp)
    simp [hi, haf]
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, V', fstWord_pairWord,
      sndWord_pairWord, Bool.and_eq_true] at hj
    rcases hj with ⟨hv, haf⟩
    have hdrop := (allFalse_eq_true_iff _).mp haf
    have hlen_take : ((wordOfFin M j).take m).length = m := by
      rw [List.length_take, wordOfFin_length, Nat.min_eq_left hm_le]
    have hwn : wordToNat ((wordOfFin M j).take m) = j.val := by
      have happ : wordOfFin M j = (wordOfFin M j).take m ++ (wordOfFin M j).drop m :=
        (List.take_append_drop m _).symm
      have hval := wordToNat_wordOfFin M j
      rw [happ, hdrop, wordToNat_append_replicate_false] at hval
      exact hval
    have hj_lt : j.val < 2 ^ m := by
      have hlt := wordToNat_lt_two_pow ((wordOfFin M j).take m)
      rw [hwn, hlen_take] at hlt
      exact hlt
    refine ⟨⟨j.val, hj_lt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have htk_eq : wordOfFin m ⟨j.val, hj_lt⟩ = (wordOfFin M j).take m := by
      rw [← natToWordLsb_wordToNat ((wordOfFin M j).take m), hlen_take, hwn]
      rfl
    rw [htk_eq]
    exact hv

/-- `#P` is closed under addition (`f₁ + f₂ ∈ #P`). -/
theorem sharpP_add {f₁ f₂ : CountFn} (h₁ : InSharpP f₁) (h₂ : InSharpP f₂) :
    InSharpP (fun x => f₁ x + f₂ x) := by
  rcases h₁ with ⟨q₁, V₁, hV₁, hspec₁⟩
  rcases h₂ with ⟨q₂, V₂, hV₂, hspec₂⟩
  let q : PolyExpr := .add (.add q₁ q₂) (.const 1)
  let V : Lang := fun z =>
    let x := fstWord z
    let w := sndWord z
    if w.headD false then
      let m₂ := q₂.eval x.length
      V₂ (pairWord x (w.tail.take m₂)) && allFalse (w.tail.drop m₂)
    else
      let m₁ := q₁.eval x.length
      V₁ (pairWord x (w.tail.take m₁)) && allFalse (w.tail.drop m₁)
  have hV : InP V := by
    rw [inP_iff_corePolyTimeFn]
    have hx := core_fst
    have hw := core_snd
    have hb := core_headD_false hw
    have ht := core_tailW_of hw
    have hm₁ := core_comp (core_polyExpr_unary q₁) hx
    have hm₂ := core_comp (core_polyExpr_unary q₂) hx
    have hV1c : CorePolyTimeFn (fun z =>
        [V₁ (pairWord (fstWord z)
          (takeUnaryW (unaryWord (q₁.eval (fstWord z).length)) (sndWord z).tail))]) :=
      core_comp ((inP_iff_corePolyTimeFn V₁).mp hV₁) (core_pair hx (core_takeUnaryW hm₁ ht))
    have hV2c : CorePolyTimeFn (fun z =>
        [V₂ (pairWord (fstWord z)
          (takeUnaryW (unaryWord (q₂.eval (fstWord z).length)) (sndWord z).tail))]) :=
      core_comp ((inP_iff_corePolyTimeFn V₂).mp hV₂) (core_pair hx (core_takeUnaryW hm₂ ht))
    have hbr₁ := core_andBool hV1c (core_allFalse (core_dropUnaryW hm₁ ht))
    have hbr₂ := core_andBool hV2c (core_allFalse (core_dropUnaryW hm₂ ht))
    exact (core_iteBool hb hbr₂ hbr₁).of_eq fun z => by
      dsimp only [V]
      cases (sndWord z).headD false <;> simp [takeUnaryW_eq, dropUnaryW_eq]
  refine ⟨q, V, hV, fun x => ?_⟩
  dsimp only
  rw [hspec₁ x, hspec₂ x]
  set m₁ := q₁.eval x.length
  set m₂ := q₂.eval x.length
  set M := m₁ + m₂
  change (Finset.univ.filter (fun i : Fin (2 ^ m₁) => V₁ (pairWord x (wordOfFin m₁ i)) = true)).card +
      (Finset.univ.filter (fun j : Fin (2 ^ m₂) => V₂ (pairWord x (wordOfFin m₂ j)) = true)).card =
    (Finset.univ.filter (fun k : Fin (2 ^ (M + 1)) => V (pairWord x (wordOfFin (M + 1) k)) = true)).card
  let S₁ := Finset.univ.filter (fun i : Fin (2 ^ m₁) => V₁ (pairWord x (wordOfFin m₁ i)) = true)
  let S₂ := Finset.univ.filter (fun j : Fin (2 ^ m₂) => V₂ (pairWord x (wordOfFin m₂ j)) = true)
  let f₁' : Fin (2 ^ m₁) ↪ Fin (2 ^ (M + 1)) :=
    ⟨fun i => ⟨2 * i.val, by
      have hi : i.val < 2 ^ M := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.pow_succ]; omega⟩,
     fun _ _ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
  let f₂' : Fin (2 ^ m₂) ↪ Fin (2 ^ (M + 1)) :=
    ⟨fun j => ⟨1 + 2 * j.val, by
      have hj : j.val < 2 ^ M := lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.pow_succ]; omega⟩,
     fun _ _ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
  have heq_set : Finset.univ.filter (fun k : Fin (2 ^ (M + 1)) =>
      V (pairWord x (wordOfFin (M + 1) k)) = true) = S₁.map f₁' ∪ S₂.map f₂' := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      S₁, S₂, f₁', f₂']
    have hsplit : wordOfFin (M + 1) k = decide (k.val % 2 = 1) :: natToWordLsb M (k.val / 2) := rfl
    have hk_div : k.val / 2 < 2 ^ M := by
      have hk' : k.val < 2 ^ M * 2 := by simpa [Nat.pow_succ] using k.isLt
      omega
    rw [hsplit]
    by_cases hodd : k.val % 2 = 1
    · simp only [V, fstWord_pairWord, sndWord_pairWord, hodd, decide_true, List.headD_cons,
        ↓reduceIte, List.tail_cons, Bool.and_eq_true]
      constructor
      · rintro ⟨hv, haf⟩
        right
        have hdrop := (allFalse_eq_true_iff _).mp haf
        have hlen_t : ((natToWordLsb M (k.val / 2)).take m₂).length = m₂ := by
          rw [List.length_take, natToWordLsb_length, Nat.min_eq_left (by omega)]
        have hwn : wordToNat ((natToWordLsb M (k.val / 2)).take m₂) = k.val / 2 := by
          have h1 : wordToNat (natToWordLsb M (k.val / 2)) = k.val / 2 :=
            wordToNat_natToWordLsb M (k.val / 2) hk_div
          rw [← List.take_append_drop m₂ (natToWordLsb M (k.val / 2)), hdrop,
            wordToNat_append_replicate_false] at h1
          exact h1
        have hlt : k.val / 2 < 2 ^ m₂ := by
          have h := wordToNat_lt_two_pow ((natToWordLsb M (k.val / 2)).take m₂)
          rw [hwn, hlen_t] at h
          exact h
        refine ⟨⟨k.val / 2, hlt⟩, ?_, Fin.ext (by change 1 + 2 * (k.val / 2) = k.val; omega)⟩
        have htk : wordOfFin m₂ ⟨k.val / 2, hlt⟩ = (natToWordLsb M (k.val / 2)).take m₂ := by
          rw [← natToWordLsb_wordToNat ((natToWordLsb M (k.val / 2)).take m₂), hlen_t, hwn]; rfl
        rw [htk]; exact hv
      · rintro (⟨i, _, hk⟩ | ⟨j, hv, hk⟩)
        · have hk' : 2 * i.val = k.val := congrArg Fin.val hk
          omega
        · have hdiv : k.val / 2 = j.val := by
            have hk' : 1 + 2 * j.val = k.val := congrArg Fin.val hk
            omega
          rw [hdiv]
          have hM : m₂ + m₁ = M := by omega
          have hadd := natToWordLsb_add_of_lt m₂ m₁ j.val j.isLt
          rw [hM] at hadd
          rw [hadd, List.take_left' (natToWordLsb_length m₂ j.val),
            List.drop_left' (natToWordLsb_length m₂ j.val)]
          exact ⟨hv, (allFalse_eq_true_iff _).mpr (by simp)⟩
    · have hev : k.val % 2 = 0 := by omega
      simp only [V, fstWord_pairWord, sndWord_pairWord, hodd, decide_false, List.headD_cons,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons, Bool.and_eq_true]
      constructor
      · rintro ⟨hv, haf⟩
        left
        have hdrop := (allFalse_eq_true_iff _).mp haf
        have hlen_t : ((natToWordLsb M (k.val / 2)).take m₁).length = m₁ := by
          rw [List.length_take, natToWordLsb_length, Nat.min_eq_left (by omega)]
        have hwn : wordToNat ((natToWordLsb M (k.val / 2)).take m₁) = k.val / 2 := by
          have h1 : wordToNat (natToWordLsb M (k.val / 2)) = k.val / 2 :=
            wordToNat_natToWordLsb M (k.val / 2) hk_div
          rw [← List.take_append_drop m₁ (natToWordLsb M (k.val / 2)), hdrop,
            wordToNat_append_replicate_false] at h1
          exact h1
        have hlt : k.val / 2 < 2 ^ m₁ := by
          have h := wordToNat_lt_two_pow ((natToWordLsb M (k.val / 2)).take m₁)
          rw [hwn, hlen_t] at h
          exact h
        refine ⟨⟨k.val / 2, hlt⟩, ?_, Fin.ext (by change 2 * (k.val / 2) = k.val; omega)⟩
        have htk : wordOfFin m₁ ⟨k.val / 2, hlt⟩ = (natToWordLsb M (k.val / 2)).take m₁ := by
          rw [← natToWordLsb_wordToNat ((natToWordLsb M (k.val / 2)).take m₁), hlen_t, hwn]; rfl
        rw [htk]; exact hv
      · rintro (⟨i, hv, hk⟩ | ⟨j, _, hk⟩)
        · have hdiv : k.val / 2 = i.val := by
            have hk' : 2 * i.val = k.val := congrArg Fin.val hk
            omega
          rw [hdiv]
          have hadd := natToWordLsb_add_of_lt m₁ m₂ i.val i.isLt
          rw [hadd, List.take_left' (natToWordLsb_length m₁ i.val),
            List.drop_left' (natToWordLsb_length m₁ i.val)]
          exact ⟨hv, (allFalse_eq_true_iff _).mpr (by simp)⟩
        · have hk' : 1 + 2 * j.val = k.val := congrArg Fin.val hk
          omega
  rw [heq_set, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  simp only [Finset.mem_map, f₁', f₂'] at hk₁ hk₂
  rcases hk₁ with ⟨i, _, rfl⟩
  rcases hk₂ with ⟨j, _, heq⟩
  have hval : 1 + 2 * j.val = 2 * i.val := congrArg Fin.val heq
  omega

/-- `#P` is closed under scaling by `2 ^ (b.eval x.length)` for any `PolyExpr` `b`. -/
theorem sharpP_mul_pow2 {f : CountFn} (hf : InSharpP f) (b : PolyExpr) :
    InSharpP (fun x => 2 ^ b.eval x.length * f x) := by
  rcases hf with ⟨q, V, hV, hspec⟩
  let q' : PolyExpr := .add q b
  let V' : Lang := fun z =>
    let x := fstWord z
    let w := sndWord z
    V (pairWord x (w.take (q.eval x.length)))
  have hV' : InP V' := by
    rw [inP_iff_corePolyTimeFn]
    have hx := core_fst
    have hw := core_snd
    have hm := core_comp (core_polyExpr_unary q) hx
    exact (core_comp ((inP_iff_corePolyTimeFn V).mp hV) (core_pair hx (core_takeUnaryW hm hw))).of_eq
      fun z => by simp [V', takeUnaryW_eq]
  refine ⟨q', V', hV', fun x => ?_⟩
  dsimp only
  rw [hspec x]
  set m := q.eval x.length
  set k := b.eval x.length
  change 2 ^ k * (Finset.univ.filter (fun j : Fin (2 ^ m) =>
      V (pairWord x (wordOfFin m j)) = true)).card =
    (Finset.univ.filter (fun i : Fin (2 ^ (m + k)) =>
      V' (pairWord x (wordOfFin (m + k) i)) = true)).card
  have hdiv : ∀ (a v : Nat), v < 2 ^ (a + k) →
      natToWordLsb (a + k) v = natToWordLsb a (v % 2 ^ a) ++ natToWordLsb k (v / 2 ^ a) := by
    intro a
    induction a with
    | zero => intro v _; simp [natToWordLsb]
    | succ a ih =>
        intro v hv
        have hadd : a + 1 + k = (a + k) + 1 := by omega
        rw [hadd, natToWordLsb, natToWordLsb, List.cons_append]
        have h1 : (v % 2 ^ (a + 1)) % 2 = v % 2 := by
          rw [Nat.pow_succ]
          exact Nat.mod_mul_left_mod v (2 ^ a) 2
        have h2 : (v % 2 ^ (a + 1)) / 2 = (v / 2) % 2 ^ a := by
          rw [Nat.pow_succ, Nat.mod_mul_left_div_self]
        have h3 : v / 2 ^ (a + 1) = (v / 2) / 2 ^ a := by
          rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
        have hv' : v / 2 < 2 ^ (a + k) := by
          rw [hadd, Nat.pow_succ] at hv; omega
        rw [h1, h2, h3, ih (v / 2) hv']
  let e : Fin (2 ^ (m + k)) ≃ Fin (2 ^ k) × Fin (2 ^ m) :=
    { toFun := fun i =>
        (⟨i.val / 2 ^ m, by
          have hi : i.val < 2 ^ m * 2 ^ k := by simpa [Nat.pow_add] using i.isLt
          exact Nat.div_lt_of_lt_mul hi⟩,
         ⟨i.val % 2 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
      invFun := fun p =>
        ⟨p.2.val + 2 ^ m * p.1.val, by
          rw [Nat.pow_add]
          have h1 := p.1.isLt
          have h2 := p.2.isLt
          have hmul : 2 ^ m * p.1.val + 2 ^ m ≤ 2 ^ m * 2 ^ k := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
          omega⟩
      left_inv := fun i => by
        apply Fin.ext
        dsimp only
        rw [Nat.add_comm]
        exact Nat.div_add_mod i.val (2 ^ m)
      right_inv := fun ⟨a, c⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only
        · rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt c.isLt, Nat.zero_add]
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt] }
  have hbij : (Finset.univ.filter (fun i : Fin (2 ^ (m + k)) =>
      V' (pairWord x (wordOfFin (m + k) i)) = true)).card =
    (Finset.univ.filter (fun p : Fin (2 ^ k) × Fin (2 ^ m) =>
      V (pairWord x (wordOfFin m p.2)) = true)).card := by
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V', fstWord_pairWord,
        sndWord_pairWord] at hi ⊢
      have hw : (wordOfFin (m + k) i).take m = wordOfFin m (e i).2 := by
        change (natToWordLsb (m + k) i.val).take m = natToWordLsb m (i.val % 2 ^ m)
        rw [hdiv m i.val i.isLt, List.take_left' (natToWordLsb_length m _)]
      rw [← hw]; exact hi
    · intro _ _ _ _ h; exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V', fstWord_pairWord,
        sndWord_pairWord] at hp ⊢
      have hw : (wordOfFin (m + k) (e.symm p)).take m = wordOfFin m p.2 := by
        change (natToWordLsb (m + k) (e.symm p).val).take m = natToWordLsb m p.2.val
        rw [hdiv m (e.symm p).val (e.symm p).isLt, List.take_left' (natToWordLsb_length m _)]
        have hmod : (e.symm p).val % 2 ^ m = p.2.val :=
          congrArg (fun q : Fin (2 ^ k) × Fin (2 ^ m) => q.2.val) (e.apply_symm_apply p)
        rw [hmod]
      rw [hw]; exact hp
  rw [hbij]
  have hprod : Finset.univ.filter (fun p : Fin (2 ^ k) × Fin (2 ^ m) =>
      V (pairWord x (wordOfFin m p.2)) = true) =
    (Finset.univ : Finset (Fin (2 ^ k))) ×ˢ
      (Finset.univ.filter (fun j : Fin (2 ^ m) => V (pairWord x (wordOfFin m j)) = true)) := by
    ext ⟨a, c⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-! ## Section 2: Binary Word Arithmetic & `Nat`-List Codecs in `CorePolyTimeFn` -/

/-- Encodes a list of natural numbers into a `Word` using minimal LSB-first binary elements. -/
def encodeNatList (ns : List Nat) : Word :=
  encodeWordList (ns.map natToBin)

/-- Decodes any `Word` into a list of natural numbers via `decodeWordList` and `wordToNat`. -/
def decodeNatList (z : Word) : List Nat :=
  (decodeWordList z).map wordToNat

/-- `decodeNatList` left-inverts `encodeNatList`. -/
@[simp]
theorem decodeNatList_encodeNatList (ns : List Nat) :
    decodeNatList (encodeNatList ns) = ns := by
  simp [decodeNatList, encodeNatList, List.map_map, Function.comp_def]

/-- Pads or truncates an LSB-first binary word `w` to exact bit-width `b` (right-padding with
`false`, which preserves `wordToNat` when `wordToNat w < 2 ^ b`). -/
def padLsbW (bU w : Word) : Word :=
  takeUnaryW bU (w ++ List.replicate bU.length false)

/-- Exact length of `padLsbW bU w`. -/
@[simp]
theorem padLsbW_length (bU w : Word) : (padLsbW bU w).length = bU.length := by
  simp [padLsbW, takeUnaryW_eq, List.length_take, List.length_append]

/-- `padLsbW` preserves `wordToNat` whenever `wordToNat w < 2 ^ bU.length`. -/
theorem wordToNat_padLsbW {bU w : Word} (hlt : wordToNat w < 2 ^ bU.length) :
    wordToNat (padLsbW bU w) = wordToNat w := by
  have hzero_rep : ∀ k, wordToNat (List.replicate k false) = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, wordToNat, ih]
  have hzero : ∀ (u : Word) (k : Nat), wordToNat (u ++ List.replicate k false) = wordToNat u := by
    intro u; induction u with
    | nil => intro k; simpa [wordToNat] using hzero_rep k
    | cons b bs ih => intro k; simp [wordToNat, ih k]
  have htake : ∀ (n : Nat) (u : Word), wordToNat u < 2 ^ n → wordToNat (u.take n) = wordToNat u := by
    intro n; induction n with
    | zero =>
        intro u hu
        simp only [Nat.pow_zero] at hu
        have h0 : wordToNat u = 0 := by omega
        simp [h0, wordToNat]
    | succ n ih =>
        intro u hu
        cases u with
        | nil => rfl
        | cons b bs =>
            simp only [List.take_succ_cons, wordToNat] at hu ⊢
            rw [Nat.pow_succ] at hu
            have hlt' : wordToNat bs < 2 ^ n := by cases b <;> simp at hu <;> omega
            rw [ih bs hlt']
  have h1 : wordToNat (w ++ List.replicate bU.length false) < 2 ^ bU.length := by
    rw [hzero]; exact hlt
  simpa [padLsbW, takeUnaryW_eq, hzero] using htake bU.length (w ++ List.replicate bU.length false) h1

/-- `padLsbW` computes `natToWordLsb bU.length (wordToNat w)` whenever `wordToNat w < 2 ^ bU.length`. -/
theorem padLsbW_eq_natToWordLsb {bU w : Word} (hlt : wordToNat w < 2 ^ bU.length) :
    padLsbW bU w = natToWordLsb bU.length (wordToNat w) := by
  rw [← natToWordLsb_wordToNat (padLsbW bU w), padLsbW_length, wordToNat_padLsbW hlt]

/-- `List.replicate n false` is computable from `nU` (of length `n`) in `CorePolyTimeFn`. -/
theorem core_replicateFalse {nFn : Word → Word} (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => List.replicate (nFn u).length false) := by
  rcases hn with ⟨wn⟩
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_consBit_of hout false))).of_eq fun p => by
      cases h : fstWord (fstWord (sndWord p)) with
      | nil => simp [step, h]
      | cons _ _ => simp [step, h]
  have hloop := core_loopBits_bounded ⟨wn⟩ (core_pair ⟨wn⟩ (core_const [])) hstep
    (fun u acc => ∃ rem out : Word, acc = pairWord rem out ∧
      rem.length + out.length ≤ (nFn u).length)
    (2 * wn.coeff + 1) wn.deg
    (fun u => ⟨nFn u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hlen⟩ => by
      subst hacc_eq
      have h1 : 1 ≤ (u.length + 1) ^ wn.deg := Nat.pow_pos (Nat.succ_pos _)
      have hwn := wn.len_le u
      refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hlen⟩
      | cons _ rs =>
          exact ⟨rs, false :: out, by simp [step], by simp only [List.length_cons] at hlen ⊢; omega⟩)
  refine (core_snd_of hloop).of_eq fun u => ?_
  suffices h : ∀ (ks rem out : Word), rem.length = ks.length →
      sndWord (ks.foldl (fun a b => step b a u) (pairWord rem out)) =
        List.replicate ks.length false ++ out by
    simpa using h (nFn u) (nFn u) [] rfl
  intro ks
  induction ks with
  | nil =>
      intro rem out hlen
      obtain rfl : rem = [] := List.eq_nil_of_length_eq_zero hlen
      simp
  | cons k ks ih =>
      intro rem out hlen
      cases rem with
      | nil => simp at hlen
      | cons r rs =>
          have hst : step k (pairWord (r :: rs) out) u = pairWord rs (false :: out) := by
            simp [step]
          rw [List.foldl_cons, hst, ih rs (false :: out) (Nat.succ.inj hlen)]
          simp only [List.length_cons, List.replicate_succ']
          rw [List.append_assoc, List.singleton_append]

/-- Exact fixed-width LSB-first binary adder step on `(remA, remB, [carry], revOut)`. -/
private def binAddStepW (_b : Bool) (acc _u : Word) : Word :=
  let remA := fstWord acc
  let remB := fstWord (sndWord acc)
  let c := (fstWord (sndWord (sndWord acc))).headD false
  let out := sndWord (sndWord (sndWord acc))
  if remA.isEmpty || remB.isEmpty then acc
  else
    let x := remA.headD false
    let y := remB.headD false
    let s := Bool.xor (Bool.xor x y) c
    let c' := (x && y) || (c && (x || y))
    pairWord remA.tail (pairWord remB.tail (pairWord [c'] (s :: out)))

/-- Fixed-width LSB-first binary addition on equal-length words `a, b`, returning
`pairWord [carryOut] sumWord` where `sumWord.length = a.length` and
`wordToNat a + wordToNat b = wordToNat sumWord + (if carryOut then 2 ^ a.length else 0)`. -/
def binAddFixedW (a b : Word) : Word :=
  let fin := a.foldl (fun acc bit => binAddStepW bit acc a)
    (pairWord a (pairWord b (pairWord [false] [])))
  let c := fstWord (sndWord (sndWord fin))
  let rev := sndWord (sndWord (sndWord fin))
  pairWord c rev.reverse

private theorem foldl_binAddStepW (ks remA remB out : Word) (c : Bool) (u : Word)
    (hlenA : remA.length ≤ ks.length) (hlenEq : remA.length = remB.length) :
    let fin := ks.foldl (fun a b => binAddStepW b a u)
      (pairWord remA (pairWord remB (pairWord [c] out)))
    let cf := (fstWord (sndWord (sndWord fin))).headD false
    let rev := sndWord (sndWord (sndWord fin))
    fstWord (sndWord (sndWord fin)) = [cf] ∧
    rev.length = remA.length + out.length ∧
    wordToNat remA + wordToNat remB + (if c then 1 else 0) =
      wordToNat (rev.take remA.length).reverse +
        (if cf then 2 ^ remA.length else 0) ∧
    rev.drop remA.length = out := by
  induction ks generalizing remA remB out c with
  | nil =>
      obtain rfl : remA = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlenA)
      obtain rfl : remB = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenEq.symm)
      cases c <;> simp [wordToNat]
  | cons k ks ih =>
      cases remA with
      | nil =>
          obtain rfl : remB = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenEq.symm)
          have hno : binAddStepW k (pairWord [] (pairWord [] (pairWord [c] out))) u =
              pairWord [] (pairWord [] (pairWord [c] out)) := rfl
          rw [List.foldl_cons, hno]
          exact ih [] [] out c (Nat.zero_le _) rfl
      | cons x xs =>
          cases remB with
          | nil => simp at hlenEq
          | cons y ys =>
              set s := Bool.xor (Bool.xor x y) c
              set c' := (x && y) || (c && (x || y))
              have hstep : binAddStepW k (pairWord (x :: xs) (pairWord (y :: ys) (pairWord [c] out))) u =
                  pairWord xs (pairWord ys (pairWord [c'] (s :: out))) := by
                cases x <;> cases y <;> cases c <;> simp [binAddStepW, s, c']
              rw [List.foldl_cons, hstep]
              obtain ⟨hcf, hlen, hval, hdrop⟩ :=
                ih xs ys (s :: out) c' (by simp only [List.length_cons] at hlenA; omega)
                  (Nat.succ.inj hlenEq)
              set fin := ks.foldl (fun a b => binAddStepW b a u)
                (pairWord xs (pairWord ys (pairWord [c'] (s :: out))))
              set rev := sndWord (sndWord (sndWord fin))
              have hrev_len : rev.length = xs.length + (s :: out).length := hlen
              refine ⟨hcf, ?_, ?_, ?_⟩
              · change rev.length = (x :: xs).length + out.length
                simp only [List.length_cons] at hrev_len ⊢; omega
              · have htake_succ : rev.take (xs.length + 1) = rev.take xs.length ++ [s] := by
                  have hlt : xs.length < rev.length := by
                    simp only [List.length_cons] at hrev_len; omega
                  rw [List.take_succ_eq_append_getElem hlt]
                  congr 1
                  have hget : rev[xs.length]'hlt = (rev.drop xs.length).headD false := by
                    rw [List.headD_eq_head?, List.head?_drop, List.getElem?_eq_getElem hlt]
                    rfl
                  rw [hget, hdrop]
                  rfl
                rw [List.length_cons, htake_succ, List.reverse_append, List.reverse_singleton,
                  List.singleton_append]
                simp only [wordToNat, Nat.pow_succ]
                have hbit : (if x then 1 else 0) + (if y then 1 else 0) + (if c then 1 else 0) =
                    (if s then 1 else 0) + 2 * (if c' then 1 else 0) := by
                  cases x <;> cases y <;> cases c <;> decide
                have hval' : wordToNat xs + wordToNat ys + (if c' then 1 else 0) =
                    wordToNat (rev.take xs.length).reverse +
                      (if (fstWord (sndWord (sndWord fin))).headD false then 2 ^ xs.length else 0) :=
                  hval
                cases hcf_val : (fstWord (sndWord (sndWord fin))).headD false with
                | false =>
                    rw [hcf_val] at hval'
                    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hval' ⊢
                    have h2 := congrArg (2 * ·) hval'
                    linarith
                | true =>
                    rw [hcf_val] at hval'
                    simp only [↓reduceIte] at hval' ⊢
                    have h2 := congrArg (2 * ·) hval'
                    linarith
              · have hds : rev.drop (xs.length + 1) = (rev.drop xs.length).tail := by
                  rw [← List.drop_one, List.drop_drop, Nat.add_comm]
                rw [List.length_cons, hds, hdrop]; rfl

/-- Arithmetic specification of `binAddFixedW` on equal-length LSB-first words. -/
theorem binAddFixedW_spec {a b : Word} (hlen : a.length = b.length) :
    let res := binAddFixedW a b
    let carry := (fstWord res).headD false
    let sum := sndWord res
    fstWord res = [carry] ∧
    sum.length = a.length ∧
    wordToNat a + wordToNat b = wordToNat sum + (if carry then 2 ^ a.length else 0) := by
  obtain ⟨hcf, hlen_r, hval, _⟩ := foldl_binAddStepW a a b [] false a (Nat.le_refl _) hlen
  simp only [List.length_nil, Nat.add_zero] at hlen_r
  simp only [binAddFixedW, fstWord_pairWord, sndWord_pairWord, List.length_reverse]
  refine ⟨hcf, hlen_r, ?_⟩
  have htk : (sndWord (sndWord (sndWord (a.foldl (fun acc bit => binAddStepW bit acc a)
      (pairWord a (pairWord b (pairWord [false] []))))))).take a.length =
      sndWord (sndWord (sndWord (a.foldl (fun acc bit => binAddStepW bit acc a)
        (pairWord a (pairWord b (pairWord [false] [])))))) :=
    List.take_of_length_le (Nat.le_of_eq hlen_r)
  rw [htk] at hval
  simpa using hval

/-- Unconditional output-length bound for `binAddFixedW`: `(sndWord (binAddFixedW a b)).length ≤ a.length`. -/
theorem binAddFixedW_snd_length_le (a b : Word) :
    (sndWord (binAddFixedW a b)).length ≤ a.length := by
  unfold binAddFixedW
  simp only [sndWord_pairWord, List.length_reverse]
  have aux : ∀ (ks a0 b0 out0 : Word) (c0 : Bool) (u0 : Word),
      (sndWord (sndWord (sndWord (ks.foldl (fun acc bit => binAddStepW bit acc u0)
        (pairWord a0 (pairWord b0 (pairWord [c0] out0))))))).length ≤
        ks.length + out0.length := by
    intro ks; induction ks with
    | nil => intro _ _ _ _ _; simp
    | cons k ks ih =>
        intro a0 b0 out0 c0 u0
        cases a0 with
        | nil =>
            have hno : binAddStepW k (pairWord [] (pairWord b0 (pairWord [c0] out0))) u0 =
                pairWord [] (pairWord b0 (pairWord [c0] out0)) := rfl
            rw [List.foldl_cons, hno]
            exact le_trans (ih [] b0 out0 c0 u0) (by simp)
        | cons x xs =>
            cases b0 with
            | nil =>
                have hno : binAddStepW k (pairWord (x :: xs) (pairWord [] (pairWord [c0] out0))) u0 =
                    pairWord (x :: xs) (pairWord [] (pairWord [c0] out0)) := by simp [binAddStepW]
                rw [List.foldl_cons, hno]
                exact le_trans (ih (x :: xs) [] out0 c0 u0) (by simp)
            | cons y ys =>
                have hst : binAddStepW k (pairWord (x :: xs) (pairWord (y :: ys)
                    (pairWord [c0] out0))) u0 =
                    pairWord xs (pairWord ys (pairWord [(x && y) || (c0 && (x || y))]
                      (Bool.xor (Bool.xor x y) c0 :: out0))) := by
                  cases x <;> cases y <;> cases c0 <;> simp [binAddStepW]
                rw [List.foldl_cons, hst]
                have h1 := ih xs ys (Bool.xor (Bool.xor x y) c0 :: out0)
                  ((x && y) || (c0 && (x || y))) u0
                simp only [List.length_cons] at h1 ⊢; omega
  simpa using aux a a b [] false a

/-- `binAddFixedW` is computable in `CorePolyTimeFn` on equal-length words. -/
theorem core_binAddFixedW {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => binAddFixedW (aFn u) (bFn u)) := by
  rcases ha with ⟨wa⟩
  rcases hb with ⟨wb⟩
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hremA := core_fst_of hacc
  have hremB := core_fst_of (core_snd_of hacc)
  have hcarry := core_headD_false (core_fst_of (core_snd_of (core_snd_of hacc)))
  have hout := core_snd_of (core_snd_of (core_snd_of hacc))
  have hx := core_headD_false hremA
  have hy := core_headD_false hremB
  have hstop := core_orBool (core_isNil_of hremA) (core_isNil_of hremB)
  have hxor1 := core_xorBool hx hy
  have hs := core_xorBool hxor1 hcarry
  have hc' := core_orBool (core_andBool hx hy) (core_andBool hcarry (core_orBool hx hy))
  have hstep : CorePolyTimeFn (fun p =>
      binAddStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hstop hacc
      (core_pair (core_tailW_of hremA)
        (core_pair (core_tailW_of hremB)
          (core_pair hc'
            (core_iteBool hs (core_consBit_of hout true) (core_consBit_of hout false)))))).of_eq
      fun p => by
        dsimp only [binAddStepW]
        cases fstWord (fstWord (sndWord p)) with
        | nil => simp
        | cons x _ =>
            cases fstWord (sndWord (fstWord (sndWord p))) with
            | nil => simp
            | cons y _ =>
                cases (fstWord (sndWord (sndWord (fstWord (sndWord p))))).headD false <;>
                  cases x <;> cases y <;> simp
  let D := max wa.deg wb.deg
  let C := 3 * wa.coeff + 3 * wb.coeff + 10
  have hloop := core_loopBits_bounded ⟨wa⟩
    (core_pair ⟨wa⟩ (core_pair ⟨wb⟩ (core_pair (core_const [false]) (core_const [])))) hstep
    (fun u acc => ∃ remA remB c out, acc = pairWord remA (pairWord remB (pairWord [c] out)) ∧
      remA.length + out.length ≤ (aFn u).length ∧ remB.length ≤ (bFn u).length)
    C D
    (fun u => ⟨aFn u, bFn u, false, [], rfl, Nat.le_refl _, Nat.le_refl _⟩)
    (fun u _ acc ⟨remA, remB, c, out, hacc_eq, hleA, hleB⟩ => by
      subst hacc_eq
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have ha_le : (aFn u).length ≤ wa.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wa.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      have hb_le : (bFn u).length ≤ wb.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wb.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn
      refine ⟨by
        rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton]
        dsimp only [C]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; omega, ?_⟩
      cases remA with
      | nil => exact ⟨[], remB, c, out, by simp [binAddStepW], hleA, hleB⟩
      | cons x xs =>
          cases remB with
          | nil => exact ⟨x :: xs, [], c, out, by simp [binAddStepW], hleA, hleB⟩
          | cons y ys =>
              refine ⟨xs, ys, (x && y) || (c && (x || y)), Bool.xor (Bool.xor x y) c :: out,
                ?_, by simp only [List.length_cons] at hleA ⊢; omega,
                by simp only [List.length_cons] at hleB; omega⟩
              cases x <;> cases y <;> cases c <;> simp [binAddStepW])
  have hfin := core_snd_of (core_snd_of hloop)
  have hcar := core_fst_of hfin
  have hrev := core_comp PNP.SecondOrderBoundedArith.core_rev (core_snd_of hfin)
  exact (core_pair hcar hrev).of_eq fun u => by
    have hconst : ∀ (xs : Word) (init : Word) (u₁ u₂ : Word),
        xs.foldl (fun a b => binAddStepW b a u₁) init =
          xs.foldl (fun a b => binAddStepW b a u₂) init := by
      intro xs; induction xs with
      | nil => intro _ _ _; rfl
      | cons x xs ih => intro init u₁ u₂; exact ih _ u₁ u₂
    simp only [binAddFixedW]
    rw [hconst (aFn u) _ u (aFn u)]

/-- `padLsbW` is computable in `CorePolyTimeFn`. -/
theorem core_padLsbW {bFn wFn : Word → Word}
    (hb : CorePolyTimeFn bFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => padLsbW (bFn u) (wFn u)) :=
  core_takeUnaryW hb (core_append hw (core_replicateFalse hb))

/-- Fixed-width LSB-first binary equality: on equal-length words, `a == b` matches `wordToNat a = wordToNat b`. -/
theorem wordToNat_eq_iff_of_length_eq {a b : Word} (hlen : a.length = b.length) :
    wordToNat a = wordToNat b ↔ a = b := by
  constructor
  · intro h
    rw [← natToWordLsb_wordToNat a, ← natToWordLsb_wordToNat b, hlen, h]
  · intro h; rw [h]

/-- Single step of `sliceBlocksW`. -/
private def sliceBlocksStepW (bU st : Word) : Word :=
  let remCnt := fstWord st
  let rem := fstWord (sndWord st)
  let revOut := sndWord (sndWord st)
  if remCnt.isEmpty then st
  else
    let chunk := padLsbW bU rem
    let rest := dropUnaryW bU rem
    pairWord remCnt.tail (pairWord rest (pairWord chunk revOut))

/-- Exact bit-slice extraction of `r` consecutive `b`-bit blocks from an LSB-first word `vW`
(representing `V = ∑_{i < r} (2^b)^i * d_i`), returning `encodeWordList [d_0, ..., d_{r-1}]`
with each `d_i` of exact length `b`. -/
def sliceBlocksW (bU rU vW : Word) : Word :=
  let fin := Nat.repeat (sliceBlocksStepW bU) rU.length (pairWord rU (pairWord vW []))
  PNP.OgiwaraWatanabePeqNPTheorem.revWordListW (sndWord (sndWord fin))

private theorem repeat_sliceBlocksW_aux (bU : Word) :
    ∀ (r : Nat) (remCnt rem revOut : Word),
      remCnt.length = r →
      decodeWordList (sndWord (sndWord (Nat.repeat (sliceBlocksStepW bU) r
        (pairWord remCnt (pairWord rem revOut))))) =
        ((List.range r).map fun i => padLsbW bU (rem.drop (i * bU.length))).reverse ++
          decodeWordList revOut := by
  intro r
  induction r with
  | zero =>
      intro remCnt rem revOut _
      simp [Nat.repeat]
  | succ r ih =>
      intro remCnt rem revOut hlen
      cases remCnt with
      | nil => simp at hlen
      | cons c cs =>
          have hrep : ∀ (f : Word → Word) (n : Nat) (x : Word),
              Nat.repeat f (n + 1) x = Nat.repeat f n (f x) := by
            intro f n; induction n with
            | zero => intro _; rfl
            | succ n ih' => intro x; exact congrArg f (ih' x)
          rw [hrep]
          have hst : sliceBlocksStepW bU (pairWord (c :: cs) (pairWord rem revOut)) =
              pairWord cs (pairWord (rem.drop bU.length) (pairWord (padLsbW bU rem) revOut)) := by
            simp [sliceBlocksStepW, dropUnaryW_eq]
          rw [hst, ih cs (rem.drop bU.length) (pairWord (padLsbW bU rem) revOut) (Nat.succ.inj hlen),
            decodeWordList_pairWord, List.range_succ_eq_map, List.map_cons, List.map_map,
            Nat.zero_mul, List.drop_zero, List.reverse_cons, List.append_assoc,
            List.singleton_append]
          congr 1
          congr 1
          refine List.map_congr_left fun i _ => ?_
          simp only [Function.comp_def, List.drop_drop, Nat.succ_mul, Nat.add_comm]

/-- `decodeWordList (sliceBlocksW bU rU vW)` equals the `r`-element list of `b`-bit slices. -/
theorem decodeWordList_sliceBlocksW (bU rU vW : Word) :
    decodeWordList (sliceBlocksW bU rU vW) =
      (List.range rU.length).map fun i => padLsbW bU (vW.drop (i * bU.length)) := by
  unfold sliceBlocksW
  have haux := repeat_sliceBlocksW_aux bU rU.length rU vW [] rfl
  rw [PNP.OgiwaraWatanabePeqNPTheorem.revWordListW_eq, decodeWordList_encodeWordList,
    haux, decodeWordList_nil, List.append_nil, List.reverse_reverse]

/-- `sliceBlocksW` is computable in `CorePolyTimeFn`. -/
theorem core_sliceBlocksW {bFn rFn vFn : Word → Word}
    (hb : CorePolyTimeFn bFn) (hr : CorePolyTimeFn rFn) (hv : CorePolyTimeFn vFn) :
    CorePolyTimeFn (fun u => sliceBlocksW (bFn u) (rFn u) (vFn u)) := by
  rcases hb with ⟨wb⟩
  rcases hr with ⟨wr⟩
  rcases hv with ⟨wv⟩
  have hst := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hbU := core_comp ⟨wb⟩ hu
  have hrc := core_fst_of hst
  have hrm := core_fst_of (core_snd_of hst)
  have hro := core_snd_of (core_snd_of hst)
  have hstep : CorePolyTimeFn (fun p =>
      sliceBlocksStepW (bFn (sndWord (sndWord p))) (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrc) hst
      (core_pair (core_tailW_of hrc)
        (core_pair (core_dropUnaryW hbU hrm) (core_pair (core_padLsbW hbU hrm) hro)))).of_eq
      fun p => by
        cases h : fstWord (fstWord (sndWord p)) with
        | nil => simp [sliceBlocksStepW, h]
        | cons _ _ => simp [sliceBlocksStepW, h]
  let D := max (max wb.deg wr.deg) wv.deg + max wb.deg wr.deg
  let C := 2 * wr.coeff + 2 * wv.coeff + 2 * wr.coeff * wb.coeff + wr.coeff + 4
  have hloop := @core_loopN_bounded rFn (fun u => pairWord (rFn u) (pairWord (vFn u) []))
    (fun st u => sliceBlocksStepW (bFn u) st) ⟨wr⟩
    (core_pair ⟨wr⟩ (core_pair ⟨wv⟩ (core_const []))) hstep
    (fun u acc => ∃ rc rm ro : Word, acc = pairWord rc (pairWord rm ro) ∧
      rc.length ≤ (rFn u).length ∧
      rm.length ≤ (vFn u).length ∧
      ro.length ≤ ((rFn u).length - rc.length) * (2 * (bFn u).length + 1))
    C D
    (fun u => ⟨rFn u, vFn u, [], rfl, Nat.le_refl _, Nat.le_refl _, by simp⟩)
    (fun u acc ⟨rc, rm, ro, hacc_eq, hrc_le, hrm_le, hro_le⟩ => by
      subst hacc_eq
      have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      set D1 := max (max wb.deg wr.deg) wv.deg
      set D2 := max wb.deg wr.deg
      have hD : D = D1 + D2 := rfl
      have h1_D1 : 1 ≤ (u.length + 1) ^ D1 := Nat.pow_pos hn1
      have h1_D2 : 1 ≤ (u.length + 1) ^ D2 := Nat.pow_pos hn1
      have h1_D : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn1
      have hD1_le : (u.length + 1) ^ D1 ≤ (u.length + 1) ^ D :=
        Nat.pow_le_pow_right hn1 (by omega)
      have hb_le : (bFn u).length ≤ wb.coeff * (u.length + 1) ^ D2 :=
        le_trans (wb.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left _ _)))
      have hr_le : (rFn u).length ≤ wr.coeff * (u.length + 1) ^ D1 :=
        le_trans (wr.len_le u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hn1 (le_trans (le_max_right _ _) (le_max_left _ _))))
      have hv_le : (vFn u).length ≤ wv.coeff * (u.length + 1) ^ D1 :=
        le_trans (wv.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_right _ _)))
      have hro_bd : ro.length ≤ (2 * wr.coeff * wb.coeff + wr.coeff) * (u.length + 1) ^ D := by
        have h1 : (rFn u).length - rc.length ≤ wr.coeff * (u.length + 1) ^ D1 :=
          le_trans (Nat.sub_le _ _) hr_le
        have h2 : 2 * (bFn u).length + 1 ≤ (2 * wb.coeff + 1) * (u.length + 1) ^ D2 := by
          have := Nat.mul_le_mul_left 2 hb_le
          linarith
        calc ro.length ≤ ((rFn u).length - rc.length) * (2 * (bFn u).length + 1) := hro_le
          _ ≤ (wr.coeff * (u.length + 1) ^ D1) * ((2 * wb.coeff + 1) * (u.length + 1) ^ D2) :=
            Nat.mul_le_mul h1 h2
          _ = (2 * wr.coeff * wb.coeff + wr.coeff) * (u.length + 1) ^ D := by
            rw [hD, Nat.pow_add]; ring
      have hr_bd : rc.length ≤ wr.coeff * (u.length + 1) ^ D :=
        le_trans hrc_le (le_trans hr_le (Nat.mul_le_mul_left _ hD1_le))
      have hv_bd : rm.length ≤ wv.coeff * (u.length + 1) ^ D :=
        le_trans hrm_le (le_trans hv_le (Nat.mul_le_mul_left _ hD1_le))
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length]
        have hC : C * (u.length + 1) ^ D =
            2 * (wr.coeff * (u.length + 1) ^ D) + 2 * (wv.coeff * (u.length + 1) ^ D) +
            (2 * wr.coeff * wb.coeff + wr.coeff) * (u.length + 1) ^ D + 4 * (u.length + 1) ^ D := by
          dsimp only [C]; ring
        omega
      · cases rc with
        | nil => exact ⟨[], rm, ro, by simp [sliceBlocksStepW], hrc_le, hrm_le, hro_le⟩
        | cons _ cs =>
            refine ⟨cs, dropUnaryW (bFn u) rm, pairWord (padLsbW (bFn u) rm) ro,
              by simp [sliceBlocksStepW],
              by simp only [List.length_cons] at hrc_le; omega,
              le_trans (dropUnaryW_length_le _ _) hrm_le, ?_⟩
            rw [pairWord_length, padLsbW_length]
            have hsub : (rFn u).length - cs.length = ((rFn u).length - (cs.length + 1)) + 1 := by
              simp only [List.length_cons] at hrc_le; omega
            rw [hsub, Nat.add_mul, Nat.one_mul]
            simp only [List.length_cons] at hro_le
            omega)
  exact core_revWordListW (core_snd_of (core_snd_of hloop))

/-! ## Section 3: Cai–Hemachandra `k(n)`-Enumerability & Boundary Equivalences -/

/-- Cai–Hemachandra `k(n)`-enumerability: `f : CountFn` is `k`-enumerable (`IsKEnumerable f k`)
if there exists a `CorePolyTimeFn` word transducer `eW` whose decoded `Nat`-list
`decodeNatList (eW x)` contains at most `k x.length` candidates and always contains `f x`. -/
def IsKEnumerable (f : CountFn) (k : Nat → Nat) : Prop :=
  ∃ eW : Word → Word, CorePolyTimeFn eW ∧
    ∀ x : Word, (decodeNatList (eW x)).length ≤ k x.length ∧ f x ∈ decodeNatList (eW x)

/-- Monotonicity of `k(n)`-enumerability in the candidate-list bound `k`. -/
theorem isKEnumerable_mono {f : CountFn} {k₁ k₂ : Nat → Nat}
    (hle : ∀ n, k₁ n ≤ k₂ n) (h : IsKEnumerable f k₁) : IsKEnumerable f k₂ := by
  rcases h with ⟨eW, heW, hspec⟩
  exact ⟨eW, heW, fun x => ⟨le_trans (hspec x).1 (hle x.length), (hspec x).2⟩⟩

/-- **Boundary Equivalence (`k = 1`):** `f` is `1`-enumerable if and only if `f ∈ FP`. -/
theorem ch89_one_enumerable_iff_inFP (f : CountFn) :
    IsKEnumerable f (fun _ => 1) ↔ InFP f := by
  rw [inFP_iff_corePolyTimeFn]
  constructor
  · rintro ⟨eW, heW, hspec⟩
    refine ⟨fun x => fstWord (eW x), core_fst_of heW, fun x => ?_⟩
    obtain ⟨hlen, hmem⟩ := hspec x
    cases hd : decodeWordList (eW x) with
    | nil =>
        simp [decodeNatList, hd] at hmem
    | cons w rest =>
        have hnil : rest = [] := by
          simp only [decodeNatList, hd, List.map_cons, List.length_cons, List.length_map] at hlen
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        simp only [decodeNatList, hd, List.map_cons, List.map_nil, List.mem_singleton] at hmem
        have hpair : isPairWord (eW x) = true := by
          cases hp : isPairWord (eW x) with
          | true => rfl
          | false =>
              have hnil' : decodeWordList (eW x) = [] := by
                rw [decodeWordList]; simp [hp]
              rw [hnil'] at hd; cases hd
        have hfst : fstWord (eW x) = w := by
          have hdec : decodeWordList (eW x) = fstWord (eW x) :: decodeWordList (sndWord (eW x)) := by
            rw [decodeWordList]; simp [hpair]
          rw [hdec] at hd
          exact (List.cons.inj hd).1
        dsimp only
        rw [hfst, ← hmem]
  · rintro ⟨fW, hfW, hspec⟩
    refine ⟨fun x => pairWord (fW x) [], core_pair hfW (core_const []), fun x => ?_⟩
    simp [decodeNatList, decodeWordList_pairWord, decodeWordList_nil, hspec x]

/-- Pullback of `k`-enumerability along any `CorePolyTimeFn` reduction `g` with length bound `p`. -/
theorem isKEnumerable_pullback {f : CountFn} {g : Word → Word} {k k' : Nat → Nat}
    (hf : IsKEnumerable f k) (hg : CorePolyTimeFn g)
    (hk : ∀ x : Word, k (g x).length ≤ k' x.length) :
    IsKEnumerable (fun x => f (g x)) k' := by
  rcases hf with ⟨eW, heW, hspec⟩
  refine ⟨fun x => eW (g x), core_comp heW hg, fun x => ?_⟩
  exact ⟨le_trans (hspec (g x)).1 (hk x), (hspec (g x)).2⟩

/-- Every `InP` language's `0/1` indicator is `1`-enumerable. -/
theorem inP_indicator_one_enumerable {L : Lang} (hL : InP L) :
    IsKEnumerable (fun x => if L x then 1 else 0) (fun _ => 1) :=
  (ch89_one_enumerable_iff_inFP _).mpr (inP_indicator_inFP hL)

/-! ## Section 4: Exact `#SAT` & General `#P` Prefix-Tree Self-Reducibility -/

/-- Exact number of satisfying Boolean assignments of a propositional formula `f : Formula n`. -/
def countSat {n : Nat} (f : Formula n) : Nat :=
  (Finset.univ.filter (fun α : Assignment n => f.eval α = true)).card

/-- `countSat f ≤ 2 ^ n` for every `n`-variable formula `f`. -/
theorem countSat_le_two_pow {n : Nat} (f : Formula n) : countSat f ≤ 2 ^ n := by
  calc
    countSat f ≤ (Finset.univ : Finset (Assignment n)).card := Finset.card_filter_le _ _
    _ = 2 ^ n := by simp

/-- Base case (`n = 0`): `countSat f` is `1` if `f.eval ![] = true`, else `0`. -/
theorem countSat_zero (f : Formula 0) :
    countSat f = if f.eval (fun i => Fin.elim0 i) then 1 else 0 := by
  unfold countSat
  have huniv : (Finset.univ : Finset (Assignment 0)) = {fun i => Fin.elim0 i} := by
    ext α; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i; exact Fin.elim0 i
  rw [huniv]
  cases hf : f.eval (fun i => Fin.elim0 i) <;> simp [Finset.filter_singleton, hf]

/-- Exact downward self-reducibility of `#SAT` on `Formula (n + 1)`:
`countSat f = countSat (f.restrict false) + countSat (f.restrict true)`. -/
theorem countSat_restrict_add {n : Nat} (f : Formula (n + 1)) :
    countSat f = countSat (f.restrict false) + countSat (f.restrict true) := by
  unfold countSat
  let e : Assignment (n + 1) ≃ Bool × Assignment n :=
    { toFun := fun α => (α 0, fun i => α i.succ)
      invFun := fun p => FiniteSearch.extend p.1 p.2
      left_inv := fun α => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      right_inv := fun ⟨b, β⟩ => by
        ext
        · rfl
        · rfl }
  have hbij : (Finset.univ.filter (fun α : Assignment (n + 1) => f.eval α = true)).card =
      (Finset.univ.filter (fun p : Bool × Assignment n => (f.restrict p.1).eval p.2 = true)).card := by
    refine Finset.card_bij (fun α _ => e α) ?_ ?_ ?_
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
      change (f.restrict (α 0)).eval (fun i : Fin n => α i.succ) = true
      rw [Formula.eval_restrict]
      have heq : FiniteSearch.extend (α 0) (fun i : Fin n => α i.succ) = α := e.left_inv α
      rw [heq]; exact hα
    · intro _ _ _ _ h; exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      change f.eval (FiniteSearch.extend p.1 p.2) = true
      rw [← Formula.eval_restrict]; exact hp
  rw [hbij]
  let embF : Assignment n ↪ Bool × Assignment n :=
    ⟨fun β => (false, β), fun _ _ h => (Prod.mk.inj h).2⟩
  let embT : Assignment n ↪ Bool × Assignment n :=
    ⟨fun β => (true, β), fun _ _ h => (Prod.mk.inj h).2⟩
  have hsplit : Finset.univ.filter (fun p : Bool × Assignment n => (f.restrict p.1).eval p.2 = true) =
      (Finset.univ.filter (fun β : Assignment n => (f.restrict false).eval β = true)).map embF ∪
      (Finset.univ.filter (fun β : Assignment n => (f.restrict true).eval β = true)).map embT := by
    ext ⟨b, β⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
    cases b with
    | false =>
        constructor
        · intro h; exact Or.inl ⟨β, h, rfl⟩
        · rintro (⟨β', h, heq⟩ | ⟨_, _, heq⟩)
          · have hβ : β' = β := (Prod.mk.inj heq).2; subst hβ; exact h
          · cases heq
    | true =>
        constructor
        · intro h; exact Or.inr ⟨β, h, rfl⟩
        · rintro (⟨_, _, heq⟩ | ⟨β', h, heq⟩)
          · cases heq
          · have hβ : β' = β := (Prod.mk.inj heq).2; subst hβ; exact h
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [Finset.mem_map, embF, embT] at hp₁ hp₂
  rcases hp₁ with ⟨_, _, rfl⟩
  rcases hp₂ with ⟨_, _, heq⟩
  cases heq

/-- `FiniteSearch.sat f = true ↔ 0 < countSat f`. -/
theorem sat_eq_true_iff_countSat_pos {n : Nat} (f : Formula n) :
    FiniteSearch.sat f = true ↔ 0 < countSat f := by
  rw [FiniteSearch.sat_iff_satisfiable]
  unfold FiniteSearch.Satisfiable countSat
  rw [Finset.card_pos]
  constructor
  · rintro ⟨α, hα⟩; exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
  · rintro ⟨α, hα⟩; exact ⟨α, (Finset.mem_filter.mp hα).2⟩

/-- Word-level `#SAT` counting function on binary-encoded formulas: returns `countSat f` when
`decodeFormula xs = some ⟨n, f⟩`, and `0` on malformed words. -/
def sharpSAT (xs : Word) : Nat :=
  match decodeFormula xs with
  | some ⟨_, f⟩ => countSat f
  | none => 0

/-- Exact evaluation of `sharpSAT` on any encoded formula `encodeFormula f`. -/
@[simp]
theorem sharpSAT_encodeFormula {n : Nat} (f : Formula n) :
    sharpSAT (encodeFormula f) = countSat f := by
  simp [sharpSAT, decodeFormula_encodeFormula]

/-- Exact downward self-reducibility of `sharpSAT` on encoded formulas. -/
theorem sharpSAT_restrict_add {n : Nat} (f : Formula (n + 1)) :
    sharpSAT (encodeFormula f) =
      sharpSAT (encodeFormula (f.restrict false)) + sharpSAT (encodeFormula (f.restrict true)) := by
  simp [countSat_restrict_add]

/-- Exact satisfiability link: `SATCertificate.satWord xs = decide (0 < sharpSAT xs)`. -/
theorem satWord_eq_decide_sharpSAT_pos (xs : Word) :
    SATCertificate.satWord xs = decide (0 < sharpSAT xs) := by
  unfold SATCertificate.satWord sharpSAT
  cases h : decodeFormula xs with
  | none => rfl
  | some p =>
      rcases p with ⟨n, f⟩
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact sat_eq_true_iff_countSat_pos f

/-- `sharpSAT` belongs to `InSharpP`. -/
theorem sharpSAT_inSharpP : InSharpP sharpSAT := by
  let q : PolyExpr := .var
  let V : Lang := fun z =>
    let xs := fstWord z
    let w := sndWord z
    let nU := leadingTrues xs
    (evalFormulaWord xs (takeUnaryW nU w) == [true]) && allFalse (dropUnaryW nU w)
  have hV : InP V := by
    rw [inP_iff_corePolyTimeFn]
    have hxs := core_fst
    have hw := core_snd
    have hnU := core_leadingTrues hxs
    have hev := core_eq (core_evalFormulaWord hxs (core_takeUnaryW hnU hw)) (core_const [true])
    have haf := core_allFalse (core_dropUnaryW hnU hw)
    exact (core_andBool hev haf).of_eq fun _ => rfl
  refine ⟨q, V, hV, fun xs => ?_⟩
  unfold sharpSAT
  cases hdec : decodeFormula xs with
  | none =>
      symm
      change (Finset.univ.filter (fun i : Fin (2 ^ xs.length) =>
        V (pairWord xs (wordOfFin xs.length i)) = true)).card = 0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ htrue
      simp only [V, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, beq_iff_eq] at htrue
      have hev := PNP.YapThirdLevelCollapseCore.evalFormulaWord_eq xs
        (takeUnaryW (leadingTrues xs) (wordOfFin xs.length i))
      rw [SATCertificate.evalFormulaNat_eq, hdec] at hev
      rw [htrue.1] at hev
      cases hev
  | some p =>
      rcases p with ⟨n, f⟩
      have hxs : xs = encodeFormula f := SATCertificate.decodeFormula_sound hdec
      subst hxs
      have hlt_len : n < (encodeFormula f).length := by
        simp only [encodeFormula, List.length_append, SATCertificate.unary_length]
        omega
      have hlead : leadingTrues (encodeFormula f) = unaryWord n := by
        have aux : ∀ k rest, leadingTrues (List.replicate k true ++ false :: rest) = List.replicate k true := by
          intro k; induction k with
          | zero => intro rest; rfl
          | succ k ih =>
              intro rest
              simp only [List.replicate_succ, List.cons_append, leadingTrues]
              exact congrArg (List.cons true) (ih rest)
        simpa [encodeFormula, SATCertificate.unary, unaryWord, List.append_assoc] using
          aux n (encodeBody f)
      set M := (encodeFormula f).length
      have hn_le : n ≤ M := Nat.le_of_lt hlt_len
      change countSat f = (Finset.univ.filter (fun i : Fin (2 ^ M) =>
        V (pairWord (encodeFormula f) (wordOfFin M i)) = true)).card
      unfold countSat
      let encA : Assignment n → Fin (2 ^ M) := fun α =>
        ⟨wordToNat (List.ofFn α),
         lt_of_lt_of_le (by simpa [List.length_ofFn] using wordToNat_lt_two_pow (List.ofFn α))
           (Nat.pow_le_pow_right (by decide) hn_le)⟩
      refine Finset.card_bij (fun α _ => encA α) ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
        have hsplit : wordOfFin M (encA α) = List.ofFn α ++ List.replicate (M - n) false := by
          have hsub : n + (M - n) = M := Nat.add_sub_of_le hn_le
          have hlt_a : wordToNat (List.ofFn α) < 2 ^ n := by
            simpa [List.length_ofFn] using wordToNat_lt_two_pow (List.ofFn α)
          have h1 := natToWordLsb_add_of_lt n (M - n) (wordToNat (List.ofFn α)) hlt_a
          rw [hsub] at h1
          have h2 : natToWordLsb n (wordToNat (List.ofFn α)) = List.ofFn α := by
            simpa [List.length_ofFn] using natToWordLsb_wordToNat (List.ofFn α)
          rw [h2] at h1
          exact h1
        simp only [V, fstWord_pairWord, sndWord_pairWord, hlead, takeUnaryW_eq, dropUnaryW_eq,
          unaryWord_length, hsplit, List.take_left' (List.length_ofFn : (List.ofFn α).length = n),
          List.drop_left' (List.length_ofFn : (List.ofFn α).length = n), Bool.and_eq_true,
          beq_iff_eq]
        refine ⟨?_, (allFalse_eq_true_iff _).mpr (by simp)⟩
        rw [evalFormulaWord_encodeFormula f (List.ofFn α) α (fun i => by simp), hα]
      · intro α₁ _ α₂ _ heq
        have hv : wordToNat (List.ofFn α₁) = wordToNat (List.ofFn α₂) := congrArg Fin.val heq
        have hlist : List.ofFn α₁ = List.ofFn α₂ :=
          (wordToNat_eq_iff_of_length_eq (by simp)).mp hv
        funext i
        have := congrArg (fun l : List Bool => l[i.val]?) hlist
        simpa using this
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, V, fstWord_pairWord,
          sndWord_pairWord, hlead, takeUnaryW_eq, dropUnaryW_eq, unaryWord_length,
          Bool.and_eq_true, beq_iff_eq] at hj
        rcases hj with ⟨hev, haf⟩
        have hdrop := (allFalse_eq_true_iff _).mp haf
        have hlen_t : ((wordOfFin M j).take n).length = n := by
          rw [List.length_take, wordOfFin_length, Nat.min_eq_left hn_le]
        let α : Assignment n := fun i => ((wordOfFin M j).take n).getD i.val false
        have hofFn : List.ofFn α = (wordOfFin M j).take n := by
          refine List.ext_getElem (by simp [hlen_t]) fun k hk1 hk2 => ?_
          rw [List.getElem_ofFn]
          simp only [α, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
        refine ⟨α, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hev' := evalFormulaWord_encodeFormula f ((wordOfFin M j).take n) α (fun _ => rfl)
          rw [hev'] at hev
          exact (List.cons.inj hev).1
        · apply Fin.ext
          dsimp only [encA]
          rw [hofFn]
          have happ : wordOfFin M j = (wordOfFin M j).take n ++ (wordOfFin M j).drop n :=
            (List.take_append_drop n _).symm
          have hval := wordToNat_wordOfFin M j
          rw [happ, hdrop, wordToNat_append_replicate_false] at hval
          exact hval

/-- Prefix-subtree witness count for a verifier `V : Lang`, input `x : Word`, fixed witness length
`m : Nat`, and prefix `u : Word` (`u.length ≤ m`): counts `m`-bit witnesses `w` starting with `u`
such that `V (pairWord x w) = true`. -/
def prefixCount (V : Lang) (x u : Word) (m : Nat) : Nat :=
  (Finset.univ.filter (fun i : Fin (2 ^ (m - u.length)) =>
    V (pairWord x (u ++ wordOfFin (m - u.length) i)) = true)).card

/-- At the root prefix `u = []`, `prefixCount V x [] m = countWitnesses V x m`. -/
@[simp]
theorem prefixCount_nil (V : Lang) (x : Word) (m : Nat) :
    prefixCount V x [] m = countWitnesses V x m := by
  simp [prefixCount, countWitnesses]

/-- Upper bound `prefixCount V x u m ≤ 2 ^ (m - u.length)`. -/
theorem prefixCount_le (V : Lang) (x u : Word) (m : Nat) :
    prefixCount V x u m ≤ 2 ^ (m - u.length) := by
  calc
    prefixCount V x u m ≤ (Finset.univ : Finset (Fin (2 ^ (m - u.length)))).card :=
      Finset.card_filter_le _ _
    _ = 2 ^ (m - u.length) := by simp

/-- At a full-length leaf `u.length = m`, `prefixCount V x u m` equals `1` if `V(x, u) = true`
and `0` otherwise. -/
theorem prefixCount_leaf (V : Lang) (x u : Word) (m : Nat) (hu : u.length = m) :
    prefixCount V x u m = if V (pairWord x u) then 1 else 0 := by
  unfold prefixCount
  have hsub : m - u.length = 0 := by omega
  have hcard : (Finset.univ.filter (fun i : Fin (2 ^ (m - u.length)) =>
      V (pairWord x (u ++ wordOfFin (m - u.length) i)) = true)).card =
    (Finset.univ.filter (fun _ : Fin 1 => V (pairWord x u) = true)).card := by
    refine Finset.card_bij (fun _ _ => ⟨0, by decide⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hnil : wordOfFin (m - u.length) i = [] := List.eq_nil_of_length_eq_zero (by simp [hsub])
      simpa [hnil] using hi
    · intro i₁ _ i₂ _ _
      apply Fin.ext
      have h1 : i₁.val < 2 ^ 0 := hsub ▸ i₁.isLt
      have h2 : i₂.val < 2 ^ 0 := hsub ▸ i₂.isLt
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨0, Nat.pow_pos (by decide)⟩, ?_, Fin.ext (by omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hnil : wordOfFin (m - u.length) ⟨0, Nat.pow_pos (by decide)⟩ = [] :=
        List.eq_nil_of_length_eq_zero (by rw [wordOfFin_length]; exact hsub)
      rw [hnil, List.append_nil]; exact hj
  rw [hcard]
  cases hV : V (pairWord x u) with
  | true =>
      rw [Finset.filter_true_of_mem (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]
      rfl
  | false => simp

/-- Exact downward self-reducibility of `prefixCount` for every prefix `u` with `u.length < m`:
`prefixCount V x u m = prefixCount V x (u ++ [false]) m + prefixCount V x (u ++ [true]) m`. -/
theorem prefixCount_branch (V : Lang) (x u : Word) (m : Nat) (hu : u.length < m) :
    prefixCount V x u m =
      prefixCount V x (u ++ [false]) m + prefixCount V x (u ++ [true]) m := by
  unfold prefixCount
  set d := m - (u.length + 1)
  have h1 : m - u.length = d + 1 := by omega
  have h2 : m - (u ++ [false]).length = d := by simp [d]
  have h3 : m - (u ++ [true]).length = d := by simp [d]
  let e : Fin (2 ^ (m - u.length)) ≃ Bool × Fin (2 ^ d) :=
    { toFun := fun i =>
        (decide (i.val % 2 = 1), ⟨i.val / 2, by
          have hi : i.val < 2 ^ (d + 1) := h1 ▸ i.isLt
          rw [Nat.pow_succ] at hi; omega⟩)
      invFun := fun p =>
        ⟨(if p.1 then 1 else 0) + 2 * p.2.val, by
          rw [h1, Nat.pow_succ]; have hp := p.2.isLt; cases p.1 <;> simp <;> omega⟩
      left_inv := fun i => by
        apply Fin.ext; by_cases hm : i.val % 2 = 1 <;> simp [hm] <;> omega
      right_inv := fun ⟨b, j⟩ => by
        cases b with
        | false => ext <;> simp
        | true => ext <;> simp; omega }
  have hword_e : ∀ i : Fin (2 ^ (m - u.length)),
      wordOfFin (m - u.length) i = (e i).1 :: wordOfFin d (e i).2 := by
    intro i
    change natToWordLsb (m - u.length) i.val = decide (i.val % 2 = 1) :: natToWordLsb d (i.val / 2)
    have h := congrArg (fun k => natToWordLsb k i.val) h1
    exact h
  have hbij : (Finset.univ.filter (fun i : Fin (2 ^ (m - u.length)) =>
      V (pairWord x (u ++ wordOfFin (m - u.length) i)) = true)).card =
    (Finset.univ.filter (fun p : Bool × Fin (2 ^ d) =>
      V (pairWord x (u ++ (p.1 :: wordOfFin d p.2))) = true)).card := by
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hword_e i]; exact hi
    · intro _ _ _ _ h; exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [hword_e (e.symm p), e.apply_symm_apply]
      exact hp
  rw [hbij]
  let embF : Fin (2 ^ (m - (u ++ [false]).length)) ↪ Bool × Fin (2 ^ d) :=
    ⟨fun j => (false, ⟨j.val, h2 ▸ j.isLt⟩),
     fun _ _ h => Fin.ext (by have := congrArg (fun p : Bool × Fin (2 ^ d) => p.2.val) h; exact this)⟩
  let embT : Fin (2 ^ (m - (u ++ [true]).length)) ↪ Bool × Fin (2 ^ d) :=
    ⟨fun j => (true, ⟨j.val, h3 ▸ j.isLt⟩),
     fun _ _ h => Fin.ext (by have := congrArg (fun p : Bool × Fin (2 ^ d) => p.2.val) h; exact this)⟩
  have hsplit : Finset.univ.filter (fun p : Bool × Fin (2 ^ d) =>
      V (pairWord x (u ++ (p.1 :: wordOfFin d p.2))) = true) =
    (Finset.univ.filter (fun j : Fin (2 ^ (m - (u ++ [false]).length)) =>
      V (pairWord x ((u ++ [false]) ++ wordOfFin (m - (u ++ [false]).length) j)) = true)).map embF ∪
    (Finset.univ.filter (fun j : Fin (2 ^ (m - (u ++ [true]).length)) =>
      V (pairWord x ((u ++ [true]) ++ wordOfFin (m - (u ++ [true]).length) j)) = true)).map embT := by
    ext ⟨b, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
    cases b with
    | false =>
        constructor
        · intro hv
          left
          refine ⟨⟨j.val, h2.symm ▸ j.isLt⟩, ?_, rfl⟩
          have hw : wordOfFin (m - (u ++ [false]).length) ⟨j.val, h2.symm ▸ j.isLt⟩ =
              wordOfFin d j := by
            change natToWordLsb (m - (u ++ [false]).length) j.val = natToWordLsb d j.val
            rw [h2]
          simpa [List.append_assoc, hw] using hv
        · rintro (⟨j', hv, heq⟩ | ⟨_, _, heq⟩)
          · have hj' : j'.val = j.val := congrArg Fin.val (Prod.mk.inj heq).2
            have hw : wordOfFin (m - (u ++ [false]).length) j' = wordOfFin d j := by
              change natToWordLsb (m - (u ++ [false]).length) j'.val = natToWordLsb d j.val
              rw [hj', h2]
            simpa [List.append_assoc, hw] using hv
          · cases heq
    | true =>
        constructor
        · intro hv
          right
          refine ⟨⟨j.val, h3.symm ▸ j.isLt⟩, ?_, rfl⟩
          have hw : wordOfFin (m - (u ++ [true]).length) ⟨j.val, h3.symm ▸ j.isLt⟩ =
              wordOfFin d j := by
            change natToWordLsb (m - (u ++ [true]).length) j.val = natToWordLsb d j.val
            rw [h3]
          simpa [List.append_assoc, hw] using hv
        · rintro (⟨_, _, heq⟩ | ⟨j', hv, heq⟩)
          · cases heq
          · have hj' : j'.val = j.val := congrArg Fin.val (Prod.mk.inj heq).2
            have hw : wordOfFin (m - (u ++ [true]).length) j' = wordOfFin d j := by
              change natToWordLsb (m - (u ++ [true]).length) j'.val = natToWordLsb d j.val
              rw [hj', h3]
            simpa [List.append_assoc, hw] using hv
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [Finset.mem_map, embF, embT] at hp₁ hp₂
  rcases hp₁ with ⟨_, _, rfl⟩
  rcases hp₂ with ⟨_, _, heq⟩
  cases heq

/-! ## Section 5: Exact Base-`B` Radix Packing, Unique Decoding, and `#P` Compression -/

/-- Exact base-`B` positional radix packing of a list of natural numbers:
`radixPack B [v_0, v_1, ..., v_{r-1}] = ∑_{i=0}^{r-1} B ^ i * v_i`. -/
def radixPack (B : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => v + B * radixPack B vs

/-- Closed-form finite-sum expression for `radixPack B vs`. -/
theorem radixPack_eq_sum (B : Nat) (vs : List Nat) :
    radixPack B vs = ∑ i : Fin vs.length, B ^ i.val * vs[i.val] := by
  induction vs with
  | nil => simp [radixPack]
  | cons v vs ih =>
      rw [radixPack, ih]
      let l := v :: vs
      change v + B * ∑ i : Fin vs.length, B ^ i.val * vs[i.val] =
        ∑ i : Fin (vs.length + 1), B ^ i.val * l[i.val]
      rw [Fin.sum_univ_succ]
      simp only [l, Fin.val_zero, Nat.pow_zero, Nat.one_mul, List.getElem_cons_zero,
        Fin.val_succ, List.getElem_cons_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.pow_succ]; ring

/-- Upper bound `radixPack B vs < B ^ vs.length` whenever every digit satisfies `v < B`. -/
theorem radixPack_lt_pow {B : Nat} {vs : List Nat} (hdig : ∀ v ∈ vs, v < B) :
    radixPack B vs < B ^ vs.length := by
  induction vs with
  | nil => simp [radixPack]
  | cons v vs ih =>
      have hv : v < B := hdig v List.mem_cons_self
      have htail : radixPack B vs < B ^ vs.length :=
        ih fun u hu => hdig u (List.mem_cons_of_mem v hu)
      simp only [radixPack, List.length_cons, Nat.pow_succ]
      have hmul : B * radixPack B vs + B ≤ B * B ^ vs.length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left B htail
      rw [Nat.mul_comm (B ^ vs.length) B]
      omega

/-- Exact base-`B` digit extraction of `r` digits from a packed integer `V`. -/
def radixUnpack (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | r + 1, V => (V % B) :: radixUnpack B r (V / B)

/-- Length of `radixUnpack B r V` is always `r`. -/
@[simp]
theorem radixUnpack_length (B r V : Nat) : (radixUnpack B r V).length = r := by
  induction r generalizing V with
  | zero => rfl
  | succ r ih => simp [radixUnpack, ih]

/-- **Unique Base-`B` Decoding (`ch89_radix_unique_decode`):**
If every digit in `vs` satisfies `v < B` (with `0 < B`), then `radixUnpack B vs.length (radixPack B vs)`
recovers `vs` uniquely and injectively. -/
theorem ch89_radix_unique_decode {B : Nat} {vs : List Nat}
    (hB : 0 < B) (hdig : ∀ v ∈ vs, v < B) :
    radixUnpack B vs.length (radixPack B vs) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      have hv : v < B := hdig v List.mem_cons_self
      have htail : ∀ u ∈ vs, u < B := fun u hu => hdig u (List.mem_cons_of_mem v hu)
      simp only [List.length_cons, radixPack, radixUnpack]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv,
        Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hv, Nat.zero_add, ih htail]

/-- Injectivity of `radixPack B` on equal-length bounded digit lists. -/
theorem radixPack_inj {B : Nat} {vs₁ vs₂ : List Nat} (hB : 0 < B)
    (hlen : vs₁.length = vs₂.length)
    (h₁ : ∀ v ∈ vs₁, v < B) (h₂ : ∀ v ∈ vs₂, v < B)
    (heq : radixPack B vs₁ = radixPack B vs₂) : vs₁ = vs₂ := by
  have h1 := ch89_radix_unique_decode hB h₁
  have h2 := ch89_radix_unique_decode hB h₂
  rw [← h1, ← h2, hlen, heq]

/-- Bit-aligned radix decoding (`B = 2 ^ b`): slicing `b`-bit blocks from any LSB-first word `vW`
with `wordToNat vW = V` matches `radixUnpack (2 ^ b) r V` verbatim. -/
theorem ch89_radix_pow2_slice_eq (bU rU vW : Word) :
    (decodeWordList (sliceBlocksW bU rU vW)).map wordToNat =
      radixUnpack (2 ^ bU.length) rU.length (wordToNat vW) := by
  rw [decodeWordList_sliceBlocksW, List.map_map]
  have hdrop_div : ∀ (k : Nat) (w : Word), wordToNat (w.drop k) = wordToNat w / 2 ^ k := by
    intro k; induction k with
    | zero => intro w; simp
    | succ k ih =>
        intro w
        cases w with
        | nil => simp [wordToNat]
        | cons bit bs =>
            simp only [List.drop_succ_cons, ih bs, wordToNat, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2,
              ← Nat.div_div_eq_div_mul]
            cases bit with
            | false => simp
            | true =>
                simp only [↓reduceIte]
                have hdiv2 : (1 + 2 * wordToNat bs) / 2 = wordToNat bs := by omega
                rw [hdiv2]
  have htake_mod : ∀ (k : Nat) (w : Word), wordToNat (w.take k) = wordToNat w % 2 ^ k := by
    intro k; induction k with
    | zero => intro w; simp [wordToNat, Nat.mod_one]
    | succ k ih =>
        intro w
        cases w with
        | nil => simp [wordToNat]
        | cons bit bs =>
            simp only [List.take_succ_cons, wordToNat, ih bs, Nat.pow_succ]
            have hmod : ∀ (b : Nat), b < 2 →
                (b + 2 * wordToNat bs) % (2 ^ k * 2) = b + 2 * (wordToNat bs % 2 ^ k) := by
              intro b hb
              have hdiv := Nat.div_add_mod (wordToNat bs) (2 ^ k)
              have hlt : b + 2 * (wordToNat bs % 2 ^ k) < 2 ^ k * 2 := by
                have := Nat.mod_lt (wordToNat bs) (Nat.pow_pos (by decide : 0 < 2) (n := k))
                omega
              have heq : b + 2 * wordToNat bs =
                  (b + 2 * (wordToNat bs % 2 ^ k)) + (2 ^ k * 2) * (wordToNat bs / 2 ^ k) := by
                linarith
              rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
            cases bit with
            | false => simpa using (hmod 0 (by decide)).symm
            | true => simpa using (hmod 1 (by decide)).symm
  have hpad : ∀ (w : Word), wordToNat (padLsbW bU w) = wordToNat w % 2 ^ bU.length := by
    intro w
    have happ : (w ++ List.replicate bU.length false).take bU.length =
        w.take bU.length ++ List.replicate (bU.length - w.length) false := by
      rw [List.take_append, List.take_replicate, Nat.min_eq_left (Nat.sub_le _ _)]
    simp only [padLsbW, takeUnaryW_eq, happ, wordToNat_append_replicate_false, htake_mod]
  suffices aux : ∀ (r : Nat) (w : Word),
      ((List.range r).map fun i => wordToNat (padLsbW bU (w.drop (i * bU.length)))) =
        radixUnpack (2 ^ bU.length) r (wordToNat w) by
    simpa [Function.comp_def] using aux rU.length vW
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
      intro w
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.zero_mul, List.drop_zero,
        hpad w, radixUnpack]
      congr 1
      have hstep : ∀ i : Nat, (w.drop ((i + 1) * bU.length)) =
          (w.drop bU.length).drop (i * bU.length) := by
        intro i; rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
      have hmap : ((List.range r).map ((fun i => wordToNat (padLsbW bU (w.drop (i * bU.length)))) ∘
          Nat.succ)) =
          (List.range r).map (fun i => wordToNat (padLsbW bU ((w.drop bU.length).drop (i * bU.length)))) := by
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_def, hstep i]
      rw [hmap, ih (w.drop bU.length), hdrop_div bU.length w]

/-- `getElemUnaryW z iU` indexes directly into `decodeWordList z` for any word `z`. -/
theorem getElemUnaryW_decodeWordList (z iU : Word) :
    PNP.OgiwaraWatanabePeqNPTheorem.getElemUnaryW z iU = (decodeWordList z).getD iU.length [] := by
  have hrep : ∀ (n : Nat) (w : Word),
      decodeWordList (Nat.repeat PNP.OgiwaraWatanabePeqNPTheorem.tailWordListW n w) =
        (decodeWordList w).drop n := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ n ih =>
        intro w
        have hstep : ∀ (f : Word → Word) (k : Nat) (a : Word),
            Nat.repeat f (k + 1) a = Nat.repeat f k (f a) := by
          intro f k; induction k with
          | zero => intro _; rfl
          | succ k ih' => intro a; exact congrArg f (ih' a)
        rw [hstep, ih]
        have htail : decodeWordList (PNP.OgiwaraWatanabePeqNPTheorem.tailWordListW w) =
            (decodeWordList w).tail := by
          unfold PNP.OgiwaraWatanabePeqNPTheorem.tailWordListW
          by_cases hp : isPairWord w = true
          · simp only [hp, ↓reduceIte]
            conv_rhs => rw [decodeWordList]
            simp [hp]
          · have hpf : isPairWord w = false := Bool.eq_false_iff.mpr hp
            simp only [hpf, Bool.false_eq_true, ↓reduceIte, decodeWordList_nil]
            conv_rhs => rw [decodeWordList]
            simp [hpf]
        rw [htail, ← List.drop_one, List.drop_drop, Nat.add_comm]
  unfold PNP.OgiwaraWatanabePeqNPTheorem.getElemUnaryW
  set rem := Nat.repeat PNP.OgiwaraWatanabePeqNPTheorem.tailWordListW iU.length z
  have hdec : decodeWordList rem = (decodeWordList z).drop iU.length := hrep iU.length z
  by_cases hp : isPairWord rem = true
  · simp only [hp, ↓reduceIte]
    have hcons : decodeWordList rem = fstWord rem :: decodeWordList (sndWord rem) := by
      rw [decodeWordList]; simp [hp]
    rw [hcons] at hdec
    have hlt : iU.length < (decodeWordList z).length := by
      by_contra hge
      have hnil : (decodeWordList z).drop iU.length = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hnil] at hdec; cases hdec
    have hdrop := List.drop_eq_getElem_cons hlt
    rw [hdrop] at hdec
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact (List.cons.inj hdec).1
  · have hpf : isPairWord rem = false := Bool.eq_false_iff.mpr hp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte]
    have hnil : decodeWordList rem = [] := by rw [decodeWordList]; simp [hpf]
    rw [hnil] at hdec
    have hge : (decodeWordList z).length ≤ iU.length := List.drop_eq_nil_iff.mp hdec.symm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]

/-- Radix-packed `#P` tuple function for a verifier `V : Lang`:
on packet `pkt = pairWord x (pairWord mU (encodeWordList prefixes))`, packs the exact prefix counts
`prefixCount V x u m` (for each `u ∈ prefixes` with `u.length ≤ m`, and `0` if `u.length > m`)
in base `B = 2 ^ (m + 1)`. -/
def packedPrefixCount (V : Lang) (pkt : Word) : Nat :=
  let x := fstWord pkt
  let m := (fstWord (sndWord pkt)).length
  let us := decodeWordList (sndWord (sndWord pkt))
  radixPack (2 ^ (m + 1)) (us.map fun u => if u.length ≤ m then prefixCount V x u m else 0)

/-- Evaluation of `packedPrefixCount V` on well-formed prefix lists `us` (`∀ u ∈ us, u.length ≤ m`). -/
theorem packedPrefixCount_eq (V : Lang) (x : Word) (m : Nat) (us : List Word)
    (hlen : ∀ u ∈ us, u.length ≤ m) :
    packedPrefixCount V (pairWord x (pairWord (unaryWord m) (encodeWordList us))) =
      radixPack (2 ^ (m + 1)) (us.map fun u => prefixCount V x u m) := by
  simp only [packedPrefixCount, fstWord_pairWord, sndWord_pairWord, unaryWord_length,
    decodeWordList_encodeWordList]
  congr 1
  refine List.map_congr_left fun u hu => ?_
  simp [hlen u hu]

/-- Helper characterization of unary-prefix witness blocks `wIdx`:
`leadingTrues w = unaryWord i ∧ allFalse (w.drop i) = true` iff
`w = List.replicate i true ++ List.replicate (w.length - i) false`. -/
private theorem leadingTrues_allFalse_iff (w : Word) (i : Nat) :
    ((leadingTrues w).length = i ∧ allFalse (w.drop i) = true) ↔
      w = List.replicate i true ++ List.replicate (w.length - i) false := by
  have hlead_rep : ∀ (a b : Nat),
      leadingTrues (List.replicate a true ++ List.replicate b false) = List.replicate a true := by
    intro a; induction a with
    | zero =>
        intro b; cases b with
        | zero => rfl
        | succ b => simp [List.replicate_succ, leadingTrues]
    | succ a ih =>
        intro b
        simp only [List.replicate_succ, List.cons_append, leadingTrues]
        exact congrArg (List.cons true) (ih b)
  have hlead_prefix : ∀ (u : Word), u.take (leadingTrues u).length = List.replicate (leadingTrues u).length true := by
    intro u; induction u with
    | nil => rfl
    | cons b bs ih =>
        cases b with
        | false => simp [leadingTrues]
        | true => simp [leadingTrues, List.replicate_succ, ih]
  constructor
  · rintro ⟨hlen, haf⟩
    have htk := hlead_prefix w
    rw [hlen] at htk
    have hdr := (allFalse_eq_true_iff _).mp haf
    rw [List.length_drop] at hdr
    have happ := (List.take_append_drop i w).symm
    rw [htk, hdr] at happ
    exact happ
  · intro heq
    constructor
    · rw [heq, hlead_rep, List.length_replicate]
    · rw [heq, List.drop_left' (List.length_replicate)]
      exact (allFalse_eq_true_iff _).mpr (by simp)

/-- **Exact Radix-Packing `#P` Compression Lemma (`ch89_sharpP_radix_tuple_pack`):**
For ANY `V ∈ InP`, `packedPrefixCount V` lies in `InSharpP`!
Each witness splits into `(wIdx, wScale, wWit)` selecting block `i < |us|` (uniquely via a unary
prefix in `wIdx`), `i * (m + 1)` free scaling bits contributing exact radix weight
`(2 ^ (m + 1)) ^ i`, and an `(m - |u_i|)`-bit witness extension accepted by `V(x, u_i ++ ext)`. -/
theorem ch89_sharpP_radix_tuple_pack {V : Lang} (hV : InP V) :
    InSharpP (packedPrefixCount V) := by
  let q : PolyExpr := .add .var (.add (.mul .var (.add .var (.const 1))) .var)
  let Vpack : Lang := fun z =>
    let pkt := fstWord z
    let w := sndWord z
    let x := fstWord pkt
    let mU := fstWord (sndWord pkt)
    let usW := sndWord (sndWord pkt)
    let nU := unaryWord pkt.length
    let wIdx := takeUnaryW nU w
    let rest1 := dropUnaryW nU w
    let iU := leadingTrues wIdx
    let wIdxTail := dropUnaryW iU wIdx
    let scaleLenU := unaryWord (iU.length * (mU.length + 1))
    let maxScaleU := unaryWord (pkt.length * (pkt.length + 1))
    let wScaleRest := dropUnaryW scaleLenU rest1
    let wScalePad := takeUnaryW (dropUnaryW scaleLenU maxScaleU) wScaleRest
    let wWitness := dropUnaryW maxScaleU rest1
    let u := PNP.OgiwaraWatanabePeqNPTheorem.getElemUnaryW usW iU
    let cntU := PNP.OgiwaraWatanabePeqNPTheorem.countWordListW usW
    let remLenU := dropUnaryW u mU
    let wWitUse := takeUnaryW remLenU wWitness
    let wWitPad := dropUnaryW remLenU wWitness
    allFalse wIdxTail &&
      !unaryLeW cntU iU &&
      unaryLeW u mU &&
      allFalse wScalePad &&
      allFalse wWitPad &&
      V (pairWord x (u ++ wWitUse))
  have hVpack : InP Vpack := by
    rw [inP_iff_corePolyTimeFn]
    have hpkt := core_fst
    have hw := core_snd
    have hx := core_fst_of hpkt
    have hmU := core_fst_of (core_snd_of hpkt)
    have husW := core_snd_of (core_snd_of hpkt)
    have hnU := core_toUnaryLen hpkt
    have hwIdx := core_takeUnaryW hnU hw
    have hrest1 := core_dropUnaryW hnU hw
    have hiU := core_leadingTrues hwIdx
    have hwIdxTail := core_dropUnaryW hiU hwIdx
    have hmU1 := core_consBit_of hmU true
    have hscaleLenU : CorePolyTimeFn (fun z =>
        unaryWord ((leadingTrues (takeUnaryW (unaryWord (fstWord z).length) (sndWord z))).length *
          ((fstWord (sndWord (fstWord z))).length + 1))) :=
      (core_unaryLenMul hiU hmU1).of_eq fun _ => rfl
    have hnU1 := core_consBit_of hnU true
    have hmaxScaleU : CorePolyTimeFn (fun z =>
        unaryWord ((fstWord z).length * ((fstWord z).length + 1))) :=
      (core_unaryLenMul hnU hnU1).of_eq fun _ => by simp [unaryWord]
    have hwScaleRest := core_dropUnaryW hscaleLenU hrest1
    have hwScalePad := core_takeUnaryW (core_dropUnaryW hscaleLenU hmaxScaleU) hwScaleRest
    have hwWitness := core_dropUnaryW hmaxScaleU hrest1
    have hu := core_getElemUnaryW husW hiU
    have hcntU := core_countWordListW husW
    have hremLenU := core_dropUnaryW hu hmU
    have hwWitUse := core_takeUnaryW hremLenU hwWitness
    have hwWitPad := core_dropUnaryW hremLenU hwWitness
    have hVcall : CorePolyTimeFn (fun z =>
        [V (pairWord (fstWord (fstWord z))
          (PNP.OgiwaraWatanabePeqNPTheorem.getElemUnaryW (sndWord (sndWord (fstWord z)))
              (leadingTrues (takeUnaryW (unaryWord (fstWord z).length) (sndWord z))) ++
            takeUnaryW (dropUnaryW
              (PNP.OgiwaraWatanabePeqNPTheorem.getElemUnaryW (sndWord (sndWord (fstWord z)))
                (leadingTrues (takeUnaryW (unaryWord (fstWord z).length) (sndWord z))))
              (fstWord (sndWord (fstWord z))))
              (dropUnaryW (unaryWord ((fstWord z).length * ((fstWord z).length + 1)))
                (dropUnaryW (unaryWord (fstWord z).length) (sndWord z)))))]) :=
      core_comp ((inP_iff_corePolyTimeFn V).mp hV) (core_pair hx (core_append hu hwWitUse))
    exact (core_andBool (core_andBool (core_andBool (core_andBool (core_andBool
      (core_allFalse hwIdxTail)
      (core_notBool (core_unaryLeW hcntU hiU)))
      (core_unaryLeW hu hmU))
      (core_allFalse hwScalePad))
      (core_allFalse hwWitPad))
      hVcall).of_eq fun _ => rfl
  refine ⟨q, Vpack, hVpack, fun pkt => ?_⟩
  set N := pkt.length
  set M := N * (N + 1)
  set Q := N + (M + N)
  set x := fstWord pkt
  set mU := fstWord (sndWord pkt)
  set m := mU.length
  set usW := sndWord (sndWord pkt)
  set us := decodeWordList usW
  have hm_le : m ≤ N := le_trans (fstWord_length_le _) (sndWord_length_le _)
  have hus_le : us.length ≤ N := le_trans (length_decodeWordList_le _)
    (le_trans (sndWord_length_le _) (sndWord_length_le _))
  change radixPack (2 ^ (m + 1)) (us.map fun u => if u.length ≤ m then prefixCount V x u m else 0) =
    (Finset.univ.filter (fun j : Fin (2 ^ Q) => Vpack (pairWord pkt (wordOfFin Q j)) = true)).card
  rw [radixPack_eq_sum]
  set S := Finset.univ.filter (fun j : Fin (2 ^ Q) => Vpack (pairWord pkt (wordOfFin Q j)) = true)
  -- Partition `S` by block index `idxOf j < us.length`.
  have hS_idx : ∀ j ∈ S, (leadingTrues ((wordOfFin Q j).take N)).length < us.length := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Vpack, fstWord_pairWord,
      sndWord_pairWord, Bool.and_eq_true, Bool.not_eq_true',
      takeUnaryW_eq, unaryWord_length, unaryLeW_eq,
      PNP.OgiwaraWatanabePeqNPTheorem.countWordListW_eq, decide_eq_false_iff_not] at hj
    have hlt : ¬ us.length ≤ (leadingTrues ((wordOfFin Q j).take N)).length := hj.1.1.1.1.2
    omega
  have hpart : S.card = ∑ i : Fin us.length,
      (S.filter (fun j => (leadingTrues ((wordOfFin Q j).take N)).length = i.val)).card := by
    have hbi : S = Finset.univ.biUnion (fun i : Fin us.length =>
        S.filter (fun j => (leadingTrues ((wordOfFin Q j).take N)).length = i.val)) := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hj
        exact ⟨⟨(leadingTrues ((wordOfFin Q j).take N)).length, hS_idx j hj⟩, hj, rfl⟩
      · rintro ⟨_, hj, _⟩; exact hj
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_filter] at hj₁ hj₂
    exact hne (Fin.ext (hj₁.2.symm.trans hj₂.2))
  rw [hpart]
  -- Now match each fiber `i : Fin us.length` with `(2 ^ (m + 1)) ^ i * (if |u_i| ≤ m then prefixCount else 0)`.
  let vals := us.map fun u => if u.length ≤ m then prefixCount V x u m else 0
  have hsum_eq : (∑ i : Fin vals.length, (2 ^ (m + 1)) ^ i.val * vals[i.val]) =
    ∑ i : Fin us.length,
      (2 ^ (m + 1)) ^ i.val * (if us[i.val].length ≤ m then prefixCount V x us[i.val] m else 0) := by
    refine Finset.sum_bij (fun i _ => ⟨i.val, by simpa [vals] using i.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun i _ => ⟨⟨i.val, by simp [vals]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => by simp [vals])
  change (∑ i : Fin vals.length, (2 ^ (m + 1)) ^ i.val * vals[i.val]) = _
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  set u := us[i.val]
  have hi_le : i.val ≤ N := le_trans (Nat.le_of_lt i.isLt) hus_le
  have hscale_le : i.val * (m + 1) ≤ M := by
    have h1 : i.val ≤ N := hi_le
    have h2 : m + 1 ≤ N + 1 := Nat.succ_le_succ hm_le
    exact Nat.mul_le_mul h1 h2
  by_cases hum : u.length ≤ m
  · simp only [hum, ↓reduceIte]
    have hrem_le : m - u.length ≤ N := by omega
    -- Bijection between `Fin (2 ^ (i.val * (m + 1))) × {v | V(x, u ++ v) = true}` and the fiber `i`.
    let T := (Finset.univ : Finset (Fin (2 ^ (i.val * (m + 1))))) ×ˢ
      (Finset.univ.filter (fun v : Fin (2 ^ (m - u.length)) =>
        V (pairWord x (u ++ wordOfFin (m - u.length) v)) = true))
    have hT_card : T.card = (2 ^ (m + 1)) ^ i.val * prefixCount V x u m := by
      simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_fin, prefixCount]
      rw [← Nat.pow_mul, Nat.mul_comm (m + 1) i.val]
    rw [← hT_card]
    let mkW : Fin (2 ^ (i.val * (m + 1))) × Fin (2 ^ (m - u.length)) → Word := fun p =>
      (List.replicate i.val true ++ List.replicate (N - i.val) false) ++
      ((wordOfFin (i.val * (m + 1)) p.1 ++ List.replicate (M - i.val * (m + 1)) false) ++
       (wordOfFin (m - u.length) p.2 ++ List.replicate (N - (m - u.length)) false))
    have hmkW_len : ∀ p, (mkW p).length = Q := by
      intro p
      simp only [mkW, List.length_append, List.length_replicate, wordOfFin_length]
      omega
    refine Finset.card_bij (fun p _ => finOfWord Q (mkW p) (hmkW_len p)) ?_ ?_ ?_
    · intro p hp
      simp only [T, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and]
      have hw : wordOfFin Q (finOfWord Q (mkW p) (hmkW_len p)) = mkW p :=
        wordOfFin_finOfWord Q (mkW p) (hmkW_len p)
      have hlen_idx : (List.replicate i.val true ++ List.replicate (N - i.val) false).length = N := by
        simp; omega
      have hlen_sc : (wordOfFin (i.val * (m + 1)) p.1 ++ List.replicate (M - i.val * (m + 1)) false).length = M := by
        simp; omega
      have htk_idx : (mkW p).take N = List.replicate i.val true ++ List.replicate (N - i.val) false := by
        simp only [mkW, List.take_left' hlen_idx]
      have hdrop_idx : (mkW p).drop N =
          (wordOfFin (i.val * (m + 1)) p.1 ++ List.replicate (M - i.val * (m + 1)) false) ++
          (wordOfFin (m - u.length) p.2 ++ List.replicate (N - (m - u.length)) false) := by
        simp only [mkW, List.drop_left' hlen_idx]
      have hlead_p : (leadingTrues ((mkW p).take N)).length = i.val ∧
          allFalse (((mkW p).take N).drop i.val) = true :=
        (leadingTrues_allFalse_iff ((mkW p).take N) i.val).mpr
          (by rw [htk_idx, hlen_idx])
      refine ⟨?_, by rw [hw]; exact hlead_p.1⟩
      have hu_get : us.getD i.val [] = u := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
      have hsc_pad : (((mkW p).drop N).drop (i.val * (m + 1))).take (M - i.val * (m + 1)) =
          List.replicate (M - i.val * (m + 1)) false := by
        rw [hdrop_idx, List.append_assoc,
          List.drop_left' (wordOfFin_length (i.val * (m + 1)) p.1),
          List.take_left' (List.length_replicate)]
      have hwit_eq : ((mkW p).drop N).drop M =
          wordOfFin (m - u.length) p.2 ++ List.replicate (N - (m - u.length)) false := by
        rw [hdrop_idx, List.drop_left' hlen_sc]
      have hsub_len : (mU.drop u.length).length = m - u.length := by simp [m]
      have hsub_sc : (unaryWord M |>.drop (i.val * (m + 1))).length = M - i.val * (m + 1) := by simp
      dsimp only [Vpack]
      rw [fstWord_pairWord, sndWord_pairWord, hw]
      simp only [takeUnaryW_eq, dropUnaryW_eq, unaryWord_length, unaryLeW_eq,
        PNP.OgiwaraWatanabePeqNPTheorem.countWordListW_eq, getElemUnaryW_decodeWordList,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      change (((((allFalse (((mkW p).take N).drop (leadingTrues ((mkW p).take N)).length) = true ∧
        ¬us.length ≤ (leadingTrues ((mkW p).take N)).length) ∧
        (us.getD (leadingTrues ((mkW p).take N)).length []).length ≤ m) ∧
        allFalse ((((mkW p).drop N).drop ((leadingTrues ((mkW p).take N)).length * (m + 1))).take
          ((unaryWord M).drop ((leadingTrues ((mkW p).take N)).length * (m + 1))).length) = true) ∧
        allFalse ((((mkW p).drop N).drop M).drop
          (mU.drop (us.getD (leadingTrues ((mkW p).take N)).length []).length).length) = true) ∧
        V (pairWord x (us.getD (leadingTrues ((mkW p).take N)).length [] ++
          (((mkW p).drop N).drop M).take
            (mU.drop (us.getD (leadingTrues ((mkW p).take N)).length []).length).length)) = true)
      rw [hlead_p.1, hu_get, hsub_sc, hsub_len, hsc_pad, hwit_eq,
        List.drop_left' (wordOfFin_length (m - u.length) p.2),
        List.take_left' (wordOfFin_length (m - u.length) p.2)]
      refine ⟨⟨⟨⟨⟨hlead_p.2, by omega⟩, hum⟩, ?_⟩, ?_⟩, hp⟩
      · exact (allFalse_eq_true_iff _).mpr (by simp)
      · exact (allFalse_eq_true_iff _).mpr (by simp)
    · intro p₁ _ p₂ _ heq
      have hw : mkW p₁ = mkW p₂ := by
        have := congrArg (wordOfFin Q) heq
        simpa [wordOfFin_finOfWord] using this
      have hlen_idx : (List.replicate i.val true ++ List.replicate (N - i.val) false).length = N := by
        simp; omega
      have hlen_sc : (wordOfFin (i.val * (m + 1)) p₁.1 ++ List.replicate (M - i.val * (m + 1)) false).length = M := by
        simp; omega
      have hlen_sc2 : (wordOfFin (i.val * (m + 1)) p₂.1 ++ List.replicate (M - i.val * (m + 1)) false).length = M := by
        simp; omega
      have hrest : (mkW p₁).drop N = (mkW p₂).drop N := congrArg (List.drop N) hw
      simp only [mkW, List.drop_left' hlen_idx] at hrest
      have hsc12 : (wordOfFin (i.val * (m + 1)) p₁.1 ++ List.replicate (M - i.val * (m + 1)) false) =
          (wordOfFin (i.val * (m + 1)) p₂.1 ++ List.replicate (M - i.val * (m + 1)) false) := by
        have := congrArg (List.take M) hrest
        rwa [List.take_left' hlen_sc, List.take_left' hlen_sc2] at this
      have hp1_w : wordOfFin (i.val * (m + 1)) p₁.1 = wordOfFin (i.val * (m + 1)) p₂.1 := by
        have := congrArg (List.take (i.val * (m + 1))) hsc12
        rwa [List.take_left' (wordOfFin_length _ _), List.take_left' (wordOfFin_length _ _)] at this
      have hwit12 : (wordOfFin (m - u.length) p₁.2 ++ List.replicate (N - (m - u.length)) false) =
          (wordOfFin (m - u.length) p₂.2 ++ List.replicate (N - (m - u.length)) false) := by
        have := congrArg (List.drop M) hrest
        rwa [List.drop_left' hlen_sc, List.drop_left' hlen_sc2] at this
      have hp2_w : wordOfFin (m - u.length) p₁.2 = wordOfFin (m - u.length) p₂.2 := by
        have := congrArg (List.take (m - u.length)) hwit12
        rwa [List.take_left' (wordOfFin_length _ _), List.take_left' (wordOfFin_length _ _)] at this
      apply Prod.ext
      · rw [← finOfWord_wordOfFin _ p₁.1, ← finOfWord_wordOfFin _ p₂.1]; simp [hp1_w]
      · rw [← finOfWord_wordOfFin _ p₁.2, ← finOfWord_wordOfFin _ p₂.2]; simp [hp2_w]
    · intro j hj
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨hVp, hidx_eq⟩
      set w := wordOfFin Q j
      have hw_len : w.length = Q := wordOfFin_length Q j
      have hu_get : us.getD i.val [] = u := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
      have hsub_len : (mU.drop u.length).length = m - u.length := by simp [m]
      have hsub_sc : (unaryWord M |>.drop (i.val * (m + 1))).length = M - i.val * (m + 1) := by simp
      dsimp only [Vpack] at hVp
      rw [fstWord_pairWord, sndWord_pairWord] at hVp
      simp only [takeUnaryW_eq, dropUnaryW_eq, unaryWord_length, unaryLeW_eq,
        PNP.OgiwaraWatanabePeqNPTheorem.countWordListW_eq, getElemUnaryW_decodeWordList,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hVp
      change (((((allFalse ((w.take N).drop (leadingTrues (w.take N)).length) = true ∧
        ¬us.length ≤ (leadingTrues (w.take N)).length) ∧
        (us.getD (leadingTrues (w.take N)).length []).length ≤ m) ∧
        allFalse (((w.drop N).drop ((leadingTrues (w.take N)).length * (m + 1))).take
          ((unaryWord M).drop ((leadingTrues (w.take N)).length * (m + 1))).length) = true) ∧
        allFalse (((w.drop N).drop M).drop
          (mU.drop (us.getD (leadingTrues (w.take N)).length []).length).length) = true) ∧
        V (pairWord x (us.getD (leadingTrues (w.take N)).length [] ++
          ((w.drop N).drop M).take
            (mU.drop (us.getD (leadingTrues (w.take N)).length []).length).length)) = true) at hVp
      rw [hidx_eq, hu_get, hsub_sc, hsub_len] at hVp
      rcases hVp with ⟨⟨⟨⟨⟨hidx_af, _⟩, _⟩, hsc_af⟩, hwit_af⟩, hv_ok⟩
      set wIdx := w.take N
      set rest1 := w.drop N
      set wScale := rest1.take M
      set wWit := rest1.drop M
      have hwIdx_len : wIdx.length = N := by simp [wIdx, hw_len]; omega
      have hrest1_len : rest1.length = M + N := by simp [rest1, hw_len]; omega
      have hwScale_len : wScale.length = M := by simp [wScale, hrest1_len]
      have hwWit_len : wWit.length = N := by simp [wWit, hrest1_len]
      have hs_len : (wScale.take (i.val * (m + 1))).length = i.val * (m + 1) := by
        simp [hwScale_len]; omega
      have hv_len : (wWit.take (m - u.length)).length = m - u.length := by
        simp [hwWit_len]; omega
      let sFin : Fin (2 ^ (i.val * (m + 1))) := finOfWord _ (wScale.take (i.val * (m + 1))) hs_len
      let vFin : Fin (2 ^ (m - u.length)) := finOfWord _ (wWit.take (m - u.length)) hv_len
      refine ⟨(sFin, vFin), ?_, ?_⟩
      · simp only [T, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
        rw [wordOfFin_finOfWord]; exact hv_ok
      · apply Fin.ext
        have hmk_eq : mkW (sFin, vFin) = w := by
          have hidx_eqW : List.replicate i.val true ++ List.replicate (N - i.val) false = wIdx := by
            have h := (leadingTrues_allFalse_iff wIdx i.val).mp ⟨hidx_eq, hidx_af⟩
            rw [hwIdx_len] at h
            exact h.symm
          have hsc_pad_eq : wScale.drop (i.val * (m + 1)) =
              (rest1.drop (i.val * (m + 1))).take (M - i.val * (m + 1)) := by
            rw [List.drop_take]
          have hsc_eqW : wordOfFin (i.val * (m + 1)) sFin ++ List.replicate (M - i.val * (m + 1)) false = wScale := by
            rw [wordOfFin_finOfWord]
            have hdr := (allFalse_eq_true_iff _).mp hsc_af
            rw [← hsc_pad_eq] at hdr
            have hdl : (wScale.drop (i.val * (m + 1))).length = M - i.val * (m + 1) := by
              simp [hwScale_len]
            rw [hdl] at hdr
            rw [← hdr, List.take_append_drop]
          have hwit_eqW : wordOfFin (m - u.length) vFin ++ List.replicate (N - (m - u.length)) false = wWit := by
            rw [wordOfFin_finOfWord]
            have hdr := (allFalse_eq_true_iff _).mp hwit_af
            have hdl : (wWit.drop (m - u.length)).length = N - (m - u.length) := by
              simp [hwWit_len]
            rw [hdl] at hdr
            rw [← hdr, List.take_append_drop]
          simp only [mkW, hidx_eqW, hsc_eqW, hwit_eqW]
          rw [List.take_append_drop, List.take_append_drop]
        change wordToNat (mkW (sFin, vFin)) = j.val
        rw [hmk_eq]
        exact wordToNat_wordOfFin Q j
  · simp only [hum, ↓reduceIte, Nat.mul_zero]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj hidx_eq
    have hu_get : us.getD i.val [] = u := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Vpack, fstWord_pairWord,
      sndWord_pairWord, takeUnaryW_eq, unaryWord_length, unaryLeW_eq,
      getElemUnaryW_decodeWordList, Bool.and_eq_true, decide_eq_true_eq] at hj
    have hle : (us.getD (leadingTrues ((wordOfFin Q j).take N)).length []).length ≤ m :=
      hj.1.1.1.2
    rw [hidx_eq, hu_get] at hle
    exact hum hle

/-! ## Section 6: Direct `#SAT` Monotone-Selector Formula Packing and Valid-Formula Recognition

To obtain Cai–Hemachandra collapses from enumerability of `#SAT` alone (without assuming
`k`-enumerability for all of `#P`), we compile any formula `f : Formula m` together with a list
`us` of `r` partial prefixes into a *single* Boolean formula over `N = m + r + r * (m + 1)`
variables whose exact satisfying-assignment count equals
`radixPack (2 ^ (m + 1)) (us.map (countSatPrefix f))`. -/

/-- Lift a `Formula m` to `Formula N` (`m ≤ N`) without changing its Polish-prefix body. -/
def liftFormula {m N : Nat} (hm : m ≤ N) : Formula m → Formula N
  | .falsum => .falsum
  | .neg g => .neg (liftFormula hm g)
  | .conj g₁ g₂ => .conj (liftFormula hm g₁) (liftFormula hm g₂)
  | .var i => .var ⟨i.val, lt_of_lt_of_le i.isLt hm⟩

/-- Lifting a formula preserves `SATCertificate.encodeBody` verbatim. -/
theorem encodeBody_liftFormula {m N : Nat} (hm : m ≤ N) (f : Formula m) :
    SATCertificate.encodeBody (liftFormula hm f) = SATCertificate.encodeBody f := by
  induction f with
  | falsum => rfl
  | neg g ih => simp [liftFormula, SATCertificate.encodeBody, ih]
  | conj g₁ g₂ ih₁ ih₂ => simp [liftFormula, SATCertificate.encodeBody, ih₁, ih₂]
  | var i => rfl

/-- Evaluating a lifted formula depends only on the first `m` coordinates of the assignment. -/
theorem eval_liftFormula {m N : Nat} (hm : m ≤ N) (f : Formula m) (α : Assignment N) :
    (liftFormula hm f).eval α =
      f.eval (fun i => α ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) := by
  induction f with
  | falsum => rfl
  | neg g ih => simp [liftFormula, Formula.eval, ih]
  | conj g₁ g₂ ih₁ ih₂ => simp [liftFormula, Formula.eval, ih₁, ih₂]
  | var i => rfl

/-- Syntactic implication `a → b` in `Formula N`. -/
def impF {N : Nat} (a b : Formula N) : Formula N := .neg (.conj a (.neg b))

/-- Syntactic constant `true` (`¬⊥`) in `Formula N`. -/
def trueF {N : Nat} : Formula N := .neg .falsum

/-- Right-associated conjunction of a list of formulas in `Formula N`. -/
def conjListF {N : Nat} : List (Formula N) → Formula N
  | [] => trueF
  | g :: gs => .conj g (conjListF gs)

/-- Semantic evaluation of `impF a b`. -/
@[simp] theorem eval_impF {N : Nat} (a b : Formula N) (α : Assignment N) :
    (impF a b).eval α = (!(a.eval α) || b.eval α) := by
  unfold impF
  simp only [Formula.eval]
  cases a.eval α <;> cases b.eval α <;> rfl

/-- Semantic evaluation of `conjListF gs`: true iff every formula in `gs` evaluates to `true`. -/
@[simp] theorem eval_conjListF {N : Nat} (gs : List (Formula N)) (α : Assignment N) :
    (conjListF gs).eval α = gs.all (fun g => g.eval α) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [conjListF, ih]

/-- Word-level Polish-prefix variable body `[true, true, true] ++ idxU ++ [false]`. -/
def encVarW (idxU : Word) : Word := [true, true, true] ++ idxU ++ [false]

/-- Word-level negation body `[false, true] ++ b`. -/
def encNegW (b : Word) : Word := [false, true] ++ b

/-- Word-level conjunction body `[true, false] ++ a ++ b`. -/
def encConjW (a b : Word) : Word := [true, false] ++ a ++ b

/-- Word-level implication body matching `encodeBody (impF a b)`. -/
def encImpW (a b : Word) : Word := encNegW (encConjW a (encNegW b))

/-- Word-level `trueF` body `[false, true, false, false]`. -/
def encTrueW : Word := [false, true, false, false]

/-- Word-level right-associated conjunction of an `encodeWordList`-packed list of formula bodies. -/
def encConjListW (wsW : Word) : Word :=
  (decodeWordList (PNP.OgiwaraWatanabePeqNPTheorem.revWordListW wsW)).foldl
    (fun acc g => encConjW g acc) encTrueW

/-- `encConjListW` on encoded formula bodies equals `encodeBody (conjListF gs)`. -/
theorem encConjListW_eq {N : Nat} (gs : List (Formula N)) :
    encConjListW (encodeWordList (gs.map SATCertificate.encodeBody)) =
      SATCertificate.encodeBody (conjListF gs) := by
  have aux : ∀ (ls : List (Formula N)) (acc : Word),
      (ls.map SATCertificate.encodeBody).reverse.foldl (fun a g => encConjW g a) acc =
        ls.foldr (fun g a => encConjW (SATCertificate.encodeBody g) a) acc := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro acc
        simp only [List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
          List.foldl_nil, List.foldr_cons]
        rw [ih acc]
  unfold encConjListW
  rw [PNP.OgiwaraWatanabePeqNPTheorem.revWordListW_encodeWordList,
    decodeWordList_encodeWordList, aux]
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.foldr_cons, conjListF, SATCertificate.encodeBody]
      rw [ih]; rfl

/-- Automatic `CorePolyTimeFn` closure for `mapWordListW` without manual polynomial bounds. -/
theorem core_mapWordListW_auto {f : Word → Word → Word} {xsFn ctxFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hctx : CorePolyTimeFn ctxFn)
    (hf : CorePolyTimeFn (fun p => f (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun u => PNP.OgiwaraWatanabePeqNPTheorem.mapWordListW f (xsFn u) (ctxFn u)) := by
  rcases hxs with ⟨wxs⟩; rcases hctx with ⟨wctx⟩; rcases hf with ⟨wf⟩
  let B := 2 * wxs.coeff + wctx.coeff + 2
  let D := max wxs.deg wctx.deg
  refine core_mapWordListW ⟨wxs⟩ ⟨wctx⟩ ⟨wf⟩ (wf.coeff * B ^ wf.deg) (D * wf.deg) fun u w hw => ?_
  have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
  have h1D : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn1
  have hxs_le : w.length ≤ wxs.coeff * (u.length + 1) ^ D :=
    le_trans hw (le_trans (wxs.len_le u)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left _ _))))
  have hctx_le : (ctxFn u).length ≤ wctx.coeff * (u.length + 1) ^ D :=
    le_trans (wctx.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_right _ _)))
  have hpair : (pairWord w (ctxFn u)).length + 1 ≤ B * (u.length + 1) ^ D := by
    rw [pairWord_length]; dsimp only [B]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
  calc (f w (ctxFn u)).length
      = (f (fstWord (pairWord w (ctxFn u))) (sndWord (pairWord w (ctxFn u)))).length := by simp
    _ ≤ wf.coeff * ((pairWord w (ctxFn u)).length + 1) ^ wf.deg := wf.len_le _
    _ ≤ wf.coeff * (B * (u.length + 1) ^ D) ^ wf.deg :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair _)
    _ = wf.coeff * B ^ wf.deg * (u.length + 1) ^ (D * wf.deg) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

/-- Automatic `CorePolyTimeFn` closure for `flatMapWordListW` without manual polynomial bounds. -/
theorem core_flatMapWordListW_auto {f : Word → Word → Word} {xsFn ctxFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hctx : CorePolyTimeFn ctxFn)
    (hf : CorePolyTimeFn (fun p => f (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun u => PNP.OgiwaraWatanabePeqNPTheorem.flatMapWordListW f (xsFn u) (ctxFn u)) := by
  rcases hxs with ⟨wxs⟩; rcases hctx with ⟨wctx⟩; rcases hf with ⟨wf⟩
  let B := 2 * wxs.coeff + wctx.coeff + 2
  let D := max wxs.deg wctx.deg
  refine core_flatMapWordListW ⟨wxs⟩ ⟨wctx⟩ ⟨wf⟩ (wf.coeff * B ^ wf.deg) (D * wf.deg) fun u w hw => ?_
  have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
  have h1D : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn1
  have hxs_le : w.length ≤ wxs.coeff * (u.length + 1) ^ D :=
    le_trans hw (le_trans (wxs.len_le u)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left _ _))))
  have hctx_le : (ctxFn u).length ≤ wctx.coeff * (u.length + 1) ^ D :=
    le_trans (wctx.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_right _ _)))
  have hpair : (pairWord w (ctxFn u)).length + 1 ≤ B * (u.length + 1) ^ D := by
    rw [pairWord_length]; dsimp only [B]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
  calc (f w (ctxFn u)).length
      = (f (fstWord (pairWord w (ctxFn u))) (sndWord (pairWord w (ctxFn u)))).length := by simp
    _ ≤ wf.coeff * ((pairWord w (ctxFn u)).length + 1) ^ wf.deg := wf.len_le _
    _ ≤ wf.coeff * (B * (u.length + 1) ^ D) ^ wf.deg :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair _)
    _ = wf.coeff * B ^ wf.deg * (u.length + 1) ^ (D * wf.deg) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

/-- `encConjListW` is computable in `CorePolyTimeFn`. -/
theorem core_encConjListW {wsFn : Word → Word} (hws : CorePolyTimeFn wsFn) :
    CorePolyTimeFn (fun u => encConjListW (wsFn u)) := by
  have hrev := core_revWordListW hws
  rcases hrev with ⟨wr⟩
  have hstep : CorePolyTimeFn (fun p => encConjW (fstWord p) (fstWord (sndWord p))) :=
    core_append (core_append (core_const [true, false]) core_fst) (core_fst_of core_snd)
  refine core_foldWordList_add ⟨wr⟩ (core_const encTrueW) hstep (wr.coeff + 2) wr.deg ?_
  intro u w acc hw
  have hlen : (encConjW w acc).length = 2 + w.length + acc.length := by simp [encConjW]; omega
  have h1 : 1 ≤ (u.length + 1) ^ wr.deg := Nat.pow_pos (Nat.succ_pos _)
  have hwr := wr.len_le u
  rw [hlen, Nat.add_mul]
  omega

/-- Number of satisfying assignments of `f : Formula m` agreeing with partial prefix `u : Word`
on its first `min u.length m` coordinates. -/
def countSatPrefix {m : Nat} (f : Formula m) (u : Word) : Nat :=
  (Finset.univ.filter fun α : Assignment m =>
    f.eval α = true ∧ ∀ p : Fin m, p.val < u.length → α p = u.getD p.val false).card

/-- `countSatPrefix f [] = countSat f`. -/
theorem countSatPrefix_nil {m : Nat} (f : Formula m) :
    countSatPrefix f [] = countSat f := by
  unfold countSatPrefix countSat
  congr 1; ext α; simp

/-- Every prefix count satisfies `countSatPrefix f u ≤ 2 ^ (m - u.length)` when `u.length ≤ m`. -/
theorem countSatPrefix_le {m : Nat} (f : Formula m) (u : Word) :
    countSatPrefix f u ≤ 2 ^ m := by
  have h1 := Finset.card_le_univ (Finset.univ.filter fun α : Assignment m =>
    f.eval α = true ∧ ∀ p : Fin m, p.val < u.length → α p = u.getD p.val false)
  simpa [countSatPrefix, Assignment] using h1

/-- Exact downward self-reducibility branching for `countSatPrefix`: for `u.length < m`,
`countSatPrefix f u = countSatPrefix f (u ++ [false]) + countSatPrefix f (u ++ [true])`. -/
theorem countSatPrefix_branch {m : Nat} (f : Formula m) (u : Word) (hu : u.length < m) :
    countSatPrefix f u = countSatPrefix f (u ++ [false]) + countSatPrefix f (u ++ [true]) := by
  unfold countSatPrefix
  let S := Finset.univ.filter fun α : Assignment m =>
    f.eval α = true ∧ ∀ p : Fin m, p.val < u.length → α p = u.getD p.val false
  let S0 := Finset.univ.filter fun α : Assignment m =>
    f.eval α = true ∧ ∀ p : Fin m, p.val < (u ++ [false]).length →
      α p = (u ++ [false]).getD p.val false
  let S1 := Finset.univ.filter fun α : Assignment m =>
    f.eval α = true ∧ ∀ p : Fin m, p.val < (u ++ [true]).length →
      α p = (u ++ [true]).getD p.val false
  have hunion : S = S0 ∪ S1 := by
    ext α
    simp only [S, S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, hp⟩
      cases hb : α ⟨u.length, hu⟩ with
      | false =>
          left; refine ⟨he, fun p hlt => ?_⟩
          simp only [List.length_append, List.length_singleton] at hlt
          by_cases hpu : p.val < u.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hpu]
            simpa [List.getD_eq_getElem?_getD] using hp p hpu
          · have hpeq : p = ⟨u.length, hu⟩ := Fin.ext (by dsimp; omega)
            have hget : (u ++ [false]).getD p.val false = false := by
              rw [hpeq, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
                Nat.sub_self]; rfl
            rw [hget, hpeq]; exact hb
      | true =>
          right; refine ⟨he, fun p hlt => ?_⟩
          simp only [List.length_append, List.length_singleton] at hlt
          by_cases hpu : p.val < u.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hpu]
            simpa [List.getD_eq_getElem?_getD] using hp p hpu
          · have hpeq : p = ⟨u.length, hu⟩ := Fin.ext (by dsimp; omega)
            have hget : (u ++ [true]).getD p.val false = true := by
              rw [hpeq, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
                Nat.sub_self]; rfl
            rw [hget, hpeq]; exact hb
    · rintro (⟨he, hp⟩ | ⟨he, hp⟩)
      · refine ⟨he, fun p hpu => ?_⟩
        have := hp p (by simp; omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hpu] at this
        simpa [List.getD_eq_getElem?_getD] using this
      · refine ⟨he, fun p hpu => ?_⟩
        have := hp p (by simp; omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hpu] at this
        simpa [List.getD_eq_getElem?_getD] using this
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro α h0 h1
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    have h0' := h0.2 ⟨u.length, hu⟩ (by simp)
    have h1' := h1.2 ⟨u.length, hu⟩ (by simp)
    have hg0 : (u ++ [false]).getD u.length false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    have hg1 : (u ++ [true]).getD u.length false = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    rw [hg0] at h0'; rw [hg1] at h1'; rw [h0'] at h1'; cases h1'
  change S.card = S0.card + S1.card
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Exact leaf evaluation for `countSatPrefix`: for `u.length = m`, `countSatPrefix f u` equals
`1` if `evalFormulaWord (encodeFormula f) u == [true]` and `0` otherwise. -/
theorem countSatPrefix_leaf {m : Nat} (f : Formula m) (u : Word) (hu : u.length = m) :
    countSatPrefix f u = if evalFormulaWord (encodeFormula f) u == [true] then 1 else 0 := by
  let αu : Assignment m := fun p => u.getD p.val false
  have hev : (evalFormulaWord (encodeFormula f) u == [true]) = f.eval αu := by
    rw [evalFormulaWord_encodeFormula f u αu (fun _ => rfl)]
    cases f.eval αu <;> rfl
  rw [hev]
  unfold countSatPrefix
  cases hval : f.eval αu with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro α _ ⟨he, hp⟩
      have heq : α = αu := funext fun p => hp p (by omega)
      rw [heq, hval] at he; cases he
  | true =>
      have hsing : (Finset.univ.filter fun α : Assignment m =>
          f.eval α = true ∧ ∀ p : Fin m, p.val < u.length → α p = u.getD p.val false) =
          {αu} := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hp⟩; exact funext fun p => hp p (by omega)
        · rintro rfl; exact ⟨hval, fun _ _ => rfl⟩
      rw [hsing]; simp

/-- Monotone-selector packed formula for `f : Formula m` and a nonempty prefix list `us`
of length `r = us.length` (`1 ≤ r`), over `N := m + r + r * (m + 1)` variables. -/
def packSatFormulaBody {m : Nat} (f : Formula m) (us : List Word) (hr : 1 ≤ us.length) :
    Formula (m + us.length + us.length * (m + 1)) :=
  let r := us.length
  let N := m + r + r * (m + 1)
  let zVar : (t : Nat) → t < r → Fin N := fun t ht => ⟨m + t, by omega⟩
  let sVar : (t : Nat) → t < r → (j : Nat) → j < m + 1 → Fin N := fun t ht j hj =>
    ⟨m + r + t * (m + 1) + j, by
      have h1 : (t + 1) * (m + 1) ≤ r * (m + 1) := Nat.mul_le_mul_right (m + 1) ht
      rw [Nat.succ_mul] at h1; omega⟩
  let monoCs : List (Formula N) :=
    .var (zVar 0 hr) :: (List.range (r - 1)).attach.map fun ⟨t, ht⟩ =>
      have ht' : t < r - 1 := List.mem_range.mp ht
      impF (.var (zVar (t + 1) (by omega))) (.var (zVar t (by omega)))
  let scaleCs : List (Formula N) :=
    (List.range r).attach.flatMap fun ⟨t, ht⟩ =>
      have ht' : t < r := List.mem_range.mp ht
      (List.range (m + 1)).attach.map fun ⟨j, hj⟩ =>
        have hj' : j < m + 1 := List.mem_range.mp hj
        if t = 0 then .neg (.var (sVar t ht' j hj'))
        else impF (.var (sVar t ht' j hj')) (.var (zVar t ht'))
  let prefCs : List (Formula N) :=
    (List.range r).attach.flatMap fun ⟨i, hi⟩ =>
      have hi' : i < r := List.mem_range.mp hi
      let u := us.getD i []
      let isBlk : Formula N :=
        if hlt : i + 1 < r then .conj (.var (zVar i hi')) (.neg (.var (zVar (i + 1) hlt)))
        else .var (zVar i hi')
      (List.range (min u.length m)).attach.map fun ⟨p, hp⟩ =>
        have hp' : p < m := lt_of_lt_of_le (List.mem_range.mp hp) (Nat.min_le_right _ _)
        let litF : Formula N :=
          if u.getD p false then .var ⟨p, by omega⟩ else .neg (.var ⟨p, by omega⟩)
        impF isBlk litF
  .conj (liftFormula (by omega) f)
    (.conj (conjListF monoCs) (.conj (conjListF scaleCs) (conjListF prefCs)))

/-- Exact model count of `packSatFormulaBody f us hr`: equals
`radixPack (2 ^ (m + 1)) (us.map (countSatPrefix f))`. -/
theorem countSat_packSatFormulaBody {m : Nat} (f : Formula m) (us : List Word)
    (hr : 1 ≤ us.length) :
    countSat (packSatFormulaBody f us hr) =
      radixPack (2 ^ (m + 1)) (us.map (countSatPrefix f)) := by
  set r := us.length
  set N := m + r + r * (m + 1)
  have hbi : (Finset.univ.filter fun α : Assignment N =>
      (packSatFormulaBody f us hr).eval α = true) =
      (Finset.univ : Finset (Fin r)).biUnion fun i =>
        Finset.univ.filter fun α : Assignment N =>
          (packSatFormulaBody f us hr).eval α = true ∧
          (∀ t : Fin r, α ⟨m + t.val, by omega⟩ = decide (t.val ≤ i.val)) := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hsat
      have hmono : α ⟨m + 0, by omega⟩ = true ∧
          ∀ t (ht : t < r - 1), α ⟨m + (t + 1), by omega⟩ = true → α ⟨m + t, by omega⟩ = true := by
        dsimp only [packSatFormulaBody] at hsat
        simp only [Formula.eval, eval_conjListF, Bool.and_eq_true, List.all_cons, List.all_map,
          List.all_eq_true] at hsat
        refine ⟨hsat.2.1.1, fun t ht htrue => ?_⟩
        have hstep := hsat.2.1.2 ⟨t, List.mem_range.mpr ht⟩ (List.mem_attach _ _)
        simp only [Function.comp_def, eval_impF, Formula.eval, htrue, Bool.not_true,
          Bool.false_or] at hstep
        exact hstep
      let S : Finset (Fin r) := Finset.univ.filter fun t => α ⟨m + t.val, by omega⟩ = true
      have hSne : S.Nonempty := ⟨⟨0, hr⟩, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hmono.1⟩
      let iMax := S.max' hSne
      refine ⟨iMax, hsat, fun t => ?_⟩
      have hiMax_true : α ⟨m + iMax.val, by omega⟩ = true :=
        (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      by_cases hle : t.val ≤ iMax.val
      · rw [decide_eq_true hle]
        suffices aux : ∀ d, t.val + d ≤ iMax.val → α ⟨m + (iMax.val - d), by omega⟩ = true by
          have := aux (iMax.val - t.val) (by omega)
          have hsub : iMax.val - (iMax.val - t.val) = t.val := by omega
          simpa [hsub] using this
        intro d; induction d with
        | zero => intro _; simpa using hiMax_true
        | succ d ih =>
            intro hd
            have hprev := ih (by omega)
            have hlt : iMax.val - (d + 1) < r - 1 := by omega
            have hsucc : iMax.val - (d + 1) + 1 = iMax.val - d := by omega
            exact hmono.2 (iMax.val - (d + 1)) hlt (by simpa [hsucc] using hprev)
      · rw [decide_eq_false hle]
        by_contra htrue
        have htrue' : α ⟨m + t.val, by omega⟩ = true := Bool.eq_true_of_not_eq_false htrue
        have ht_mem : t ∈ S := by simp [S, htrue']
        exact hle (Finset.le_max' S t ht_mem)
    · rintro ⟨_, hsat, _⟩; exact hsat
  unfold countSat
  rw [hbi, Finset.card_biUnion]
  · rw [radixPack_eq_sum]
    set cs := us.map (countSatPrefix f)
    have hsum_cast : (∑ i : Fin cs.length, (2 ^ (m + 1)) ^ i.val * cs[i.val]) =
        ∑ i : Fin r, countSatPrefix f (us.getD i.val []) * (2 ^ (m + 1)) ^ i.val := by
      refine Finset.sum_bij (fun (i : Fin cs.length) _ =>
          (⟨i.val, by simpa [cs, r] using i.isLt⟩ : Fin r)) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, by simp [cs, r]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          fun i _ => ?_
      have hi_lt : i.val < us.length := by simpa [cs] using i.isLt
      simp only [cs, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt,
        Option.getD_some, Nat.mul_comm]
    rw [hsum_cast]
    refine Finset.sum_congr rfl fun i _ => ?_
    let validX := Finset.univ.filter fun αX : Assignment m =>
      f.eval αX = true ∧
      ∀ p : Fin m, p.val < (us.getD i.val []).length → αX p = (us.getD i.val []).getD p.val false
    let freeS := Assignment (i.val * (m + 1))
    have hcard_free : (Finset.univ : Finset freeS).card = (2 ^ (m + 1)) ^ i.val := by
      simp only [freeS, Assignment, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, ← Nat.pow_mul, Nat.mul_comm]
    change _ = validX.card * (2 ^ (m + 1)) ^ i.val
    rw [← hcard_free, ← Finset.card_product]
    let buildA : Assignment m × freeS → Assignment N := fun ⟨αX, αS⟩ idx =>
      if h1 : idx.val < m then αX ⟨idx.val, h1⟩
      else if h2 : idx.val < m + r then decide (idx.val - m ≤ i.val)
      else
        let off := idx.val - (m + r)
        let t := off / (m + 1)
        let j := off % (m + 1)
        if h3 : 1 ≤ t ∧ t ≤ i.val then
          αS ⟨(t - 1) * (m + 1) + j, by
            have hj : j < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
            have ht : (t - 1 + 1) * (m + 1) ≤ i.val * (m + 1) :=
              Nat.mul_le_mul_right (m + 1) (by omega)
            rw [Nat.succ_mul] at ht; omega⟩
        else false
    symm
    refine Finset.card_bij (fun p _ => buildA p) ?_ ?_ ?_
    · rintro ⟨αX, αS⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, and_true, validX, Finset.mem_filter,
        true_and] at hp ⊢
      have hbuild_x : ∀ p : Fin m, buildA (αX, αS) ⟨p.val, by omega⟩ = αX p := by
        intro p; simp [buildA, p.isLt]
      have hbuild_z : ∀ t : Fin r, buildA (αX, αS) ⟨m + t.val, by omega⟩ = decide (t.val ≤ i.val) := by
        intro t
        simp only [buildA, show ¬(m + t.val < m) by omega, show m + t.val < m + r by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left]
      have hbuild_s : ∀ (t : Nat) (ht : t < r) (j : Nat) (hj : j < m + 1),
          buildA (αX, αS) ⟨m + us.length + t * (m + 1) + j, by
            have h1 : (t + 1) * (m + 1) ≤ r * (m + 1) := Nat.mul_le_mul_right (m + 1) ht
            rw [Nat.succ_mul] at h1; omega⟩ =
          if h3 : 1 ≤ t ∧ t ≤ i.val then
            αS ⟨(t - 1) * (m + 1) + j, by
              have h1 : (t - 1 + 1) * (m + 1) ≤ i.val * (m + 1) :=
                Nat.mul_le_mul_right (m + 1) (by omega)
              rw [Nat.succ_mul] at h1; omega⟩
          else false := by
        intro t ht j hj
        simp only [buildA, show ¬(m + us.length + t * (m + 1) + j < m) by omega,
          show ¬(m + us.length + t * (m + 1) + j < m + r) by omega, ↓reduceDIte]
        have hoff : m + us.length + t * (m + 1) + j - (m + r) = t * (m + 1) + j := by omega
        have hdiv : (t * (m + 1) + j) / (m + 1) = t := by
          rw [Nat.mul_comm t, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt hj, Nat.add_zero]
        have hmod : (t * (m + 1) + j) % (m + 1) = j := by
          rw [Nat.mul_comm t, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        simp only [hoff, hdiv, hmod]
      refine ⟨?_, hbuild_z⟩
      dsimp only [packSatFormulaBody]
      simp only [Formula.eval, eval_conjListF, Bool.and_eq_true, List.all_cons, List.all_map,
        List.all_flatMap, List.all_eq_true, eval_liftFormula, Function.comp_def]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
      · have hfn : (fun p : Fin m => buildA (αX, αS) ⟨p.val, by omega⟩) = αX := funext hbuild_x
        rw [hfn]; exact hp.1
      · simpa using hbuild_z ⟨0, hr⟩
      · intro ⟨t, ht⟩ _
        have ht' : t < r - 1 := List.mem_range.mp ht
        simp only [eval_impF, Formula.eval]
        rw [hbuild_z ⟨t + 1, by omega⟩, hbuild_z ⟨t, by omega⟩]
        by_cases h1 : t + 1 ≤ i.val
        · simp [h1, show t ≤ i.val by omega]
        · simp [h1]
      · intro ⟨t, ht⟩ _ ⟨j, hj⟩ _
        have ht' : t < r := List.mem_range.mp ht
        have hj' : j < m + 1 := List.mem_range.mp hj
        by_cases ht0 : t = 0
        · subst ht0
          simp only [↓reduceIte, Formula.eval]
          rw [hbuild_s 0 ht' j hj']; rfl
        · simp only [ht0, ↓reduceIte, eval_impF, Formula.eval]
          rw [hbuild_s t ht' j hj', hbuild_z ⟨t, ht'⟩]
          by_cases hle : t ≤ i.val
          · simp [hle]
          · have hnot : ¬(1 ≤ t ∧ t ≤ i.val) := by omega
            simp [hnot]
      · intro ⟨k, hk⟩ _ ⟨p, hp'⟩ _
        have hk' : k < r := List.mem_range.mp hk
        have hpm : p < m := lt_of_lt_of_le (List.mem_range.mp hp') (Nat.min_le_right _ _)
        have hpu : p < (us.getD k []).length :=
          lt_of_lt_of_le (List.mem_range.mp hp') (Nat.min_le_left _ _)
        simp only [eval_impF]
        by_cases hki : k = i.val
        · subst hki
          have hval := hp.2 ⟨p, hpm⟩ hpu
          cases hb : (us.getD i.val []).getD p false with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Formula.eval]
              rw [hbuild_x ⟨p, hpm⟩, hval, hb]; simp
          | true =>
              simp only [↓reduceIte, Formula.eval]
              rw [hbuild_x ⟨p, hpm⟩, hval, hb]; simp
        · have hblk_false :
              (if hlt : k + 1 < us.length then
                Formula.conj (.var (⟨m + k, by omega⟩ : Fin N)) (.neg (.var ⟨m + (k + 1), by omega⟩))
              else .var ⟨m + k, by omega⟩).eval (buildA (αX, αS)) = false := by
            split_ifs with hlt
            · simp only [Formula.eval]
              rw [hbuild_z ⟨k, hk'⟩, hbuild_z ⟨k + 1, hlt⟩]
              by_cases hle : k ≤ i.val
              · have hle2 : k + 1 ≤ i.val := by omega
                simp [hle, hle2]
              · simp [hle]
            · simp only [Formula.eval]
              rw [hbuild_z ⟨k, hk'⟩]
              have hnot : ¬(k ≤ i.val) := by omega
              simp [hnot]
          simp [hblk_false]
    · rintro ⟨αX₁, αS₁⟩ _ ⟨αX₂, αS₂⟩ _ heq
      have hx : αX₁ = αX₂ := by
        funext p
        have := congrFun heq ⟨p.val, by omega⟩
        simpa [buildA, p.isLt] using this
      have hs : αS₁ = αS₂ := by
        funext q
        let t := q.val / (m + 1) + 1
        let j := q.val % (m + 1)
        have hj : j < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
        have hqdiv : q.val / (m + 1) < i.val :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq q.isLt (Nat.mul_comm _ _))
        have ht_le : t ≤ i.val := Nat.succ_le_of_lt hqdiv
        have ht_ge1 : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
        have hidx_lt : m + r + t * (m + 1) + j < N := by
          have h1 : (t + 1) * (m + 1) ≤ r * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
          rw [Nat.succ_mul] at h1; omega
        have hstep := congrFun heq ⟨m + r + t * (m + 1) + j, hidx_lt⟩
        simp only [buildA, show ¬(m + r + t * (m + 1) + j < m) by omega,
          show ¬(m + r + t * (m + 1) + j < m + r) by omega, ↓reduceDIte] at hstep
        have hoff : m + r + t * (m + 1) + j - (m + r) = t * (m + 1) + j := by omega
        have hdiv : (t * (m + 1) + j) / (m + 1) = t := by
          rw [Nat.mul_comm t, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt hj, Nat.add_zero]
        have hmod : (t * (m + 1) + j) % (m + 1) = j := by
          rw [Nat.mul_comm t, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have hcond : 1 ≤ t ∧ t ≤ i.val := ⟨ht_ge1, ht_le⟩
        have hqeq : (t - 1) * (m + 1) + j = q.val := by
          have := Nat.div_add_mod q.val (m + 1)
          simp only [t, j, Nat.add_sub_cancel]; linarith
        simp only [hoff, hdiv, hmod, hcond, and_self, ↓reduceDIte] at hstep
        convert hstep using 2 <;> exact Fin.ext hqeq.symm
      exact Prod.ext hx hs
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
      rcases hα with ⟨hsat, hz⟩
      let αX : Assignment m := fun p => α ⟨p.val, by omega⟩
      let αS : freeS := fun q =>
        let t := q.val / (m + 1) + 1
        let j := q.val % (m + 1)
        α ⟨m + r + t * (m + 1) + j, by
          have hj : j < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
          have hqdiv : q.val / (m + 1) < i.val :=
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq q.isLt (Nat.mul_comm _ _))
          have ht : t ≤ i.val := Nat.succ_le_of_lt hqdiv
          have h1 : (t + 1) * (m + 1) ≤ r * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
          rw [Nat.succ_mul] at h1; dsimp only [N, r] at h1 ⊢; omega⟩
      refine ⟨(αX, αS), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, and_true, validX, Finset.mem_filter,
          true_and]
        dsimp only [packSatFormulaBody] at hsat
        simp only [Formula.eval, eval_conjListF, Bool.and_eq_true, List.all_cons, List.all_map,
          List.all_flatMap, List.all_eq_true, eval_liftFormula, Function.comp_def] at hsat
        refine ⟨hsat.1, fun p hp => ?_⟩
        have hpm_min : p.val < min (us.getD i.val []).length m := Nat.lt_min.mpr ⟨hp, p.isLt⟩
        have hcl := hsat.2.2.2 ⟨i.val, List.mem_range.mpr i.isLt⟩ (List.mem_attach _ _)
          ⟨p.val, List.mem_range.mpr hpm_min⟩ (List.mem_attach _ _)
        have hblk :
            (if hlt : i.val + 1 < us.length then
              Formula.conj (.var (⟨m + i.val, by omega⟩ : Fin N))
                (.neg (.var ⟨m + (i.val + 1), by omega⟩))
            else .var ⟨m + i.val, by omega⟩).eval α = true := by
          split_ifs with hlt
          · simp only [Formula.eval, hz ⟨i.val, i.isLt⟩, hz ⟨i.val + 1, hlt⟩]; simp
          · simp [Formula.eval, hz ⟨i.val, i.isLt⟩]
        simp only [eval_impF, hblk, Bool.not_true, Bool.false_or] at hcl
        cases hb : (us.getD i.val []).getD p.val false with
        | false =>
            simp only [hb, Bool.false_eq_true, ↓reduceIte, Formula.eval, Bool.not_eq_true'] at hcl
            exact hcl
        | true =>
            simp only [hb, ↓reduceIte, Formula.eval] at hcl
            exact hcl
      · funext idx
        simp only [buildA]
        split_ifs with h1 h2 h3
        · rfl
        · have hsub : idx.val - m < r := by omega
          have hadd : m + (idx.val - m) = idx.val := by omega
          have := hz ⟨idx.val - m, hsub⟩
          simpa [hadd] using this.symm
        · simp only [αS]
          set off := idx.val - (m + r)
          set t := off / (m + 1)
          set j := off % (m + 1)
          have h1t : 1 ≤ t := h3.1
          have hj : j < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
          have hdiv : ((t - 1) * (m + 1) + j) / (m + 1) = t - 1 := by
            rw [Nat.mul_comm (t - 1), Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt hj, Nat.add_zero]
          have hmod : ((t - 1) * (m + 1) + j) % (m + 1) = j := by
            rw [Nat.mul_comm (t - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
          have hval_eq : m + r + (t - 1 + 1) * (m + 1) + j = idx.val := by
            rw [show t - 1 + 1 = t by omega]
            have hdm := Nat.div_add_mod off (m + 1)
            have : t * (m + 1) + j = off := by dsimp [t, j]; linarith
            omega
          congr 1; apply Fin.ext
          change m + r + (((t - 1) * (m + 1) + j) / (m + 1) + 1) * (m + 1) +
              ((t - 1) * (m + 1) + j) % (m + 1) = idx.val
          rw [hdiv, hmod]; exact hval_eq
        · dsimp only [packSatFormulaBody] at hsat
          simp only [Formula.eval, eval_conjListF, Bool.and_eq_true, List.all_cons, List.all_map,
            List.all_flatMap, List.all_eq_true, Function.comp_def] at hsat
          set off := idx.val - (m + r)
          set t := off / (m + 1)
          set j := off % (m + 1)
          have hnot3 : ¬(1 ≤ t ∧ t ≤ i.val) := h3
          have hj : j < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
          have ht_lt : t < r := by
            have : off < r * (m + 1) := by omega
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
          have hcl := hsat.2.2.1 ⟨t, List.mem_range.mpr ht_lt⟩ (List.mem_attach _ _)
            ⟨j, List.mem_range.mpr hj⟩ (List.mem_attach _ _)
          have hidx_eq : m + us.length + t * (m + 1) + j = idx.val := by
            have hdm := Nat.div_add_mod off (m + 1)
            have : t * (m + 1) + j = off := by dsimp [t, j]; linarith
            omega
          by_cases ht0 : t = 0
          · simp only [ht0, ↓reduceIte, Formula.eval, Bool.not_eq_true'] at hcl
            have hfin : (⟨m + us.length + 0 * (m + 1) + j, by omega⟩ : Fin N) = idx :=
              Fin.ext (by simpa [ht0] using hidx_eq)
            rw [hfin] at hcl; exact hcl.symm
          · have hgt : ¬(t ≤ i.val) := fun hle => hnot3 ⟨Nat.pos_of_ne_zero ht0, hle⟩
            have hzt : α ⟨m + t, by omega⟩ = false := by
              have := hz ⟨t, ht_lt⟩; rw [decide_eq_false hgt] at this; exact this
            simp only [ht0, ↓reduceIte, eval_impF, Formula.eval, hzt,
              Bool.or_false, Bool.not_eq_true'] at hcl
            have hfin : (⟨m + us.length + t * (m + 1) + j, by omega⟩ : Fin N) = idx :=
              Fin.ext hidx_eq
            rw [hfin] at hcl; exact hcl.symm
  · intro i _ j _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro α h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have h1 := h₁.2 i; have h2 := h₂.2 i; have h3 := h₁.2 j; have h4 := h₂.2 j
    rw [h1] at h2; rw [h3] at h4
    simp only [le_refl, decide_true] at h2 h4
    exact hne (Fin.ext (le_antisymm (of_decide_eq_true h2.symm) (of_decide_eq_true h4)))

/-- Polynomial-time syntactic validity recognizer for `SATCertificate.encodeFormula`:
checks that `xs` has a terminating `false` bit after its unary variable count and that either `xs`
or its syntactic negation evaluates to `true` on the all-false assignment. -/
def isValidFormulaW (xs : Word) : Bool :=
  let nU := leadingTrues xs
  let tail := dropUnaryW nU xs
  if tail.isEmpty then false
  else
    let negXs := nU ++ [false, false, true] ++ tail.tail
    (evalFormulaWord xs [] == [true]) || (evalFormulaWord negXs [] == [true])

/-- `isValidFormulaW` is computable in `CorePolyTimeFn`. -/
theorem core_isValidFormulaW : CorePolyTimeFn (fun xs => [isValidFormulaW xs]) := by
  have hnU := core_leadingTrues core_id
  have htail := core_dropUnaryW hnU core_id
  have hneg := core_append (core_append hnU (core_const [false, false, true])) (core_tailW_of htail)
  exact (core_iteBool (core_isNil_of htail) (core_const [false])
    (core_orBool (core_eq (core_evalFormulaWord core_id (core_const [])) (core_const [true]))
      (core_eq (core_evalFormulaWord hneg (core_const [])) (core_const [true])))).of_eq fun xs => by
    dsimp only [isValidFormulaW]
    cases (dropUnaryW (leadingTrues xs) xs).isEmpty <;> rfl

/-- Exact specification of `isValidFormulaW`: returns `true` iff `decodeFormula xs` is `some _`. -/
theorem isValidFormulaW_iff (xs : Word) :
    isValidFormulaW xs = true ↔ (decodeFormula xs).isSome := by
  have hsplit : ∀ w : Word, w = leadingTrues w ++ dropUnaryW (leadingTrues w) w := by
    intro w; rw [dropUnaryW_eq]
    induction w with
    | nil => rfl
    | cons b bs ih =>
        cases b with
        | false => simp [leadingTrues]
        | true =>
            simp only [leadingTrues, List.length_cons, List.drop_succ_cons, List.cons_append]
            exact congrArg (true :: ·) ih
  have hlead_rep : ∀ w : Word, leadingTrues w = List.replicate (leadingTrues w).length true := by
    intro w; induction w with
    | nil => rfl
    | cons b bs ih =>
        cases b with
        | false => rfl
        | true => simp only [leadingTrues, List.length_cons, List.replicate_succ]; exact congrArg _ ih
  have hdrop_head : ∀ w : Word, (dropUnaryW (leadingTrues w) w).isEmpty = false →
      ∃ body : Word, dropUnaryW (leadingTrues w) w = false :: body := by
    intro w hne; rw [dropUnaryW_eq] at hne ⊢
    induction w with
    | nil => simp at hne
    | cons b bs ih =>
        cases b with
        | false => exact ⟨bs, by simp [leadingTrues]⟩
        | true =>
            simp only [leadingTrues, List.length_cons, List.drop_succ_cons] at hne ⊢
            exact ih hne
  constructor
  · intro hvalid
    dsimp only [isValidFormulaW] at hvalid
    cases hne : (dropUnaryW (leadingTrues xs) xs).isEmpty with
    | true => rw [hne] at hvalid; simp at hvalid
    | false =>
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hvalid
        rcases hdrop_head xs hne with ⟨body, hbody⟩
        have hxs_eq : xs = SATCertificate.unary (leadingTrues xs).length ++ body := by
          have hs := hsplit xs
          rw [hbody] at hs
          conv_lhs => rw [hs]
          rw [hlead_rep xs]
          simp [SATCertificate.unary, List.append_assoc]
        rcases hvalid with hpos | hneg
        · rw [PNP.YapThirdLevelCollapseCore.evalFormulaWord_eq, SATCertificate.evalFormulaNat_eq] at hpos
          cases hdec : decodeFormula xs with
          | none => rw [hdec] at hpos; simp at hpos
          | some _ => simp
        · set negXs := leadingTrues xs ++ [false, false, true] ++ (dropUnaryW (leadingTrues xs) xs).tail
          rw [PNP.YapThirdLevelCollapseCore.evalFormulaWord_eq, SATCertificate.evalFormulaNat_eq] at hneg
          cases hdec : decodeFormula negXs with
          | none => rw [hdec] at hneg; simp at hneg
          | some p =>
              rcases p with ⟨n', g⟩
              have hsound := SATCertificate.decodeFormula_sound hdec
              have hneg_eq : negXs = SATCertificate.unary (leadingTrues xs).length ++ [false, true] ++ body := by
                simp only [negXs, hbody, List.tail_cons]
                rw [hlead_rep xs]
                simp [SATCertificate.unary, List.append_assoc]
              rw [hneg_eq, encodeFormula] at hsound
              have hparse := congrArg SATCertificate.parseUnary hsound
              simp only [List.append_assoc, SATCertificate.parseUnary_append, Option.some.injEq,
                Prod.mk.injEq] at hparse
              rcases hparse with ⟨hn_eq, hb_eq⟩
              cases g with
              | falsum => simp [encodeBody] at hb_eq
              | conj _ _ => simp [encodeBody] at hb_eq
              | var _ => simp [encodeBody] at hb_eq
              | neg f' =>
                  simp only [encodeBody, List.cons_append, List.nil_append, List.cons.injEq,
                    true_and] at hb_eq
                  have hxs_enc : xs = encodeFormula f' := by
                    rw [hxs_eq, encodeFormula, hn_eq, hb_eq]
                  rw [hxs_enc, SATCertificate.decodeFormula_encodeFormula]; rfl
  · intro hsome
    cases hdec : decodeFormula xs with
    | none => rw [hdec] at hsome; simp at hsome
    | some p =>
        rcases p with ⟨n, f⟩
        have hxs : xs = encodeFormula f := SATCertificate.decodeFormula_sound hdec
        subst hxs
        have hlead : leadingTrues (encodeFormula f) = List.replicate n true := by
          have aux : ∀ k rest, leadingTrues (List.replicate k true ++ false :: rest) = List.replicate k true := by
            intro k; induction k with
            | zero => intro _; rfl
            | succ k ih =>
                intro rest
                simp only [List.replicate_succ, List.cons_append, leadingTrues]
                exact congrArg _ (ih rest)
          simpa [encodeFormula, SATCertificate.unary, List.append_assoc] using aux n (encodeBody f)
        have htail : dropUnaryW (leadingTrues (encodeFormula f)) (encodeFormula f) =
            false :: encodeBody f := by
          rw [dropUnaryW_eq, hlead, List.length_replicate]
          simp [encodeFormula, SATCertificate.unary, List.append_assoc]
        dsimp only [isValidFormulaW]
        rw [htail]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
          Bool.or_eq_true, beq_iff_eq]
        have hneg_eq : leadingTrues (encodeFormula f) ++ [false, false, true] ++ encodeBody f =
            encodeFormula (.neg f) := by
          rw [hlead]; simp [encodeFormula, SATCertificate.unary, encodeBody, List.append_assoc]
        rw [hneg_eq, evalFormulaWord_encodeFormula f [] (fun _ => false) (fun _ => rfl),
          evalFormulaWord_encodeFormula (.neg f) [] (fun _ => false) (fun _ => rfl)]
        cases h : f.eval (fun _ => false) with
        | true => left; rfl
        | false => right; simp [Formula.eval, h]

end PNP.CH89EnumerativeCountingAndSharpPCore

