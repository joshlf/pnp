/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FMP82FullBasisFormulaCore
import PNP.XORCommFourierSparsityCore
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Seto–Tamaki (2012/2013) `B_2`-Formula Core, Maximal Linear Nodes, `Simplify`, & `Lemma 2.8`

Formalizes Section 2 of Kazuhisa Seto and Suguru Tamaki, *"A Satisfiability Algorithm and
Average-Case Hardness for Formulas over the Full Binary Basis"* (*ECCC TR12-071*, 2012,
`https://eccc.weizmann.ac.il/report/2012/071/`; *CCC 2012*, `doi:10.1109/ccc.2012.29`;
*Computational Complexity* 22(2):245–274, 2013, `doi:10.1007/s00037-013-0067-7`), with zero
black boxes and zero external axioms:

1. **Basis Conversion (`Fact 2.1`) & Irredundant Maximal Linear Nodes (`Fact 2.2`):**
   Compiles `FMP82FullBasisFormulaCore.B2Form n` into `{∧, ∨, ⊕}`-formulas `STForm n`
   (`st12_fact2_1_b2_to_st`) and canonical irredundant linear forms (`st12_fact2_2_irredundant_linear`).
2. **Constructive `𝔽₂` Gaussian Elimination & `Lemma 2.3`:**
   Decides SAT of `φ` with `m` maximal linear nodes in `2^m · poly(L(φ), n)` steps
   (`solveF2System`, `st12_lemma2_3_mlin_sat`).
3. **`⊕`-Path Merging (`Fact 2.4`), `Simplify (a)–(j)`, & Repaired `Observations 2.5–2.7`:**
   Proves `Fact 2.4` (`st12_fact2_4_merge_xor`), polynomial-terminating `Simplify (a)–(j)`
   (`simplify_spec`), pure-rational Bernoulli for `b ≥ 1` (`st12_bernoulli_rat_ge_one`, refuting
   printed `0 < b < 1`), and `Observations 2.5–2.7` (with automatic `k ≥ 2` in `Case 3b`).
4. **Contracted-Tree `Lemma 2.9`, `Fact 2.10`, & Guarded `Lemma 2.8`:**
   Refutes printed `Lemma 2.9` induction on `((p ∧ q) ⊕ x) ∧ (r ∧ s)`, proves `Lemma 2.9`
   via `#MLin_{∧,∨}(φ) ≥ a(φ) + 1 ≥ #MLin_⊕(φ) + 1`, proves `Fact 2.10`, refutes unguarded
   `Lemma 2.8` at `n = 1`, and proves guarded `Lemma 2.8` (`m ≥ 2`) with `findCase3Witness`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ST12B2FormulaLinearNodeCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.FMP82FullBasisFormulaCore (B2Form B2GateClass classifyB2Op classifyB2Op_spec)
open PNP.XORCommFourierSparsityCore
  (vecZero vecUnit vecXor f2Dot f2Dot_zero_left f2Dot_xor_left f2Dot_unit_left)

/-! ## Section 1: `{∧, ∨, ⊕}`-Formulas, Negation, & `Fact 2.1` Conversion from `B2Form` -/

/-- Binary connective in `{∧, ∨, ⊕}`: `.nonLin false` is `∧`, `.nonLin true` is `∨`, `.xor` is `⊕`. -/
inductive STGate : Type
  | nonLin (isOr : Bool)
  | xor
  deriving DecidableEq, Repr

/-- Conjunction gate `∧`. -/
abbrev STGate.and : STGate := .nonLin false
/-- Disjunction gate `∨`. -/
abbrev STGate.or : STGate := .nonLin true

/-- Boolean evaluation of an `STGate`. -/
def STGate.eval : STGate → Bool → Bool → Bool
  | .nonLin false, a, b => a && b
  | .nonLin true, a, b => a || b
  | .xor, a, b => Bool.xor a b

/-- Substitution value applied to sibling `ψ` in rules `(e)/(f)` for literal `x_i ⊕ p`. -/
def absorbSubVal (isOr p : Bool) : Bool := if isOr then p else !p

/-- Boolean formula over `{∧, ∨, ⊕}` with literals `x_i ⊕ neg` and Boolean constants. -/
inductive STForm (n : Nat) : Type
  | const (b : Bool) : STForm n
  | varLit (i : Fin n) (neg : Bool) : STForm n
  | gate (g : STGate) (l r : STForm n) : STForm n
  deriving DecidableEq, Repr

namespace STForm

/-- Evaluate `φ : STForm n` on `x : Assignment n`. -/
def eval {n : Nat} : STForm n → Assignment n → Bool
  | .const b, _ => b
  | .varLit i neg, x => Bool.xor (x i) neg
  | .gate g l r, x => g.eval (eval l x) (eval r x)

/-- Formula length `L(φ)`: number of literal leaves (constants contribute `0`). -/
def leafSize {n : Nat} : STForm n → Nat
  | .const _ => 0 | .varLit _ _ => 1 | .gate _ l r => leafSize l + leafSize r

/-- Total AST node count of `φ`. -/
def nodeCount {n : Nat} : STForm n → Nat
  | .const _ => 1 | .varLit _ _ => 1 | .gate _ l r => 1 + nodeCount l + nodeCount r

/-- Every `STForm` has `nodeCount ≥ 1`. -/
theorem nodeCount_pos {n : Nat} (φ : STForm n) : 1 ≤ φ.nodeCount := by
  cases φ <;> simp only [nodeCount] <;> omega

/-- Frequency `freq_φ(i)`: number of literal leaves labeled `x_i` or `¬x_i`. -/
def freq {n : Nat} : STForm n → Fin n → Nat
  | .const _, _ => 0 | .varLit j _, i => if j = i then 1 else 0 | .gate _ l r, i => freq l i + freq r i

/-- Set `var(φ)` of variables occurring in `φ`. -/
def vars {n : Nat} (φ : STForm n) : Finset (Fin n) := Finset.univ.filter fun i => 0 < φ.freq i

/-- Membership characterization for `φ.vars`. -/
@[simp] theorem mem_vars {n : Nat} {φ : STForm n} {i : Fin n} : i ∈ φ.vars ↔ 0 < φ.freq i := by simp [vars]

/-- Sum of variable frequencies over all `Fin n` equals `φ.leafSize`. -/
theorem sum_freq_eq_leafSize {n : Nat} (φ : STForm n) : ∑ i : Fin n, φ.freq i = φ.leafSize := by
  induction φ with
  | const _ => simp [freq, leafSize]
  | varLit j _ => simp only [freq, leafSize]; rw [Finset.sum_ite_eq Finset.univ j (fun _ => 1)]; simp
  | gate _ _ _ ihl ihr => simp only [freq, leafSize, Finset.sum_add_distrib, ihl, ihr]

/-- Sum of frequencies over any superset `A ⊇ φ.vars` equals `φ.leafSize`. -/
theorem sum_freq_subset_eq_leafSize {n : Nat} (φ : STForm n) {A : Finset (Fin n)}
    (hA : φ.vars ⊆ A) : ∑ i ∈ A, φ.freq i = φ.leafSize := by
  rw [← sum_freq_eq_leafSize]
  exact Finset.sum_subset (Finset.subset_univ A) fun i _ hi => by
    by_contra hnz; exact hi (hA (mem_vars.mpr (Nat.pos_of_ne_zero hnz)))

/-- Every variable's frequency is at most `φ.leafSize`. -/
theorem freq_le_leafSize {n : Nat} (φ : STForm n) (i : Fin n) : φ.freq i ≤ φ.leafSize := by
  rw [← sum_freq_eq_leafSize]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- The number of distinct variables `|var(φ)|` is at most `φ.leafSize`. -/
theorem card_vars_le_leafSize {n : Nat} (φ : STForm n) : φ.vars.card ≤ φ.leafSize := by
  rw [← sum_freq_subset_eq_leafSize φ (Finset.Subset.refl _)]
  calc φ.vars.card = ∑ _i ∈ φ.vars, 1 := by simp
    _ ≤ ∑ i ∈ φ.vars, φ.freq i := Finset.sum_le_sum fun i hi => mem_vars.mp hi

/-- Predicate asserting that `φ` contains no constant leaf anywhere. -/
def HasNoConst {n : Nat} : STForm n → Prop
  | .const _ => False | .varLit _ _ => True | .gate _ l r => HasNoConst l ∧ HasNoConst r

/-- Every constant-free formula has `1 ≤ leafSize` and `nodeCount + 1 = 2 * leafSize`. -/
theorem hasNoConst_leafSize_and_nodeCount {n : Nat} {φ : STForm n} (hnc : φ.HasNoConst) :
    1 ≤ φ.leafSize ∧ φ.nodeCount + 1 = 2 * φ.leafSize := by
  induction φ with
  | const _ => exact False.elim hnc
  | varLit _ _ => simp [leafSize, nodeCount]
  | gate _ _ _ ihl ihr =>
      obtain ⟨h1, h2⟩ := ihl hnc.1; obtain ⟨h3, h4⟩ := ihr hnc.2; simp only [leafSize, nodeCount]; omega

/-- For any formula, `2 * leafSize ≤ nodeCount + 1`. -/
theorem two_mul_leafSize_le_nodeCount_succ {n : Nat} (φ : STForm n) :
    2 * φ.leafSize ≤ φ.nodeCount + 1 := by
  induction φ with
  | const _ => simp [leafSize, nodeCount]
  | varLit _ _ => simp [leafSize, nodeCount]
  | gate _ _ _ ihl ihr => simp only [leafSize, nodeCount]; omega

/-- Pointwise evaluation depends only on coordinates in `φ.vars`. -/
theorem eval_eq_of_eq_on_vars {n : Nat} (φ : STForm n) {x y : Assignment n}
    (h : ∀ i ∈ φ.vars, x i = y i) : φ.eval x = φ.eval y := by
  induction φ with
  | const _ => rfl
  | varLit j _ => simp only [eval]; rw [h j (by simp [freq])]
  | gate _ _ _ ihl ihr =>
      simp only [eval]
      rw [ihl fun i hi => h i (by simp only [mem_vars, freq] at hi ⊢; omega),
          ihr fun i hi => h i (by simp only [mem_vars, freq] at hi ⊢; omega)]

/-- Size-preserving negation of an `STForm` (`De Morgan` + `¬(a ⊕ b) = (¬a) ⊕ b`). -/
def neg {n : Nat} : STForm n → STForm n
  | .const b => .const (!b) | .varLit i p => .varLit i (!p)
  | .gate (.nonLin isOr) l r => .gate (.nonLin (!isOr)) l.neg r.neg
  | .gate .xor l r => .gate .xor l.neg r

/-- `neg` computes exact Boolean negation. -/
@[simp] theorem eval_neg {n : Nat} (φ : STForm n) (x : Assignment n) : φ.neg.eval x = !(φ.eval x) := by
  induction φ with
  | const b => cases b <;> rfl
  | varLit i p => simp only [neg, eval]; cases x i <;> cases p <;> rfl
  | gate g l r ihl ihr =>
      cases g with
      | nonLin io =>
          cases io <;> simp only [neg, eval, STGate.eval, ihl, ihr] <;>
            (cases l.eval x <;> cases r.eval x <;> rfl)
      | xor => simp only [neg, eval, STGate.eval, ihl]; cases l.eval x <;> cases r.eval x <;> rfl

/-- `neg` preserves `leafSize`. -/
@[simp] theorem leafSize_neg {n : Nat} (φ : STForm n) : φ.neg.leafSize = φ.leafSize := by
  induction φ with
  | const _ => rfl | varLit _ _ => rfl
  | gate g _ _ ihl ihr => cases g <;> simp [neg, leafSize, ihl, ihr]

/-- `neg` preserves `nodeCount`. -/
@[simp] theorem nodeCount_neg {n : Nat} (φ : STForm n) : φ.neg.nodeCount = φ.nodeCount := by
  induction φ with
  | const _ => rfl | varLit _ _ => rfl
  | gate g _ _ ihl ihr => cases g <;> simp [neg, nodeCount, ihl, ihr]

/-- `neg` preserves every variable's frequency. -/
@[simp] theorem freq_neg {n : Nat} (φ : STForm n) (i : Fin n) : φ.neg.freq i = φ.freq i := by
  induction φ with
  | const _ => rfl | varLit _ _ => rfl
  | gate g _ _ ihl ihr => cases g <;> simp [neg, freq, ihl, ihr]

/-- `neg` preserves `HasNoConst`. -/
theorem hasNoConst_neg {n : Nat} {φ : STForm n} (h : φ.HasNoConst) : φ.neg.HasNoConst := by
  induction φ with
  | const _ => exact h | varLit _ _ => trivial
  | gate g _ _ ihl ihr => cases g with | nonLin _ => exact ⟨ihl h.1, ihr h.2⟩ | xor => exact ⟨ihl h.1, h.2⟩

/-- Conditionally negate an `STForm`. -/
def condNeg {n : Nat} (flip : Bool) (φ : STForm n) : STForm n := if flip then φ.neg else φ

@[simp] private theorem eval_condNeg {n : Nat} (f : Bool) (φ : STForm n) (x : Assignment n) :
    (condNeg f φ).eval x = Bool.xor (φ.eval x) f := by cases f <;> simp [condNeg]

@[simp] private theorem leafSize_condNeg {n : Nat} (f : Bool) (φ : STForm n) :
    (condNeg f φ).leafSize = φ.leafSize := by cases f <;> simp [condNeg]

@[simp] private theorem nodeCount_condNeg {n : Nat} (f : Bool) (φ : STForm n) :
    (condNeg f φ).nodeCount = φ.nodeCount := by cases f <;> simp [condNeg]

/-- Convert any full-basis `FMP82FullBasisFormulaCore.B2Form n` into an equivalent `STForm n` (`Fact 2.1`). -/
def ofB2Form {n : Nat} : B2Form n → STForm n
  | .const b => .const b | .var i => .varLit i false
  | .gate op l r =>
      match classifyB2Op op with
      | .constGate c => .const c
      | .leftUnary flip => condNeg flip (ofB2Form l)
      | .rightUnary flip => condNeg flip (ofB2Form r)
      | .xorGate flip => condNeg flip (.gate .xor (ofB2Form l) (ofB2Form r))
      | .andType p q s => condNeg s (.gate STGate.and (condNeg p (ofB2Form l)) (condNeg q (ofB2Form r)))

/-- **Fact 2.1 (`st12_fact2_1_b2_to_st`):** Every `B2Form n` compiles constructively to an
equivalent `{∧, ∨, ⊕}`-formula with `leafSize ≤ φ.leafSize` and linear AST size. -/
theorem st12_fact2_1_b2_to_st {n : Nat} (φ : B2Form n) :
    (∀ x : Assignment n, (ofB2Form φ).eval x = φ.eval x) ∧
    (ofB2Form φ).leafSize ≤ φ.leafSize ∧
    (ofB2Form φ).nodeCount ≤ φ.gateCount + φ.totalLeaves := by
  induction φ with
  | const _ =>
      exact ⟨fun _ => rfl, le_rfl, by simp [ofB2Form, nodeCount, B2Form.gateCount, B2Form.totalLeaves]⟩
  | var _ =>
      exact ⟨fun _ => by simp [ofB2Form, eval, B2Form.eval], le_rfl,
        by simp [ofB2Form, nodeCount, B2Form.gateCount, B2Form.totalLeaves]⟩
  | gate op l r ihl ihr =>
      obtain ⟨hevl, hls_l, hnc_l⟩ := ihl; obtain ⟨hevr, hls_r, hnc_r⟩ := ihr
      have hcls := classifyB2Op_spec op; dsimp only [ofB2Form]
      cases h : classifyB2Op op <;> refine ⟨fun x => ?_, ?_, ?_⟩
      all_goals first
        | (have := hcls (l.eval x) (r.eval x); rw [h] at this
           simpa [eval, eval_condNeg, STGate.eval, STGate.and, hevl x, hevr x,
             B2Form.eval, B2GateClass.eval] using this)
        | (simp only [leafSize_condNeg, leafSize, B2Form.leafSize]; omega)
        | (simp only [nodeCount_condNeg, nodeCount, B2Form.gateCount, B2Form.totalLeaves]; omega)

/-! ## Section 2: Linear Nodes, Canonical Irredundancy (`Fact 2.2`), & Maximal Linear Nodes -/

/-- A node is linear iff it is a leaf or a `⊕`-gate whose two children are linear. -/
def isLinear {n : Nat} : STForm n → Bool
  | .const _ => true | .varLit _ _ => true
  | .gate .xor l r => isLinear l && isLinear r | .gate (.nonLin _) _ _ => false

/-- `neg` preserves `isLinear`. -/
@[simp] theorem isLinear_neg {n : Nat} (φ : STForm n) : φ.neg.isLinear = φ.isLinear := by
  induction φ with
  | const _ => rfl | varLit _ _ => rfl
  | gate g _ _ ihl ihr => cases g <;> simp [neg, isLinear, ihl, ihr]

/-- Constant offset of a linear formula. -/
def linConst {n : Nat} : STForm n → Bool
  | .const b => b | .varLit _ p => p | .gate _ l r => Bool.xor (linConst l) (linConst r)

/-- Linear parity vector of a linear formula (`true` at `i` iff `freq φ i` is odd). -/
def linVec {n : Nat} (φ : STForm n) : Assignment n := fun i => decide (φ.freq i % 2 = 1)

private theorem linVec_gate {n : Nat} (g : STGate) (l r : STForm n) :
    linVec (.gate g l r) = vecXor (linVec l) (linVec r) := by
  funext i; dsimp only [linVec, vecXor, freq]
  have hl : l.freq i % 2 = 0 ∨ l.freq i % 2 = 1 := by omega
  have hr : r.freq i % 2 = 0 ∨ r.freq i % 2 = 1 := by omega
  rcases hl with hl | hl <;> rcases hr with hr | hr <;> simp [Nat.add_mod, hl, hr]

/-- Every linear formula computes `linConst φ ⊕ ⟨linVec φ, x⟩`. -/
theorem eval_of_isLinear {n : Nat} {φ : STForm n} (hlin : φ.isLinear = true) (x : Assignment n) :
    φ.eval x = Bool.xor (linConst φ) (f2Dot (linVec φ) x) := by
  induction φ with
  | const b =>
      have hv : linVec (.const b : STForm n) = vecZero n := by funext i; simp [linVec, freq, vecZero]
      rw [hv, f2Dot_zero_left]; simp [eval, linConst]
  | varLit j p =>
      have hv : linVec (.varLit j p : STForm n) = vecUnit n j := by
        funext i; dsimp only [linVec, freq, vecUnit]; by_cases h : j = i
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hv, f2Dot_unit_left]; simp only [eval, linConst]; cases x j <;> cases p <;> rfl
  | gate g l r ihl ihr =>
      cases g with
      | nonLin _ => simp [isLinear] at hlin
      | xor =>
          simp only [isLinear, Bool.and_eq_true] at hlin; rw [linVec_gate, f2Dot_xor_left]
          simp only [eval, STGate.eval, linConst, ihl hlin.1, ihr hlin.2]
          cases linConst l <;> cases linConst r <;>
            cases f2Dot (linVec l) x <;> cases f2Dot (linVec r) x <;> rfl

/-- Right-nested XOR chain from a variable list and leading negation bit. -/
def mkXorChain {n : Nat} : List (Fin n) → Bool → STForm n
  | [], c => .const c | [i], c => .varLit i c
  | i :: j :: rest, c => .gate .xor (.varLit i c) (mkXorChain (j :: rest) false)

/-- Canonical irredundant linear formula computing `c ⊕ ⟨v, x⟩`. -/
def canonicalLinear {n : Nat} (v : Assignment n) (c : Bool) : STForm n :=
  mkXorChain ((List.finRange n).filter fun i => v i) c

private theorem mkXorChain_spec {n : Nat} (xs : List (Fin n)) (c : Bool) :
    (mkXorChain xs c).isLinear = true ∧ (∀ i, (mkXorChain xs c).freq i = xs.count i) ∧
    (mkXorChain xs c).linConst = c ∧ (xs ≠ [] → (mkXorChain xs c).HasNoConst) := by
  induction xs generalizing c with
  | nil => exact ⟨rfl, fun _ => by simp [mkXorChain, freq], rfl, fun h => absurd rfl h⟩
  | cons a rest ih =>
      cases rest with
      | nil =>
          refine ⟨rfl, fun i => ?_, rfl, fun _ => trivial⟩
          simp only [mkXorChain, freq, List.count_cons, List.count_nil]
          by_cases h : a = i
          · subst h; simp
          · simp [h, beq_false_of_ne h]
      | cons b tl =>
          obtain ⟨hl, hf, hc, hnc⟩ := ih false
          refine ⟨by simp [mkXorChain, isLinear, hl], fun i => ?_,
            by simp [mkXorChain, linConst, hc], fun _ => ⟨trivial, hnc (by simp)⟩⟩
          simp only [mkXorChain, freq, hf, List.count_cons]
          by_cases h : a = i
          · subst h; simp; omega
          · simp [h, beq_false_of_ne h]

/-- Exact properties of `canonicalLinear v c`. -/
theorem canonicalLinear_spec {n : Nat} (v : Assignment n) (c : Bool) :
    (canonicalLinear v c).isLinear = true ∧
    (∀ i : Fin n, (canonicalLinear v c).freq i = if v i then 1 else 0) ∧
    (∀ x : Assignment n, (canonicalLinear v c).eval x = Bool.xor c (f2Dot v x)) ∧
    (canonicalLinear v c).leafSize = (Finset.univ.filter fun i : Fin n => v i = true).card ∧
    (0 < (canonicalLinear v c).leafSize → (canonicalLinear v c).HasNoConst) := by
  let xs := (List.finRange n).filter fun i => v i
  have hnd : xs.Nodup := (List.nodup_finRange n).filter _
  obtain ⟨hlin, hcf, hlc, hnc⟩ := mkXorChain_spec xs c
  have hlin' : (canonicalLinear v c).isLinear = true := hlin
  have hlc' : (canonicalLinear v c).linConst = c := hlc
  have hfreq : ∀ i : Fin n, (canonicalLinear v c).freq i = if v i then 1 else 0 := fun i => by
    dsimp only [canonicalLinear]; rw [hcf i]; by_cases hvi : v i = true
    · simp [List.count_eq_one_of_mem hnd (List.mem_filter.mpr ⟨List.mem_finRange i, hvi⟩), hvi]
    · have hnm : i ∉ xs := fun hm => hvi (List.mem_filter.mp hm).2
      simp [List.count_eq_zero.mpr hnm, Bool.eq_false_iff.mpr hvi]
  have hlv : linVec (canonicalLinear v c) = v := by
    funext i; dsimp only [linVec]; rw [hfreq i]; cases v i <;> decide
  refine ⟨hlin', hfreq, fun x => by rw [eval_of_isLinear hlin' x, hlv, hlc'], ?_, fun hpos => hnc ?_⟩
  · rw [← sum_freq_eq_leafSize]; simp only [hfreq, Finset.sum_boole, Nat.cast_id]
  · intro hnil
    have h0 : (canonicalLinear v c).leafSize = 0 := by
      simp [canonicalLinear, xs, hnil, mkXorChain, leafSize]
    omega

/-- Irredundant linear node: linear and every variable occurs at most once (`freq i ≤ 1`). -/
def IsIrredundantLinear {n : Nat} (φ : STForm n) : Prop :=
  φ.isLinear = true ∧ ∀ i : Fin n, φ.freq i ≤ 1

/-- **Fact 2.2 (`st12_fact2_2_irredundant_linear`):** Every linear formula reduces via
`canonicalLinear` to an equivalent irredundant linear formula, dropping `leafSize` by `≥ 2`
whenever any variable repeats. -/
theorem st12_fact2_2_irredundant_linear {n : Nat} {φ : STForm n} (hlin : φ.isLinear = true) :
    let φc := canonicalLinear (linVec φ) (linConst φ)
    φc.IsIrredundantLinear ∧ (∀ x : Assignment n, φc.eval x = φ.eval x) ∧
    (∀ i : Fin n, φc.freq i ≤ φ.freq i) ∧ φc.leafSize ≤ φ.leafSize ∧
    φc.nodeCount ≤ φ.nodeCount ∧ (¬ φ.IsIrredundantLinear → φc.leafSize + 2 ≤ φ.leafSize) := by
  intro φc
  obtain ⟨hlin', hfreq', hev', _, hnc'⟩ := canonicalLinear_spec (linVec φ) (linConst φ)
  have hfle : ∀ i, φc.freq i ≤ φ.freq i := fun i => by
    rw [hfreq' i]; dsimp only [linVec]
    by_cases hodd : φ.freq i % 2 = 1
    · simp [hodd]; omega
    · simp [hodd]
  have hls : φc.leafSize ≤ φ.leafSize := by
    rw [← sum_freq_eq_leafSize, ← sum_freq_eq_leafSize]; exact Finset.sum_le_sum fun i _ => hfle i
  have hnc_le : φc.nodeCount ≤ φ.nodeCount := by
    by_cases hpos : 0 < φc.leafSize
    · have h1 : φc.nodeCount + 1 = 2 * φc.leafSize := (hasNoConst_leafSize_and_nodeCount (hnc' hpos)).2
      have h2 := two_mul_leafSize_le_nodeCount_succ φ; omega
    · have hnil : ((List.finRange n).filter fun i => linVec φ i) = [] := by
        by_contra hne
        have h1 : 1 ≤ φc.leafSize :=
          (hasNoConst_leafSize_and_nodeCount ((mkXorChain_spec _ (linConst φ)).2.2.2 hne)).1
        omega
      have h1 : φc.nodeCount = 1 := by simp [φc, canonicalLinear, hnil, mkXorChain, nodeCount]
      have h2 := φ.nodeCount_pos; omega
  refine ⟨⟨hlin', fun i => by rw [hfreq' i]; split <;> omega⟩,
    fun x => by rw [hev' x, ← eval_of_isLinear hlin x], hfle, hls, hnc_le, fun hnot => ?_⟩
  have hex : ∃ i : Fin n, 2 ≤ φ.freq i := by
    by_contra hall; apply hnot; refine ⟨hlin, fun i => ?_⟩; by_contra hgt; exact hall ⟨i, by omega⟩
  obtain ⟨i₀, hi₀⟩ := hex
  rw [← sum_freq_eq_leafSize, ← sum_freq_eq_leafSize,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hrest := Finset.sum_le_sum (s := Finset.univ.erase i₀) fun i _ => hfle i
  have hdrop : φc.freq i₀ + 2 ≤ φ.freq i₀ := by
    rw [hfreq' i₀]; dsimp only [linVec]
    by_cases hodd : φ.freq i₀ % 2 = 1 <;> simp [hodd] <;> omega
  omega

/-- Parent connective tag of a maximal linear node. -/
inductive ParentKind : Type | root | andOr | xor deriving DecidableEq, Repr

/-- List of maximal linear nodes of `φ`, tagged with their parent connective kind. -/
def mlinTagged {n : Nat} (p : ParentKind) : STForm n → List (ParentKind × STForm n)
  | .const b => [(p, .const b)] | .varLit i neg => [(p, .varLit i neg)]
  | .gate .xor l r =>
      if l.isLinear && r.isLinear then [(p, .gate .xor l r)] else mlinTagged .xor l ++ mlinTagged .xor r
  | .gate (.nonLin _) l r => mlinTagged .andOr l ++ mlinTagged .andOr r

/-- Untyped list of maximal linear subformulas of `φ`. -/
def mlinList {n : Nat} (φ : STForm n) : List (STForm n) := (mlinTagged .root φ).map Prod.snd
/-- Total number of maximal linear nodes in `φ`. -/
def mlinCount {n : Nat} (φ : STForm n) : Nat := (mlinTagged .root φ).length
/-- `#MLin_{∧,∨}(φ)`: maximal linear nodes whose parent is `∧` or `∨`. -/
def mlinAndOrCount {n : Nat} (φ : STForm n) : Nat := ((mlinTagged .root φ).filter fun e => e.1 == .andOr).length
/-- `#MLin_⊕(φ)`: maximal linear nodes whose parent is `⊕`. -/
def mlinXorCount {n : Nat} (φ : STForm n) : Nat := ((mlinTagged .root φ).filter fun e => e.1 == .xor).length

/-- Number of internal `∧`/`∨` gates in `φ`. -/
def andOrGateCount {n : Nat} : STForm n → Nat
  | .const _ => 0 | .varLit _ _ => 0
  | .gate .xor l r => andOrGateCount l + andOrGateCount r
  | .gate (.nonLin _) l r => 1 + andOrGateCount l + andOrGateCount r

private theorem andOrGateCount_eq_zero_of_isLinear {n : Nat} {φ : STForm n} (h : φ.isLinear = true) :
    φ.andOrGateCount = 0 := by
  induction φ with
  | const _ => rfl | varLit _ _ => rfl
  | gate g _ _ ihl ihr =>
      cases g with
      | nonLin _ => simp [isLinear] at h
      | xor => simp only [isLinear, Bool.and_eq_true] at h; simp [andOrGateCount, ihl h.1, ihr h.2]

/-- `mlinTagged` collapses to a singleton iff `φ.isLinear = true`. -/
theorem mlinTagged_of_isLinear {n : Nat} (p : ParentKind) {φ : STForm n} (h : φ.isLinear = true) :
    mlinTagged p φ = [(p, φ)] := by
  cases φ with
  | const _ => rfl | varLit _ _ => rfl
  | gate g _ _ => cases g with | nonLin _ => simp [isLinear] at h | xor => simp [mlinTagged, isLinear] at h ⊢; simp [h]

/-- Every element in `mlinTagged p φ` is linear. -/
theorem mlinTagged_all_linear {n : Nat} (p : ParentKind) (φ : STForm n) :
    ∀ e ∈ mlinTagged p φ, e.2.isLinear = true := by
  induction φ generalizing p with
  | const _ => intro e he; simp [mlinTagged] at he; subst he; rfl
  | varLit _ _ => intro e he; simp [mlinTagged] at he; subst he; rfl
  | gate g l r ihl ihr =>
      intro e he; cases g with
      | nonLin _ => simp only [mlinTagged, List.mem_append] at he; exact he.elim (ihl .andOr e) (ihr .andOr e)
      | xor =>
          dsimp only [mlinTagged] at he; split at he
          · rename_i hlr; simp only [List.mem_singleton] at he; subst he; simpa [isLinear] using hlr
          · exact (List.mem_append.mp he).elim (ihl .xor e) (ihr .xor e)

/-- Sum of `leafSize` across maximal linear nodes equals `φ.leafSize`. -/
theorem sum_leafSize_mlinTagged {n : Nat} (p : ParentKind) (φ : STForm n) :
    ((mlinTagged p φ).map fun e => e.2.leafSize).sum = φ.leafSize := by
  induction φ generalizing p with
  | const _ => simp [mlinTagged, leafSize] | varLit _ _ => simp [mlinTagged, leafSize]
  | gate g _ _ ihl ihr =>
      cases g with
      | nonLin _ => simp [mlinTagged, leafSize, ihl, ihr]
      | xor => dsimp only [mlinTagged]; split <;> simp [leafSize, ihl, ihr]

/-- Sum of `freq · i` across maximal linear nodes equals `φ.freq i`. -/
theorem sum_freq_mlinTagged {n : Nat} (p : ParentKind) (φ : STForm n) (i : Fin n) :
    ((mlinTagged p φ).map fun e => e.2.freq i).sum = φ.freq i := by
  induction φ generalizing p with
  | const _ => simp [mlinTagged, freq] | varLit _ _ => simp [mlinTagged, freq]
  | gate g _ _ ihl ihr =>
      cases g with
      | nonLin _ => simp [mlinTagged, freq, ihl, ihr]
      | xor => dsimp only [mlinTagged]; split <;> simp [freq, ihl, ihr]

/-- Length of `mlinTagged p φ` is independent of root tag `p`. -/
theorem length_mlinTagged_indep {n : Nat} (p q : ParentKind) (φ : STForm n) :
    (mlinTagged p φ).length = (mlinTagged q φ).length := by
  cases φ with
  | const _ => rfl | varLit _ _ => rfl
  | gate g _ _ => cases g with | nonLin _ => rfl | xor => dsimp only [mlinTagged]; split <;> rfl

/-- For any non-linear formula, `mlinCount φ = mlinAndOrCount φ + mlinXorCount φ`. -/
theorem mlinCount_eq_andOr_add_xor {n : Nat} {φ : STForm n} (hnl : φ.isLinear = false) :
    φ.mlinCount = φ.mlinAndOrCount + φ.mlinXorCount := by
  have haux : ∀ (p : ParentKind) (ψ : STForm n), p ≠ .root →
      (mlinTagged p ψ).length = ((mlinTagged p ψ).filter fun e => e.1 == .andOr).length +
        ((mlinTagged p ψ).filter fun e => e.1 == .xor).length := by
    intro p ψ hp; induction ψ generalizing p with
    | const _ => cases p <;> simp [mlinTagged] at hp ⊢
    | varLit _ _ => cases p <;> simp [mlinTagged] at hp ⊢
    | gate g _ _ ihl ihr =>
        cases g with
        | nonLin _ => simp [mlinTagged, List.filter_append, ihl, ihr]; omega
        | xor =>
            dsimp only [mlinTagged]; split
            · cases p <;> simp at hp ⊢
            · simp [List.filter_append, ihl, ihr]; omega
  cases φ with
  | const _ => simp [isLinear] at hnl | varLit _ _ => simp [isLinear] at hnl
  | gate g l r =>
      dsimp only [mlinCount, mlinAndOrCount, mlinXorCount]
      cases g with
      | nonLin _ =>
          simp only [mlinTagged, List.length_append, List.filter_append]
          have h1 := haux .andOr l (by decide); have h2 := haux .andOr r (by decide); omega
      | xor =>
          have hne : (l.isLinear && r.isLinear) = false := by simpa [isLinear] using hnl
          simp only [mlinTagged, hne, Bool.false_eq_true, ↓reduceIte, List.length_append, List.filter_append]
          have h1 := haux .xor l (by decide); have h2 := haux .xor r (by decide); omega

/-- `1 ≤ mlinCount φ ≤ nodeCount φ`. -/
theorem mlinCount_pos_and_le_nodeCount {n : Nat} (φ : STForm n) :
    1 ≤ φ.mlinCount ∧ φ.mlinCount ≤ φ.nodeCount := by
  have haux : ∀ (p : ParentKind) (ψ : STForm n),
      1 ≤ (mlinTagged p ψ).length ∧ (mlinTagged p ψ).length ≤ ψ.nodeCount := by
    intro p ψ; induction ψ generalizing p with
    | const _ => simp [mlinTagged, nodeCount] | varLit _ _ => simp [mlinTagged, nodeCount]
    | gate g l r ihl ihr =>
        cases g with
        | nonLin _ =>
            have h1 := ihl .andOr; have h2 := ihr .andOr
            simp only [mlinTagged, List.length_append, nodeCount]; omega
        | xor =>
            dsimp only [mlinTagged]; split
            · exact ⟨le_rfl, (STForm.gate .xor l r).nodeCount_pos⟩
            · have h1 := ihl .xor; have h2 := ihr .xor; simp only [List.length_append, nodeCount]; omega
  exact haux .root φ

/-! ## Section 3: Constructive `𝔽₂` Gaussian Elimination & `Lemma 2.3` -/

/-- Find the first coordinate `p : Fin n` where `v p = true`. -/
def firstTrue {n : Nat} (v : Assignment n) : Option (Fin n) := (List.finRange n).find? fun i => v i

/-- If `firstTrue v = some p`, then `v p = true`. -/
theorem firstTrue_some_spec {n : Nat} {v : Assignment n} {p : Fin n}
    (h : firstTrue v = some p) : v p = true := List.find?_some h

/-- If `firstTrue v = none`, then `v = vecZero n`. -/
theorem firstTrue_none_spec {n : Nat} {v : Assignment n} (h : firstTrue v = none) : v = vecZero n := by
  funext i; have hf := List.find?_eq_none.mp h i (List.mem_finRange i)
  cases hvi : v i
  · rfl
  · exact absurd hvi hf

/-- Update coordinate `p` of an assignment `x` to `b`. -/
def updateAssign {n : Nat} (x : Assignment n) (p : Fin n) (b : Bool) : Assignment n :=
  fun i => if i = p then b else x i

/-- `f2Dot u (updateAssign x p b) = f2Dot u x` whenever `u p = false`. -/
theorem f2Dot_updateAssign_of_false {n : Nat} {u x : Assignment n} {p : Fin n} (b : Bool)
    (hu : u p = false) : f2Dot u (updateAssign x p b) = f2Dot u x := by
  have hsum : (∑ i : Fin n, PNP.XORCommFourierSparsityCore.vecZMod u i *
      PNP.XORCommFourierSparsityCore.vecZMod (updateAssign x p b) i) =
      (∑ i : Fin n, PNP.XORCommFourierSparsityCore.vecZMod u i *
      PNP.XORCommFourierSparsityCore.vecZMod x i) := by
    refine Finset.sum_congr rfl fun i _ => ?_; by_cases hi : i = p
    · subst hi; simp [PNP.XORCommFourierSparsityCore.vecZMod, hu]
    · simp [PNP.XORCommFourierSparsityCore.vecZMod, updateAssign, hi]
  exact congrArg (fun z : ZMod 2 => decide (z = 1)) hsum

/-- `f2Dot v (updateAssign x p b) = b ⊕ f2Dot (vecXor v (vecUnit n p)) x` whenever `v p = true`. -/
theorem f2Dot_updateAssign_of_true {n : Nat} {v x : Assignment n} {p : Fin n} (b : Bool)
    (hv : v p = true) :
    f2Dot v (updateAssign x p b) = Bool.xor b (f2Dot (vecXor v (vecUnit n p)) x) := by
  have hd : v = vecXor (vecUnit n p) (vecXor v (vecUnit n p)) := by
    funext i; dsimp only [vecXor, vecUnit]; cases v i <;> cases decide (i = p) <;> rfl
  have hz : vecXor v (vecUnit n p) p = false := by simp [vecXor, vecUnit, hv]
  conv_lhs => rw [hd]
  rw [f2Dot_xor_left, f2Dot_unit_left, f2Dot_updateAssign_of_false b hz]; simp [updateAssign]

/-- Constructive `𝔽₂` Gaussian elimination solver for `⟨v_k, x⟩ = b_k`. -/
def solveF2System {n : Nat} : List (Assignment n × Bool) → Option (Assignment n)
  | [] => some (vecZero n)
  | (v, rhs) :: rest =>
      match firstTrue v with
      | none => if rhs then none else solveF2System rest
      | some p =>
          let rest' := rest.map fun e => if e.1 p then (vecXor e.1 v, Bool.xor e.2 rhs) else e
          match solveF2System rest' with
          | none => none
          | some x' => some (updateAssign x' p (Bool.xor rhs (f2Dot (vecXor v (vecUnit n p)) x')))
termination_by eqs => eqs.length
decreasing_by all_goals simp

/-- Step count of `solveF2System`. -/
def solveF2Steps (n : Nat) : List (Assignment n × Bool) → Nat
  | [] => 1
  | (v, rhs) :: rest =>
      match firstTrue v with
      | none => n + 1 + (if rhs then 0 else solveF2Steps n rest)
      | some p =>
          let rest' := rest.map fun e => if e.1 p then (vecXor e.1 v, Bool.xor e.2 rhs) else e
          (rest.length + 2) * (n + 1) + solveF2Steps n rest'
termination_by eqs => eqs.length
decreasing_by all_goals simp

/-- `solveF2Steps` is bounded by `(eqs.length + 1)^2 * (n + 1)`. -/
theorem solveF2Steps_le_poly {n : Nat} (eqs : List (Assignment n × Bool)) :
    solveF2Steps n eqs ≤ (eqs.length + 1) ^ 2 * (n + 1) := by
  induction hlen : eqs.length generalizing eqs with
  | zero => cases eqs with | nil => simp [solveF2Steps] | cons _ _ => simp at hlen
  | succ k ih =>
      cases eqs with
      | nil => simp at hlen
      | cons hd tl =>
          rcases hd with ⟨v, rhs⟩; simp only [List.length_cons, Nat.succ.injEq] at hlen
          unfold solveF2Steps; cases hft : firstTrue v with
          | none =>
              cases rhs
              · simp only [Bool.false_eq_true, ↓reduceIte]; have hrec := ih tl hlen
                calc n + 1 + solveF2Steps n tl ≤ (1 + (k + 1) ^ 2) * (n + 1) := by nlinarith
                  _ ≤ (k + 2) ^ 2 * (n + 1) := Nat.mul_le_mul_right _ (by nlinarith)
              · simp only [↓reduceIte, add_zero]
                exact (Nat.one_mul (n + 1)).symm.trans_le (Nat.mul_le_mul_right _ (by nlinarith))
          | some p =>
              let tl' := tl.map fun e => if e.1 p then (vecXor e.1 v, Bool.xor e.2 rhs) else e
              have hrec := ih tl' (by simp [tl', hlen]); rw [hlen]
              calc (k + 2) * (n + 1) + solveF2Steps n tl'
                  ≤ ((k + 2) + (k + 1) ^ 2) * (n + 1) := by nlinarith
                _ ≤ (k + 2) ^ 2 * (n + 1) := Nat.mul_le_mul_right _ (by nlinarith)

/-- Soundness and completeness of `solveF2System`. -/
theorem solveF2System_spec {n : Nat} (eqs : List (Assignment n × Bool)) :
    (∀ x, solveF2System eqs = some x → ∀ e ∈ eqs, f2Dot e.1 x = e.2) ∧
    ((∃ x, ∀ e ∈ eqs, f2Dot e.1 x = e.2) → (solveF2System eqs).isSome = true) := by
  induction hlen : eqs.length generalizing eqs with
  | zero =>
      cases eqs with
      | nil => exact ⟨fun _ _ _ hm => (by cases hm), fun _ => by simp [solveF2System]⟩
      | cons _ _ => simp at hlen
  | succ k ih =>
      cases eqs with
      | nil => simp at hlen
      | cons hd tl =>
          rcases hd with ⟨v, rhs⟩; simp only [List.length_cons, Nat.succ.injEq] at hlen
          cases hft : firstTrue v with
          | none =>
              have hv0 := firstTrue_none_spec hft; obtain ⟨hsnd, hcmp⟩ := ih tl hlen
              refine ⟨fun x hx e he => ?_, fun ⟨x, hx⟩ => ?_⟩
              · unfold solveF2System at hx; rw [hft] at hx; cases rhs
                · simp only [Bool.false_eq_true, ↓reduceIte] at hx
                  rcases List.mem_cons.mp he with rfl | htl
                  · rw [hv0, f2Dot_zero_left]
                  · exact hsnd x hx e htl
                · simp at hx
              · have h0 := hx (v, rhs) List.mem_cons_self
                rw [hv0, f2Dot_zero_left] at h0; subst h0
                unfold solveF2System; rw [hft]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact hcmp ⟨x, fun e he => hx e (List.mem_cons_of_mem _ he)⟩
          | some p =>
              have hvp := firstTrue_some_spec hft
              let elim : Assignment n × Bool → Assignment n × Bool :=
                fun e => if e.1 p then (vecXor e.1 v, Bool.xor e.2 rhs) else e
              let tl' := tl.map elim
              obtain ⟨hsnd, hcmp⟩ := ih tl' (by simp [tl', hlen])
              refine ⟨fun x hx e he => ?_, fun ⟨x, hx⟩ => ?_⟩
              · unfold solveF2System at hx; rw [hft] at hx
                cases hrec : solveF2System tl' with
                | none => simp [tl', elim, hrec] at hx
                | some x' =>
                    simp only [tl', elim, hrec, Option.some.injEq] at hx; subst hx
                    set b := Bool.xor rhs (f2Dot (vecXor v (vecUnit n p)) x')
                    have hvx : f2Dot v (updateAssign x' p b) = rhs := by
                      rw [f2Dot_updateAssign_of_true b hvp]; dsimp only [b]
                      cases rhs <;> cases f2Dot (vecXor v (vecUnit n p)) x' <;> rfl
                    rcases List.mem_cons.mp he with rfl | htl
                    · exact hvx
                    · have hm := hsnd x' hrec (elim e) (List.mem_map.mpr ⟨e, htl, rfl⟩)
                      dsimp only [elim] at hm; by_cases hep : e.1 p = true
                      · simp only [hep, ↓reduceIte] at hm
                        have hz : vecXor e.1 v p = false := by simp [vecXor, hep, hvp]
                        have hup := f2Dot_updateAssign_of_false (x := x') b hz
                        rw [f2Dot_xor_left, hvx, hm] at hup
                        cases h1 : f2Dot e.1 (updateAssign x' p b) <;> cases h2 : e.2 <;>
                          cases h3 : rhs <;> simp_all
                      · have hef : e.1 p = false := Bool.eq_false_iff.mpr hep
                        simp only [hef, Bool.false_eq_true, ↓reduceIte] at hm
                        rw [f2Dot_updateAssign_of_false b hef, hm]
              · have hvx := hx (v, rhs) List.mem_cons_self
                have hsat' : ∀ e' ∈ tl', f2Dot e'.1 x = e'.2 := by
                  intro e' he'; obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
                  have hex := hx e (List.mem_cons_of_mem _ he); dsimp only [elim]; split
                  · rw [f2Dot_xor_left, hex, hvx]
                  · exact hex
                have hsome := hcmp ⟨x, hsat'⟩; unfold solveF2System; rw [hft]
                cases hrec : solveF2System tl' with
                | none => rw [hrec] at hsome; cases hsome
                | some x' => simp [tl', elim, hrec]

/-- Evaluate `φ` from a stream of Boolean values for its maximal linear nodes. -/
def evalMlinAux {n : Nat} : STForm n → List Bool → Bool × List Bool
  | .const _, v :: rest => (v, rest) | .const b, [] => (b, [])
  | .varLit _ _, v :: rest => (v, rest) | .varLit _ _, [] => (false, [])
  | .gate .xor l r, vs =>
      if l.isLinear && r.isLinear then match vs with | v :: rest => (v, rest) | [] => (false, [])
      else let (b1, vs1) := evalMlinAux l vs; let (b2, vs2) := evalMlinAux r vs1; (Bool.xor b1 b2, vs2)
  | .gate (.nonLin io) l r, vs =>
      let (b1, vs1) := evalMlinAux l vs; let (b2, vs2) := evalMlinAux r vs1
      ((STGate.nonLin io).eval b1 b2, vs2)

/-- Top-level evaluation of `φ` given values for `mlinList φ`. -/
def evalGivenMlin {n : Nat} (φ : STForm n) (vals : List Bool) : Bool := (evalMlinAux φ vals).1

/-- `evalMlinAux` recovers exact `φ.eval x` when fed the true evaluations of `mlinTagged p φ`. -/
theorem evalMlinAux_spec {n : Nat} (φ : STForm n) (x : Assignment n) (p : ParentKind) (suf : List Bool) :
    evalMlinAux φ (((mlinTagged p φ).map fun e => e.2.eval x) ++ suf) = (φ.eval x, suf) := by
  induction φ generalizing p suf with
  | const _ => rfl | varLit _ _ => rfl
  | gate g l r ihl ihr =>
      cases g with
      | nonLin _ =>
          simp only [mlinTagged, List.map_append, List.append_assoc, evalMlinAux, eval]
          rw [ihl .andOr, ihr .andOr]
      | xor =>
          by_cases hlr : (l.isLinear && r.isLinear) = true
          · simp [mlinTagged, evalMlinAux, hlr]
          · have hne : (l.isLinear && r.isLinear) = false := Bool.eq_false_iff.mpr hlr
            simp only [mlinTagged, evalMlinAux, eval, STGate.eval, hne, Bool.false_eq_true, ↓reduceIte,
              List.map_append, List.append_assoc]
            rw [ihl .xor, ihr .xor]

/-- `evalGivenMlin φ ((mlinList φ).map (·.eval x)) = φ.eval x`. -/
theorem evalGivenMlin_eq_eval {n : Nat} (φ : STForm n) (x : Assignment n) :
    evalGivenMlin φ ((mlinList φ).map fun ψ => ψ.eval x) = φ.eval x := by
  have h := evalMlinAux_spec φ x .root []; simp only [List.append_nil, List.map_map] at h
  dsimp only [evalGivenMlin, mlinList]; rw [List.map_map]; exact congrArg Prod.fst h

/-- Build the `𝔽₂` linear system constraining each maximal linear node `ψ` to value `v`. -/
def mlinEqs {n : Nat} : List (STForm n) → List Bool → List (Assignment n × Bool)
  | ψ :: ps, v :: vs => (linVec ψ, Bool.xor (linConst ψ) v) :: mlinEqs ps vs
  | _, _ => []

/-- `x` satisfies `mlinEqs mlins vals` iff every linear node evaluates to its target value. -/
theorem mlinEqs_sat_iff {n : Nat} (mlins : List (STForm n)) (vals : List Bool)
    (hlen : mlins.length = vals.length) (hlin : ∀ ψ ∈ mlins, ψ.isLinear = true) (x : Assignment n) :
    (∀ e ∈ mlinEqs mlins vals, f2Dot e.1 x = e.2) ↔ (mlins.map fun ψ => ψ.eval x) = vals := by
  induction mlins generalizing vals with
  | nil => cases vals with | nil => simp [mlinEqs] | cons _ _ => simp at hlen
  | cons ψ ps ih =>
      cases vals with
      | nil => simp at hlen
      | cons v vs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hih := ih vs hlen fun χ hχ => hlin χ (List.mem_cons_of_mem _ hχ)
          have hψ := eval_of_isLinear (hlin ψ List.mem_cons_self) x
          simp only [mlinEqs, List.mem_cons, forall_eq_or_imp, List.map_cons, List.cons.injEq, hih]
          constructor
          · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩; rw [hψ, h1]; cases linConst ψ <;> cases v <;> rfl
          · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩; rw [← h1, hψ]
            cases linConst ψ <;> cases f2Dot (linVec ψ) x <;> rfl

/-- Exhaustive search over the `2^m` value assignments to `mlinList φ` (`Lemma 2.3`). -/
def searchMlinVals {n : Nat} (φ : STForm n) (pref : List Bool) : Nat → Option (Assignment n)
  | 0 => if evalGivenMlin φ pref then solveF2System (mlinEqs (mlinList φ) pref) else none
  | k + 1 =>
      match searchMlinVals φ (pref ++ [false]) k with
      | some x => some x | none => searchMlinVals φ (pref ++ [true]) k

/-- Constructive `Lemma 2.3` SAT solver for `φ`. -/
def solveByMlin {n : Nat} (φ : STForm n) : Option (Assignment n) := searchMlinVals φ [] φ.mlinCount

/-- Step count of `searchMlinVals`. -/
def searchMlinSteps {n : Nat} (φ : STForm n) (pref : List Bool) : Nat → Nat
  | 0 => φ.nodeCount + solveF2Steps n (mlinEqs (mlinList φ) pref)
  | k + 1 => 1 + searchMlinSteps φ (pref ++ [false]) k + searchMlinSteps φ (pref ++ [true]) k

private theorem searchMlinSteps_le {n : Nat} (φ : STForm n) (pref : List Bool) (k : Nat) :
    searchMlinSteps φ pref k + 1 ≤
      2 ^ k * (φ.nodeCount + (φ.mlinCount + 1) ^ 2 * (n + 1) + 1) := by
  have hmlen : ∀ (ms : List (STForm n)) (vs : List Bool), (mlinEqs ms vs).length ≤ ms.length := by
    intro ms; induction ms with
    | nil => intro _; simp [mlinEqs]
    | cons _ _ ih => intro vs; cases vs with | nil => simp [mlinEqs] | cons _ _ => simp [mlinEqs, ih]
  induction k generalizing pref with
  | zero =>
      simp only [searchMlinSteps, pow_zero, one_mul]
      have h1 := solveF2Steps_le_poly (mlinEqs (mlinList φ) pref)
      have h2 : (mlinEqs (mlinList φ) pref).length ≤ φ.mlinCount := by
        simpa [mlinList, mlinCount] using hmlen (mlinList φ) pref
      have h3 := Nat.mul_le_mul_right (n + 1)
        (Nat.pow_le_pow_left (show (mlinEqs (mlinList φ) pref).length + 1 ≤ φ.mlinCount + 1 by omega) 2)
      have h13 := h1.trans h3; omega
  | succ k ih =>
      simp only [searchMlinSteps, pow_succ]
      have hF := ih (pref ++ [false]); have hT := ih (pref ++ [true])
      set C := φ.nodeCount + (φ.mlinCount + 1) ^ 2 * (n + 1) + 1
      calc 1 + searchMlinSteps φ (pref ++ [false]) k + searchMlinSteps φ (pref ++ [true]) k + 1
          = (searchMlinSteps φ (pref ++ [false]) k + 1) + (searchMlinSteps φ (pref ++ [true]) k + 1) := by ring
        _ ≤ 2 ^ k * C + 2 ^ k * C := Nat.add_le_add hF hT
        _ = 2 ^ k * 2 * C := by ring

private theorem searchMlinVals_spec {n : Nat} (φ : STForm n) (pref : List Bool) (k : Nat) :
    (∀ x, searchMlinVals φ pref k = some x →
      ∃ suf : List Bool, suf.length = k ∧ evalGivenMlin φ (pref ++ suf) = true ∧
        ∀ e ∈ mlinEqs (mlinList φ) (pref ++ suf), f2Dot e.1 x = e.2) ∧
    ((∃ suf : List Bool, suf.length = k ∧ evalGivenMlin φ (pref ++ suf) = true ∧
        ∃ x, ∀ e ∈ mlinEqs (mlinList φ) (pref ++ suf), f2Dot e.1 x = e.2) →
      (searchMlinVals φ pref k).isSome = true) := by
  induction k generalizing pref with
  | zero =>
      refine ⟨fun x hx => ?_, fun ⟨suf, hlen, hev, x, hsat⟩ => ?_⟩
      · unfold searchMlinVals at hx; split at hx
        · rename_i hev
          exact ⟨[], rfl, by simpa using hev, by simpa using (solveF2System_spec _).1 x hx⟩
        · cases hx
      · cases suf with
        | nil =>
            simp only [List.append_nil] at hev hsat; unfold searchMlinVals; rw [hev]
            simp only [↓reduceIte]; exact (solveF2System_spec _).2 ⟨x, hsat⟩
        | cons _ _ => simp at hlen
  | succ k ih =>
      obtain ⟨hsF, hcF⟩ := ih (pref ++ [false]); obtain ⟨hsT, hcT⟩ := ih (pref ++ [true])
      refine ⟨fun x hx => ?_, fun ⟨suf, hlen, hev, x, hsat⟩ => ?_⟩
      · unfold searchMlinVals at hx
        cases hF : searchMlinVals φ (pref ++ [false]) k with
        | some x0 =>
            rw [hF] at hx; injection hx with hxe; subst hxe; obtain ⟨suf, hl, he, hs⟩ := hsF x0 hF
            exact ⟨false :: suf, by simp [hl], by simpa [List.append_assoc] using he,
              by simpa [List.append_assoc] using hs⟩
        | none =>
            rw [hF] at hx; obtain ⟨suf, hl, he, hs⟩ := hsT x hx
            exact ⟨true :: suf, by simp [hl], by simpa [List.append_assoc] using he,
              by simpa [List.append_assoc] using hs⟩
      · cases suf with
        | nil => simp at hlen
        | cons b tl =>
            simp only [List.length_cons, Nat.succ.injEq] at hlen; unfold searchMlinVals
            cases hF : searchMlinVals φ (pref ++ [false]) k with
            | some _ => rfl
            | none =>
                cases b
                · have hs := hcF ⟨tl, hlen, by simpa [List.append_assoc] using hev,
                    x, by simpa [List.append_assoc] using hsat⟩; rw [hF] at hs; cases hs
                · exact hcT ⟨tl, hlen, by simpa [List.append_assoc] using hev,
                    x, by simpa [List.append_assoc] using hsat⟩

/-- **Lemma 2.3 (`st12_lemma2_3_mlin_sat`):** Constructive `2^m · poly(L(φ), n)` SAT algorithm. -/
theorem st12_lemma2_3_mlin_sat {n : Nat} (φ : STForm n) :
    (∀ x, solveByMlin φ = some x → φ.eval x = true) ∧
    ((∃ x, φ.eval x = true) → (solveByMlin φ).isSome = true) ∧
    searchMlinSteps φ [] φ.mlinCount ≤
      2 ^ φ.mlinCount * (φ.nodeCount + (φ.mlinCount + 1) ^ 2 * (n + 1) + 1) := by
  have hlin : ∀ ψ ∈ mlinList φ, ψ.isLinear = true := fun ψ hψ => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hψ; exact mlinTagged_all_linear .root φ e he
  have hmlen : (mlinList φ).length = φ.mlinCount := by simp [mlinList, mlinCount]
  obtain ⟨hsnd, hcmp⟩ := searchMlinVals_spec φ [] φ.mlinCount
  refine ⟨fun x hx => ?_, fun ⟨x, hx⟩ => ?_, Nat.le_of_succ_le (searchMlinSteps_le φ [] φ.mlinCount)⟩
  · obtain ⟨vals, hvlen, hev, hsat⟩ := hsnd x hx; simp only [List.nil_append] at hev hsat
    rw [← evalGivenMlin_eq_eval φ x, (mlinEqs_sat_iff (mlinList φ) vals (by omega) hlin x).mp hsat]
    exact hev
  · let vals := (mlinList φ).map fun ψ => ψ.eval x
    exact hcmp ⟨vals, by simp [vals, hmlen], by dsimp only [vals]; rw [List.nil_append, evalGivenMlin_eq_eval, hx],
      x, (mlinEqs_sat_iff (mlinList φ) vals (by simp [vals, hmlen]) hlin x).mpr rfl⟩

/-! ## Section 4: `⊕`-Path Merging (`Fact 2.4`), `Lemma 2.9` (`[ST12-E3]`), & `Simplify (a)–(j)` -/

/-- Number of maximal linear nodes attached directly to the top `⊕`-component of `φ`. -/
def xorTopLinCount {n : Nat} : STForm n → Nat
  | .const _ => 1 | .varLit _ _ => 1 | .gate (.nonLin _) _ _ => 0
  | .gate .xor l r => if l.isLinear && r.isLinear then 1 else xorTopLinCount l + xorTopLinCount r

/-- Absence of mergeable pairs of maximal linear nodes (`xorTopLinCount ≤ 1` on every `⊕`-component). -/
def NoMergeablePairs {n : Nat} : STForm n → Prop
  | .const _ => True | .varLit _ _ => True
  | .gate (.nonLin _) l r => NoMergeablePairs l ∧ NoMergeablePairs r
  | .gate .xor l r =>
      if l.isLinear && r.isLinear then True
      else xorTopLinCount l + xorTopLinCount r ≤ 1 ∧ NoMergeablePairs l ∧ NoMergeablePairs r

private def NoMergeableSub {n : Nat} : STForm n → Prop
  | .const _ => True | .varLit _ _ => True
  | .gate (.nonLin _) l r => NoMergeablePairs l ∧ NoMergeablePairs r
  | .gate .xor l r => if l.isLinear && r.isLinear then True else NoMergeableSub l ∧ NoMergeableSub r

private theorem noMergeablePairs_to_sub {n : Nat} {φ : STForm n} (h : φ.NoMergeablePairs) :
    φ.NoMergeableSub := by
  induction φ with
  | const _ => trivial | varLit _ _ => trivial
  | gate g l r ihl ihr =>
      cases g with
      | nonLin _ => exact h
      | xor => dsimp only [NoMergeableSub, NoMergeablePairs] at h ⊢; split at h <;> simp_all [ihl, ihr]

private theorem xorTopLinCount_of_isLinear {n : Nat} {φ : STForm n} (h : φ.isLinear = true) :
    φ.xorTopLinCount = 1 := by
  cases φ with
  | const _ => rfl | varLit _ _ => rfl
  | gate g _ _ =>
      cases g with
      | nonLin _ => simp [isLinear] at h
      | xor => simp [xorTopLinCount, isLinear] at h ⊢; simp [h]

private theorem xorTopLinCount_le_one_of_noMergeable {n : Nat} {φ : STForm n}
    (hnm : φ.NoMergeablePairs) : φ.xorTopLinCount ≤ 1 := by
  cases φ with
  | const _ => simp [xorTopLinCount] | varLit _ _ => simp [xorTopLinCount]
  | gate g l r =>
      cases g with
      | nonLin _ => simp [xorTopLinCount]
      | xor =>
          dsimp only [xorTopLinCount]; dsimp only [NoMergeablePairs] at hnm
          by_cases hlr : (l.isLinear && r.isLinear) = true <;> simp [hlr] at hnm ⊢; omega

/-- **Sharp Structural Contracted-Tree Invariant (`Lemma 2.9` Core):**
For every non-linear formula `φ` with `NoMergeablePairs φ`,
`#MLin_{∧,∨}(φ) ≥ andOrGateCount φ + 1` and `#MLin_⊕(φ) + 1 ≤ andOrGateCount φ + xorTopLinCount φ`. -/
theorem st12_contracted_tree_invariant {n : Nat} {φ : STForm n}
    (hnl : φ.isLinear = false) (hnm : φ.NoMergeablePairs) :
    φ.andOrGateCount + 1 ≤ φ.mlinAndOrCount ∧
    φ.mlinXorCount + 1 ≤ φ.andOrGateCount + φ.xorTopLinCount := by
  have htag : ∀ (p : ParentKind) (ψ : STForm n), ψ.isLinear = false →
      ((mlinTagged p ψ).filter fun e => e.1 == .andOr).length = ψ.mlinAndOrCount ∧
      ((mlinTagged p ψ).filter fun e => e.1 == .xor).length = ψ.mlinXorCount := by
    intro p ψ hψ; cases ψ with
    | const _ => simp [isLinear] at hψ | varLit _ _ => simp [isLinear] at hψ
    | gate g l r =>
        cases g with
        | nonLin _ => exact ⟨rfl, rfl⟩
        | xor =>
            have hne : (l.isLinear && r.isLinear) = false := by simpa [isLinear] using hψ
            simp [mlinAndOrCount, mlinXorCount, mlinTagged, hne]
  induction φ with
  | const _ => simp [isLinear] at hnl | varLit _ _ => simp [isLinear] at hnl
  | gate g l r ihl ihr =>
      cases g with
      | nonLin isOr =>
          dsimp only [NoMergeablePairs] at hnm
          have hb : (STForm.gate (.nonLin isOr) l r).mlinAndOrCount =
              ((mlinTagged .andOr l).filter fun e => e.1 == .andOr).length +
              ((mlinTagged .andOr r).filter fun e => e.1 == .andOr).length := by
            simp [mlinAndOrCount, mlinTagged, List.filter_append]
          have hr : (STForm.gate (.nonLin isOr) l r).mlinXorCount =
              ((mlinTagged .andOr l).filter fun e => e.1 == .xor).length +
              ((mlinTagged .andOr r).filter fun e => e.1 == .xor).length := by
            simp [mlinXorCount, mlinTagged, List.filter_append]
          have htl := xorTopLinCount_le_one_of_noMergeable hnm.1
          have htr := xorTopLinCount_le_one_of_noMergeable hnm.2
          rw [hb, hr]; dsimp only [andOrGateCount, xorTopLinCount]
          cases hll : l.isLinear <;> cases hrl : r.isLinear
          · obtain ⟨b1, r1⟩ := ihl hll hnm.1; obtain ⟨b2, r2⟩ := ihr hrl hnm.2
            rw [(htag .andOr l hll).1, (htag .andOr l hll).2,
              (htag .andOr r hrl).1, (htag .andOr r hrl).2]; omega
          · obtain ⟨b1, r1⟩ := ihl hll hnm.1
            rw [(htag .andOr l hll).1, (htag .andOr l hll).2, mlinTagged_of_isLinear .andOr hrl,
              andOrGateCount_eq_zero_of_isLinear hrl]; simp; omega
          · obtain ⟨b2, r2⟩ := ihr hrl hnm.2
            rw [(htag .andOr r hrl).1, (htag .andOr r hrl).2, mlinTagged_of_isLinear .andOr hll,
              andOrGateCount_eq_zero_of_isLinear hll]; simp; omega
          · rw [mlinTagged_of_isLinear .andOr hll, mlinTagged_of_isLinear .andOr hrl,
              andOrGateCount_eq_zero_of_isLinear hll, andOrGateCount_eq_zero_of_isLinear hrl]; simp
      | xor =>
          have hne : (l.isLinear && r.isLinear) = false := by simpa [isLinear] using hnl
          dsimp only [NoMergeablePairs] at hnm; simp only [hne, Bool.false_eq_true, ↓reduceIte] at hnm
          have hb : (STForm.gate .xor l r).mlinAndOrCount =
              ((mlinTagged .xor l).filter fun e => e.1 == .andOr).length +
              ((mlinTagged .xor r).filter fun e => e.1 == .andOr).length := by
            simp [mlinAndOrCount, mlinTagged, hne, List.filter_append]
          have hr : (STForm.gate .xor l r).mlinXorCount =
              ((mlinTagged .xor l).filter fun e => e.1 == .xor).length +
              ((mlinTagged .xor r).filter fun e => e.1 == .xor).length := by
            simp [mlinXorCount, mlinTagged, hne, List.filter_append]
          rw [hb, hr]; dsimp only [andOrGateCount, xorTopLinCount]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
          cases hll : l.isLinear <;> cases hrl : r.isLinear
          · obtain ⟨b1, r1⟩ := ihl hll hnm.2.1; obtain ⟨b2, r2⟩ := ihr hrl hnm.2.2
            rw [(htag .xor l hll).1, (htag .xor l hll).2,
              (htag .xor r hrl).1, (htag .xor r hrl).2]; omega
          · obtain ⟨b1, r1⟩ := ihl hll hnm.2.1
            rw [(htag .xor l hll).1, (htag .xor l hll).2, mlinTagged_of_isLinear .xor hrl,
              xorTopLinCount_of_isLinear hrl, andOrGateCount_eq_zero_of_isLinear hrl]; simp; omega
          · obtain ⟨b2, r2⟩ := ihr hrl hnm.2.2
            rw [(htag .xor r hrl).1, (htag .xor r hrl).2, mlinTagged_of_isLinear .xor hll,
              xorTopLinCount_of_isLinear hll, andOrGateCount_eq_zero_of_isLinear hll]; simp; omega
          · simp [hll, hrl] at hne

/-- **Lemma 2.9 (`st12_lemma2_9_mlin_andor_gt_xor`, `[ST12-E3]`):**
For every non-linear formula `φ` with no mergeable pairs, `#MLin_⊕(φ) < #MLin_{∧,∨}(φ)`. -/
theorem st12_lemma2_9_mlin_andor_gt_xor {n : Nat} {φ : STForm n}
    (hnl : φ.isLinear = false) (hnm : φ.NoMergeablePairs) : φ.mlinXorCount < φ.mlinAndOrCount := by
  obtain ⟨h1, h2⟩ := st12_contracted_tree_invariant hnl hnm
  have h3 := xorTopLinCount_le_one_of_noMergeable hnm; omega

/-- Concrete 5-variable counterexample `((p ∧ q) ⊕ x) ∧ (r ∧ s)` refuting printed `Lemma 2.9` induction. -/
def st12E3Counterexample : STForm 5 :=
  .gate STGate.and
    (.gate .xor (.gate STGate.and (.varLit ⟨0, by decide⟩ false) (.varLit ⟨1, by decide⟩ false))
      (.varLit ⟨2, by decide⟩ false))
    (.gate STGate.and (.varLit ⟨3, by decide⟩ false) (.varLit ⟨4, by decide⟩ false))

/-- Formula obtained by replacing `(p ∧ q) ⊕ x` with `x` in `st12E3Counterexample`. -/
def st12E3AfterStep : STForm 5 :=
  .gate STGate.and (.varLit ⟨2, by decide⟩ false)
    (.gate STGate.and (.varLit ⟨3, by decide⟩ false) (.varLit ⟨4, by decide⟩ false))

/-- **`[ST12-E3]` Refutation (`st12_e3_lemma29_induction_refutation`):**
`(#MLin_{∧,∨}, #MLin_⊕)` changes from `(4, 1)` to `(3, 0) ≠ (2, 1)`. -/
theorem st12_e3_lemma29_induction_refutation :
    st12E3Counterexample.mlinAndOrCount = 4 ∧ st12E3Counterexample.mlinXorCount = 1 ∧
    st12E3AfterStep.mlinAndOrCount = 3 ∧ st12E3AfterStep.mlinXorCount = 0 ∧
    st12E3AfterStep.mlinAndOrCount ≠ st12E3Counterexample.mlinAndOrCount - 2 ∧
    st12E3AfterStep.mlinXorCount ≠ st12E3Counterexample.mlinXorCount := by decide

/-- Combine two optional subformulas under `⊕`. -/
def combineOptXor {n : Nat} : Option (STForm n) → Option (STForm n) → Option (STForm n)
  | none, o => o | o, none => o | some a, some b => some (.gate .xor a b)

/-- Peel top-level `⊕`-connected non-linear and linear components of `φ`. -/
def peelXorLin {n : Nat} : STForm n → Option (STForm n) × Option (STForm n)
  | .const b => (none, some (.const b)) | .varLit i p => (none, some (.varLit i p))
  | .gate (.nonLin io) l r => (some (.gate (.nonLin io) l r), none)
  | .gate .xor l r =>
      if l.isLinear && r.isLinear then (none, some (.gate .xor l r))
      else let (nl1, lin1) := peelXorLin l; let (nl2, lin2) := peelXorLin r
           (combineOptXor nl1 nl2, combineOptXor lin1 lin2)

/-- Bottom-up `⊕`-path merging (`Fact 2.4`). -/
def mergeXor {n : Nat} : STForm n → STForm n
  | .const b => .const b | .varLit i p => .varLit i p
  | .gate (.nonLin io) l r => .gate (.nonLin io) (mergeXor l) (mergeXor r)
  | .gate .xor l r =>
      let ml := mergeXor l; let mr := mergeXor r
      if ml.isLinear && mr.isLinear then .gate .xor ml mr
      else match peelXorLin (.gate .xor ml mr) with
           | (some a, some b) => .gate .xor a b | (some a, none) => a
           | (none, some b) => b | (none, none) => .const false

private def optEval {n : Nat} : Option (STForm n) → Assignment n → Bool
  | none, _ => false | some ψ, x => ψ.eval x
private def optFreq {n : Nat} : Option (STForm n) → Fin n → Nat
  | none, _ => 0 | some ψ, i => ψ.freq i
private def optNode {n : Nat} : Option (STForm n) → Nat | none => 0 | some ψ => ψ.nodeCount + 1
private def optMlin {n : Nat} : Option (STForm n) → Nat | none => 0 | some ψ => ψ.mlinCount

private theorem combineOptXor_props {n : Nat} (o1 o2 : Option (STForm n)) :
    (∀ x, optEval (combineOptXor o1 o2) x = Bool.xor (optEval o1 x) (optEval o2 x)) ∧
    (∀ i, optFreq (combineOptXor o1 o2) i = optFreq o1 i + optFreq o2 i) ∧
    optNode (combineOptXor o1 o2) = optNode o1 + optNode o2 := by
  refine ⟨fun x => ?_, fun i => ?_, ?_⟩
  · cases o1 <;> cases o2 <;> simp [combineOptXor, optEval, eval, STGate.eval]
  · cases o1 <;> cases o2 <;> simp [combineOptXor, optFreq, freq]
  · cases o1 <;> cases o2 <;> simp [combineOptXor, optNode, nodeCount]; omega

private theorem peelXorLin_spec {n : Nat} (φ : STForm n) :
    let (nl, lin) := peelXorLin φ
    (∀ a, nl = some a → a.isLinear = false ∧ a.xorTopLinCount = 0 ∧
      (φ.NoMergeableSub → a.NoMergeablePairs)) ∧
    (∀ b, lin = some b → b.isLinear = true) ∧ (φ.isLinear = false → nl.isSome = true) ∧
    (0 < φ.xorTopLinCount → lin.isSome = true) ∧
    (∀ x, φ.eval x = Bool.xor (optEval nl x) (optEval lin x)) ∧
    (∀ i, φ.freq i = optFreq nl i + optFreq lin i) ∧ optNode nl + optNode lin = φ.nodeCount + 1 ∧
    optMlin nl + (if lin.isSome then 1 else 0) + (if 2 ≤ φ.xorTopLinCount then 1 else 0) ≤ φ.mlinCount := by
  induction φ with
  | const _ =>
      exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; rfl), fun h => (by cases h), fun _ => rfl,
        fun _ => by simp [peelXorLin, optEval], fun _ => by simp [peelXorLin, optFreq],
        by simp [peelXorLin, optNode], by simp [peelXorLin, optMlin, mlinCount, mlinTagged, xorTopLinCount]⟩
  | varLit _ _ =>
      exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; rfl), fun h => (by cases h), fun _ => rfl,
        fun _ => by simp [peelXorLin, optEval], fun _ => by simp [peelXorLin, optFreq],
        by simp [peelXorLin, optNode], by simp [peelXorLin, optMlin, mlinCount, mlinTagged, xorTopLinCount]⟩
  | gate g l r ihl ihr =>
      cases g with
      | nonLin _ =>
          exact ⟨fun a h => (by simp only [peelXorLin, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, id⟩),
            fun _ h => (by cases h), fun _ => rfl, fun h => (by simp [xorTopLinCount] at h),
            fun _ => by simp [peelXorLin, optEval], fun _ => by simp [peelXorLin, optFreq],
            by simp [peelXorLin, optNode], by simp [peelXorLin, optMlin, xorTopLinCount]⟩
      | xor =>
          by_cases hlin : (l.isLinear && r.isLinear) = true
          · simp only [peelXorLin, hlin, ↓reduceIte]
            exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; simpa [isLinear] using hlin),
              fun h => (by simp [isLinear, hlin] at h), fun _ => rfl,
              fun _ => by simp [optEval], fun _ => by simp [optFreq], by simp [optNode],
              by simp [optMlin, mlinCount, mlinTagged, xorTopLinCount, hlin]⟩
          · have hne : (l.isLinear && r.isLinear) = false := Bool.eq_false_iff.mpr hlin
            simp only [peelXorLin, hne, Bool.false_eq_true, ↓reduceIte]
            rcases hl : peelXorLin l with ⟨nl1, lin1⟩; rcases hr : peelXorLin r with ⟨nl2, lin2⟩
            rw [hl] at ihl; rw [hr] at ihr; dsimp only at ihl ihr
            obtain ⟨h1a, h1b, h1ne, h1tp, h1ev, h1fr, h1nd, h1mc⟩ := ihl
            obtain ⟨h2a, h2b, h2ne, h2tp, h2ev, h2fr, h2nd, h2mc⟩ := ihr
            have hmc_g : (STForm.gate .xor l r).mlinCount = l.mlinCount + r.mlinCount := by
              simp only [mlinCount, mlinTagged, hne, Bool.false_eq_true, ↓reduceIte, List.length_append]
              rw [length_mlinTagged_indep .xor .root, length_mlinTagged_indep .xor .root]
            have hsub_sp : (STForm.gate .xor l r).NoMergeableSub → l.NoMergeableSub ∧ r.NoMergeableSub :=
              fun h => by dsimp only [NoMergeableSub] at h; simpa [hne] using h
            refine ⟨fun a ha => ?_, fun b hb => ?_, fun _ => ?_, fun htp => ?_, fun x => ?_,
              fun i => ?_, ?_, ?_⟩
            · cases nl1 <;> cases nl2 <;> simp only [combineOptXor, Option.some.injEq] at ha <;> try cases ha
              · obtain ⟨u1, u2, u3⟩ := h2a _ rfl; exact ⟨u1, u2, fun h => u3 (hsub_sp h).2⟩
              · obtain ⟨u1, u2, u3⟩ := h1a _ rfl; exact ⟨u1, u2, fun h => u3 (hsub_sp h).1⟩
              · obtain ⟨u1, u2, u3⟩ := h1a _ rfl; obtain ⟨v1, v2, v3⟩ := h2a _ rfl
                exact ⟨by simp [isLinear, u1], by simp [xorTopLinCount, u1, u2, v2],
                  fun h => by dsimp only [NoMergeablePairs]; simp [u1, u2, v2, u3 (hsub_sp h).1, v3 (hsub_sp h).2]⟩
            · cases lin1 <;> cases lin2 <;> simp only [combineOptXor, Option.some.injEq] at hb <;> try cases hb
              · exact h2b _ rfl
              · exact h1b _ rfl
              · simp [isLinear, h1b _ rfl, h2b _ rfl]
            · rcases Bool.and_eq_false_iff.mp hne with h0 | h0
              · have := h1ne h0; cases nl1 <;> cases nl2 <;> simp [combineOptXor] at this ⊢
              · have := h2ne h0; cases nl1 <;> cases nl2 <;> simp [combineOptXor] at this ⊢
            · simp only [xorTopLinCount, hne, Bool.false_eq_true, ↓reduceIte] at htp
              rcases (show 0 < l.xorTopLinCount ∨ 0 < r.xorTopLinCount by omega) with hp | hp
              · have := h1tp hp; cases lin1 <;> cases lin2 <;> simp [combineOptXor] at this ⊢
              · have := h2tp hp; cases lin1 <;> cases lin2 <;> simp [combineOptXor] at this ⊢
            · simp only [eval, STGate.eval, h1ev x, h2ev x, (combineOptXor_props _ _).1]
              cases optEval nl1 x <;> cases optEval nl2 x <;>
                cases optEval lin1 x <;> cases optEval lin2 x <;> rfl
            · simp only [freq, h1fr i, h2fr i, (combineOptXor_props _ _).2.1]; omega
            · simp only [nodeCount, (combineOptXor_props _ _).2.2]; omega
            · rw [hmc_g]; simp only [xorTopLinCount, hne, Bool.false_eq_true, ↓reduceIte]
              have hml_nl : optMlin (combineOptXor nl1 nl2) = optMlin nl1 + optMlin nl2 := by
                cases nl1 with
                | none => simp [combineOptXor, optMlin]
                | some a1 => cases nl2 with
                  | none => simp [combineOptXor, optMlin]
                  | some a2 =>
                      have ha1 := (h1a a1 rfl).1
                      simp only [combineOptXor, optMlin, mlinCount, mlinTagged, ha1, Bool.false_and,
                        Bool.false_eq_true, ↓reduceIte, List.length_append]
                      rw [length_mlinTagged_indep .xor .root, length_mlinTagged_indep .xor .root]
              rw [hml_nl]; by_cases h2sum : 2 ≤ l.xorTopLinCount + r.xorTopLinCount
              · by_cases h2lr : 2 ≤ l.xorTopLinCount ∨ 2 ≤ r.xorTopLinCount
                · rcases h2lr with h2l | h2r
                  · cases lin1 <;> cases lin2 <;> simp [combineOptXor, h2sum, h2l] at h1mc h2mc ⊢ <;> omega
                  · cases lin1 <;> cases lin2 <;> simp [combineOptXor, h2sum, h2r] at h1mc h2mc ⊢ <;> omega
                · have h1s := h1tp (by omega); have h2s := h2tp (by omega)
                  cases lin1 <;> cases lin2 <;> simp [combineOptXor, h2sum] at h1s h2s h1mc h2mc ⊢; omega
              · cases lin1 <;> cases lin2 <;> simp [combineOptXor, h2sum] at h1mc h2mc ⊢ <;> omega

/-- **Fact 2.4 (`st12_fact2_4_merge_xor`):** `mergeXor φ` eliminates all mergeable pairs while
preserving semantics, frequencies, `leafSize`, and `nodeCount`, and strictly dropping `mlinCount`
whenever mergeable pairs exist. -/
theorem st12_fact2_4_merge_xor {n : Nat} (φ : STForm n) :
    (mergeXor φ).NoMergeablePairs ∧ (∀ x : Assignment n, (mergeXor φ).eval x = φ.eval x) ∧
    (∀ i : Fin n, (mergeXor φ).freq i = φ.freq i) ∧ (mergeXor φ).leafSize = φ.leafSize ∧
    (mergeXor φ).nodeCount = φ.nodeCount ∧ (mergeXor φ).mlinCount ≤ φ.mlinCount ∧
    (¬ φ.NoMergeablePairs → (mergeXor φ).mlinCount < φ.mlinCount) := by
  have hmain : (mergeXor φ).NoMergeablePairs ∧ (∀ x, (mergeXor φ).eval x = φ.eval x) ∧
      (∀ i, (mergeXor φ).freq i = φ.freq i) ∧ (mergeXor φ).nodeCount = φ.nodeCount ∧
      (mergeXor φ).mlinCount ≤ φ.mlinCount ∧
      (¬ φ.NoMergeablePairs → (mergeXor φ).mlinCount < φ.mlinCount) ∧
      (mergeXor φ).isLinear = φ.isLinear ∧
      (0 < φ.xorTopLinCount → 0 < (mergeXor φ).xorTopLinCount) := by
    induction φ with
    | const _ => exact ⟨trivial, fun _ => rfl, fun _ => rfl, rfl, le_rfl, fun h => absurd trivial h, rfl, id⟩
    | varLit _ _ => exact ⟨trivial, fun _ => rfl, fun _ => rfl, rfl, le_rfl, fun h => absurd trivial h, rfl, id⟩
    | gate g l r ihl ihr =>
        obtain ⟨hnml, hevl, hfrl, hncl, hmcl, hstrl, hlinl, htpl⟩ := ihl
        obtain ⟨hnmr, hevr, hfrr, hncr, hmcr, hstrr, hlinr, htpr⟩ := ihr
        cases g with
        | nonLin isOr =>
            have hmc : ∀ a b : STForm n, (STForm.gate (.nonLin isOr) a b).mlinCount = a.mlinCount + b.mlinCount :=
              fun a b => by
                simp only [mlinCount, mlinTagged, List.length_append]
                rw [length_mlinTagged_indep .andOr .root, length_mlinTagged_indep .andOr .root]
            refine ⟨⟨hnml, hnmr⟩, fun x => by simp [mergeXor, eval, hevl x, hevr x],
              fun i => by simp [mergeXor, freq, hfrl i, hfrr i],
              by simp [mergeXor, nodeCount, hncl, hncr], by dsimp only [mergeXor]; rw [hmc, hmc]; omega,
              fun hnot => ?_, rfl, fun h => by simp [xorTopLinCount] at h⟩
            dsimp only [mergeXor]; rw [hmc, hmc]
            have hor : ¬ l.NoMergeablePairs ∨ ¬ r.NoMergeablePairs := by by_contra h; push Not at h; exact hnot h
            rcases hor with h1 | h2
            · have := hstrl h1; omega
            · have := hstrr h2; omega
        | xor =>
            dsimp only [mergeXor]
            by_cases hlr : (l.isLinear && r.isLinear) = true
            · have hlr' : ((mergeXor l).isLinear && (mergeXor r).isLinear) = true := by rw [hlinl, hlinr, hlr]
              simp only [hlr', ↓reduceIte]
              refine ⟨by dsimp only [NoMergeablePairs]; simp [hlr'],
                fun x => by simp [eval, hevl x, hevr x], fun i => by simp [freq, hfrl i, hfrr i],
                by simp [nodeCount, hncl, hncr], by simp [mlinCount, mlinTagged, hlr, hlr'],
                fun hnot => by exfalso; apply hnot; dsimp only [NoMergeablePairs]; simp [hlr],
                by simp [isLinear, hlinl, hlinr], fun _ => by simp [xorTopLinCount, hlr']⟩
            · have hne0 : (l.isLinear && r.isLinear) = false := Bool.eq_false_iff.mpr hlr
              have hne' : ((mergeXor l).isLinear && (mergeXor r).isLinear) = false := by rw [hlinl, hlinr, hne0]
              simp only [hne', Bool.false_eq_true, ↓reduceIte]
              let mid := STForm.gate .xor (mergeXor l) (mergeXor r)
              have hps := peelXorLin_spec mid; rcases hp : peelXorLin mid with ⟨nl, lin⟩
              rw [hp] at hps; dsimp only at hps
              obtain ⟨ha_spec, hb_spec, hnl_ne, htp_mid, hev_m, hfr_m, hnd_m, hmc_m⟩ := hps
              have hmid_nl : mid.isLinear = false := by simpa [mid, isLinear] using hne'
              have hmid_sub : mid.NoMergeableSub := by
                dsimp only [mid, NoMergeableSub]; simp only [hne', Bool.false_eq_true, ↓reduceIte]
                exact ⟨noMergeablePairs_to_sub hnml, noMergeablePairs_to_sub hnmr⟩
              have hmid_mc : mid.mlinCount = (mergeXor l).mlinCount + (mergeXor r).mlinCount := by
                simp only [mid, mlinCount, mlinTagged, hne', Bool.false_eq_true, ↓reduceIte, List.length_append]
                rw [length_mlinTagged_indep .xor .root, length_mlinTagged_indep .xor .root]
              have hold_mc : (STForm.gate .xor l r).mlinCount = l.mlinCount + r.mlinCount := by
                simp only [mlinCount, mlinTagged, hne0, Bool.false_eq_true, ↓reduceIte, List.length_append]
                rw [length_mlinTagged_indep .xor .root, length_mlinTagged_indep .xor .root]
              cases nl with
              | none => have := hnl_ne hmid_nl; simp at this
              | some a =>
                  obtain ⟨ha_nl, ha_t0, ha_nm_fn⟩ := ha_spec a rfl; have ha_nm := ha_nm_fn hmid_sub
                  have hmid_tp : 0 < (STForm.gate .xor l r).xorTopLinCount → 0 < mid.xorTopLinCount := by
                    intro h; simp only [mid, xorTopLinCount, hne0, hne', Bool.false_eq_true, ↓reduceIte] at h ⊢
                    rcases (show 0 < l.xorTopLinCount ∨ 0 < r.xorTopLinCount by omega) with h1 | h2
                    · have := htpl h1; omega
                    · have := htpr h2; omega
                  have hstr_core : ∀ k, k + (if 2 ≤ mid.xorTopLinCount then 1 else 0) ≤ mid.mlinCount →
                      ¬ (STForm.gate .xor l r).NoMergeablePairs → k < (STForm.gate .xor l r).mlinCount := by
                    intro k hkle hnot; rw [hold_mc]; rw [hmid_mc] at hkle
                    by_cases hnl_l : ¬ l.NoMergeablePairs
                    · have := hstrl hnl_l; omega
                    · by_cases hnl_r : ¬ r.NoMergeablePairs
                      · have := hstrr hnl_r; omega
                      · push Not at hnl_l hnl_r
                        have h20 : 2 ≤ l.xorTopLinCount + r.xorTopLinCount := by
                          by_contra hlt; apply hnot
                          dsimp only [NoMergeablePairs]; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
                          exact ⟨by omega, hnl_l, hnl_r⟩
                        have h1l := xorTopLinCount_le_one_of_noMergeable hnl_l
                        have h1r := xorTopLinCount_le_one_of_noMergeable hnl_r
                        have htl' := htpl (by omega); have htr' := htpr (by omega)
                        have h2m : 2 ≤ mid.xorTopLinCount := by
                          simp only [mid, xorTopLinCount, hne', Bool.false_eq_true, ↓reduceIte]; omega
                        simp only [h2m, ↓reduceIte] at hkle; omega
                  cases lin with
                  | none =>
                      refine ⟨ha_nm, fun x => by
                          have h := hev_m x
                          simp only [mid, eval, STGate.eval, optEval, Bool.xor_false, hevl x, hevr x] at h
                          exact h.symm,
                        fun i => by
                          have h := hfr_m i; simp only [mid, freq, optFreq, hfrl i, hfrr i] at h
                          simp only [freq]; omega,
                        by simp only [mid, nodeCount, optNode, hncl, hncr] at hnd_m; simp only [nodeCount]; omega,
                        by dsimp only [optMlin] at hmc_m ⊢
                           simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero] at hmc_m
                           rw [hmid_mc] at hmc_m; rw [hold_mc]
                           by_cases h2 : 2 ≤ mid.xorTopLinCount <;> simp [h2] at hmc_m <;> omega,
                        fun hnot => hstr_core a.mlinCount (by simpa [optMlin] using hmc_m) hnot,
                        by simp [isLinear, ha_nl, hne0],
                        fun htp => by exfalso; have := htp_mid (hmid_tp htp); simp at this⟩
                  | some b =>
                      have hb_lin := hb_spec b rfl; have hb_t1 := xorTopLinCount_of_isLinear hb_lin
                      have hb_nm : b.NoMergeablePairs := by
                        cases b with
                        | const _ => trivial | varLit _ _ => trivial
                        | gate gb _ _ => cases gb with
                          | nonLin _ => simp [isLinear] at hb_lin
                          | xor => dsimp only [NoMergeablePairs]; simp [isLinear] at hb_lin; simp [hb_lin]
                      have htop_mc : (STForm.gate .xor a b).mlinCount = a.mlinCount + 1 := by
                        simp only [mlinCount, mlinTagged, ha_nl, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                          List.length_append]
                        rw [length_mlinTagged_indep .xor .root, mlinTagged_of_isLinear .xor hb_lin]; rfl
                      refine ⟨by dsimp only [NoMergeablePairs]; simp [ha_nl, ha_t0, hb_t1, ha_nm, hb_nm],
                        fun x => by
                          have h := hev_m x; simp only [mid, eval, STGate.eval, optEval, hevl x, hevr x] at h
                          simpa [eval, STGate.eval] using h.symm,
                        fun i => by
                          have h := hfr_m i; simp only [mid, freq, optFreq, hfrl i, hfrr i] at h
                          simp only [freq]; omega,
                        by simp only [mid, nodeCount, optNode, hncl, hncr] at hnd_m; simp only [nodeCount]; omega,
                        by rw [htop_mc, hold_mc]; simp only [optMlin, Option.isSome_some, ↓reduceIte] at hmc_m
                           rw [hmid_mc] at hmc_m; omega,
                        fun hnot => by
                          rw [htop_mc]; exact hstr_core (a.mlinCount + 1) (by simpa [optMlin] using hmc_m) hnot,
                        by simp [isLinear, ha_nl, hne0],
                        fun _ => by simp [xorTopLinCount, ha_nl, ha_t0, hb_t1]⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := hmain
  have hls : (mergeXor φ).leafSize = φ.leafSize := by
    rw [← sum_freq_eq_leafSize, ← sum_freq_eq_leafSize]; exact Finset.sum_congr rfl fun i _ => h3 i
  exact ⟨h1, h2, h3, hls, h4, h5, h6⟩

/-! ### `Simplify (a)–(j)` Rules, One-Hole Contexts, & Polynomial Termination -/

/-- Substitute variable `i` with Boolean constant `a` throughout `φ`. -/
def substVar {n : Nat} (φ : STForm n) (i : Fin n) (a : Bool) : STForm n :=
  match φ with
  | .const b => .const b
  | .varLit j p => if j = i then .const (Bool.xor a p) else .varLit j p
  | .gate g l r => .gate g (substVar l i a) (substVar r i a)

/-- Exact evaluation of `substVar`. -/
theorem eval_substVar {n : Nat} (φ : STForm n) (i : Fin n) (a : Bool) (x : Assignment n) :
    (substVar φ i a).eval x = φ.eval (updateAssign x i a) := by
  induction φ with
  | const _ => rfl
  | varLit j p =>
      dsimp only [substVar]; split
      · rename_i h; subst h; simp [eval, updateAssign]
      · rename_i h; simp [eval, updateAssign, h]
  | gate _ _ _ ihl ihr => simp [substVar, eval, ihl, ihr]

/-- Exact frequency of `substVar`. -/
theorem freq_substVar {n : Nat} (φ : STForm n) (i : Fin n) (a : Bool) (j : Fin n) :
    (substVar φ i a).freq j = if j = i then 0 else φ.freq j := by
  induction φ with
  | const _ => simp [substVar, freq]
  | varLit k _ =>
      dsimp only [substVar, freq]; by_cases hki : k = i <;> by_cases hji : j = i <;>
        by_cases hkj : k = j <;> simp_all [freq]
  | gate _ _ _ ihl ihr => simp only [substVar, freq, ihl, ihr]; split <;> omega

/-- Exact `leafSize` drop of `substVar`. -/
theorem leafSize_substVar {n : Nat} (φ : STForm n) (i : Fin n) (a : Bool) :
    (substVar φ i a).leafSize + φ.freq i = φ.leafSize := by
  induction φ with
  | const _ => simp [substVar, leafSize, freq]
  | varLit k _ => dsimp only [substVar, leafSize, freq]; by_cases h : k = i <;> simp [h, leafSize]
  | gate _ _ _ ihl ihr => simp only [substVar, leafSize, freq]; omega

/-- `substVar` preserves `nodeCount`, `isLinear`, and commutes with `neg`. -/
theorem substVar_props {n : Nat} (φ : STForm n) (i : Fin n) (a : Bool) :
    (substVar φ i a).nodeCount = φ.nodeCount ∧ (substVar φ i a).isLinear = φ.isLinear ∧
    substVar φ.neg i a = (substVar φ i a).neg := by
  induction φ with
  | const _ => exact ⟨rfl, rfl, rfl⟩
  | varLit k p =>
      refine ⟨by dsimp only [substVar]; split <;> rfl, by dsimp only [substVar]; split <;> rfl, ?_⟩
      dsimp only [neg, substVar]; by_cases h : k = i
      · simp only [h, ↓reduceIte, neg]; cases a <;> cases p <;> rfl
      · simp [h, neg]
  | gate g _ _ ihl ihr =>
      cases g <;> simp [substVar, neg, nodeCount, isLinear, ihl.1, ihr.1, ihl.2.1, ihr.2.1, ihl.2.2, ihr.2.2]

/-- Single-gate constant elimination (`Simplify` rules `(a)–(d), (g)–(h)`). -/
def mkGateElim {n : Nat} : STGate → STForm n → STForm n → STForm n
  | .nonLin io, .const b, r => if b == io then .const io else r
  | .nonLin io, l, .const b => if b == io then .const io else l
  | .xor, .const b, r => if b then r.neg else r
  | .xor, l, .const b => if b then l.neg else l
  | g, l, r => .gate g l r

/-- Bottom-up constant elimination pass (`Simplify` rules `(a)–(d), (g)–(h)`). -/
def elimConsts {n : Nat} : STForm n → STForm n
  | .const b => .const b | .varLit i p => .varLit i p
  | .gate g l r => mkGateElim g (elimConsts l) (elimConsts r)

private theorem mkGateElim_cases {n : Nat} (g : STGate) (l r : STForm n) :
    (∃ b, mkGateElim g l r = .const b) ∨ mkGateElim g l r = l ∨ mkGateElim g l r = r ∨
    mkGateElim g l r = l.neg ∨ mkGateElim g l r = r.neg ∨ mkGateElim g l r = .gate g l r := by
  cases g with
  | nonLin io =>
      cases l with
      | const b => cases io <;> cases b <;> simp [mkGateElim]
      | varLit _ _ => cases r with | const b => cases io <;> cases b <;> simp [mkGateElim] | _ => simp [mkGateElim]
      | gate _ _ _ => cases r with | const b => cases io <;> cases b <;> simp [mkGateElim] | _ => simp [mkGateElim]
  | xor =>
      cases l with
      | const b => cases b <;> simp [mkGateElim]
      | varLit _ _ => cases r with | const b => cases b <;> simp [mkGateElim] | _ => simp [mkGateElim]
      | gate _ _ _ => cases r with | const b => cases b <;> simp [mkGateElim] | _ => simp [mkGateElim]

/-- `neg` is an involution (`φ.neg.neg = φ`). -/
@[simp] theorem neg_neg {n : Nat} (φ : STForm n) : φ.neg.neg = φ := by
  induction φ with
  | const b => cases b <;> rfl | varLit i p => cases p <;> rfl
  | gate g _ _ ihl ihr => cases g with | nonLin io => cases io <;> simp [neg, ihl, ihr] | xor => simp [neg, ihl]

private theorem mkGateElim_neg {n : Nat} (g : STGate) (l r : STForm n) :
    (mkGateElim g l r).neg =
      match g with
      | .nonLin isOr => mkGateElim (.nonLin (!isOr)) l.neg r.neg
      | .xor => mkGateElim .xor l.neg r := by
  cases g with
  | nonLin io =>
      cases l with
      | const b => cases io <;> cases b <;> simp [mkGateElim, neg]
      | varLit _ _ =>
          cases r with
          | const b => cases io <;> cases b <;> simp [mkGateElim, neg]
          | varLit _ _ => simp [mkGateElim, neg]
          | gate g' _ _ => cases g' <;> simp [mkGateElim, neg]
      | gate g1 _ _ =>
          cases r with
          | const b => cases io <;> cases b <;> cases g1 <;> simp [mkGateElim, neg]
          | varLit _ _ => cases g1 <;> simp [mkGateElim, neg]
          | gate g2 _ _ => cases g1 <;> cases g2 <;> simp [mkGateElim, neg]
  | xor =>
      cases l with
      | const b => cases b <;> simp [mkGateElim, neg]
      | varLit _ _ =>
          cases r with
          | const b => cases b <;> simp [mkGateElim, neg]
          | varLit _ _ => simp [mkGateElim, neg]
          | gate _ _ _ => simp [mkGateElim, neg]
      | gate g1 _ _ =>
          cases r with
          | const b => cases b <;> cases g1 <;> simp [mkGateElim, neg]
          | varLit _ _ => cases g1 <;> simp [mkGateElim, neg]
          | gate _ _ _ => cases g1 <;> simp [mkGateElim, neg]

/-- `elimConsts` commutes with `neg`. -/
theorem elimConsts_neg {n : Nat} (φ : STForm n) : elimConsts φ.neg = (elimConsts φ).neg := by
  induction φ with
  | const _ => rfl | varLit _ _ => rfl
  | gate g _ _ ihl ihr => cases g <;> simp [neg, elimConsts, ihl, ihr, mkGateElim_neg]

private theorem mkGateElim_spec {n : Nat} (g : STGate) (l r : STForm n) :
    (∀ x, (mkGateElim g l r).eval x = g.eval (l.eval x) (r.eval x)) ∧
    (∀ i, (mkGateElim g l r).freq i ≤ l.freq i + r.freq i) ∧
    (mkGateElim g l r).leafSize ≤ l.leafSize + r.leafSize ∧
    (mkGateElim g l r).nodeCount ≤ 1 + l.nodeCount + r.nodeCount ∧
    ((l.HasNoConst ∨ ∃ b, l = .const b) → (r.HasNoConst ∨ ∃ b, r = .const b) →
      (mkGateElim g l r).HasNoConst ∨ ∃ b, mkGateElim g l r = .const b) ∧
    ((∀ b, l ≠ .const b) → (∀ b, r ≠ .const b) → mkGateElim g l r = .gate g l r) ∧
    (((∃ b, l = .const b) ∨ (∃ b, r = .const b)) →
      (mkGateElim g l r).nodeCount < 1 + l.nodeCount + r.nodeCount) := by
  have h1 : ∀ x, (mkGateElim g l r).eval x = g.eval (l.eval x) (r.eval x) := by
    intro x; cases g with
    | nonLin io =>
        cases l with
        | const b => cases io <;> cases b <;> simp [mkGateElim, eval, STGate.eval]
        | varLit _ _ => cases r with
          | const b => cases io <;> cases b <;> simp [mkGateElim, eval, STGate.eval] | _ => rfl
        | gate _ _ _ => cases r with
          | const b => cases io <;> cases b <;> simp [mkGateElim, eval, STGate.eval] | _ => rfl
    | xor =>
        cases l with
        | const b => cases b <;> simp [mkGateElim, eval, STGate.eval]
        | varLit _ _ => cases r with | const b => cases b <;> simp [mkGateElim, eval, STGate.eval] | _ => rfl
        | gate _ _ _ => cases r with | const b => cases b <;> simp [mkGateElim, eval, STGate.eval] | _ => rfl
  have h2 : ∀ i, (mkGateElim g l r).freq i ≤ l.freq i + r.freq i := fun i => by
    rcases mkGateElim_cases g l r with ⟨_, h⟩ | h | h | h | h | h <;> rw [h] <;> simp [freq]
  have h3 : (mkGateElim g l r).leafSize ≤ l.leafSize + r.leafSize := by
    rw [← sum_freq_eq_leafSize, ← sum_freq_eq_leafSize, ← sum_freq_eq_leafSize, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => h2 i
  have h4 : (mkGateElim g l r).nodeCount ≤ 1 + l.nodeCount + r.nodeCount := by
    have hl := l.nodeCount_pos; have hr := r.nodeCount_pos
    rcases mkGateElim_cases g l r with ⟨_, h⟩ | h | h | h | h | h <;> rw [h] <;> simp [nodeCount] <;> omega
  have h6 : (∀ b, l ≠ .const b) → (∀ b, r ≠ .const b) → mkGateElim g l r = .gate g l r := by
    intro hl hr; cases l with
    | const b => exact absurd rfl (hl b)
    | varLit _ _ => cases r with | const b => exact absurd rfl (hr b) | _ => cases g <;> rfl
    | gate _ _ _ => cases r with | const b => exact absurd rfl (hr b) | _ => cases g <;> rfl
  have h5 : (l.HasNoConst ∨ ∃ b, l = .const b) → (r.HasNoConst ∨ ∃ b, r = .const b) →
      (mkGateElim g l r).HasNoConst ∨ ∃ b, mkGateElim g l r = .const b := by
    intro hl hr
    by_cases hcl : ∃ b, l = .const b
    · rcases hcl with ⟨b, rfl⟩; cases g with
      | nonLin io =>
          cases io <;> cases b <;>
            (simp only [mkGateElim, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte];
             first | exact Or.inr ⟨_, rfl⟩ | exact hr)
      | xor =>
          cases b
          · simpa only [mkGateElim, Bool.false_eq_true, ↓reduceIte] using hr
          · simp only [mkGateElim, ↓reduceIte]; rcases hr with a | ⟨c, rfl⟩
            · exact Or.inl (hasNoConst_neg a)
            · exact Or.inr ⟨!c, rfl⟩
    · by_cases hcr : ∃ b, r = .const b
      · rcases hcr with ⟨b, rfl⟩; cases l with
        | const c => exact absurd ⟨c, rfl⟩ hcl
        | varLit _ _ => cases g with
          | nonLin io => cases io <;> cases b <;> simp [mkGateElim, HasNoConst]
          | xor => cases b <;> simp [mkGateElim, HasNoConst, neg]
        | gate _ _ _ => cases g with
          | nonLin io =>
              cases io <;> cases b <;>
                (simp only [mkGateElim, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte];
                 first | exact Or.inr ⟨_, rfl⟩ | exact hl)
          | xor =>
              cases b
              · simpa only [mkGateElim, Bool.false_eq_true, ↓reduceIte] using hl
              · simp only [mkGateElim, ↓reduceIte]; rcases hl with a | ⟨c, hc⟩
                · exact Or.inl (hasNoConst_neg a)
                · cases hc
      · rw [h6 (fun b h => hcl ⟨b, h⟩) (fun b h => hcr ⟨b, h⟩)]
        rcases hl with a | h
        · rcases hr with c | h'
          · exact Or.inl ⟨a, c⟩
          · exact absurd h' hcr
        · exact absurd h hcl
  have h7 : ((∃ b, l = .const b) ∨ (∃ b, r = .const b)) →
      (mkGateElim g l r).nodeCount < 1 + l.nodeCount + r.nodeCount := by
    have hl := l.nodeCount_pos; have hr := r.nodeCount_pos
    rintro (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · cases g with
      | nonLin io => cases io <;> cases b <;> simp [mkGateElim, nodeCount] <;> omega
      | xor => cases b <;> simp [mkGateElim, nodeCount]
    · cases l with
      | const b1 => cases g with
          | nonLin io => cases io <;> cases b1 <;> simp [mkGateElim, nodeCount]
          | xor => cases b1 <;> simp [mkGateElim, nodeCount]
      | varLit _ _ => cases g with
          | nonLin io => cases io <;> cases b <;> simp [mkGateElim, nodeCount]
          | xor => cases b <;> simp [mkGateElim, nodeCount]
      | gate _ _ _ => cases g with
          | nonLin io => cases io <;> cases b <;> simp [mkGateElim, nodeCount]
          | xor => cases b <;> simp [mkGateElim, nodeCount]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Specification of `elimConsts`. -/
theorem elimConsts_spec {n : Nat} (φ : STForm n) :
    (∀ x, (elimConsts φ).eval x = φ.eval x) ∧ (∀ i, (elimConsts φ).freq i ≤ φ.freq i) ∧
    (elimConsts φ).leafSize ≤ φ.leafSize ∧ (elimConsts φ).nodeCount ≤ φ.nodeCount ∧
    ((elimConsts φ).HasNoConst ∨ ∃ b, elimConsts φ = .const b) ∧
    (¬ (φ.HasNoConst ∨ ∃ b, φ = .const b) → (elimConsts φ).nodeCount < φ.nodeCount) := by
  induction φ with
  | const b =>
      exact ⟨fun _ => rfl, fun _ => le_rfl, le_rfl, le_rfl, Or.inr ⟨b, rfl⟩, fun h => absurd (Or.inr ⟨b, rfl⟩) h⟩
  | varLit _ _ =>
      exact ⟨fun _ => rfl, fun _ => le_rfl, le_rfl, le_rfl, Or.inl trivial, fun h => absurd (Or.inl trivial) h⟩
  | gate g l r ihl ihr =>
      obtain ⟨hevl, hfrl, hlsl, hncl, hokl, hstrl⟩ := ihl
      obtain ⟨hevr, hfrr, hlsr, hncr, hokr, hstrr⟩ := ihr
      obtain ⟨hev, hfr, hls, hnc, hok, _, hstr⟩ := mkGateElim_spec g (elimConsts l) (elimConsts r)
      refine ⟨fun x => by dsimp only [elimConsts]; rw [hev, hevl, hevr]; rfl,
        fun i => by dsimp only [elimConsts]; exact (hfr i).trans (Nat.add_le_add (hfrl i) (hfrr i)),
        by dsimp only [elimConsts]; exact hls.trans (Nat.add_le_add hlsl hlsr),
        by dsimp only [elimConsts]; simp only [nodeCount]; omega, hok hokl hokr, fun hbad => ?_⟩
      dsimp only [elimConsts]; simp only [nodeCount]
      by_cases hcl : ∃ b, elimConsts l = .const b
      · have hs := hstr (Or.inl hcl); omega
      · by_cases hcr : ∃ b, elimConsts r = .const b
        · have hs := hstr (Or.inr hcr); omega
        · have hor : ¬ l.HasNoConst ∨ ¬ r.HasNoConst := by by_contra h; push Not at h; exact hbad (Or.inl h)
          rcases hor with hnl | hnr
          · cases l with
            | const b => exact absurd ⟨b, rfl⟩ hcl
            | varLit _ _ => exact absurd trivial hnl
            | gate _ _ _ => have hs := hstrl (by rintro (a | ⟨_, hb⟩); exact hnl a; cases hb); omega
          · cases r with
            | const b => exact absurd ⟨b, rfl⟩ hcr
            | varLit _ _ => exact absurd trivial hnr
            | gate _ _ _ => have hs := hstrr (by rintro (a | ⟨_, hb⟩); exact hnr a; cases hb); omega

/-- One-hole formula context for local subformula replacement. -/
inductive STCtx (n : Nat) : Type
  | hole : STCtx n
  | gateL (g : STGate) (C : STCtx n) (r : STForm n) : STCtx n
  | gateR (g : STGate) (l : STForm n) (C : STCtx n) : STCtx n
  deriving DecidableEq, Repr

/-- Plug subformula `s` into one-hole context `C`. -/
def STCtx.plug {n : Nat} : STCtx n → STForm n → STForm n
  | .hole, s => s | .gateL g C r, s => .gate g (C.plug s) r | .gateR g l C, s => .gate g l (C.plug s)

/-- Number of literal leaves strictly outside the hole of `C`. -/
def STCtx.leafSize {n : Nat} : STCtx n → Nat
  | .hole => 0 | .gateL _ C r => C.leafSize + r.leafSize | .gateR _ l C => l.leafSize + C.leafSize

/-- Substitute variable `i` with `a` across `C`. -/
def STCtx.substVar {n : Nat} (C : STCtx n) (i : Fin n) (a : Bool) : STCtx n :=
  match C with
  | .hole => .hole | .gateL g C' r => .gateL g (C'.substVar i a) (STForm.substVar r i a)
  | .gateR g l C' => .gateR g (STForm.substVar l i a) (C'.substVar i a)

/-- `leafSize` splits additively across a one-hole context. -/
theorem STCtx.leafSize_plug {n : Nat} (C : STCtx n) (s : STForm n) :
    (C.plug s).leafSize = C.leafSize + s.leafSize := by
  induction C with
  | hole => simp [plug, leafSize]
  | gateL _ _ _ ih => simp [plug, leafSize, STForm.leafSize, ih]; omega
  | gateR _ _ _ ih => simp [plug, leafSize, STForm.leafSize, ih]; omega

/-- `substVar` commutes with `STCtx.plug`. -/
theorem STCtx.substVar_plug {n : Nat} (C : STCtx n) (s : STForm n) (i : Fin n) (a : Bool) :
    STForm.substVar (C.plug s) i a = (C.substVar i a).plug (STForm.substVar s i a) := by
  induction C with
  | hole => rfl
  | gateL _ _ _ ih => simp [plug, substVar, STForm.substVar, ih]
  | gateR _ _ _ ih => simp [plug, substVar, STForm.substVar, ih]

/-- Absence of literal-absorption redexes (`Simplify` rules `(e)`/`(f)`). -/
def NoLitAbsorption {n : Nat} : STForm n → Prop
  | .const _ => True | .varLit _ _ => True
  | .gate .xor l r => NoLitAbsorption l ∧ NoLitAbsorption r
  | .gate (.nonLin _) l r =>
      NoLitAbsorption l ∧ NoLitAbsorption r ∧
      (∀ i p, l = .varLit i p → r.freq i = 0) ∧ (∀ i p, r = .varLit i p → l.freq i = 0)

private def absorbSib {n : Nat} (isOr : Bool) (i : Fin n) (p : Bool) (ψ : STForm n) : STForm n :=
  if 0 < ψ.freq i then elimConsts (substVar ψ i (absorbSubVal isOr p)) else ψ

/-- Single-gate literal absorption (`Simplify` rules `(e)`/`(f)`). -/
def mkNonLinAbsorb {n : Nat} (isOr : Bool) : STForm n → STForm n → STForm n
  | .varLit i p, ψ => mkGateElim (.nonLin isOr) (.varLit i p) (absorbSib isOr i p ψ)
  | ψ, .varLit i p => mkGateElim (.nonLin isOr) (absorbSib isOr i p ψ) (.varLit i p)
  | u, v => mkGateElim (.nonLin isOr) u v

/-- Bottom-up literal absorption pass (`Simplify` rules `(e)`/`(f)`). -/
def elimLitAbsorb {n : Nat} : STForm n → STForm n
  | .const b => .const b | .varLit i p => .varLit i p
  | .gate .xor l r => mkGateElim .xor (elimLitAbsorb l) (elimLitAbsorb r)
  | .gate (.nonLin isOr) l r => mkNonLinAbsorb isOr (elimLitAbsorb l) (elimLitAbsorb r)

private theorem absorbSib_spec {n : Nat} (isOr : Bool) (i : Fin n) (p : Bool) (ψ : STForm n) :
    (∀ x, (STGate.nonLin isOr).eval (Bool.xor (x i) p) ((absorbSib isOr i p ψ).eval x) =
      (STGate.nonLin isOr).eval (Bool.xor (x i) p) (ψ.eval x)) ∧
    (∀ j, (absorbSib isOr i p ψ).freq j ≤ ψ.freq j) ∧
    (absorbSib isOr i p ψ).leafSize ≤ ψ.leafSize ∧ (absorbSib isOr i p ψ).nodeCount ≤ ψ.nodeCount ∧
    (0 < ψ.freq i → (absorbSib isOr i p ψ).leafSize < ψ.leafSize) ∧
    (absorbSib isOr i p ψ).neg = absorbSib (!isOr) i (!p) ψ.neg := by
  have habs : absorbSubVal (!isOr) (!p) = absorbSubVal isOr p := by cases isOr <;> cases p <;> rfl
  by_cases hpos : 0 < ψ.freq i
  · simp only [absorbSib, hpos, ↓reduceIte]
    obtain ⟨ev, fr, ls, nc, _, _⟩ := elimConsts_spec (substVar ψ i (absorbSubVal isOr p))
    have hls_s := leafSize_substVar ψ i (absorbSubVal isOr p)
    have hsp := substVar_props ψ i (absorbSubVal isOr p)
    refine ⟨fun x => ?_, fun j => by have hj := fr j; rw [freq_substVar] at hj; split at hj <;> omega,
      by omega, by omega, fun _ => by omega,
      by simp only [freq_neg, hpos, ↓reduceIte, habs, ← elimConsts_neg, hsp.2.2]⟩
    rw [ev, eval_substVar]; by_cases hkill : Bool.xor (x i) p = isOr
    · cases isOr <;> simp [STGate.eval, hkill]
    · have hxi : x i = absorbSubVal isOr p := by
        cases isOr <;> cases h1 : x i <;> cases p <;> simp_all [absorbSubVal]
      have hupd : updateAssign x i (absorbSubVal isOr p) = x := by
        funext j; dsimp only [updateAssign]; split
        · subst_vars; exact hxi.symm
        · rfl
      rw [hupd]
  · refine ⟨fun _ => by simp only [absorbSib, hpos, ↓reduceIte],
      fun _ => by simp only [absorbSib, hpos, ↓reduceIte]; exact le_rfl,
      by simp only [absorbSib, hpos, ↓reduceIte]; exact le_rfl,
      by simp only [absorbSib, hpos, ↓reduceIte]; exact le_rfl,
      fun h => absurd h hpos,
      by simp only [absorbSib, freq_neg, hpos, ↓reduceIte]⟩

/-- `elimLitAbsorb` commutes with `neg`. -/
theorem elimLitAbsorb_neg {n : Nat} (φ : STForm n) : elimLitAbsorb φ.neg = (elimLitAbsorb φ).neg := by
  have hmk : ∀ (io : Bool) (a b : STForm n),
      (mkNonLinAbsorb io a b).neg = mkNonLinAbsorb (!io) a.neg b.neg := by
    intro io a b
    cases a with
    | varLit _ _ => simp [mkNonLinAbsorb, neg, mkGateElim_neg, (absorbSib_spec _ _ _ _).2.2.2.2.2]
    | const _ => cases b with
      | varLit _ _ => simp [mkNonLinAbsorb, neg, mkGateElim_neg, (absorbSib_spec _ _ _ _).2.2.2.2.2]
      | const _ => simp [mkNonLinAbsorb, neg, mkGateElim_neg]
      | gate g' _ _ => cases g' <;> simp [mkNonLinAbsorb, neg, mkGateElim_neg]
    | gate g1 _ _ => cases b with
      | varLit _ _ => cases g1 <;> simp [mkNonLinAbsorb, neg, mkGateElim_neg, (absorbSib_spec _ _ _ _).2.2.2.2.2]
      | const _ => cases g1 <;> simp [mkNonLinAbsorb, neg, mkGateElim_neg]
      | gate g2 _ _ => cases g1 <;> cases g2 <;> simp [mkNonLinAbsorb, neg, mkGateElim_neg]
  induction φ with
  | const _ => rfl | varLit _ _ => rfl
  | gate g _ _ ihl ihr =>
      cases g with
      | xor => dsimp only [neg, elimLitAbsorb]; rw [ihl, mkGateElim_neg]
      | nonLin io => dsimp only [neg, elimLitAbsorb]; rw [ihl, ihr, ← hmk]

private theorem mkNonLinAbsorb_spec {n : Nat} (isOr : Bool) (a b : STForm n) :
    (∀ x, (mkNonLinAbsorb isOr a b).eval x = (STGate.nonLin isOr).eval (a.eval x) (b.eval x)) ∧
    (∀ i, (mkNonLinAbsorb isOr a b).freq i ≤ a.freq i + b.freq i) ∧
    (mkNonLinAbsorb isOr a b).leafSize ≤ a.leafSize + b.leafSize ∧
    (mkNonLinAbsorb isOr a b).nodeCount ≤ 1 + a.nodeCount + b.nodeCount ∧
    (((∃ i p, a = .varLit i p ∧ 0 < b.freq i) ∨ (∃ i p, b = .varLit i p ∧ 0 < a.freq i)) →
      (mkNonLinAbsorb isOr a b).leafSize < a.leafSize + b.leafSize) := by
  have hcomm : ∀ u v : Bool, (STGate.nonLin isOr).eval u v = (STGate.nonLin isOr).eval v u :=
    fun u v => by cases isOr <;> cases u <;> cases v <;> rfl
  cases a with
  | varLit i p =>
      obtain ⟨gev, gfr, gls, gnc, _, _, _⟩ := mkGateElim_spec (.nonLin isOr) (.varLit i p) (absorbSib isOr i p b)
      obtain ⟨aev, afr, als, anc, astr, _⟩ := absorbSib_spec isOr i p b
      refine ⟨fun x => by dsimp only [mkNonLinAbsorb]; rw [gev, eval]; exact aev x,
        fun j => (gfr j).trans (Nat.add_le_add_left (afr j) _),
        gls.trans (Nat.add_le_add_left als _), by dsimp only [mkNonLinAbsorb]; omega, fun h => ?_⟩
      rcases h with ⟨_, _, hEq, hgt⟩ | ⟨i', _, rfl, hgt⟩
      · cases hEq; have hs := astr hgt; dsimp only [mkNonLinAbsorb]; omega
      · have hi' : i = i' := by simp only [freq] at hgt; split at hgt <;> omega
        subst hi'; have hs := astr (by simp [freq] : 0 < (STForm.varLit i _).freq i)
        dsimp only [mkNonLinAbsorb]; omega
  | const c =>
      cases b with
      | varLit i p =>
          obtain ⟨gev, gfr, gls, gnc, _, _, _⟩ :=
            mkGateElim_spec (.nonLin isOr) (absorbSib isOr i p (.const c)) (.varLit i p)
          obtain ⟨aev, afr, als, anc, _, _⟩ := absorbSib_spec isOr i p (.const c)
          exact ⟨fun x => by dsimp only [mkNonLinAbsorb]; rw [gev, hcomm]; simp only [eval]; rw [aev, hcomm]; rfl,
            fun j => (gfr j).trans (Nat.add_le_add_right (afr j) _),
            gls.trans (Nat.add_le_add_right als _), by dsimp only [mkNonLinAbsorb]; omega,
            fun h => by
              rcases h with ⟨_, _, h1, _⟩ | ⟨_, _, _, h2⟩
              · cases h1
              · simp [freq] at h2⟩
      | const d =>
          obtain ⟨h1, h2, h3, h4, _, _, _⟩ := mkGateElim_spec (.nonLin isOr) (.const c) (.const d)
          exact ⟨h1, h2, h3, h4, fun h => by rcases h with ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ <;> cases h'⟩
      | gate gg l2 r2 =>
          obtain ⟨h1, h2, h3, h4, _, _, _⟩ := mkGateElim_spec (.nonLin isOr) (.const c) (.gate gg l2 r2)
          exact ⟨h1, h2, h3, h4, fun h => by rcases h with ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ <;> cases h'⟩
  | gate gg l1 r1 =>
      cases b with
      | varLit i p =>
          obtain ⟨gev, gfr, gls, gnc, _, _, _⟩ :=
            mkGateElim_spec (.nonLin isOr) (absorbSib isOr i p (.gate gg l1 r1)) (.varLit i p)
          obtain ⟨aev, afr, als, anc, astr, _⟩ := absorbSib_spec isOr i p (.gate gg l1 r1)
          refine ⟨fun x => by dsimp only [mkNonLinAbsorb]; rw [gev, hcomm]; simp only [eval]; rw [aev, hcomm]; rfl,
            fun j => (gfr j).trans (Nat.add_le_add_right (afr j) _),
            gls.trans (Nat.add_le_add_right als _), by dsimp only [mkNonLinAbsorb]; omega, fun h => ?_⟩
          rcases h with ⟨_, _, h1, _⟩ | ⟨_, _, h1, hgt⟩
          · cases h1
          · cases h1; have hs := astr hgt; dsimp only [mkNonLinAbsorb]; omega
      | const d =>
          obtain ⟨h1, h2, h3, h4, _, _, _⟩ := mkGateElim_spec (.nonLin isOr) (.gate gg l1 r1) (.const d)
          exact ⟨h1, h2, h3, h4, fun h => by rcases h with ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ <;> cases h'⟩
      | gate g2 l2 r2 =>
          obtain ⟨h1, h2, h3, h4, _, _, _⟩ := mkGateElim_spec (.nonLin isOr) (.gate gg l1 r1) (.gate g2 l2 r2)
          exact ⟨h1, h2, h3, h4, fun h => by rcases h with ⟨_, _, h', _⟩ | ⟨_, _, h', _⟩ <;> cases h'⟩

/-- Specification of `elimLitAbsorb`. -/
theorem elimLitAbsorb_spec {n : Nat} (φ : STForm n) :
    (∀ x, (elimLitAbsorb φ).eval x = φ.eval x) ∧ (∀ i, (elimLitAbsorb φ).freq i ≤ φ.freq i) ∧
    (elimLitAbsorb φ).leafSize ≤ φ.leafSize ∧ (elimLitAbsorb φ).nodeCount ≤ φ.nodeCount ∧
    (¬ φ.NoLitAbsorption → (elimLitAbsorb φ).leafSize < φ.leafSize) := by
  induction φ with
  | const _ => exact ⟨fun _ => rfl, fun _ => le_rfl, le_rfl, le_rfl, fun h => absurd trivial h⟩
  | varLit _ _ => exact ⟨fun _ => rfl, fun _ => le_rfl, le_rfl, le_rfl, fun h => absurd trivial h⟩
  | gate g l r ihl ihr =>
      obtain ⟨hevl, hfrl, hlsl, hncl, hstrl⟩ := ihl; obtain ⟨hevr, hfrr, hlsr, hncr, hstrr⟩ := ihr
      cases g with
      | xor =>
          obtain ⟨hev, hfr, hls, hnc, _, _, _⟩ := mkGateElim_spec .xor (elimLitAbsorb l) (elimLitAbsorb r)
          refine ⟨fun x => by dsimp only [elimLitAbsorb]; rw [hev, hevl, hevr]; rfl,
            fun i => by dsimp only [elimLitAbsorb]; exact (hfr i).trans (Nat.add_le_add (hfrl i) (hfrr i)),
            by dsimp only [elimLitAbsorb]; exact hls.trans (Nat.add_le_add hlsl hlsr),
            by dsimp only [elimLitAbsorb]; simp only [nodeCount]; omega, fun hnot => ?_⟩
          have hor : ¬ l.NoLitAbsorption ∨ ¬ r.NoLitAbsorption := by by_contra h; push Not at h; exact hnot h
          dsimp only [elimLitAbsorb]; simp only [leafSize]
          rcases hor with h1 | h2
          · have hs := hstrl h1; omega
          · have hs := hstrr h2; omega
      | nonLin isOr =>
          obtain ⟨hev, hfr, hls, hnc, hstr⟩ := mkNonLinAbsorb_spec isOr (elimLitAbsorb l) (elimLitAbsorb r)
          refine ⟨fun x => by dsimp only [elimLitAbsorb]; rw [hev, hevl, hevr]; rfl,
            fun i => by dsimp only [elimLitAbsorb]; exact (hfr i).trans (Nat.add_le_add (hfrl i) (hfrr i)),
            by dsimp only [elimLitAbsorb]; exact hls.trans (Nat.add_le_add hlsl hlsr),
            by dsimp only [elimLitAbsorb]; simp only [nodeCount]; omega, fun hnot => ?_⟩
          dsimp only [elimLitAbsorb]
          by_cases hnl : ¬ l.NoLitAbsorption
          · have hs := hstrl hnl; simp only [leafSize]; omega
          · by_cases hnr : ¬ r.NoLitAbsorption
            · have hs := hstrr hnr; simp only [leafSize]; omega
            · push Not at hnl hnr
              have hbad : (∃ i p, l = .varLit i p ∧ 0 < r.freq i) ∨
                  (∃ i p, r = .varLit i p ∧ 0 < l.freq i) := by
                by_contra h; push Not at h
                exact hnot ⟨hnl, hnr, fun i p hl => Nat.eq_zero_of_le_zero (h.1 i p hl),
                  fun i p hr => Nat.eq_zero_of_le_zero (h.2 i p hr)⟩
              have hfeq : ∀ (ψ : STForm n), (∀ j, (elimLitAbsorb ψ).freq j ≤ ψ.freq j) →
                  ¬ (elimLitAbsorb ψ).leafSize < ψ.leafSize → ∀ j, (elimLitAbsorb ψ).freq j = ψ.freq j :=
                fun ψ hle hnd j => by
                  by_contra hne
                  have hs := Finset.sum_lt_sum (fun k _ => hle k)
                    ⟨j, Finset.mem_univ j, Nat.lt_of_le_of_ne (hle j) hne⟩
                  rw [sum_freq_eq_leafSize, sum_freq_eq_leafSize] at hs; exact hnd hs
              rcases hbad with ⟨i, p, rfl, hpos⟩ | ⟨i, p, rfl, hpos⟩
              · by_cases hd : (elimLitAbsorb r).leafSize < r.leafSize
                · simp only [elimLitAbsorb, leafSize] at hls ⊢; omega
                · have hs := hstr (Or.inl ⟨i, p, rfl, by rw [hfeq r hfrr hd i]; exact hpos⟩)
                  simp only [elimLitAbsorb, leafSize] at hs ⊢; omega
              · by_cases hd : (elimLitAbsorb l).leafSize < l.leafSize
                · simp only [elimLitAbsorb, leafSize] at hls ⊢; omega
                · have hs := hstr (Or.inr ⟨i, p, rfl, by rw [hfeq l hfrl hd i]; exact hpos⟩)
                  simp only [elimLitAbsorb, leafSize] at hs ⊢; omega

/-- Reduce every maximal linear node of `φ` to canonical irredundant form (`Simplify` rule `(i)`). -/
def reduceMlin {n : Nat} : STForm n → STForm n
  | .const b => .const b | .varLit i p => .varLit i p
  | .gate .xor l r =>
      if l.isLinear && r.isLinear then canonicalLinear (linVec (.gate .xor l r)) (linConst (.gate .xor l r))
      else .gate .xor (reduceMlin l) (reduceMlin r)
  | .gate (.nonLin isOr) l r => .gate (.nonLin isOr) (reduceMlin l) (reduceMlin r)

/-- Predicate: every maximal linear node of `φ` is irredundant (`freq i ≤ 1`). -/
def AllMlinIrredundant {n : Nat} : STForm n → Prop
  | .const _ => True | .varLit _ _ => True
  | .gate .xor l r =>
      if l.isLinear && r.isLinear then (STForm.gate .xor l r).IsIrredundantLinear
      else AllMlinIrredundant l ∧ AllMlinIrredundant r
  | .gate (.nonLin _) l r => AllMlinIrredundant l ∧ AllMlinIrredundant r

/-- Specification of `reduceMlin`. -/
theorem reduceMlin_spec {n : Nat} (φ : STForm n) :
    (∀ x, (reduceMlin φ).eval x = φ.eval x) ∧ (∀ i, (reduceMlin φ).freq i ≤ φ.freq i) ∧
    (reduceMlin φ).leafSize ≤ φ.leafSize ∧ (reduceMlin φ).nodeCount ≤ φ.nodeCount ∧
    (¬ φ.AllMlinIrredundant → (reduceMlin φ).leafSize < φ.leafSize) := by
  induction φ with
  | const _ => exact ⟨fun _ => rfl, fun _ => le_rfl, le_rfl, le_rfl, fun h => absurd trivial h⟩
  | varLit _ _ => exact ⟨fun _ => rfl, fun _ => le_rfl, le_rfl, le_rfl, fun h => absurd trivial h⟩
  | gate g l r ihl ihr =>
      obtain ⟨el, fl, ll, nl, sl⟩ := ihl; obtain ⟨er, fr, lr, nr, sr⟩ := ihr
      cases g with
      | nonLin _ =>
          refine ⟨fun x => by simp [reduceMlin, eval, el, er],
            fun i => Nat.add_le_add (fl i) (fr i), by simp only [reduceMlin, leafSize]; omega,
            by simp only [reduceMlin, nodeCount]; omega, fun h => ?_⟩
          have hor : ¬ l.AllMlinIrredundant ∨ ¬ r.AllMlinIrredundant := by by_contra h'; push Not at h'; exact h h'
          simp only [reduceMlin, leafSize]; rcases hor with h1 | h2
          · have hs := sl h1; omega
          · have hs := sr h2; omega
      | xor =>
          by_cases hlin : (l.isLinear && r.isLinear) = true
          · simp only [reduceMlin, AllMlinIrredundant, hlin, ↓reduceIte]
            obtain ⟨_, hev, hfr, hls, hnc, hstr⟩ :=
              st12_fact2_2_irredundant_linear (φ := .gate .xor l r) (by simpa [isLinear] using hlin)
            exact ⟨hev, hfr, hls, hnc, fun h => by have hs := hstr h; omega⟩
          · have hne : (l.isLinear && r.isLinear) = false := Bool.eq_false_iff.mpr hlin
            simp only [reduceMlin, AllMlinIrredundant, hne, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun x => by simp [eval, el, er], fun i => Nat.add_le_add (fl i) (fr i),
              by simp only [leafSize]; omega, by simp only [nodeCount]; omega, fun h => ?_⟩
            have hor : ¬ l.AllMlinIrredundant ∨ ¬ r.AllMlinIrredundant := by by_contra h'; push Not at h'; exact h h'
            simp only [leafSize]; rcases hor with h1 | h2
            · have hs := sl h1; omega
            · have hs := sr h2; omega

/-- Full irreducibility predicate for `Simplify (a)–(j)`. -/
def IsIrreducible {n : Nat} (φ : STForm n) : Prop :=
  (φ.HasNoConst ∨ ∃ b, φ = .const b) ∧ φ.NoLitAbsorption ∧ φ.AllMlinIrredundant ∧ φ.NoMergeablePairs

/-- Polynomial termination measure `(leafSize + nodeCount) * (nodeCount + 2) + mlinCount`. -/
def simplifyMeasure {n : Nat} (φ : STForm n) : Nat :=
  (φ.leafSize + φ.nodeCount) * (φ.nodeCount + 2) + φ.mlinCount

private theorem simplifyMeasure_lt_of_primary {n : Nat} {φ ψ : STForm n}
    (hnc : ψ.nodeCount ≤ φ.nodeCount) (hstrict : ψ.leafSize + ψ.nodeCount < φ.leafSize + φ.nodeCount) :
    simplifyMeasure ψ < simplifyMeasure φ := by
  dsimp only [simplifyMeasure]
  have hm1 := (mlinCount_pos_and_le_nodeCount ψ).2; have hm2 := (mlinCount_pos_and_le_nodeCount φ).1
  have hm3 := Nat.mul_le_mul_left (ψ.leafSize + ψ.nodeCount)
    (show ψ.nodeCount + 2 ≤ φ.nodeCount + 2 by omega)
  have hm4 := Nat.mul_le_mul_right (φ.nodeCount + 2)
    (show ψ.leafSize + ψ.nodeCount + 1 ≤ φ.leafSize + φ.nodeCount by omega)
  nlinarith

/-- One prioritized `Simplify` step implementing `(a)–(j)`. -/
def simplifyStep {n : Nat} (φ : STForm n) : STForm n :=
  let φ1 := elimConsts φ
  if φ1.nodeCount < φ.nodeCount then φ1
  else
    let φ2 := elimLitAbsorb φ1
    if φ2.leafSize < φ1.leafSize then φ2
    else
      let φ3 := reduceMlin φ1
      if φ3.leafSize < φ1.leafSize then φ3
      else
        let φ4 := mergeXor φ1
        if φ4.mlinCount < φ1.mlinCount then φ4 else φ1

/-- Fuel-bounded `Simplify` loop. -/
def simplifyFuel {n : Nat} : Nat → STForm n → STForm n
  | 0, φ => φ
  | k + 1, φ =>
      let φ' := simplifyStep φ
      if simplifyMeasure φ' < simplifyMeasure φ then simplifyFuel k φ' else φ'

/-- Complete `Simplify (a)–(j)` procedure running in polynomial passes. -/
def simplify {n : Nat} (φ : STForm n) : STForm n := simplifyFuel (simplifyMeasure φ) φ

private theorem elimConsts_idem {n : Nat} {χ : STForm n} (hok : χ.HasNoConst ∨ ∃ b, χ = .const b) :
    elimConsts χ = χ := by
  induction χ with
  | const _ => rfl | varLit _ _ => rfl
  | gate g l r ihl ihr =>
      rcases hok with hnc | ⟨_, hb⟩
      · dsimp only [elimConsts]; rw [ihl (Or.inl hnc.1), ihr (Or.inl hnc.2)]
        exact (mkGateElim_spec g l r).2.2.2.2.2.1 (fun _ hb => by rw [hb] at hnc; exact hnc.1)
          (fun _ hb => by rw [hb] at hnc; exact hnc.2)
      · cases hb

private theorem simplifyStep_spec {n : Nat} (φ : STForm n) :
    (∀ x, (simplifyStep φ).eval x = φ.eval x) ∧ (∀ i, (simplifyStep φ).freq i ≤ φ.freq i) ∧
    (simplifyStep φ).leafSize ≤ φ.leafSize ∧ (simplifyStep φ).nodeCount ≤ φ.nodeCount ∧
    (¬ (simplifyStep φ).IsIrreducible → simplifyMeasure (simplifyStep φ) < simplifyMeasure φ) := by
  dsimp only [simplifyStep]; obtain ⟨ev1, fr1, ls1, nc1, ok1, str1⟩ := elimConsts_spec φ
  split_ifs with h1 h2 h3 h4
  · exact ⟨ev1, fr1, ls1, nc1, fun _ => simplifyMeasure_lt_of_primary nc1 (by omega)⟩
  · obtain ⟨ev2, fr2, ls2, nc2, _⟩ := elimLitAbsorb_spec (elimConsts φ)
    exact ⟨fun x => (ev2 x).trans (ev1 x), fun i => (fr2 i).trans (fr1 i), ls2.trans ls1, nc2.trans nc1,
      fun _ => simplifyMeasure_lt_of_primary (nc2.trans nc1) (by omega)⟩
  · obtain ⟨ev3, fr3, ls3, nc3, _⟩ := reduceMlin_spec (elimConsts φ)
    exact ⟨fun x => (ev3 x).trans (ev1 x), fun i => (fr3 i).trans (fr1 i), ls3.trans ls1, nc3.trans nc1,
      fun _ => simplifyMeasure_lt_of_primary (nc3.trans nc1) (by omega)⟩
  · obtain ⟨_, ev4, fr4, ls4, nc4, _, _⟩ := st12_fact2_4_merge_xor (elimConsts φ)
    have heq := elimConsts_idem (by by_contra hb; exact h1 (str1 hb))
    refine ⟨fun x => (ev4 x).trans (ev1 x), fun i => by rw [fr4 i]; exact fr1 i,
      by rw [ls4]; exact ls1, by rw [nc4]; exact nc1, fun _ => ?_⟩
    dsimp only [simplifyMeasure]; rw [ls4, nc4]; rw [heq] at h4 ⊢; omega
  · refine ⟨ev1, fr1, ls1, nc1, fun hnot => False.elim <| hnot ⟨ok1, ?_, ?_, ?_⟩⟩
    · by_contra hno; exact h2 ((elimLitAbsorb_spec _).2.2.2.2 hno)
    · by_contra hno; exact h3 ((reduceMlin_spec _).2.2.2.2 hno)
    · by_contra hno; exact h4 ((st12_fact2_4_merge_xor _).2.2.2.2.2.2 hno)

/-- **Soundness, Irreducibility, & Monotonicity of `simplify` (`Simplify (a)–(j)`).** -/
theorem simplify_spec {n : Nat} (φ : STForm n) :
    (simplify φ).IsIrreducible ∧ (∀ x : Assignment n, (simplify φ).eval x = φ.eval x) ∧
    (∀ i : Fin n, (simplify φ).freq i ≤ φ.freq i) ∧ (simplify φ).leafSize ≤ φ.leafSize ∧
    (simplify φ).nodeCount ≤ φ.nodeCount := by
  have hfuel : ∀ (k : Nat) (ψ : STForm n), simplifyMeasure ψ ≤ k →
      (simplifyFuel k ψ).IsIrreducible ∧ (∀ x, (simplifyFuel k ψ).eval x = ψ.eval x) ∧
      (∀ i, (simplifyFuel k ψ).freq i ≤ ψ.freq i) ∧ (simplifyFuel k ψ).leafSize ≤ ψ.leafSize ∧
      (simplifyFuel k ψ).nodeCount ≤ ψ.nodeCount := by
    intro k; induction k with
    | zero => intro ψ hm; dsimp only [simplifyMeasure] at hm; have h1 := (mlinCount_pos_and_le_nodeCount ψ).1; omega
    | succ k ih =>
        intro ψ hm; dsimp only [simplifyFuel]; obtain ⟨hev, hfr, hls, hnc, hstr⟩ := simplifyStep_spec ψ
        by_cases hlt : simplifyMeasure (simplifyStep ψ) < simplifyMeasure ψ
        · simp only [hlt, ↓reduceIte]; obtain ⟨hi, e', f', l', n'⟩ := ih (simplifyStep ψ) (by omega)
          exact ⟨hi, fun x => (e' x).trans (hev x), fun i => (f' i).trans (hfr i), l'.trans hls, n'.trans hnc⟩
        · simp only [hlt, ↓reduceIte]; exact ⟨by by_contra hno; exact hlt (hstr hno), hev, hfr, hls, hnc⟩
  exact hfuel (simplifyMeasure φ) φ le_rfl

/-- Restrict `φ` by setting a single variable `i` to `a` and simplifying. -/
def restrictVar {n : Nat} (φ : STForm n) (i : Fin n) (a : Bool) : STForm n := simplify (substVar φ i a)

/-- Substitute a list of `(variable, value)` assignments into `φ`. -/
def substList {n : Nat} (φ : STForm n) : List (Fin n × Bool) → STForm n
  | [] => φ | (i, a) :: rest => substList (substVar φ i a) rest

/-- Apply a list of `(variable, value)` assignments to `x : Assignment n` (head takes precedence). -/
def updateList {n : Nat} (x : Assignment n) : List (Fin n × Bool) → Assignment n
  | [] => x | (i, a) :: rest => updateAssign (updateList x rest) i a

/-- Restrict `φ` by a list of `(variable, value)` assignments and simplify (leading with `(a)–(h)`). -/
def restrictList {n : Nat} (φ : STForm n) (α : List (Fin n × Bool)) : STForm n :=
  simplify (elimLitAbsorb (elimConsts (substList φ α)))

/-- `substList` distributes over binary gates. -/
theorem substList_gate {n : Nat} (g : STGate) (a b : STForm n) (α : List (Fin n × Bool)) :
    substList (.gate g a b) α = .gate g (substList a α) (substList b α) := by
  induction α generalizing a b with
  | nil => rfl
  | cons hd _ ih => rcases hd with ⟨i, v⟩; exact ih (substVar a i v) (substVar b i v)

/-- Exact semantics of `substList`. -/
theorem eval_substList {n : Nat} (φ : STForm n) (α : List (Fin n × Bool)) (x : Assignment n) :
    (substList φ α).eval x = φ.eval (updateList x α) := by
  induction α generalizing φ x with
  | nil => rfl
  | cons hd _ ih => rcases hd with ⟨i, a⟩; simp only [substList, updateList]; rw [ih, eval_substVar]

/-- Exact frequency effect of `substList`. -/
theorem freq_substList {n : Nat} (φ : STForm n) (α : List (Fin n × Bool)) (j : Fin n) :
    (substList φ α).freq j = if j ∈ α.map Prod.fst then 0 else φ.freq j := by
  induction α generalizing φ with
  | nil => simp [substList]
  | cons hd tl ih =>
      rcases hd with ⟨i, a⟩; simp only [substList, List.map_cons, List.mem_cons]; rw [ih, freq_substVar]
      by_cases htl : j ∈ tl.map Prod.fst <;> by_cases hji : j = i <;> simp [htl, hji]

/-- Exact `leafSize` drop of `substList` on pairwise-distinct variables. -/
theorem leafSize_substList {n : Nat} (φ : STForm n) (α : List (Fin n × Bool))
    (hnd : (α.map Prod.fst).Nodup) :
    (substList φ α).leafSize + (α.map fun p => φ.freq p.1).sum = φ.leafSize := by
  induction α generalizing φ with
  | nil => simp [substList]
  | cons hd tl ih =>
      rcases hd with ⟨i, a⟩; simp only [List.map_cons, List.nodup_cons] at hnd
      have hrec := ih (substVar φ i a) hnd.2
      have hmap : (tl.map fun p => (substVar φ i a).freq p.1) = (tl.map fun p => φ.freq p.1) :=
        List.map_congr_left fun p hp => by
          have hne : p.1 ≠ i := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
          simp [freq_substVar, hne]
      rw [hmap] at hrec; have h1 := leafSize_substVar φ i a
      simp only [substList, List.map_cons, List.sum_cons]; omega

/-- Complete specification of `restrictList`. -/
theorem restrictList_spec {n : Nat} (φ : STForm n) (α : List (Fin n × Bool))
    (hnd : (α.map Prod.fst).Nodup) :
    (restrictList φ α).IsIrreducible ∧
    (∀ x, (restrictList φ α).eval x = φ.eval (updateList x α)) ∧
    (∀ j ∈ α.map Prod.fst, (restrictList φ α).freq j = 0) ∧
    (∀ j, (restrictList φ α).freq j ≤ φ.freq j) ∧
    (restrictList φ α).leafSize + (α.map fun p => φ.freq p.1).sum ≤ φ.leafSize := by
  obtain ⟨hirr, evs, frs, lss, _⟩ := simplify_spec (elimLitAbsorb (elimConsts (substList φ α)))
  obtain ⟨evl, frl, lsl, _, _⟩ := elimLitAbsorb_spec (elimConsts (substList φ α))
  obtain ⟨evc, frc, lsc, _, _, _⟩ := elimConsts_spec (substList φ α)
  have hsub := leafSize_substList φ α hnd
  refine ⟨hirr, fun x => ((evs x).trans (evl x)).trans ((evc x).trans (eval_substList φ α x)),
    fun j hj => by
      have hle := ((frs j).trans (frl j)).trans (frc j); dsimp only [restrictList]
      simp only [freq_substList, hj, ↓reduceIte] at hle; omega,
    fun j => by
      have hle := ((frs j).trans (frl j)).trans (frc j); dsimp only [restrictList]
      rw [freq_substList] at hle; split at hle <;> omega,
    by dsimp only [restrictList]; omega⟩

/-- Context `substList` helper. -/
def STCtx.substList {n : Nat} (C : STCtx n) : List (Fin n × Bool) → STCtx n
  | [] => C | (i, a) :: rest => (C.substVar i a).substList rest

/-- `substList` commutes with `STCtx.plug`. -/
theorem STCtx.substList_plug {n : Nat} (C : STCtx n) (s : STForm n) (α : List (Fin n × Bool)) :
    STForm.substList (C.plug s) α = (C.substList α).plug (STForm.substList s α) := by
  induction α generalizing C s with
  | nil => rfl
  | cons hd _ ih =>
      rcases hd with ⟨i, a⟩
      simp only [STForm.substList, STCtx.substList, STCtx.substVar_plug]
      exact ih _ _

/-! ## Section 5: Repaired Bernoulli (`[ST12-E1]`), `Observations 2.5–2.7` (`[ST12-E2]`), & `Lemma 2.8` -/

/-- Pure-rational integer Bernoulli inequality: `(1 + x)^k ≥ 1 + k * x` for `x ≥ -1`. -/
theorem rat_bernoulli_ge_neg_one {x : ℚ} (hx : -1 ≤ x) (k : Nat) : 1 + (k : ℚ) * x ≤ (1 + x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]; push_cast
      have h1 : 0 ≤ 1 + x := by linarith
      have h2 : 0 ≤ (k : ℚ) * (x * x) := mul_nonneg (Nat.cast_nonneg k) (mul_self_nonneg x)
      nlinarith

/-- Pure-rational Bernoulli for rational exponent `b = p / q ≥ 1` (`[ST12-E1]` repair):
`(1 - (p / q) * x) ^ q ≤ (1 - x) ^ p` whenever `1 ≤ q ≤ p`, `0 ≤ x`, and `p * x ≤ q`. -/
theorem st12_bernoulli_rat_ge_one {p q : Nat} {x : ℚ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (hx0 : 0 ≤ x) (hpx : (p : ℚ) * x ≤ (q : ℚ)) :
    (1 - (p : ℚ) / (q : ℚ) * x) ^ q ≤ (1 - x) ^ p := by
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have hind : ∀ d : Nat, ((q + d : Nat) : ℚ) * x ≤ (q : ℚ) →
      (1 - ((q + d : Nat) : ℚ) / (q : ℚ) * x) ^ q ≤ (1 - x) ^ (q + d) := by
    intro d; induction d with
    | zero => intro _; simp [div_self hqpos.ne']
    | succ d ih =>
        intro hpx1; set m : Nat := q + d
        rw [show q + (d + 1) = m + 1 by omega] at hpx1 ⊢
        have hpm : (m : ℚ) * x ≤ (q : ℚ) := by
          have hle : (m : ℚ) ≤ ((m + 1 : Nat) : ℚ) := by exact_mod_cast Nat.le_succ m
          nlinarith
        have hih := ih hpm
        set A : ℚ := 1 - (m : ℚ) / (q : ℚ) * x
        set B : ℚ := 1 - ((m + 1 : Nat) : ℚ) / (q : ℚ) * x
        have hB0 : 0 ≤ B := by
          have : ((m + 1 : Nat) : ℚ) / (q : ℚ) * x ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hqpos]; exact hpx1
          linarith
        have hB_le : B ≤ 1 - x := by
          have h1 : (1 : ℚ) ≤ ((m + 1 : Nat) : ℚ) / (q : ℚ) := by
            rw [one_le_div hqpos]; exact_mod_cast (show q ≤ m + 1 by omega)
          have : x ≤ ((m + 1 : Nat) : ℚ) / (q : ℚ) * x := by nlinarith
          linarith
        have h1mx : 0 ≤ 1 - x := by linarith
        rw [pow_succ]; change B ^ q ≤ (1 - x) ^ m * (1 - x)
        by_cases hBz : B = 0
        · rw [hBz, zero_pow (by omega)]; positivity
        · have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBz)
          have hAB : A = B + x / (q : ℚ) := by dsimp only [A, B]; push_cast; field_simp [hqpos.ne']; ring
          have hu0 : -1 ≤ x / ((q : ℚ) * B) := by
            have : 0 ≤ x / ((q : ℚ) * B) := by positivity
            linarith
          have hb := rat_bernoulli_ge_neg_one hu0 q
          have h1pu : 1 + x / ((q : ℚ) * B) = A / B := by
            rw [hAB]; field_simp [hqpos.ne', hBpos.ne']
          have hrhs : 1 + (q : ℚ) * (x / ((q : ℚ) * B)) = (B + x) / B := by
            field_simp [hqpos.ne', hBpos.ne']
          rw [h1pu, hrhs, div_pow] at hb
          have hBq : (B + x) / B * B ^ q ≤ A ^ q := by
            have hmul := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℚ) ≤ B ^ q)
            rwa [div_mul_cancel₀ _ (by positivity : B ^ q ≠ 0)] at hmul
          have hqpow : B ^ q = B ^ (q - 1) * B := by
            conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ]
          have hBq_rw : (B + x) / B * B ^ q = B ^ (q - 1) * (B + x) := by
            rw [hqpow]; field_simp [hBpos.ne']
          rw [hBq_rw] at hBq
          have hkey : B ≤ (B + x) * (1 - x) := by nlinarith
          calc B ^ q = B ^ (q - 1) * B := hqpow
            _ ≤ B ^ (q - 1) * ((B + x) * (1 - x)) := mul_le_mul_of_nonneg_left hkey (by positivity)
            _ = (B ^ (q - 1) * (B + x)) * (1 - x) := by ring
            _ ≤ A ^ q * (1 - x) := mul_le_mul_of_nonneg_right hBq h1mx
            _ ≤ (1 - x) ^ m * (1 - x) := mul_le_mul_of_nonneg_right hih h1mx
  have h := hind (p - q) (by rwa [Nat.add_sub_of_le hqp])
  rwa [Nat.add_sub_of_le hqp] at h

/-- **`[ST12-E1]` Refutation (`st12_e1_bernoulli_refutation`):**
Printed `Observation 2.5` cites `1 - b x ≤ (1 - x)^b` for `0 < b, x < 1`, refuted at `b = x = 1/2`. -/
theorem st12_e1_bernoulli_refutation : ((1 : ℚ) - (1 / 2) * (1 / 2)) ^ 2 > (1 - (1 / 2 : ℚ)) ^ 1 := by
  norm_num

/-- **Repaired Observation 2.5 (`st12_obs2_5_single_var_shrink`).** -/
theorem st12_obs2_5_single_var_shrink {n : Nat} (φ : STForm n) (i : Fin n) (a : Bool)
    {m K : Nat} (hm : 1 ≤ m) (hK : 1 ≤ K) :
    (restrictVar φ i a).leafSize + φ.freq i ≤ φ.leafSize ∧
    ((φ.leafSize : ℚ) / (m : ℚ) + (φ.leafSize : ℚ) / ((K : ℚ) * (m : ℚ)) ≤ (φ.freq i : ℚ) →
      ((restrictVar φ i a).leafSize : ℚ) ^ K ≤ (φ.leafSize : ℚ) ^ K * (1 - 1 / (m : ℚ)) ^ (K + 1)) := by
  have h1 : (restrictVar φ i a).leafSize + φ.freq i ≤ φ.leafSize := by
    have hs := (simplify_spec (substVar φ i a)).2.2.2.1; have hl := leafSize_substVar φ i a
    dsimp only [restrictVar]; omega
  refine ⟨h1, fun hfreq => ?_⟩
  by_cases hL0 : φ.leafSize = 0
  · have hr0 : (restrictVar φ i a).leafSize = 0 := by omega
    rw [hL0, hr0]; simp [zero_pow (Nat.pos_iff_ne_zero.mp hK)]
  · have hLpos : (0 : ℚ) < (φ.leafSize : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hL0
    have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
    have hKpos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
    have hlin : ((restrictVar φ i a).leafSize : ℚ) ≤
        (φ.leafSize : ℚ) * (1 - ((K + 1 : Nat) : ℚ) / (K : ℚ) * (1 / (m : ℚ))) := by
      have h1q : ((restrictVar φ i a).leafSize : ℚ) + (φ.freq i : ℚ) ≤ (φ.leafSize : ℚ) := by exact_mod_cast h1
      have hrw : (φ.leafSize : ℚ) * (1 - ((K + 1 : Nat) : ℚ) / (K : ℚ) * (1 / (m : ℚ))) =
          (φ.leafSize : ℚ) - (φ.leafSize : ℚ) / (m : ℚ) - (φ.leafSize : ℚ) / ((K : ℚ) * (m : ℚ)) := by
        push_cast; field_simp [hmpos.ne', hKpos.ne']; ring
      rw [hrw]; linarith
    have hfac_nn : 0 ≤ 1 - ((K + 1 : Nat) : ℚ) / (K : ℚ) * (1 / (m : ℚ)) := by
      by_contra hlt; push Not at hlt
      have hnn : (0 : ℚ) ≤ ((restrictVar φ i a).leafSize : ℚ) := Nat.cast_nonneg _
      have hneg := mul_neg_of_pos_of_neg hLpos hlt; linarith
    have hpx : ((K + 1 : Nat) : ℚ) * (1 / (m : ℚ)) ≤ (K : ℚ) := by
      have hle1 : ((K + 1 : Nat) : ℚ) / (K : ℚ) * (1 / (m : ℚ)) ≤ 1 := by linarith
      rwa [div_mul_eq_mul_div, div_le_one hKpos] at hle1
    calc ((restrictVar φ i a).leafSize : ℚ) ^ K
        ≤ ((φ.leafSize : ℚ) * (1 - ((K + 1 : Nat) : ℚ) / (K : ℚ) * (1 / (m : ℚ)))) ^ K :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hlin K
      _ = (φ.leafSize : ℚ) ^ K * (1 - ((K + 1 : Nat) : ℚ) / (K : ℚ) * (1 / (m : ℚ))) ^ K := mul_pow _ _ K
      _ ≤ (φ.leafSize : ℚ) ^ K * (1 - 1 / (m : ℚ)) ^ (K + 1) :=
          mul_le_mul_of_nonneg_left (st12_bernoulli_rat_ge_one hK (Nat.le_succ K) (by positivity) hpx) (by positivity)

/-- Place `(v, u)` in left or right child order under gate `g`. -/
def mkOrderedGate {n : Nat} (isLeft : Bool) (g : STGate) (v u : STForm n) : STForm n :=
  if isLeft then .gate g v u else .gate g u v

private theorem elimLitAbsorb_elimConsts_plug_le {n : Nat} (D : STCtx n) (s : STForm n) :
    (elimLitAbsorb (elimConsts (D.plug s))).leafSize ≤ D.leafSize + (elimLitAbsorb (elimConsts s)).leafSize := by
  have hgate : ∀ (gg : STGate) (a b : STForm n),
      (elimLitAbsorb (mkGateElim gg a b)).leafSize ≤ (elimLitAbsorb a).leafSize + b.leafSize ∧
      (elimLitAbsorb (mkGateElim gg a b)).leafSize ≤ a.leafSize + (elimLitAbsorb b).leafSize := by
    intro gg a b
    have hgl : (elimLitAbsorb (.gate gg a b)).leafSize ≤ (elimLitAbsorb a).leafSize + (elimLitAbsorb b).leafSize := by
      cases gg with
      | xor => exact (mkGateElim_spec .xor _ _).2.2.1
      | nonLin io => exact (mkNonLinAbsorb_spec io _ _).2.2.1
    have ha := (elimLitAbsorb_spec a).2.2.1; have hb := (elimLitAbsorb_spec b).2.2.1
    rcases mkGateElim_cases gg a b with ⟨_, h⟩ | h | h | h | h | h <;> rw [h]
    · simp [elimLitAbsorb, leafSize]
    · exact ⟨Nat.le_add_right _ _, by omega⟩
    · exact ⟨by omega, Nat.le_add_left _ _⟩
    · rw [elimLitAbsorb_neg, leafSize_neg]; exact ⟨Nat.le_add_right _ _, by omega⟩
    · rw [elimLitAbsorb_neg, leafSize_neg]; exact ⟨by omega, Nat.le_add_left _ _⟩
    · exact ⟨by omega, by omega⟩
  induction D with
  | hole => simp [STCtx.plug, STCtx.leafSize]
  | gateL gg C' r ih =>
      simp only [STCtx.plug, STCtx.leafSize, elimConsts]
      have h1 := (hgate gg (elimConsts (C'.plug s)) (elimConsts r)).1
      have h2 := (elimConsts_spec r).2.2.1; omega
  | gateR gg l C' ih =>
      simp only [STCtx.plug, STCtx.leafSize, elimConsts]
      have h1 := (hgate gg (elimConsts l) (elimConsts (C'.plug s))).2
      have h2 := (elimConsts_spec l).2.2.1; omega

/-- **Observation 2.6 (`st12_obs2_6_kill_sibling_shrink`):**
Unified left/right child version: if `v` evaluates to `isOr` under `α` covering `v.vars`, and `u`
contains a variable outside `α`, then `L(φ[α]) + ∑_{p ∈ α} freq_φ(p.1) + 1 ≤ L(φ)`. -/
theorem st12_obs2_6_kill_sibling_shrink {n : Nat} (C : STCtx n) (isLeft isOr : Bool)
    (v u : STForm n) (α : List (Fin n × Bool)) (hnd : (α.map Prod.fst).Nodup)
    (hv_cov : ∀ i ∈ v.vars, i ∈ α.map Prod.fst) (hkill : ∀ x, v.eval (updateList x α) = isOr)
    (hy : ∃ y, 0 < u.freq y ∧ y ∉ α.map Prod.fst) :
    let φ := C.plug (mkOrderedGate isLeft (.nonLin isOr) v u)
    (restrictList φ α).leafSize + (α.map fun p => φ.freq p.1).sum + 1 ≤ φ.leafSize := by
  intro φ
  have hv_const : elimConsts (substList v α) = .const isOr := by
    obtain ⟨hev, hfr, _, _, hok, _⟩ := elimConsts_spec (substList v α)
    rcases hok with hnc | ⟨b, hb⟩
    · exfalso; have hpos := (hasNoConst_leafSize_and_nodeCount hnc).1
      have hls0 : (elimConsts (substList v α)).leafSize = 0 := by
        rw [← sum_freq_eq_leafSize]; refine Finset.sum_eq_zero fun i _ => ?_
        have h1 := hfr i; rw [freq_substList] at h1; by_cases hmem : i ∈ α.map Prod.fst
        · simp [hmem] at h1; omega
        · simp [hmem] at h1
          have hv0 : v.freq i = 0 := by by_contra hnz; exact hmem (hv_cov i (mem_vars.mpr (Nat.pos_of_ne_zero hnz)))
          omega
      omega
    · have heq := hev (vecZero n); rw [hb, eval, eval_substList, hkill] at heq; rw [hb, heq]
  have hgate_kill : elimConsts (substList (mkOrderedGate isLeft (.nonLin isOr) v u) α) = .const isOr := by
    cases isLeft
    · simp only [mkOrderedGate, Bool.false_eq_true, ↓reduceIte, substList_gate, elimConsts, hv_const]
      cases elimConsts (substList u α) with
      | const b => cases isOr <;> cases b <;> rfl
      | _ => cases isOr <;> rfl
    · simp only [mkOrderedGate, ↓reduceIte, substList_gate, elimConsts, hv_const]; cases isOr <;> rfl
  have hu_pos : 1 ≤ (substList u α).leafSize := by
    obtain ⟨y, hypos, hynot⟩ := hy; have hfy : (substList u α).freq y = u.freq y := by simp [freq_substList, hynot]
    have hfl := freq_le_leafSize (substList u α) y; omega
  have hsub_all := leafSize_substList φ α hnd
  have hplug_ls : (substList φ α).leafSize =
      (C.substList α).leafSize + (substList v α).leafSize + (substList u α).leafSize := by
    dsimp only [φ]; rw [STCtx.substList_plug, STCtx.leafSize_plug]
    cases isLeft <;> simp [mkOrderedGate, substList_gate, leafSize] <;> omega
  have hctx := elimLitAbsorb_elimConsts_plug_le (C.substList α)
    (substList (mkOrderedGate isLeft (.nonLin isOr) v u) α)
  rw [← STCtx.substList_plug, hgate_kill] at hctx; simp only [elimLitAbsorb, leafSize, add_zero] at hctx
  have hsimp := (simplify_spec (elimLitAbsorb (elimConsts (substList φ α)))).2.2.2.1
  change (elimLitAbsorb (elimConsts (substList φ α))).leafSize ≤ (C.substList α).leafSize at hctx
  dsimp only [restrictList] at hsimp ⊢; omega

/-- Helper: constant-free `ψ` with `leafSize = 1` and `freq x = 1` is `.varLit x p`. -/
theorem eq_lit_of_hasNoConst_leafSize_one {n : Nat} {ψ : STForm n} {x : Fin n}
    (hnc : ψ.HasNoConst) (hls : ψ.leafSize = 1) (hfx : ψ.freq x = 1) : ∃ p : Bool, ψ = .varLit x p := by
  cases ψ with
  | const _ => exact False.elim hnc
  | varLit j p =>
      simp only [freq] at hfx
      have hjx : j = x := by
        by_cases h : j = x
        · exact h
        · simp [h] at hfx
      exact ⟨p, hjx ▸ rfl⟩
  | gate _ _ _ =>
      have h1 := (hasNoConst_leafSize_and_nodeCount hnc.1).1
      have h2 := (hasNoConst_leafSize_and_nodeCount hnc.2).1; simp only [leafSize] at hls; omega

private theorem elimConsts_substList_single_var_lit {n : Nat} {v : STForm n} {x : Fin n}
    (hlin : v.isLinear = true) (hfx : v.freq x = 1) (α : List (Fin n × Bool))
    (hxnot : x ∉ α.map Prod.fst) (hcov : ∀ i ∈ v.vars, i = x ∨ i ∈ α.map Prod.fst) :
    ∃ p : Bool, elimConsts (substList v α) = .varLit x p := by
  have hsub_fx : (substList v α).freq x = 1 := by simp [freq_substList, hxnot, hfx]
  have hsub_other : ∀ j ≠ x, (substList v α).freq j = 0 := fun j hj => by
    rw [freq_substList]; by_cases hm : j ∈ α.map Prod.fst
    · simp [hm]
    · simp only [hm, ↓reduceIte]; by_contra hnz
      rcases hcov j (mem_vars.mpr (Nat.pos_of_ne_zero hnz)) with rfl | hmem
      · exact hj rfl
      · exact hm hmem
  have hec := elimConsts_spec (substList v α)
  have hsub_lin : (substList v α).isLinear = true := by
    clear hsub_fx hsub_other hec hcov hxnot hfx
    induction α generalizing v with
    | nil => exact hlin
    | cons hd _ ih => rcases hd with ⟨i, a⟩; exact ih (by rw [(substVar_props v i a).2.1]; exact hlin)
  have hdep : (elimConsts (substList v α)).eval (vecZero n) ≠ (elimConsts (substList v α)).eval (vecUnit n x) := by
    rw [hec.1, hec.1, eval_of_isLinear hsub_lin, eval_of_isLinear hsub_lin]
    have hlv : linVec (substList v α) = vecUnit n x := by
      funext j; dsimp only [linVec, vecUnit]; by_cases hj : j = x
      · subst hj; simp [hsub_fx]
      · simp [hsub_other j hj, hj]
    rw [hlv, f2Dot_unit_left, f2Dot_unit_left]; simp [vecZero, vecUnit]
  rcases hec.2.2.2.2.1 with hnc | ⟨b, hb⟩
  · have h0 : ∑ j ∈ Finset.univ.erase x, (elimConsts (substList v α)).freq j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hle := hec.2.1 j; rw [hsub_other j (Finset.ne_of_mem_erase hj)] at hle; omega
    have hls_le : (elimConsts (substList v α)).leafSize ≤ 1 := by
      rw [← sum_freq_eq_leafSize, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), h0]
      have hle := hec.2.1 x; omega
    have hls1 : (elimConsts (substList v α)).leafSize = 1 := by
      have hp := (hasNoConst_leafSize_and_nodeCount hnc).1; omega
    have hfx1 : (elimConsts (substList v α)).freq x = 1 := by
      rw [← sum_freq_eq_leafSize, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), h0] at hls1; omega
    exact eq_lit_of_hasNoConst_leafSize_one hnc hls1 hfx1
  · exfalso; rw [hb] at hdep; exact hdep rfl

/-- **Observation 2.7 (`st12_obs2_7_shared_var_shrink`, `[ST12-E2]`):**
Unified left/right child version: for every assignment `α` to `v.vars \ {x}` with `x ∈ v.vars ∩ u.vars`,
`L(φ[α]) + ∑_{p ∈ α} freq_φ(p.1) + 1 ≤ L(φ)`. -/
theorem st12_obs2_7_shared_var_shrink {n : Nat} (C : STCtx n) (isLeft isOr : Bool)
    (v u : STForm n) (x : Fin n) (hv_lin : v.isLinear = true) (hvx : v.freq x = 1)
    (hux : 0 < u.freq x) (α : List (Fin n × Bool)) (hnd : (α.map Prod.fst).Nodup)
    (hxnot : x ∉ α.map Prod.fst) (hv_cov : ∀ i ∈ v.vars, i = x ∨ i ∈ α.map Prod.fst) :
    let φ := C.plug (mkOrderedGate isLeft (.nonLin isOr) v u)
    (restrictList φ α).leafSize + (α.map fun p => φ.freq p.1).sum + 1 ≤ φ.leafSize := by
  intro φ
  have hsub_all := leafSize_substList φ α hnd
  have hplug_ls : (substList φ α).leafSize =
      (C.substList α).leafSize + (substList v α).leafSize + (substList u α).leafSize := by
    dsimp only [φ]; rw [STCtx.substList_plug, STCtx.leafSize_plug]
    cases isLeft <;> simp [mkOrderedGate, substList_gate, leafSize] <;> omega
  obtain ⟨p, hvp⟩ := elimConsts_substList_single_var_lit hv_lin hvx α hxnot hv_cov
  have hux' : 0 < (substList u α).freq x := by simp [freq_substList, hxnot, hux]
  have hv_ls : 1 ≤ (substList v α).leafSize := by
    have hfx1 : (substList v α).freq x = 1 := by simp [freq_substList, hxnot, hvx]
    have hfl := freq_le_leafSize (substList v α) x; omega
  have huv_drop : (elimLitAbsorb (elimConsts (substList (mkOrderedGate isLeft (.nonLin isOr) v u) α))).leafSize + 1 ≤
      (substList v α).leafSize + (substList u α).leafSize := by
    set u' := elimConsts (substList u α)
    have hu'_le := (elimConsts_spec (substList u α)).2.2.1
    by_cases hdrop_u : u'.leafSize < (substList u α).leafSize
    · cases isLeft
      · simp only [mkOrderedGate, Bool.false_eq_true, ↓reduceIte, substList_gate, elimConsts, hvp]
        have h1 := (elimLitAbsorb_spec (mkGateElim (.nonLin isOr) u' (.varLit x p))).2.2.1
        have h2 := (mkGateElim_spec (.nonLin isOr) u' (.varLit x p)).2.2.1
        simp only [leafSize] at h2; dsimp only [u'] at h1 h2 hdrop_u; omega
      · simp only [mkOrderedGate, ↓reduceIte, substList_gate, elimConsts, hvp]
        have h1 := (elimLitAbsorb_spec (mkGateElim (.nonLin isOr) (.varLit x p) u')).2.2.1
        have h2 := (mkGateElim_spec (.nonLin isOr) (.varLit x p) u').2.2.1
        simp only [leafSize] at h2; dsimp only [u'] at h1 h2 hdrop_u; omega
    · have hfeq_u : u'.freq x = (substList u α).freq x := by
        by_contra hne
        have hs := Finset.sum_lt_sum (fun j _ => (elimConsts_spec (substList u α)).2.1 j)
          ⟨x, Finset.mem_univ x, Nat.lt_of_le_of_ne ((elimConsts_spec _).2.1 x) hne⟩
        rw [sum_freq_eq_leafSize, sum_freq_eq_leafSize] at hs; exact hdrop_u hs
      have hu'_fx : 0 < u'.freq x := by omega
      have hu'_nc : ∀ b, u' ≠ .const b := fun b hb => by rw [hb] at hu'_fx; simp [freq] at hu'_fx
      cases isLeft
      · simp only [mkOrderedGate, Bool.false_eq_true, ↓reduceIte, substList_gate, elimConsts, hvp]
        rw [(mkGateElim_spec (.nonLin isOr) u' (.varLit x p)).2.2.2.2.2.1 hu'_nc (fun _ h => (by cases h))]
        have hlt := (elimLitAbsorb_spec (.gate (.nonLin isOr) u' (.varLit x p))).2.2.2.2
          (fun hla => by have h0 := hla.2.2.2 x p rfl; omega)
        simp only [leafSize] at hlt; dsimp only [u'] at hlt hu'_le ⊢; omega
      · simp only [mkOrderedGate, ↓reduceIte, substList_gate, elimConsts, hvp]
        rw [(mkGateElim_spec (.nonLin isOr) (.varLit x p) u').2.2.2.2.2.1 (fun _ h => (by cases h)) hu'_nc]
        have hlt := (elimLitAbsorb_spec (.gate (.nonLin isOr) (.varLit x p) u')).2.2.2.2
          (fun hla => by have h0 := hla.2.2.1 x p rfl; omega)
        simp only [leafSize] at hlt; dsimp only [u'] at hlt hu'_le ⊢; omega
  have hctx := elimLitAbsorb_elimConsts_plug_le (C.substList α) (substList (mkOrderedGate isLeft (.nonLin isOr) v u) α)
  rw [← STCtx.substList_plug] at hctx
  change (elimLitAbsorb (elimConsts (substList φ α))).leafSize ≤
    (C.substList α).leafSize +
      (elimLitAbsorb (elimConsts (substList (mkOrderedGate isLeft (.nonLin isOr) v u) α))).leafSize at hctx
  have hsimp := (simplify_spec (elimLitAbsorb (elimConsts (substList φ α)))).2.2.2.1
  dsimp only [restrictList] at hsimp ⊢; omega

/-- **`[ST12-E2]` Refutation (`st12_e2_obs27_k1_refutation`):**
At `k = 1, m = 2, L = 2`, printed `Observation 2.7` gives `2 * (2/3)^2 = 8/9 < 1`. -/
theorem st12_e2_obs27_k1_refutation : (2 : ℚ) * (1 - 1 / (2 - 1 + 2 : ℚ)) ^ (1 + 2 / 2) < 1 := by norm_num

/-- **`[ST12-E2]` Automatic `k ≥ 2` Guard in `Case 3b` (`st12_case3b_k_ge_two`).** -/
theorem st12_case3b_k_ge_two {n : Nat} {isLeft isOr : Bool} {v u : STForm n} {x : Fin n}
    (hv_nc : v.HasNoConst) (hv_fx : v.freq x = 1) (hu_fx : 0 < u.freq x)
    (hla : (mkOrderedGate isLeft (.nonLin isOr) v u).NoLitAbsorption) :
    2 ≤ v.leafSize ∧ 2 ≤ v.vars.card := by
  have hls1 := (hasNoConst_leafSize_and_nodeCount hv_nc).1
  by_cases h1 : v.leafSize = 1
  · exfalso; obtain ⟨p, hvlit⟩ := eq_lit_of_hasNoConst_leafSize_one hv_nc h1 hv_fx
    cases isLeft
    · simp only [mkOrderedGate, Bool.false_eq_true, ↓reduceIte] at hla; have h0 := hla.2.2.2 x p hvlit; omega
    · simp only [mkOrderedGate, ↓reduceIte] at hla; have h0 := hla.2.2.1 x p hvlit; omega
  · refine ⟨by omega, ?_⟩; by_contra hlt
    have hsub : v.vars ⊆ {x} := fun j hj => by
      by_contra hne
      have hpair : ({j, x} : Finset (Fin n)) ⊆ v.vars := fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hj
        · exact mem_vars.mpr (by omega)
      have hc := Finset.card_le_card hpair; rw [Finset.card_pair (by simpa using hne)] at hc; omega
    have hls_eq := sum_freq_subset_eq_leafSize v hsub; simp only [Finset.sum_singleton] at hls_eq; omega

/-- **Fact 2.10 (`st12_fact2_10_heavy_and_lowfreq`).** -/
theorem st12_fact2_10_heavy_and_lowfreq {n : Nat} (φ : STForm n) (A : Finset (Fin n))
    (hvars : φ.vars ⊆ A) (hm : 1 ≤ A.card) (hLpos : 1 ≤ φ.leafSize) :
    let m : Nat := A.card
    let c : ℚ := (φ.leafSize : ℚ) / (m : ℚ)
    let heavy := ((mlinTagged .root φ).filter fun e => decide (8 * c < (e.2.leafSize : ℚ))).length
    let lowMlin := ((mlinTagged .root φ).filter fun e =>
      decide (∃ x : Fin n, 0 < e.2.freq x ∧ (φ.freq x : ℚ) < c)).length
    8 * heavy ≤ m ∧ ((∀ x ∈ A, (φ.freq x : ℚ) < c + 1 / (8 * c)) → 8 * lowMlin ≤ m) := by
  intro m c heavy lowMlin
  have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hcpos : 0 < c := by dsimp only [c]; positivity
  have hheavy : 8 * heavy ≤ m := by
    have hfilt : ∀ xs : List (ParentKind × STForm n),
        (((xs.filter fun e => decide (8 * c < (e.2.leafSize : ℚ))).length : ℚ) * (8 * c)) ≤
          (((xs.map fun e => e.2.leafSize).sum : Nat) : ℚ) := by
      intro xs; induction xs with
      | nil => simp
      | cons e _ ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons, Nat.cast_add]
          by_cases hgt : 8 * c < (e.2.leafSize : ℚ)
          · simp only [hgt, decide_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
            rw [add_mul, one_mul]; linarith
          · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hnn : (0 : ℚ) ≤ (e.2.leafSize : ℚ) := Nat.cast_nonneg _; linarith
    have h1 := hfilt (mlinTagged .root φ)
    rw [sum_leafSize_mlinTagged .root φ] at h1
    have hL_eq : (φ.leafSize : ℚ) = c * (m : ℚ) := by dsimp only [c]; field_simp [hmpos.ne']
    rw [hL_eq] at h1
    exact_mod_cast le_of_mul_le_mul_right
      (by dsimp only [heavy]; linarith : (8 * heavy : ℚ) * c ≤ (m : ℚ) * c) hcpos
  refine ⟨hheavy, fun hnocase2 => ?_⟩
  let S_low := A.filter fun x => (φ.freq x : ℚ) < c
  let S_hi := A.filter fun x => ¬ ((φ.freq x : ℚ) < c)
  have hdisj : Disjoint S_low S_hi :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : S_low ∪ S_hi = A := by ext x; simp only [S_low, S_hi, Finset.mem_union, Finset.mem_filter]; tauto
  have hcard_sum : S_low.card + S_hi.card = m := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hL : ∑ x ∈ A, (φ.freq x : ℚ) = (φ.leafSize : ℚ) := by exact_mod_cast sum_freq_subset_eq_leafSize φ hvars
  have hex_hi : ∃ x0 ∈ A, c ≤ (φ.freq x0 : ℚ) := by
    by_contra hall; push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hm) hall
    rw [hL, Finset.sum_const, nsmul_eq_mul] at hlt
    have hmceq : (m : ℚ) * c = (φ.leafSize : ℚ) := by dsimp only [m, c]; field_simp [hmpos.ne']
    linarith
  obtain ⟨x0, hx0A, hx0ge⟩ := hex_hi
  have hx0lt := hnocase2 x0 hx0A
  have hsum_zero : ∑ x ∈ A, ((φ.freq x : ℚ) - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hL]
    dsimp only [m, c]; field_simp [hmpos.ne']; ring
  have hsplit : ∑ x ∈ S_low, (c - (φ.freq x : ℚ)) = ∑ x ∈ S_hi, ((φ.freq x : ℚ) - c) := by
    rw [← hunion, Finset.sum_union hdisj] at hsum_zero
    have hneg : ∑ x ∈ S_low, ((φ.freq x : ℚ) - c) = - ∑ x ∈ S_low, (c - (φ.freq x : ℚ)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hlow_card : (S_low.card : ℚ) ≤ (m : ℚ) / (8 * c) := by
    have hL1 : (S_low.card : ℚ) * (1 - 1 / (8 * c)) ≤ ∑ x ∈ S_low, (c - (φ.freq x : ℚ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun x hx => ?_
      have hlt_nat : φ.freq x < φ.freq x0 := by exact_mod_cast lt_of_lt_of_le (Finset.mem_filter.mp hx).2 hx0ge
      have h1 : (φ.freq x : ℚ) + 1 ≤ (φ.freq x0 : ℚ) := by exact_mod_cast hlt_nat
      linarith
    have hR1 : ∑ x ∈ S_hi, ((φ.freq x : ℚ) - c) ≤ (S_hi.card : ℚ) * (1 / (8 * c)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x hx => by have h := hnocase2 x (Finset.mem_filter.mp hx).1; linarith
    have hcs : (S_low.card : ℚ) + (S_hi.card : ℚ) = (m : ℚ) := by exact_mod_cast hcard_sum
    have hle : (S_low.card : ℚ) ≤ ((S_low.card : ℚ) + (S_hi.card : ℚ)) * (1 / (8 * c)) := by linarith
    rwa [hcs, mul_one_div] at hle
  let S_low_all := Finset.univ.filter fun x : Fin n => (φ.freq x : ℚ) < c
  have hlow_le : lowMlin ≤ ∑ x ∈ S_low_all, φ.freq x := by
    have haux : ∀ xs : List (ParentKind × STForm n),
        (xs.filter fun e => decide (∃ x : Fin n, 0 < e.2.freq x ∧ (φ.freq x : ℚ) < c)).length ≤
          ∑ x ∈ S_low_all, (xs.map fun e => e.2.freq x).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons e _ ih =>
          simp only [List.filter_cons]
          simp_rw [List.map_cons, List.sum_cons]
          rw [Finset.sum_add_distrib]
          by_cases hex : ∃ x : Fin n, 0 < e.2.freq x ∧ (φ.freq x : ℚ) < c
          · simp only [hex, decide_true, ↓reduceIte, List.length_cons]; obtain ⟨x, hxpos, hxlt⟩ := hex
            have hmem : x ∈ S_low_all := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxlt⟩
            have hle : 1 ≤ ∑ y ∈ S_low_all, e.2.freq y :=
              le_trans hxpos (Finset.single_le_sum (f := fun y => e.2.freq y) (fun _ _ => Nat.zero_le _) hmem)
            omega
          · simp only [hex, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    have h1 := haux (mlinTagged .root φ)
    rwa [Finset.sum_congr rfl fun x _ => sum_freq_mlinTagged .root φ x] at h1
  have hsum_eq : ∑ x ∈ S_low_all, φ.freq x = ∑ x ∈ S_low, φ.freq x := by
    symm; refine Finset.sum_subset
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩) fun x hx hnot => by
        by_contra hnz
        exact hnot (Finset.mem_filter.mpr ⟨hvars (mem_vars.mpr (Nat.pos_of_ne_zero hnz)), (Finset.mem_filter.mp hx).2⟩)
  have hsum_low : (∑ x ∈ S_low, (φ.freq x : ℚ)) ≤ (S_low.card : ℚ) * c := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => le_of_lt (Finset.mem_filter.mp hx).2
  have h1 : (lowMlin : ℚ) ≤ ∑ x ∈ S_low, (φ.freq x : ℚ) := by exact_mod_cast (hsum_eq ▸ hlow_le)
  have h2 := mul_le_mul_of_nonneg_right hlow_card (le_of_lt hcpos)
  have h3 : ((m : ℚ) / (8 * c)) * c = (m : ℚ) / 8 := by field_simp [hcpos.ne']
  exact_mod_cast (by linarith : (8 * lowMlin : ℚ) ≤ (m : ℚ))

/-- Structured witness for `Lemma 2.8` Case 3: context, gate polarity, maximal linear node, sibling, side. -/
structure Case3Witness (n : Nat) where
  -- Surrounding one-hole formula context.
  ctx : STCtx n
  -- `false` for `∧`, `true` for `∨`.
  isOr : Bool
  -- Maximal linear node under `∧`/`∨`.
  linNode : STForm n
  -- Sibling subformula under the same gate.
  sibling : STForm n
  -- `true` if `linNode` is the left child.
  isLeft : Bool

/-- Executable witness extractor for `Lemma 2.8` Case 3. -/
def findCase3Aux {n : Nat} (rootφ : STForm n) (c : ℚ) : STForm n → Option (Case3Witness n)
  | .const _ => none | .varLit _ _ => none
  | .gate .xor l r =>
      match findCase3Aux rootφ c l with
      | some w => some { w with ctx := .gateL .xor w.ctx r }
      | none => match findCase3Aux rootφ c r with
                | some w => some { w with ctx := .gateR .xor l w.ctx } | none => none
  | .gate (.nonLin isOr) l r =>
      if l.isLinear && decide ((l.leafSize : ℚ) ≤ 8 * c) &&
          decide (∀ x : Fin n, 0 < l.freq x → c ≤ (rootφ.freq x : ℚ)) then some ⟨.hole, isOr, l, r, true⟩
      else if r.isLinear && decide ((r.leafSize : ℚ) ≤ 8 * c) &&
          decide (∀ x : Fin n, 0 < r.freq x → c ≤ (rootφ.freq x : ℚ)) then some ⟨.hole, isOr, r, l, false⟩
      else match findCase3Aux rootφ c l with
           | some w => some { w with ctx := .gateL (.nonLin isOr) w.ctx r }
           | none => match findCase3Aux rootφ c r with
                     | some w => some { w with ctx := .gateR (.nonLin isOr) l w.ctx } | none => none

/-- Top-level Case 3 witness extractor on `φ` at density `c`. -/
def findCase3Witness {n : Nat} (φ : STForm n) (c : ℚ) : Option (Case3Witness n) := findCase3Aux φ c φ

private theorem findCase3Aux_none_of_isLinear {n : Nat} (rootφ : STForm n) (c : ℚ)
    {χ : STForm n} (hl : χ.isLinear = true) : findCase3Aux rootφ c χ = none := by
  induction χ with
  | const _ => rfl | varLit _ _ => rfl
  | gate g _ _ iha ihb => cases g with
    | nonLin _ => simp [isLinear] at hl
    | xor => simp only [isLinear, Bool.and_eq_true] at hl; simp [findCase3Aux, iha hl.1, ihb hl.2]

private theorem allMlinIrredundant_of_isLinear {n : Nat} {ψ : STForm n} (hlin : ψ.isLinear = true)
    (hi : ψ.AllMlinIrredundant) : ψ.IsIrredundantLinear := by
  cases ψ with
  | const _ => exact ⟨rfl, fun _ => by simp [freq]⟩
  | varLit _ _ => exact ⟨rfl, fun i => by simp [freq]; split <;> omega⟩
  | gate g _ _ => cases g with
    | nonLin _ => simp [isLinear] at hlin
    | xor => dsimp only [AllMlinIrredundant] at hi; simp [isLinear] at hlin; simpa [hlin] using hi

/-- Soundness of `findCase3Aux`. -/
theorem findCase3Aux_sound {n : Nat} (rootφ : STForm n) (c : ℚ) :
    ∀ {ψ : STForm n} {w : Case3Witness n}, findCase3Aux rootφ c ψ = some w →
      ψ = w.ctx.plug (mkOrderedGate w.isLeft (.nonLin w.isOr) w.linNode w.sibling) ∧
      w.linNode.isLinear = true ∧ (w.linNode.leafSize : ℚ) ≤ 8 * c ∧
      (∀ x : Fin n, 0 < w.linNode.freq x → c ≤ (rootφ.freq x : ℚ)) ∧
      (ψ.HasNoConst → w.linNode.HasNoConst ∧ w.sibling.HasNoConst) ∧
      (ψ.NoLitAbsorption → (mkOrderedGate w.isLeft (.nonLin w.isOr) w.linNode w.sibling).NoLitAbsorption) ∧
      (ψ.AllMlinIrredundant → w.linNode.IsIrredundantLinear) := by
  intro ψ; induction ψ with
  | const _ => intro _ h; cases h | varLit _ _ => intro _ h; cases h
  | gate gg l r ihl ihr =>
      intro w h; cases gg with
      | xor =>
          dsimp only [findCase3Aux] at h
          cases hl : findCase3Aux rootφ c l with
          | some w' =>
              rw [hl] at h; injection h with hw; subst hw
              obtain ⟨hp, hlin, hls, hfr, hnc, hla, hirr⟩ := ihl hl
              refine ⟨by simp [STCtx.plug, hp], hlin, hls, hfr, fun hn => hnc hn.1,
                fun ha => hla ha.1, fun hi => ?_⟩
              by_cases hxl : (l.isLinear && r.isLinear) = true
              · exfalso
                rw [findCase3Aux_none_of_isLinear rootφ c (Bool.and_eq_true _ _ |>.mp hxl).1] at hl
                cases hl
              · dsimp only [AllMlinIrredundant] at hi; simp only [hxl, ↓reduceIte] at hi; exact hirr hi.1
          | none =>
              rw [hl] at h; cases hr : findCase3Aux rootφ c r with
              | none => rw [hr] at h; cases h
              | some w' =>
                  rw [hr] at h; injection h with hw; subst hw
                  obtain ⟨hp, hlin, hls, hfr, hnc, hla, hirr⟩ := ihr hr
                  refine ⟨by simp [STCtx.plug, hp], hlin, hls, hfr, fun hn => hnc hn.2,
                    fun ha => hla ha.2, fun hi => ?_⟩
                  by_cases hxl : (l.isLinear && r.isLinear) = true
                  · exfalso
                    rw [findCase3Aux_none_of_isLinear rootφ c (Bool.and_eq_true _ _ |>.mp hxl).2] at hr
                    cases hr
                  · dsimp only [AllMlinIrredundant] at hi; simp only [hxl, ↓reduceIte] at hi; exact hirr hi.2
      | nonLin io =>
          dsimp only [findCase3Aux] at h; split_ifs at h with hL hR
          · injection h with hw; subst hw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hL
            exact ⟨rfl, hL.1.1, hL.1.2, hL.2, fun hn => ⟨hn.1, hn.2⟩, fun ha => ha,
              fun hi => allMlinIrredundant_of_isLinear hL.1.1 hi.1⟩
          · injection h with hw; subst hw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
            exact ⟨rfl, hR.1.1, hR.1.2, hR.2, fun hn => ⟨hn.2, hn.1⟩, fun ha => ha,
              fun hi => allMlinIrredundant_of_isLinear hR.1.1 hi.2⟩
          · cases hl : findCase3Aux rootφ c l with
            | some w' =>
                rw [hl] at h; injection h with hw; subst hw
                obtain ⟨hp, hlin, hls, hfr, hnc, hla, hirr⟩ := ihl hl
                exact ⟨by simp [STCtx.plug, hp], hlin, hls, hfr, fun hn => hnc hn.1,
                  fun ha => hla ha.1, fun hi => hirr hi.1⟩
            | none =>
                rw [hl] at h; cases hr : findCase3Aux rootφ c r with
                | none => rw [hr] at h; cases h
                | some w' =>
                    rw [hr] at h; injection h with hw; subst hw
                    obtain ⟨hp, hlin, hls, hfr, hnc, hla, hirr⟩ := ihr hr
                    exact ⟨by simp [STCtx.plug, hp], hlin, hls, hfr, fun hn => hnc hn.2,
                      fun ha => hla ha.2.1, fun hi => hirr hi.2⟩

/-- Completeness of `findCase3Aux`. -/
theorem findCase3Aux_complete {n : Nat} (rootφ : STForm n) (c : ℚ) (ψ : STForm n) :
    (∃ e ∈ mlinTagged .root ψ, e.1 = .andOr ∧ (e.2.leafSize : ℚ) ≤ 8 * c ∧
      ∀ x : Fin n, 0 < e.2.freq x → c ≤ (rootφ.freq x : ℚ)) →
    (findCase3Aux rootφ c ψ).isSome = true := by
  have haux : ∀ (p : ParentKind) (χ : STForm n),
      (∃ e ∈ mlinTagged p χ, e.1 = .andOr ∧ (e.2.leafSize : ℚ) ≤ 8 * c ∧
        ∀ x : Fin n, 0 < e.2.freq x → c ≤ (rootφ.freq x : ℚ)) →
      (p = .andOr ∧ χ.isLinear = true ∧ (χ.leafSize : ℚ) ≤ 8 * c ∧
        ∀ x : Fin n, 0 < χ.freq x → c ≤ (rootφ.freq x : ℚ)) ∨
      (findCase3Aux rootφ c χ).isSome = true := by
    intro p χ; induction χ generalizing p with
    | const _ => rintro ⟨e, he, h1, h2, h3⟩; simp [mlinTagged] at he; subst he; exact Or.inl ⟨h1, rfl, h2, h3⟩
    | varLit _ _ => rintro ⟨e, he, h1, h2, h3⟩; simp [mlinTagged] at he; subst he; exact Or.inl ⟨h1, rfl, h2, h3⟩
    | gate gg l r ihl ihr =>
        rintro ⟨e, he, htag, hls, hfr⟩; cases gg with
        | xor =>
            dsimp only [mlinTagged] at he; split at he
            · rename_i hlr; simp only [List.mem_singleton] at he; subst he
              exact Or.inl ⟨htag, by simpa [isLinear] using hlr, hls, hfr⟩
            · right; dsimp only [findCase3Aux]
              rcases List.mem_append.mp he with hl | hr
              · rcases ihl .xor ⟨e, hl, htag, hls, hfr⟩ with ⟨hb, _⟩ | hs
                · cases hb
                · cases h1 : findCase3Aux rootφ c l with | some _ => rfl | none => rw [h1] at hs; cases hs
              · rcases ihr .xor ⟨e, hr, htag, hls, hfr⟩ with ⟨hb, _⟩ | hs
                · cases hb
                · cases h1 : findCase3Aux rootφ c l with
                  | some _ => rfl
                  | none => cases h2 : findCase3Aux rootφ c r with | some _ => rfl | none => rw [h2] at hs; cases hs
        | nonLin _ =>
            right; simp only [mlinTagged, List.mem_append] at he; dsimp only [findCase3Aux]
            split_ifs with hL hR
            · rfl
            · rfl
            · rcases he with hl | hr
              · rcases ihl .andOr ⟨e, hl, htag, hls, hfr⟩ with ⟨_, h1, h2, h3⟩ | hs
                · exfalso; apply hL; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨h1, h2⟩, h3⟩
                · cases h1 : findCase3Aux rootφ c l with | some _ => rfl | none => rw [h1] at hs; cases hs
              · rcases ihr .andOr ⟨e, hr, htag, hls, hfr⟩ with ⟨_, h1, h2, h3⟩ | hs
                · exfalso; apply hR; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨h1, h2⟩, h3⟩
                · cases h1 : findCase3Aux rootφ c l with
                  | some _ => rfl
                  | none => cases h2 : findCase3Aux rootφ c r with | some _ => rfl | none => rw [h2] at hs; cases hs
  intro hex; rcases haux .root ψ hex with ⟨hb, _⟩ | hok
  · cases hb
  · exact hok

/-- **`[ST12-P2-E7]` Refutation (`st12_p2_e7_lemma28_n1_refutation`):**
At `n = 1`, `φ = x_0` is irreducible with `c = 1 ≥ 3/4`, yet all three cases of unguarded
`Lemma 2.8` fail simultaneously. -/
theorem st12_p2_e7_lemma28_n1_refutation :
    let φ : STForm 1 := .varLit ⟨0, by decide⟩ false
    φ.IsIrreducible ∧ φ.leafSize = 1 ∧ (3 : ℚ) / 4 ≤ (φ.leafSize : ℚ) / 1 ∧
    ¬ (4 * φ.mlinCount < 3 * 1) ∧ (∀ x : Fin 1, (φ.freq x : ℚ) < (1 : ℚ) + 1 / (8 * 1)) ∧
    (findCase3Witness φ 1).isNone = true := by
  intro φ
  refine ⟨⟨Or.inl trivial, trivial, trivial, trivial⟩, rfl, by simp [φ, leafSize]; norm_num, by decide, ?_, by decide⟩
  intro x; fin_cases x; simp [φ, freq]

/-- **Guarded Lemma 2.8 (`st12_lemma2_8_branching_cases`, `[ST12-P2-E7]`):**
Under the mandatory `m = A.card ≥ 2` guard, `4 * L(φ) ≥ 3 * m`, and `NoMergeablePairs φ`, at least
one of Case 1, Case 2, or Case 3 (`(findCase3Witness φ c).isSome = true`) holds. -/
theorem st12_lemma2_8_branching_cases {n : Nat} (φ : STForm n) (A : Finset (Fin n))
    (hvars : φ.vars ⊆ A) (hm2 : 2 ≤ A.card) (hc34 : 3 * A.card ≤ 4 * φ.leafSize)
    (hnm : φ.NoMergeablePairs) :
    let m : Nat := A.card
    let c : ℚ := (φ.leafSize : ℚ) / (m : ℚ)
    (4 * φ.mlinCount < 3 * m) ∨ (∃ x ∈ A, c + 1 / (8 * c) ≤ (φ.freq x : ℚ)) ∨
    (findCase3Witness φ c).isSome = true := by
  intro m c
  by_cases h1 : 4 * φ.mlinCount < 3 * m
  · exact Or.inl h1
  · by_cases h2 : ∃ x ∈ A, c + 1 / (8 * c) ≤ (φ.freq x : ℚ)
    · exact Or.inr (Or.inl h2)
    · right; right; push Not at h2
      have hnl : φ.isLinear = false := by
        by_contra hl; have hlt : φ.isLinear = true := by cases h : φ.isLinear <;> simp_all
        have hmc1 : φ.mlinCount = 1 := by dsimp only [mlinCount]; rw [mlinTagged_of_isLinear .root hlt]; rfl
        omega
      have hsplit := mlinCount_eq_andOr_add_xor hnl
      have hgt := st12_lemma2_9_mlin_andor_gt_xor hnl hnm
      obtain ⟨hheavy, hlow_fn⟩ := st12_fact2_10_heavy_and_lowfreq φ A hvars (by omega) (by omega)
      have hlow := hlow_fn h2
      let xs := mlinTagged .root φ
      let isAndOr : ParentKind × STForm n → Bool := fun e => e.1 == .andOr
      let isHeavy : ParentKind × STForm n → Bool := fun e => decide (8 * c < (e.2.leafSize : ℚ))
      let isLow : ParentKind × STForm n → Bool :=
        fun e => decide (∃ x : Fin n, 0 < e.2.freq x ∧ (φ.freq x : ℚ) < c)
      let isGood : ParentKind × STForm n → Bool := fun e => isAndOr e && !isHeavy e && !isLow e
      have hcount : ∀ ys : List (ParentKind × STForm n),
          (ys.filter isAndOr).length ≤ (ys.filter isGood).length + (ys.filter isHeavy).length +
            (ys.filter isLow).length := by
        intro ys; induction ys with
        | nil => simp
        | cons e _ ih =>
            simp only [List.filter_cons]
            have hg : isGood e = (isAndOr e && !isHeavy e && !isLow e) := rfl
            rw [hg]
            cases ha : isAndOr e <;> cases hh : isHeavy e <;> cases hl : isLow e <;>
              simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
                Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      have hgood_pos : 0 < (xs.filter isGood).length := by
        have hc := hcount xs
        dsimp only [xs, isAndOr, isHeavy, isLow, c, m] at hc
        change φ.mlinAndOrCount ≤ (xs.filter isGood).length + _ + _ at hc; omega
      obtain ⟨e, he_filt⟩ := List.exists_mem_of_ne_nil (xs.filter isGood) (List.ne_nil_of_length_pos hgood_pos)
      obtain ⟨he_mem, he_good⟩ := List.mem_filter.mp he_filt
      simp only [isGood, isAndOr, isHeavy, isLow, Bool.and_eq_true, Bool.not_eq_true',
        beq_iff_eq, decide_eq_false_iff_not, not_lt, not_exists, not_and] at he_good
      exact findCase3Aux_complete φ c φ ⟨e, he_mem, he_good.1.1, he_good.1.2, he_good.2⟩

end STForm
end PNP.ST12B2FormulaLinearNodeCore
