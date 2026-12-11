/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KRWBlockCompositionCore
import PNP.BEGY19ParityKWConverseCore
import PNP.BEGY19ConstAlphabetCodingTheorem

/-!
# Fan-in-`k` De Morgan Formulas & Resilient KW Converse (`BEGY '19 §6`, Parts 1–2)

This module formalizes Section 6 and Appendix A (`Reach(Φ, v)`) of Mark Braverman,
Klim Efremenko, Ran Gelles, and Michael A. Yitayew, *Optimal Short-Circuit Resilient
Formulas* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`):

1. **Fan-in-`k` De Morgan Formulas & Short-Circuit `(α, β)`-Noise (`§6`, `Def 6.3`):**
   - Defines generalized bounded-fan-in De Morgan formulas `KFormula n`, depth, leaf size,
     maximum fan-in, De Morgan dual `KFormula.negate`, embedding `KFormula.ofDeMorgan`,
     tree-structured short-circuit noise `KNoise`, directional restrictions `KNoise.orPart` /
     `KNoise.andPart`, and path-wise budget `IsBudget`.
   - Proves `[KLR12 Claim 7]` (`begy_lemma_6_3`) and `begy_lemma_6_4` by direct structural
     induction, plus the `108`-evaluation (`27 × 4`) depth-3 `XOR₂` certificate (`P06`).
2. **Resilient Karchmer–Wigderson Transform (`Props 6.5–6.6`, `Thm 6.7` / `Thm 1.2`, `Cor 6.8`):**
   - Compiles any `(a, b)`-short-circuit resilient `KFormula n` for `f` into a
     `FeedbackProto` solving `KW(f)` despite `(a, b)`-channel corruptions (`begy_prop_6_5`).
   - Specializes to `PARITY_n` (`begy_prop_6_6`) and applies `Theorem 3.4` (`begy_theorem_3_4`)
     to obtain **`Theorem 6.7` / `Theorem 1.2`** (no sublinear-depth `(1/5)`-resilient formula
     for `PARITY_n`) and **`Corollary 6.8`** (exact `2^(Φ.depth / 5) = exp(Ω(n / log k))` and
     binary `2^(n / 12)` formula-size lower bounds).
3. **Reverse KLR Transform (`Prop 6.9`, `Lem 6.10`) & `CommProtocol → BinAltProto`:**
   - Converts any `CommProtocol` of depth `d` into a binary alternating `BinAltProto` of
     length `2 * d`, and compiles any `(a, b)`-resilient `FeedbackProto` for `KW(f)` into a
     constant-fan-in `(a, b)`-short-circuit resilient `KFormula n` (`begy_prop_6_9_and_lemma_6_10`).
4. **Appendix A `Reach(Φ, v)` (`Thm A.3`, `P07`) & Main `Theorem 6.11` / `Theorem 1.1`:**
   - Formalizes `Reach(Φ, p, a, b)`, proves exact execution equivalence (`begy_theorem_A_3`),
     certifies the `AND₂` `P07` witness, and unites live `SpiraFormulaBalancing` + `Algorithm 3–4`
     (`begy_theorem_5_3_eps`) + reverse KLR into **`Theorem 6.11` / `Theorem 1.1`**
     (`(1/5 - 2ε)`-resilient `poly_ε(|F₀|)`-size `O((log |F₀|) / ε)`-depth constant-fan-in
     De Morgan formulas for every Boolean formula `F₀`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19ConstAlphabetFormulaCore

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.KRWBlockCompositionCore
  (DeMorganFormula CommProtocol SolvesKW mem_allAssignments spira_deMorgan_balance
   deMorganToKW deMorganToKW_depth deMorganToKW_solves)
open PNP.BEGY19ParityKWConverseCore hiding Party
open PNP.BEGY19BlockchainFeedbackCodingCore (Party BinAltProto)
open PNP.BEGY19ConstAlphabetCodingTheorem
  (SmallMsg fintype_card_smallMsg ceilDiv chooseSmallC chooseSmallC_ge_four
   chooseSmallC_mul_bound sharedDecodeSmall alg34ToFeedbackProto begy_theorem_5_3_eps)

/-! ## Section 1: Fan-in-`k` De Morgan Formulas, Short-Circuit Noise, & `Lemmas 6.3–6.4` -/

/-- Generalized fan-in-`k` De Morgan formula over `n` Boolean variables (`BEGY '19 Def 6.3`). -/
inductive KFormula (n : Nat) where
  | const (b : Bool)
  | atom (v : Fin n) (pos : Bool)
  | and (children : List (KFormula n))
  | or (children : List (KFormula n))
  deriving Repr

mutual
/-- Standard noiseless evaluation of a `KFormula n` on Boolean assignment `x`. -/
def KFormula.eval {n : Nat} : KFormula n → Assignment n → Bool
  | .const b, _ => b
  | .atom v pos, x => x v == pos
  | .and ch, x => KFormula.evalAll ch x
  | .or ch, x => KFormula.evalAny ch x

/-- Conjunction over a list of `KFormula n` children. -/
def KFormula.evalAll {n : Nat} : List (KFormula n) → Assignment n → Bool
  | [], _ => true
  | c :: t, x => c.eval x && KFormula.evalAll t x

/-- Disjunction over a list of `KFormula n` children. -/
def KFormula.evalAny {n : Nat} : List (KFormula n) → Assignment n → Bool
  | [], _ => false
  | c :: t, x => c.eval x || KFormula.evalAny t x
end

mutual
/-- Gate depth of a `KFormula n` (leaves have depth `0`). -/
def KFormula.depth {n : Nat} : KFormula n → Nat
  | .const _ => 0
  | .atom _ _ => 0
  | .and ch => if ch.isEmpty then 0 else KFormula.depthList ch + 1
  | .or ch => if ch.isEmpty then 0 else KFormula.depthList ch + 1

/-- Maximum depth across a list of `KFormula n` children. -/
def KFormula.depthList {n : Nat} : List (KFormula n) → Nat
  | [] => 0
  | c :: t => max c.depth (KFormula.depthList t)
end

mutual
/-- Leaf count `L(Φ)` of a `KFormula n`. -/
def KFormula.leafSize {n : Nat} : KFormula n → Nat
  | .const _ => 1
  | .atom _ _ => 1
  | .and ch => KFormula.leafSizeList ch
  | .or ch => KFormula.leafSizeList ch

/-- Sum of `leafSize` across a list of `KFormula n` children. -/
def KFormula.leafSizeList {n : Nat} : List (KFormula n) → Nat
  | [] => 0
  | c :: t => c.leafSize + KFormula.leafSizeList t
end

mutual
/-- Maximum gate fan-in across all internal nodes of a `KFormula n`. -/
def KFormula.maxFanIn {n : Nat} : KFormula n → Nat
  | .const _ => 0
  | .atom _ _ => 0
  | .and ch => max ch.length (KFormula.maxFanInList ch)
  | .or ch => max ch.length (KFormula.maxFanInList ch)

/-- Maximum `maxFanIn` across a list of `KFormula n` children. -/
def KFormula.maxFanInList {n : Nat} : List (KFormula n) → Nat
  | [] => 0
  | c :: t => max c.maxFanIn (KFormula.maxFanInList t)
end

mutual
/-- Predicate asserting every internal gate of `Φ` has at least `2` children (no degenerate
fan-in-`≤ 1` chains inflating depth without branching). -/
def KFormula.NonDegenerate {n : Nat} : KFormula n → Prop
  | .const _ => True
  | .atom _ _ => True
  | .and ch => 2 ≤ ch.length ∧ KFormula.NonDegenerateList ch
  | .or ch => 2 ≤ ch.length ∧ KFormula.NonDegenerateList ch

/-- Element-wise `NonDegenerate` predicate over child list. -/
def KFormula.NonDegenerateList {n : Nat} : List (KFormula n) → Prop
  | [] => True
  | c :: t => c.NonDegenerate ∧ KFormula.NonDegenerateList t
end

private theorem nonDegenerateList_mem {n : Nat} :
    ∀ {ch : List (KFormula n)}, KFormula.NonDegenerateList ch →
      ∀ c ∈ ch, c.NonDegenerate
  | [], _, _, h => by simp at h
  | _ :: t, ⟨hc, ht⟩, c', hc' => by
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | hmem
      · exact hc
      · exact nonDegenerateList_mem ht c' hmem

private theorem nonDegenerateList_of_mem {n : Nat} :
    ∀ {ch : List (KFormula n)}, (∀ c ∈ ch, c.NonDegenerate) → KFormula.NonDegenerateList ch
  | [], _ => trivial
  | c :: _, h =>
      ⟨h c (List.mem_cons_self), nonDegenerateList_of_mem fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

mutual
/-- De Morgan dual negation of a `KFormula n` swapping `∧ ↔ ∨` and literal polarities. -/
def KFormula.negate {n : Nat} : KFormula n → KFormula n
  | .const b => .const (!b)
  | .atom v pos => .atom v (!pos)
  | .and ch => .or (KFormula.negateList ch)
  | .or ch => .and (KFormula.negateList ch)

/-- Element-wise De Morgan negation over a child list. -/
def KFormula.negateList {n : Nat} : List (KFormula n) → List (KFormula n)
  | [] => []
  | c :: t => c.negate :: KFormula.negateList t
end

/-- `KFormula.negateList ch` equals `ch.map KFormula.negate`. -/
theorem KFormula.negateList_eq_map {n : Nat} :
    ∀ ch : List (KFormula n), KFormula.negateList ch = ch.map KFormula.negate
  | [] => rfl
  | _ :: t => congrArg _ (KFormula.negateList_eq_map t)

/-- Each child depth is at most `KFormula.depthList ch`. -/
theorem KFormula.depth_child_le_depthList {n : Nat} :
    ∀ (ch : List (KFormula n)) {i : Nat} (hi : i < ch.length),
      ch[i].depth ≤ KFormula.depthList ch
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => le_max_left _ _
  | _ :: t, i + 1, hi =>
      le_trans (KFormula.depth_child_le_depthList t (by simp at hi; omega)) (le_max_right _ _)

/-- Each child of `.and ch` or `.or ch` has strictly smaller depth. -/
theorem KFormula.depth_child_lt {n : Nat} {ch : List (KFormula n)} {i : Nat} (hi : i < ch.length) :
    ch[i].depth < (KFormula.and ch).depth ∧ ch[i].depth < (KFormula.or ch).depth := by
  have hne : ch.isEmpty = false := by
    cases ch with
    | nil => simp at hi
    | cons _ _ => rfl
  have hle := KFormula.depth_child_le_depthList ch hi
  dsimp only [KFormula.depth]
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨by omega, by omega⟩

mutual
/-- Mutual helper showing De Morgan negation preserves `leafSize`. -/
theorem KFormula.leafSize_negate_aux {n : Nat} :
    ∀ Φ : KFormula n, Φ.negate.leafSize = Φ.leafSize
  | .const _ => rfl
  | .atom _ _ => rfl
  | .and ch => KFormula.leafSizeList_negate_aux ch
  | .or ch => KFormula.leafSizeList_negate_aux ch

/-- Mutual helper showing `negateList` preserves `leafSizeList`. -/
theorem KFormula.leafSizeList_negate_aux {n : Nat} :
    ∀ ch : List (KFormula n), KFormula.leafSizeList (KFormula.negateList ch) = KFormula.leafSizeList ch
  | [] => rfl
  | c :: t => by
      dsimp only [KFormula.negateList, KFormula.leafSizeList]
      rw [KFormula.leafSize_negate_aux c, KFormula.leafSizeList_negate_aux t]
end

/-- De Morgan negation preserves `KFormula.leafSize`. -/
@[simp] theorem KFormula.leafSize_negate {n : Nat} (Φ : KFormula n) :
    Φ.negate.leafSize = Φ.leafSize :=
  KFormula.leafSize_negate_aux Φ

mutual
/-- Mutual helper showing De Morgan negation preserves `depth`. -/
theorem KFormula.depth_negate_aux {n : Nat} :
    ∀ Φ : KFormula n, Φ.negate.depth = Φ.depth
  | .const _ => rfl
  | .atom _ _ => rfl
  | .and ch => by
      dsimp only [KFormula.negate, KFormula.depth]
      rw [KFormula.negateList_eq_map, List.isEmpty_map]
      by_cases he : ch.isEmpty
      · simp [he]
      · simp only [he, Bool.false_eq_true, ↓reduceIte, ← KFormula.negateList_eq_map]
        rw [KFormula.depthList_negate_aux ch]
  | .or ch => by
      dsimp only [KFormula.negate, KFormula.depth]
      rw [KFormula.negateList_eq_map, List.isEmpty_map]
      by_cases he : ch.isEmpty
      · simp [he]
      · simp only [he, Bool.false_eq_true, ↓reduceIte, ← KFormula.negateList_eq_map]
        rw [KFormula.depthList_negate_aux ch]

/-- Mutual helper showing `negateList` preserves `depthList`. -/
theorem KFormula.depthList_negate_aux {n : Nat} :
    ∀ ch : List (KFormula n), KFormula.depthList (KFormula.negateList ch) = KFormula.depthList ch
  | [] => rfl
  | c :: t => by
      dsimp only [KFormula.negateList, KFormula.depthList]
      rw [KFormula.depth_negate_aux c, KFormula.depthList_negate_aux t]
end

/-- De Morgan negation preserves `KFormula.depth`. -/
@[simp] theorem KFormula.depth_negate {n : Nat} (Φ : KFormula n) :
    Φ.negate.depth = Φ.depth :=
  KFormula.depth_negate_aux Φ

mutual
/-- Mutual helper showing De Morgan negation preserves `maxFanIn`. -/
theorem KFormula.maxFanIn_negate_aux {n : Nat} :
    ∀ Φ : KFormula n, Φ.negate.maxFanIn = Φ.maxFanIn
  | .const _ => rfl
  | .atom _ _ => rfl
  | .and ch => by
      dsimp only [KFormula.negate, KFormula.maxFanIn]
      rw [KFormula.negateList_eq_map, List.length_map, ← KFormula.negateList_eq_map,
        KFormula.maxFanInList_negate_aux ch]
  | .or ch => by
      dsimp only [KFormula.negate, KFormula.maxFanIn]
      rw [KFormula.negateList_eq_map, List.length_map, ← KFormula.negateList_eq_map,
        KFormula.maxFanInList_negate_aux ch]

/-- Mutual helper showing `negateList` preserves `maxFanInList`. -/
theorem KFormula.maxFanInList_negate_aux {n : Nat} :
    ∀ ch : List (KFormula n), KFormula.maxFanInList (KFormula.negateList ch) = KFormula.maxFanInList ch
  | [] => rfl
  | c :: t => by
      dsimp only [KFormula.negateList, KFormula.maxFanInList]
      rw [KFormula.maxFanIn_negate_aux c, KFormula.maxFanInList_negate_aux t]
end

/-- De Morgan negation preserves `KFormula.maxFanIn`. -/
@[simp] theorem KFormula.maxFanIn_negate {n : Nat} (Φ : KFormula n) :
    Φ.negate.maxFanIn = Φ.maxFanIn :=
  KFormula.maxFanIn_negate_aux Φ

mutual
/-- Mutual helper showing `negate` preserves `NonDegenerate`. -/
theorem KFormula.nonDegenerate_negate_aux {n : Nat} :
    ∀ Φ : KFormula n, Φ.NonDegenerate → Φ.negate.NonDegenerate
  | .const _, _ => trivial
  | .atom _ _, _ => trivial
  | .and ch, ⟨hlen, hch⟩ => by
      dsimp only [KFormula.negate, KFormula.NonDegenerate]
      rw [KFormula.negateList_eq_map, List.length_map, ← KFormula.negateList_eq_map]
      exact ⟨hlen, KFormula.nonDegenerateList_negate_aux ch hch⟩
  | .or ch, ⟨hlen, hch⟩ => by
      dsimp only [KFormula.negate, KFormula.NonDegenerate]
      rw [KFormula.negateList_eq_map, List.length_map, ← KFormula.negateList_eq_map]
      exact ⟨hlen, KFormula.nonDegenerateList_negate_aux ch hch⟩

/-- Mutual helper showing `negateList` preserves `NonDegenerateList`. -/
theorem KFormula.nonDegenerateList_negate_aux {n : Nat} :
    ∀ ch : List (KFormula n), KFormula.NonDegenerateList ch →
      KFormula.NonDegenerateList (KFormula.negateList ch)
  | [], _ => trivial
  | c :: t, ⟨hc, ht⟩ =>
      ⟨KFormula.nonDegenerate_negate_aux c hc, KFormula.nonDegenerateList_negate_aux t ht⟩
end

/-- De Morgan negation preserves `KFormula.NonDegenerate`. -/
theorem KFormula.nonDegenerate_negate {n : Nat} (Φ : KFormula n) (h : Φ.NonDegenerate) :
    Φ.negate.NonDegenerate :=
  KFormula.nonDegenerate_negate_aux Φ h

mutual
/-- Mutual helper evaluating noiseless De Morgan negation. -/
theorem KFormula.eval_negate_aux {n : Nat} (x : Assignment n) :
    ∀ Φ : KFormula n, Φ.negate.eval x = !(Φ.eval x)
  | .const _ => rfl
  | .atom v pos => by dsimp only [KFormula.negate, KFormula.eval]; cases x v <;> cases pos <;> rfl
  | .and ch => KFormula.evalAny_negateList x ch
  | .or ch => KFormula.evalAll_negateList x ch

/-- Noiseless `evalAny` over `negateList` flips `evalAll`. -/
theorem KFormula.evalAny_negateList {n : Nat} (x : Assignment n) :
    ∀ ch : List (KFormula n), KFormula.evalAny (KFormula.negateList ch) x = !(KFormula.evalAll ch x)
  | [] => rfl
  | c :: t => by
      dsimp only [KFormula.negateList, KFormula.evalAny, KFormula.evalAll]
      rw [KFormula.eval_negate_aux x c, KFormula.evalAny_negateList x t, Bool.not_and]

/-- Noiseless `evalAll` over `negateList` flips `evalAny`. -/
theorem KFormula.evalAll_negateList {n : Nat} (x : Assignment n) :
    ∀ ch : List (KFormula n), KFormula.evalAll (KFormula.negateList ch) x = !(KFormula.evalAny ch x)
  | [] => rfl
  | c :: t => by
      dsimp only [KFormula.negateList, KFormula.evalAll, KFormula.evalAny]
      rw [KFormula.eval_negate_aux x c, KFormula.evalAll_negateList x t, Bool.not_or]
end

/-- Noiseless evaluation of `Φ.negate` negates `Φ.eval`. -/
@[simp] theorem KFormula.eval_negate {n : Nat} (Φ : KFormula n) (x : Assignment n) :
    Φ.negate.eval x = !(Φ.eval x) :=
  KFormula.eval_negate_aux x Φ

/-- Embed a binary `DeMorganFormula n` into a fan-in-`≤ 2` `NonDegenerate` `KFormula n`. -/
def KFormula.ofDeMorgan {n : Nat} : DeMorganFormula n → KFormula n
  | .const b => .const b
  | .atom v pos => .atom v pos
  | .and l r => .and [KFormula.ofDeMorgan l, KFormula.ofDeMorgan r]
  | .or l r => .or [KFormula.ofDeMorgan l, KFormula.ofDeMorgan r]

/-- Embedding `KFormula.ofDeMorgan` preserves noiseless boolean evaluation. -/
@[simp] theorem KFormula.eval_ofDeMorgan {n : Nat} :
    ∀ (φ : DeMorganFormula n) (x : Assignment n), (KFormula.ofDeMorgan φ).eval x = φ.eval x
  | .const _, _ => rfl
  | .atom _ _, _ => rfl
  | .and l r, x => by
      simp [KFormula.ofDeMorgan, KFormula.eval, KFormula.evalAll, DeMorganFormula.eval,
        KFormula.eval_ofDeMorgan l x, KFormula.eval_ofDeMorgan r x]
  | .or l r, x => by
      simp [KFormula.ofDeMorgan, KFormula.eval, KFormula.evalAny, DeMorganFormula.eval,
        KFormula.eval_ofDeMorgan l x, KFormula.eval_ofDeMorgan r x]

/-- Embedding `KFormula.ofDeMorgan` preserves formula depth. -/
@[simp] theorem KFormula.depth_ofDeMorgan {n : Nat} :
    ∀ φ : DeMorganFormula n, (KFormula.ofDeMorgan φ).depth = φ.depth
  | .const _ => rfl
  | .atom _ _ => rfl
  | .and l r => by
      simp [KFormula.ofDeMorgan, KFormula.depth, KFormula.depthList, DeMorganFormula.depth,
        KFormula.depth_ofDeMorgan l, KFormula.depth_ofDeMorgan r]
  | .or l r => by
      simp [KFormula.ofDeMorgan, KFormula.depth, KFormula.depthList, DeMorganFormula.depth,
        KFormula.depth_ofDeMorgan l, KFormula.depth_ofDeMorgan r]

/-- Embedding `KFormula.ofDeMorgan` preserves leaf size. -/
@[simp] theorem KFormula.leafSize_ofDeMorgan {n : Nat} :
    ∀ φ : DeMorganFormula n, (KFormula.ofDeMorgan φ).leafSize = φ.leafSize
  | .const _ => rfl
  | .atom _ _ => rfl
  | .and l r => by
      simp [KFormula.ofDeMorgan, KFormula.leafSize, KFormula.leafSizeList, DeMorganFormula.leafSize,
        KFormula.leafSize_ofDeMorgan l, KFormula.leafSize_ofDeMorgan r]
  | .or l r => by
      simp [KFormula.ofDeMorgan, KFormula.leafSize, KFormula.leafSizeList, DeMorganFormula.leafSize,
        KFormula.leafSize_ofDeMorgan l, KFormula.leafSize_ofDeMorgan r]

/-- Embedding a binary De Morgan formula has `maxFanIn ≤ 2`. -/
theorem KFormula.maxFanIn_ofDeMorgan {n : Nat} :
    ∀ φ : DeMorganFormula n, (KFormula.ofDeMorgan φ).maxFanIn ≤ 2
  | .const _ => Nat.zero_le _
  | .atom _ _ => Nat.zero_le _
  | .and l r => by
      have hl := KFormula.maxFanIn_ofDeMorgan l
      have hr := KFormula.maxFanIn_ofDeMorgan r
      simp [KFormula.ofDeMorgan, KFormula.maxFanIn, KFormula.maxFanInList]
      omega
  | .or l r => by
      have hl := KFormula.maxFanIn_ofDeMorgan l
      have hr := KFormula.maxFanIn_ofDeMorgan r
      simp [KFormula.ofDeMorgan, KFormula.maxFanIn, KFormula.maxFanInList]
      omega

/-- Embedding `KFormula.ofDeMorgan` yields a non-degenerate `KFormula`. -/
theorem KFormula.nonDegenerate_ofDeMorgan {n : Nat} :
    ∀ φ : DeMorganFormula n, (KFormula.ofDeMorgan φ).NonDegenerate
  | .const _ => trivial
  | .atom _ _ => trivial
  | .and l r => by
      dsimp only [KFormula.ofDeMorgan, KFormula.NonDegenerate]
      refine ⟨le_rfl, nonDegenerateList_of_mem fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact KFormula.nonDegenerate_ofDeMorgan l
      · exact KFormula.nonDegenerate_ofDeMorgan r
  | .or l r => by
      dsimp only [KFormula.ofDeMorgan, KFormula.NonDegenerate]
      refine ⟨le_rfl, nonDegenerateList_of_mem fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact KFormula.nonDegenerate_ofDeMorgan l
      · exact KFormula.nonDegenerate_ofDeMorgan r

/-- Tree-structured short-circuit noise pattern `E` on a formula tree: at each internal gate,
`short = some idx` short-circuits the gate to its `idx`-th child (when `idx < children.length`),
and `children` assigns sub-patterns to the children. `.leaf` denotes zero errors everywhere. -/
inductive KNoise where
  | leaf
  | gate (short : Option Nat) (children : List KNoise)
  deriving Repr

/-- Extract the `i`-th child noise pattern (`KNoise.leaf` if absent). -/
def KNoise.childAt (E : KNoise) (i : Nat) : KNoise :=
  match E with
  | .leaf => .leaf
  | .gate _ ch => ch.getD i .leaf

/-- Extract the optional short-circuit child index at the root of `E` (`none` if uncorrupted or
out of bounds for `len`). -/
def KNoise.shortAt (E : KNoise) (len : Nat) : Option Nat :=
  match E with
  | .leaf => none
  | .gate none _ => none
  | .gate (some i) _ => if i < len then some i else none

/-- Any valid short-circuit index returned by `KNoise.shortAt` is strictly less than `len`. -/
theorem shortAt_lt {E : KNoise} {len idx : Nat}
    (h : E.shortAt len = some idx) : idx < len := by
  cases E with
  | leaf => simp [KNoise.shortAt] at h
  | gate s _ =>
      cases s with
      | none => simp [KNoise.shortAt] at h
      | some i =>
          dsimp only [KNoise.shortAt] at h
          split_ifs at h with hlt
          · cases h; exact hlt

mutual
/-- Faulty evaluation `Φ_E(x)` of `KFormula n` under short-circuit error pattern `E`. -/
def KFormula.evalErr {n : Nat} : KFormula n → KNoise → Assignment n → Bool
  | .const b, _, _ => b
  | .atom v pos, _, x => x v == pos
  | .and ch, E, x =>
      match E.shortAt ch.length with
      | some idx => KFormula.evalErrNth idx ch (E.childAt idx) true x
      | none => KFormula.evalErrAll E 0 ch x
  | .or ch, E, x =>
      match E.shortAt ch.length with
      | some idx => KFormula.evalErrNth idx ch (E.childAt idx) false x
      | none => KFormula.evalErrAny E 0 ch x

/-- Structural child evaluation at index `idx` under child noise `Echild`. -/
def KFormula.evalErrNth {n : Nat} :
    Nat → List (KFormula n) → KNoise → Bool → Assignment n → Bool
  | _, [], _, fallback, _ => fallback
  | 0, c :: _, Echild, _, x => c.evalErr Echild x
  | idx + 1, _ :: t, Echild, fallback, x => KFormula.evalErrNth idx t Echild fallback x

/-- Uncorrupted faulty conjunction over child tail starting at index `k`. -/
def KFormula.evalErrAll {n : Nat} (E : KNoise) (k : Nat) :
    List (KFormula n) → Assignment n → Bool
  | [], _ => true
  | c :: t, x => c.evalErr (E.childAt k) x && KFormula.evalErrAll E (k + 1) t x

/-- Uncorrupted faulty disjunction over child tail starting at index `k`. -/
def KFormula.evalErrAny {n : Nat} (E : KNoise) (k : Nat) :
    List (KFormula n) → Assignment n → Bool
  | [], _ => false
  | c :: t, x => c.evalErr (E.childAt k) x || KFormula.evalErrAny E (k + 1) t x
end

/-- Structural `KFormula.evalErrNth` agrees with child lookup at any in-bounds index. -/
theorem evalErrNth_eq_getElem {n : Nat} :
    ∀ (idx : Nat) (ch : List (KFormula n)) (Echild : KNoise) (fallback : Bool) (x : Assignment n)
      (hi : idx < ch.length),
      KFormula.evalErrNth idx ch Echild fallback x = (ch[idx]).evalErr Echild x
  | _, [], _, _, _, hi => by simp at hi
  | 0, _ :: _, _, _, _, _ => rfl
  | idx + 1, _ :: t, Echild, fallback, x, hi =>
      evalErrNth_eq_getElem idx t Echild fallback x (by simp at hi; omega)

mutual
/-- Mutual helper showing `.leaf` noise matches noiseless `eval`. -/
theorem KFormula.evalErr_leaf_aux {n : Nat} :
    ∀ (Φ : KFormula n) (x : Assignment n), Φ.evalErr .leaf x = Φ.eval x
  | .const _, _ => rfl
  | .atom _ _, _ => rfl
  | .and ch, x => KFormula.evalErrAll_leaf 0 ch x
  | .or ch, x => KFormula.evalErrAny_leaf 0 ch x

/-- Conjunction under `.leaf` noise equals noiseless `evalAll`. -/
theorem KFormula.evalErrAll_leaf {n : Nat} :
    ∀ (k : Nat) (ch : List (KFormula n)) (x : Assignment n),
      KFormula.evalErrAll .leaf k ch x = KFormula.evalAll ch x
  | _, [], _ => rfl
  | k, c :: t, x => by
      dsimp only [KFormula.evalErrAll, KNoise.childAt, KFormula.evalAll]
      rw [KFormula.evalErr_leaf_aux c x, KFormula.evalErrAll_leaf (k + 1) t x]

/-- Disjunction under `.leaf` noise equals noiseless `evalAny`. -/
theorem KFormula.evalErrAny_leaf {n : Nat} :
    ∀ (k : Nat) (ch : List (KFormula n)) (x : Assignment n),
      KFormula.evalErrAny .leaf k ch x = KFormula.evalAny ch x
  | _, [], _ => rfl
  | k, c :: t, x => by
      dsimp only [KFormula.evalErrAny, KNoise.childAt, KFormula.evalAny]
      rw [KFormula.evalErr_leaf_aux c x, KFormula.evalErrAny_leaf (k + 1) t x]
end

/-- Noisy evaluation under `.leaf` equals noiseless `Φ.eval`. -/
@[simp] theorem KFormula.evalErr_leaf {n : Nat} (Φ : KFormula n) (x : Assignment n) :
    Φ.evalErr .leaf x = Φ.eval x :=
  KFormula.evalErr_leaf_aux Φ x

mutual
/-- Mutual helper relating `Φ.negate.evalErr` to `!(Φ.evalErr)`. -/
theorem KFormula.evalErr_negate_aux {n : Nat} :
    ∀ (Φ : KFormula n) (E : KNoise) (x : Assignment n),
      Φ.negate.evalErr E x = !(Φ.evalErr E x)
  | .const _, _, _ => rfl
  | .atom v pos, _, x => by
      dsimp only [KFormula.negate, KFormula.evalErr]
      cases x v <;> cases pos <;> rfl
  | .and ch, E, x => by
      dsimp only [KFormula.negate, KFormula.evalErr]
      rw [KFormula.negateList_eq_map, List.length_map, ← KFormula.negateList_eq_map]
      cases hs : E.shortAt ch.length with
      | none => exact KFormula.evalErrAny_negateList E 0 ch x
      | some idx => exact KFormula.evalErrNth_negateList idx ch (E.childAt idx) true x
  | .or ch, E, x => by
      dsimp only [KFormula.negate, KFormula.evalErr]
      rw [KFormula.negateList_eq_map, List.length_map, ← KFormula.negateList_eq_map]
      cases hs : E.shortAt ch.length with
      | none => exact KFormula.evalErrAll_negateList E 0 ch x
      | some idx => exact KFormula.evalErrNth_negateList idx ch (E.childAt idx) false x

/-- Child evaluation flips boolean value across `negateList`. -/
theorem KFormula.evalErrNth_negateList {n : Nat} :
    ∀ (idx : Nat) (ch : List (KFormula n)) (Echild : KNoise) (fb : Bool) (x : Assignment n),
      KFormula.evalErrNth idx (KFormula.negateList ch) Echild (!fb) x =
        !(KFormula.evalErrNth idx ch Echild fb x)
  | _, [], _, _, _ => rfl
  | 0, c :: _, Echild, _, x => KFormula.evalErr_negate_aux c Echild x
  | idx + 1, _ :: t, Echild, fb, x => KFormula.evalErrNth_negateList idx t Echild fb x

/-- `evalErrAll` over `negateList` negates `evalErrAny`. -/
theorem KFormula.evalErrAll_negateList {n : Nat} :
    ∀ (E : KNoise) (k : Nat) (ch : List (KFormula n)) (x : Assignment n),
      KFormula.evalErrAll E k (KFormula.negateList ch) x = !(KFormula.evalErrAny E k ch x)
  | _, _, [], _ => rfl
  | E, k, c :: t, x => by
      dsimp only [KFormula.negateList, KFormula.evalErrAll, KFormula.evalErrAny]
      rw [KFormula.evalErr_negate_aux c (E.childAt k) x,
        KFormula.evalErrAll_negateList E (k + 1) t x, Bool.not_or]

/-- `evalErrAny` over `negateList` negates `evalErrAll`. -/
theorem KFormula.evalErrAny_negateList {n : Nat} :
    ∀ (E : KNoise) (k : Nat) (ch : List (KFormula n)) (x : Assignment n),
      KFormula.evalErrAny E k (KFormula.negateList ch) x = !(KFormula.evalErrAll E k ch x)
  | _, _, [], _ => rfl
  | E, k, c :: t, x => by
      dsimp only [KFormula.negateList, KFormula.evalErrAny, KFormula.evalErrAll]
      rw [KFormula.evalErr_negate_aux c (E.childAt k) x,
        KFormula.evalErrAny_negateList E (k + 1) t x, Bool.not_and]
end

/-- Short-circuit evaluation of `Φ.negate` flips `Φ.evalErr`. -/
@[simp] theorem KFormula.evalErr_negate {n : Nat} (Φ : KFormula n) (E : KNoise)
    (x : Assignment n) : Φ.negate.evalErr E x = !(Φ.evalErr E x) :=
  KFormula.evalErr_negate_aux Φ E x

mutual
/-- Path-wise `(a, b)`-short-circuit error budget `IsBudget Φ E a b`: every root-to-leaf path in
`Φ` encounters at most `a` corrupted `∨`-gates and at most `b` corrupted `∧`-gates. -/
def KFormula.IsBudget {n : Nat} : KFormula n → KNoise → Nat → Nat → Prop
  | .const _, _, _, _ => True
  | .atom _ _, _, _, _ => True
  | .and ch, E, a, b =>
      match E.shortAt ch.length with
      | some _ => 1 ≤ b ∧ KFormula.IsBudgetList ch E 0 a (b - 1)
      | none => KFormula.IsBudgetList ch E 0 a b
  | .or ch, E, a, b =>
      match E.shortAt ch.length with
      | some _ => 1 ≤ a ∧ KFormula.IsBudgetList ch E 0 (a - 1) b
      | none => KFormula.IsBudgetList ch E 0 a b

/-- Child-list helper for `KFormula.IsBudget` starting at child index `k`. -/
def KFormula.IsBudgetList {n : Nat} :
    List (KFormula n) → KNoise → Nat → Nat → Nat → Prop
  | [], _, _, _, _ => True
  | c :: t, E, k, a, b =>
      c.IsBudget (E.childAt k) a b ∧ KFormula.IsBudgetList t E (k + 1) a b
end

mutual
/-- Mutual helper swapping `(a, b)` budgets across `Φ.negate`. -/
theorem KFormula.isBudget_negate_iff_aux {n : Nat} :
    ∀ (Φ : KFormula n) (E : KNoise) (a b : Nat),
      Φ.negate.IsBudget E b a ↔ Φ.IsBudget E a b
  | .const _, _, _, _ => Iff.rfl
  | .atom _ _, _, _, _ => Iff.rfl
  | .and ch, E, a, b => by
      dsimp only [KFormula.negate, KFormula.IsBudget]
      rw [KFormula.negateList_eq_map, List.length_map, ← KFormula.negateList_eq_map]
      cases E.shortAt ch.length with
      | none => exact KFormula.isBudgetList_negate_iff_aux ch E 0 a b
      | some _ => exact and_congr Iff.rfl (KFormula.isBudgetList_negate_iff_aux ch E 0 a (b - 1))
  | .or ch, E, a, b => by
      dsimp only [KFormula.negate, KFormula.IsBudget]
      rw [KFormula.negateList_eq_map, List.length_map, ← KFormula.negateList_eq_map]
      cases E.shortAt ch.length with
      | none => exact KFormula.isBudgetList_negate_iff_aux ch E 0 a b
      | some _ => exact and_congr Iff.rfl (KFormula.isBudgetList_negate_iff_aux ch E 0 (a - 1) b)

/-- Mutual helper swapping `(a, b)` budgets across `negateList`. -/
theorem KFormula.isBudgetList_negate_iff_aux {n : Nat} :
    ∀ (ch : List (KFormula n)) (E : KNoise) (k a b : Nat),
      KFormula.IsBudgetList (KFormula.negateList ch) E k b a ↔ KFormula.IsBudgetList ch E k a b
  | [], _, _, _, _ => Iff.rfl
  | c :: t, E, k, a, b => by
      dsimp only [KFormula.negateList, KFormula.IsBudgetList]
      exact and_congr (KFormula.isBudget_negate_iff_aux c (E.childAt k) a b)
        (KFormula.isBudgetList_negate_iff_aux t E (k + 1) a b)
end

/-- `Φ.negate.IsBudget E b a` is equivalent to `Φ.IsBudget E a b`. -/
@[simp] theorem KFormula.isBudget_negate_iff {n : Nat} (Φ : KFormula n) (E : KNoise) (a b : Nat) :
    Φ.negate.IsBudget E b a ↔ Φ.IsBudget E a b :=
  KFormula.isBudget_negate_iff_aux Φ E a b

/-- Extracting child budget from `KFormula.IsBudgetList` at any in-bounds index. -/
theorem isBudgetList_getElem {n : Nat} :
    ∀ {ch : List (KFormula n)} {E : KNoise} {k a b : Nat},
      KFormula.IsBudgetList ch E k a b →
      ∀ i (hi : i < ch.length), (ch[i]).IsBudget (E.childAt (k + i)) a b
  | [], _, _, _, _, _, _, hi => by simp at hi
  | _ :: _, _, _, _, _, ⟨hc, _⟩, 0, _ => by simpa using hc
  | _ :: t, E, k, a, b, ⟨_, ht⟩, i + 1, hi => by
      have hsub := isBudgetList_getElem ht i (by simp at hi; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hsub

/-- Constructing `KFormula.IsBudgetList` from child-wise budget witnesses. -/
theorem isBudgetList_of_forall {n : Nat} :
    ∀ (ch : List (KFormula n)) (E : KNoise) (k a b : Nat),
      (∀ i (hi : i < ch.length), (ch[i]).IsBudget (E.childAt (k + i)) a b) →
      KFormula.IsBudgetList ch E k a b
  | [], _, _, _, _, _ => trivial
  | c :: t, E, k, a, b, h => by
      refine ⟨?_, ?_⟩
      · have h0 := h 0 (by simp)
        simpa [Nat.add_zero] using h0
      · refine isBudgetList_of_forall t E (k + 1) a b fun i hi => ?_
        have h1 := h (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h1
        rw [show k + (i + 1) = k + 1 + i by omega] at h1
        exact h1

mutual
/-- Restriction `(E_∨, *_∧)` preserving short-circuits on `∨`-gates and removing them on `∧`. -/
def KNoise.orPart {n : Nat} : KFormula n → KNoise → KNoise
  | .const _, _ => .leaf
  | .atom _ _, _ => .leaf
  | .and ch, E => .gate none (KNoise.orPartList ch E 0)
  | .or ch, E => .gate (E.shortAt ch.length) (KNoise.orPartList ch E 0)

/-- Child-list helper for `KNoise.orPart`. -/
def KNoise.orPartList {n : Nat} : List (KFormula n) → KNoise → Nat → List KNoise
  | [], _, _ => []
  | c :: t, E, k => KNoise.orPart c (E.childAt k) :: KNoise.orPartList t E (k + 1)
end

mutual
/-- Restriction `(*_∨, E_∧)` preserving short-circuits on `∧`-gates and removing them on `∨`. -/
def KNoise.andPart {n : Nat} : KFormula n → KNoise → KNoise
  | .const _, _ => .leaf
  | .atom _ _, _ => .leaf
  | .and ch, E => .gate (E.shortAt ch.length) (KNoise.andPartList ch E 0)
  | .or ch, E => .gate none (KNoise.andPartList ch E 0)

/-- Child-list helper for `KNoise.andPart`. -/
def KNoise.andPartList {n : Nat} : List (KFormula n) → KNoise → Nat → List KNoise
  | [], _, _ => []
  | c :: t, E, k => KNoise.andPart c (E.childAt k) :: KNoise.andPartList t E (k + 1)
end

private theorem getD_orPartList {n : Nat} :
    ∀ (ch : List (KFormula n)) (E : KNoise) (k i : Nat) (hi : i < ch.length),
      (KNoise.orPartList ch E k).getD i .leaf = KNoise.orPart ch[i] (E.childAt (k + i))
  | [], _, _, _, hi => by simp at hi
  | _ :: _, E, k, 0, _ => by simp [KNoise.orPartList]
  | _ :: t, E, k, i + 1, hi => by
      rw [KNoise.orPartList, List.getD_cons_succ]
      dsimp only [List.getElem_cons_succ]
      rw [getD_orPartList t E (k + 1) i (by simp at hi; omega)]
      congr 2; omega

private theorem getD_andPartList {n : Nat} :
    ∀ (ch : List (KFormula n)) (E : KNoise) (k i : Nat) (hi : i < ch.length),
      (KNoise.andPartList ch E k).getD i .leaf = KNoise.andPart ch[i] (E.childAt (k + i))
  | [], _, _, _, hi => by simp at hi
  | _ :: _, E, k, 0, _ => by simp [KNoise.andPartList]
  | _ :: t, E, k, i + 1, hi => by
      rw [KNoise.andPartList, List.getD_cons_succ]
      dsimp only [List.getElem_cons_succ]
      rw [getD_andPartList t E (k + 1) i (by simp at hi; omega)]
      congr 2; omega

private theorem shortAt_gate_shortAt {E : KNoise} {len : Nat} {l : List KNoise} :
    (KNoise.gate (E.shortAt len) l).shortAt len = E.shortAt len := by
  cases hs : E.shortAt len with
  | none => rfl
  | some idx => simp [KNoise.shortAt, shortAt_lt hs]

mutual
/-- Mutual helper showing `IsBudget` is monotone in `(a, b)`. -/
theorem KFormula.isBudget_mono_aux {n : Nat} :
    ∀ (Φ : KFormula n) (E : KNoise) (a₁ a₂ b₁ b₂ : Nat),
      a₁ ≤ a₂ → b₁ ≤ b₂ → Φ.IsBudget E a₁ b₁ → Φ.IsBudget E a₂ b₂
  | .const _, _, _, _, _, _, _, _, _ => trivial
  | .atom _ _, _, _, _, _, _, _, _, _ => trivial
  | .and ch, E, a₁, a₂, b₁, b₂, ha, hb, h => by
      dsimp only [KFormula.IsBudget] at h ⊢
      cases hs : E.shortAt ch.length with
      | none => rw [hs] at h; exact KFormula.isBudgetList_mono ch E 0 ha hb h
      | some _ => rw [hs] at h; exact ⟨by omega, KFormula.isBudgetList_mono ch E 0 ha (by omega) h.2⟩
  | .or ch, E, a₁, a₂, b₁, b₂, ha, hb, h => by
      dsimp only [KFormula.IsBudget] at h ⊢
      cases hs : E.shortAt ch.length with
      | none => rw [hs] at h; exact KFormula.isBudgetList_mono ch E 0 ha hb h
      | some _ => rw [hs] at h; exact ⟨by omega, KFormula.isBudgetList_mono ch E 0 (by omega) hb h.2⟩

/-- Mutual helper showing `IsBudgetList` is monotone in `(a, b)`. -/
theorem KFormula.isBudgetList_mono {n : Nat} :
    ∀ (ch : List (KFormula n)) (E : KNoise) (k : Nat) {a₁ a₂ b₁ b₂ : Nat},
      a₁ ≤ a₂ → b₁ ≤ b₂ → KFormula.IsBudgetList ch E k a₁ b₁ →
      KFormula.IsBudgetList ch E k a₂ b₂
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | c :: t, E, k, a₁, a₂, b₁, b₂, ha, hb, ⟨hc, ht⟩ =>
      ⟨KFormula.isBudget_mono_aux c (E.childAt k) a₁ a₂ b₁ b₂ ha hb hc,
       KFormula.isBudgetList_mono t E (k + 1) ha hb ht⟩
end

/-- `KFormula.IsBudget` is monotone in both corruption budgets. -/
theorem KFormula.isBudget_mono {n : Nat} {Φ : KFormula n} {E : KNoise} {a₁ a₂ b₁ b₂ : Nat}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (h : Φ.IsBudget E a₁ b₁) : Φ.IsBudget E a₂ b₂ :=
  KFormula.isBudget_mono_aux Φ E a₁ a₂ b₁ b₂ ha hb h

mutual
/-- Mutual helper showing `.leaf` noise meets every budget `(a, b)`. -/
theorem KFormula.isBudget_leaf_aux {n : Nat} :
    ∀ (Φ : KFormula n) (a b : Nat), Φ.IsBudget .leaf a b
  | .const _, _, _ => trivial
  | .atom _ _, _, _ => trivial
  | .and ch, a, b => KFormula.isBudgetList_leaf ch 0 a b
  | .or ch, a, b => KFormula.isBudgetList_leaf ch 0 a b

/-- Mutual helper showing `.leaf` noise meets `IsBudgetList` for any `(a, b)`. -/
theorem KFormula.isBudgetList_leaf {n : Nat} :
    ∀ (ch : List (KFormula n)) (k a b : Nat), KFormula.IsBudgetList ch .leaf k a b
  | [], _, _, _ => trivial
  | c :: t, k, a, b => ⟨KFormula.isBudget_leaf_aux c a b, KFormula.isBudgetList_leaf t (k + 1) a b⟩
end

/-- Trivial `.leaf` noise satisfies `Φ.IsBudget .leaf a b` for all `a, b`. -/
theorem KFormula.isBudget_leaf {n : Nat} (Φ : KFormula n) (a b : Nat) :
    Φ.IsBudget .leaf a b :=
  KFormula.isBudget_leaf_aux Φ a b

mutual
/-- Mutual helper showing `KNoise.orPart` uses zero AND-short-circuits. -/
theorem KFormula.isBudget_orPart_aux {n : Nat} :
    ∀ (Φ : KFormula n) (E : KNoise) (a b : Nat),
      Φ.IsBudget E a b → Φ.IsBudget (KNoise.orPart Φ E) a 0
  | .const _, _, _, _, _ => trivial
  | .atom _ _, _, _, _, _ => trivial
  | .and ch, E, a, b, h => by
      dsimp only [KFormula.IsBudget, KNoise.orPart] at h ⊢
      cases hs : E.shortAt ch.length with
      | none =>
          rw [hs] at h
          exact KFormula.isBudgetList_orPart ch E 0 _
            (fun i hi => by simpa [Nat.zero_add] using getD_orPartList ch E 0 i hi) h
      | some _ =>
          rw [hs] at h
          exact KFormula.isBudgetList_orPart ch E 0 _
            (fun i hi => by simpa [Nat.zero_add] using getD_orPartList ch E 0 i hi) h.2
  | .or ch, E, a, b, h => by
      dsimp only [KFormula.IsBudget, KNoise.orPart] at h ⊢
      rw [shortAt_gate_shortAt]
      cases hs : E.shortAt ch.length with
      | none =>
          rw [hs] at h
          exact KFormula.isBudgetList_orPart ch E 0 _
            (fun i hi => by simpa [Nat.zero_add] using getD_orPartList ch E 0 i hi) h
      | some _ =>
          rw [hs] at h
          exact ⟨h.1, KFormula.isBudgetList_orPart ch E 0 _
            (fun i hi => by simpa [Nat.zero_add] using getD_orPartList ch E 0 i hi) h.2⟩

/-- Mutual helper verifying `IsBudgetList` for `KNoise.orPart`. -/
theorem KFormula.isBudgetList_orPart {n : Nat} :
    ∀ (sub : List (KFormula n)) (E : KNoise) (k : Nat) (l : List KNoise)
      {opt : Option Nat} {a b : Nat},
      (∀ i (hi : i < sub.length), l.getD (k + i) .leaf = KNoise.orPart sub[i] (E.childAt (k + i))) →
      KFormula.IsBudgetList sub E k a b →
      KFormula.IsBudgetList sub (.gate opt l) k a 0
  | [], _, _, _, _, _, _, _, _ => trivial
  | c :: t, E, k, l, opt, a, b, hl, ⟨hc, ht⟩ => by
      refine ⟨?_, ?_⟩
      · dsimp only [KNoise.childAt]
        have h0 := hl 0 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at h0
        rw [h0]
        exact KFormula.isBudget_orPart_aux c (E.childAt k) a b hc
      · refine KFormula.isBudgetList_orPart t E (k + 1) l (fun i hi => ?_) ht
        have h1 := hl (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h1
end

/-- `KNoise.orPart Φ E` preserves OR budget `a` and zeroes AND budget. -/
theorem KFormula.isBudget_orPart {n : Nat} {Φ : KFormula n} {E : KNoise} {a b : Nat}
    (h : Φ.IsBudget E a b) : Φ.IsBudget (KNoise.orPart Φ E) a 0 :=
  KFormula.isBudget_orPart_aux Φ E a b h

mutual
/-- Mutual helper showing `KNoise.andPart` uses zero OR-short-circuits. -/
theorem KFormula.isBudget_andPart_aux {n : Nat} :
    ∀ (Φ : KFormula n) (E : KNoise) (a b : Nat),
      Φ.IsBudget E a b → Φ.IsBudget (KNoise.andPart Φ E) 0 b
  | .const _, _, _, _, _ => trivial
  | .atom _ _, _, _, _, _ => trivial
  | .and ch, E, a, b, h => by
      dsimp only [KFormula.IsBudget, KNoise.andPart] at h ⊢
      rw [shortAt_gate_shortAt]
      cases hs : E.shortAt ch.length with
      | none =>
          rw [hs] at h
          exact KFormula.isBudgetList_andPart ch E 0 _
            (fun i hi => by simpa [Nat.zero_add] using getD_andPartList ch E 0 i hi) h
      | some _ =>
          rw [hs] at h
          exact ⟨h.1, KFormula.isBudgetList_andPart ch E 0 _
            (fun i hi => by simpa [Nat.zero_add] using getD_andPartList ch E 0 i hi) h.2⟩
  | .or ch, E, a, b, h => by
      dsimp only [KFormula.IsBudget, KNoise.andPart] at h ⊢
      cases hs : E.shortAt ch.length with
      | none =>
          rw [hs] at h
          exact KFormula.isBudgetList_andPart ch E 0 _
            (fun i hi => by simpa [Nat.zero_add] using getD_andPartList ch E 0 i hi) h
      | some _ =>
          rw [hs] at h
          exact KFormula.isBudgetList_andPart ch E 0 _
            (fun i hi => by simpa [Nat.zero_add] using getD_andPartList ch E 0 i hi) h.2

/-- Mutual helper verifying `IsBudgetList` for `KNoise.andPart`. -/
theorem KFormula.isBudgetList_andPart {n : Nat} :
    ∀ (sub : List (KFormula n)) (E : KNoise) (k : Nat) (l : List KNoise)
      {opt : Option Nat} {a b : Nat},
      (∀ i (hi : i < sub.length), l.getD (k + i) .leaf = KNoise.andPart sub[i] (E.childAt (k + i))) →
      KFormula.IsBudgetList sub E k a b →
      KFormula.IsBudgetList sub (.gate opt l) k 0 b
  | [], _, _, _, _, _, _, _, _ => trivial
  | c :: t, E, k, l, opt, a, b, hl, ⟨hc, ht⟩ => by
      refine ⟨?_, ?_⟩
      · dsimp only [KNoise.childAt]
        have h0 := hl 0 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at h0
        rw [h0]
        exact KFormula.isBudget_andPart_aux c (E.childAt k) a b hc
      · refine KFormula.isBudgetList_andPart t E (k + 1) l (fun i hi => ?_) ht
        have h1 := hl (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h1
end

/-- `KNoise.andPart Φ E` preserves AND budget `b` and zeroes OR budget. -/
theorem KFormula.isBudget_andPart {n : Nat} {Φ : KFormula n} {E : KNoise} {a b : Nat}
    (h : Φ.IsBudget E a b) : Φ.IsBudget (KNoise.andPart Φ E) 0 b :=
  KFormula.isBudget_andPart_aux Φ E a b h

/-- Extracting any child evaluation from an uncorrupted `evalErrAll = true` gate. -/
theorem evalErrAll_mem_of_true {n : Nat} :
    ∀ (E : KNoise) (k : Nat) (ch : List (KFormula n)) (x : Assignment n) (i : Nat)
      (hi : i < ch.length),
      KFormula.evalErrAll E k ch x = true → (ch[i]).evalErr (E.childAt (k + i)) x = true
  | _, _, [], _, _, hi, _ => by simp at hi
  | E, k, c :: _, x, 0, _, h => by
      dsimp only [KFormula.evalErrAll] at h
      exact (Bool.and_eq_true_iff.mp h).1
  | E, k, _ :: t, x, i + 1, hi, h => by
      dsimp only [KFormula.evalErrAll] at h
      have hsub := evalErrAll_mem_of_true E (k + 1) t x i (by simp at hi; omega)
        (Bool.and_eq_true_iff.mp h).2
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hsub

/-- Constructing `evalErrAll = true` from child-wise `evalErr = true` witnesses. -/
theorem evalErrAll_of_forall {n : Nat} :
    ∀ (E : KNoise) (k : Nat) (ch : List (KFormula n)) (x : Assignment n),
      (∀ i (hi : i < ch.length), (ch[i]).evalErr (E.childAt (k + i)) x = true) →
      KFormula.evalErrAll E k ch x = true
  | _, _, [], _, _ => rfl
  | E, k, c :: t, x, hall => by
      dsimp only [KFormula.evalErrAll]
      rw [Bool.and_eq_true_iff]
      refine ⟨by have h0 := hall 0 (by simp); simpa [Nat.add_zero] using h0,
        evalErrAll_of_forall E (k + 1) t x fun i hi => ?_⟩
      have h1 := hall (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using h1

/-- Constructing `evalErrAny = true` from a single true child witness. -/
theorem evalErrAny_of_exists {n : Nat} :
    ∀ (E : KNoise) (k : Nat) (ch : List (KFormula n)) (x : Assignment n) (i : Nat)
      (hi : i < ch.length),
      (ch[i]).evalErr (E.childAt (k + i)) x = true →
      KFormula.evalErrAny E k ch x = true
  | _, _, [], _, _, hi, _ => by simp at hi
  | E, k, _ :: _, x, 0, _, h => by
      dsimp only [KFormula.evalErrAny]
      rw [Bool.or_eq_true]
      exact Or.inl (by simpa using h)
  | E, k, _ :: t, x, i + 1, hi, h => by
      dsimp only [KFormula.evalErrAny]
      rw [Bool.or_eq_true]
      exact Or.inr (evalErrAny_of_exists E (k + 1) t x i (by simp at hi; omega)
        (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h))

/-- Extracting a true child index from `evalErrAny = true`. -/
theorem exists_of_evalErrAny {n : Nat} :
    ∀ (E : KNoise) (k : Nat) (ch : List (KFormula n)) (x : Assignment n),
      KFormula.evalErrAny E k ch x = true →
      ∃ i, ∃ (_ : i < ch.length), (ch[i]).evalErr (E.childAt (k + i)) x = true
  | _, _, [], _, h => by cases h
  | E, k, _ :: t, x, h => by
      dsimp only [KFormula.evalErrAny] at h
      rcases Bool.or_eq_true_iff.mp h with hc | ht
      · exact ⟨0, by simp, by simpa using hc⟩
      · rcases exists_of_evalErrAny E (k + 1) t x ht with ⟨i, hi, hci⟩
        exact ⟨i + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hci⟩

mutual
private theorem begy_lemma_6_3_aux {n : Nat} :
    ∀ (Φ : KFormula n) (E : KNoise) (x : Assignment n),
      (Φ.evalErr (KNoise.orPart Φ E) x = true → Φ.evalErr E x = true) ∧
      (Φ.evalErr E x = true → Φ.evalErr (KNoise.andPart Φ E) x = true)
  | .const _, _, _ => ⟨id, id⟩
  | .atom _ _, _, _ => ⟨id, id⟩
  | .and ch, E, x => by
      dsimp only [KFormula.evalErr, KNoise.orPart, KNoise.andPart]
      rw [shortAt_gate_shortAt]
      constructor
      · intro hor
        cases hs : E.shortAt ch.length with
        | none =>
            exact begy_lemma_6_3_all ch E 0 _ x
              (fun i hi => by simpa [Nat.zero_add] using getD_orPartList ch E 0 i hi) hor
        | some idx =>
            have hlt := shortAt_lt hs
            dsimp only
            rw [evalErrNth_eq_getElem idx ch (E.childAt idx) true x hlt]
            have hidx := evalErrAll_mem_of_true _ 0 ch x idx hlt hor
            dsimp only [KNoise.childAt] at hidx
            rw [Nat.zero_add, getD_orPartList ch E 0 idx hlt] at hidx
            exact begy_lemma_6_3_nth_left idx ch (E.childAt idx) x hlt (by simpa using hidx)
      · intro he
        cases hs : E.shortAt ch.length with
        | none =>
            rw [hs] at he
            exact begy_lemma_6_3_all_right ch E 0 _ x
              (fun i hi => by simpa [Nat.zero_add] using getD_andPartList ch E 0 i hi) he
        | some idx =>
            rw [hs] at he
            have hlt := shortAt_lt hs
            dsimp only at he ⊢
            rw [evalErrNth_eq_getElem idx ch _ true x hlt] at he ⊢
            dsimp only [KNoise.childAt]
            rw [getD_andPartList ch E 0 idx hlt]
            simpa using begy_lemma_6_3_nth_right idx ch (E.childAt idx) x hlt (by simpa using he)
  | .or ch, E, x => by
      dsimp only [KFormula.evalErr, KNoise.orPart, KNoise.andPart]
      rw [shortAt_gate_shortAt]
      constructor
      · intro hor
        cases hs : E.shortAt ch.length with
        | none =>
            rw [hs] at hor
            exact begy_lemma_6_3_any_left ch E 0 _ x
              (fun i hi => by simpa [Nat.zero_add] using getD_orPartList ch E 0 i hi) hor
        | some idx =>
            rw [hs] at hor
            have hlt := shortAt_lt hs
            dsimp only at hor ⊢
            rw [evalErrNth_eq_getElem idx ch _ false x hlt] at hor ⊢
            dsimp only [KNoise.childAt] at hor
            rw [getD_orPartList ch E 0 idx hlt] at hor
            exact begy_lemma_6_3_nth_left idx ch (E.childAt idx) x hlt (by simpa using hor)
      · intro he
        cases hs : E.shortAt ch.length with
        | none =>
            rw [hs] at he
            exact begy_lemma_6_3_any ch E 0 _ x
              (fun i hi => by simpa [Nat.zero_add] using getD_andPartList ch E 0 i hi) he
        | some idx =>
            rw [hs] at he
            have hlt := shortAt_lt hs
            dsimp only at he
            rw [evalErrNth_eq_getElem idx ch (E.childAt idx) false x hlt] at he
            refine evalErrAny_of_exists _ 0 ch x idx hlt ?_
            dsimp only [KNoise.childAt]
            rw [Nat.zero_add, getD_andPartList ch E 0 idx hlt]
            simpa using begy_lemma_6_3_nth_right idx ch (E.childAt idx) x hlt he

private theorem begy_lemma_6_3_nth_left {n : Nat} :
    ∀ (idx : Nat) (ch : List (KFormula n)) (Echild : KNoise) (x : Assignment n)
      (hi : idx < ch.length),
      (ch[idx]).evalErr (KNoise.orPart ch[idx] Echild) x = true →
      (ch[idx]).evalErr Echild x = true
  | _, [], _, _, hi, _ => by simp at hi
  | 0, c :: _, Echild, x, _, h => (begy_lemma_6_3_aux c Echild x).1 h
  | idx + 1, _ :: t, Echild, x, hi, h =>
      begy_lemma_6_3_nth_left idx t Echild x (by simp at hi; omega) h

private theorem begy_lemma_6_3_nth_right {n : Nat} :
    ∀ (idx : Nat) (ch : List (KFormula n)) (Echild : KNoise) (x : Assignment n)
      (hi : idx < ch.length),
      (ch[idx]).evalErr Echild x = true →
      (ch[idx]).evalErr (KNoise.andPart ch[idx] Echild) x = true
  | _, [], _, _, hi, _ => by simp at hi
  | 0, c :: _, Echild, x, _, h => (begy_lemma_6_3_aux c Echild x).2 h
  | idx + 1, _ :: t, Echild, x, hi, h =>
      begy_lemma_6_3_nth_right idx t Echild x (by simp at hi; omega) h

private theorem begy_lemma_6_3_all {n : Nat} :
    ∀ (sub : List (KFormula n)) (E : KNoise) (k : Nat) (l : List KNoise) (x : Assignment n),
      (∀ i (hi : i < sub.length), l.getD (k + i) .leaf = KNoise.orPart sub[i] (E.childAt (k + i))) →
      KFormula.evalErrAll (.gate none l) k sub x = true →
      KFormula.evalErrAll E k sub x = true
  | [], _, _, _, _, _, _ => rfl
  | c :: t, E, k, l, x, hl, h => by
      dsimp only [KFormula.evalErrAll] at h ⊢
      rcases Bool.and_eq_true_iff.mp h with ⟨hc, ht⟩
      dsimp only [KNoise.childAt] at hc
      have h0 := hl 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      rw [h0] at hc
      rw [(begy_lemma_6_3_aux c (E.childAt k) x).1 hc, Bool.true_and]
      refine begy_lemma_6_3_all t E (k + 1) l x (fun i hi => ?_) ht
      have h1 := hl (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using h1

private theorem begy_lemma_6_3_all_right {n : Nat} :
    ∀ (sub : List (KFormula n)) (E : KNoise) (k : Nat) (l : List KNoise) (x : Assignment n)
      {opt : Option Nat},
      (∀ i (hi : i < sub.length), l.getD (k + i) .leaf = KNoise.andPart sub[i] (E.childAt (k + i))) →
      KFormula.evalErrAll E k sub x = true →
      KFormula.evalErrAll (.gate opt l) k sub x = true
  | [], _, _, _, _, _, _, _ => rfl
  | c :: t, E, k, l, x, opt, hl, h => by
      dsimp only [KFormula.evalErrAll] at h ⊢
      rcases Bool.and_eq_true_iff.mp h with ⟨hc, ht⟩
      rw [Bool.and_eq_true_iff]
      refine ⟨?_, begy_lemma_6_3_all_right t E (k + 1) l x (fun i hi => ?_) ht⟩
      · dsimp only [KNoise.childAt]
        have h0 := hl 0 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at h0
        rw [h0]
        exact (begy_lemma_6_3_aux c (E.childAt k) x).2 hc
      · have h1 := hl (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h1

private theorem begy_lemma_6_3_any_left {n : Nat} :
    ∀ (sub : List (KFormula n)) (E : KNoise) (k : Nat) (l : List KNoise) (x : Assignment n)
      {opt : Option Nat},
      (∀ i (hi : i < sub.length), l.getD (k + i) .leaf = KNoise.orPart sub[i] (E.childAt (k + i))) →
      KFormula.evalErrAny (.gate opt l) k sub x = true →
      KFormula.evalErrAny E k sub x = true
  | [], _, _, _, _, _, _, h => by cases h
  | c :: t, E, k, l, x, opt, hl, h => by
      dsimp only [KFormula.evalErrAny] at h ⊢
      rw [Bool.or_eq_true]
      rcases Bool.or_eq_true_iff.mp h with hc | ht
      · left
        dsimp only [KNoise.childAt] at hc
        have h0 := hl 0 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at h0
        rw [h0] at hc
        exact (begy_lemma_6_3_aux c (E.childAt k) x).1 hc
      · right
        refine begy_lemma_6_3_any_left t E (k + 1) l x (fun i hi => ?_) ht
        have h1 := hl (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h1

private theorem begy_lemma_6_3_any {n : Nat} :
    ∀ (sub : List (KFormula n)) (E : KNoise) (k : Nat) (l : List KNoise) (x : Assignment n),
      (∀ i (hi : i < sub.length), l.getD (k + i) .leaf = KNoise.andPart sub[i] (E.childAt (k + i))) →
      KFormula.evalErrAny E k sub x = true →
      KFormula.evalErrAny (.gate none l) k sub x = true
  | [], _, _, _, _, _, h => by cases h
  | c :: t, E, k, l, x, hl, h => by
      dsimp only [KFormula.evalErrAny] at h ⊢
      rw [Bool.or_eq_true]
      rcases Bool.or_eq_true_iff.mp h with hc | ht
      · left
        dsimp only [KNoise.childAt]
        have h0 := hl 0 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at h0
        rw [h0]
        exact (begy_lemma_6_3_aux c (E.childAt k) x).2 hc
      · right
        refine begy_lemma_6_3_any t E (k + 1) l x (fun i hi => ?_) ht
        have h1 := hl (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h1
end

/-- **`Lemma 6.3` (`[KLR12]` Claim 7, Structural Induction Inlined):**
Short-circuiting only `∨`-gates never increases output (`Φ_{(E_∨, *)}(x) ≤ Φ_E(x)`), while
short-circuiting only `∧`-gates never decreases output (`Φ_E(x) ≤ Φ_{(*, E_∧)}(x)`). -/
theorem begy_lemma_6_3 {n : Nat} (Φ : KFormula n) (E : KNoise) (x : Assignment n) :
    (Φ.evalErr (KNoise.orPart Φ E) x = true → Φ.evalErr E x = true) ∧
    (Φ.evalErr E x = true → Φ.evalErr (KNoise.andPart Φ E) x = true) :=
  begy_lemma_6_3_aux Φ E x

/-- **`(a, b)`-Short-Circuit Resilience:** `Φ` computes `f` despite up to `a` `∨`-errors and `b`
`∧`-errors along every root-to-leaf path. -/
def KFormula.ComputesDespite {n : Nat} (Φ : KFormula n) (f : Assignment n → Bool)
    (a b : Nat) : Prop :=
  ∀ (x : Assignment n) (E : KNoise), Φ.IsBudget E a b → Φ.evalErr E x = f x

/-- **`Lemma 6.4` (`BEGY '19`):** If `Φ` computes `f` despite `(a, b)`-short-circuit errors, then:
1. On every `1`-input `x` (`f x = true`), `Φ_E(x) = true` holds under up to `a` `∨`-errors and
   **arbitrary unbounded `∧`-errors**;
2. On every `0`-input `y` (`f y = false`), `Φ_E(y) = false` holds under up to `b` `∧`-errors and
   **arbitrary unbounded `∨`-errors**. -/
theorem begy_lemma_6_4 {n : Nat} {Φ : KFormula n} {f : Assignment n → Bool} {a b : Nat}
    (hcomp : Φ.ComputesDespite f a b) :
    (∀ (x : Assignment n) (E : KNoise),
      f x = true → Φ.IsBudget (KNoise.orPart Φ E) a 0 → Φ.evalErr E x = true) ∧
    (∀ (y : Assignment n) (E : KNoise),
      f y = false → Φ.IsBudget (KNoise.andPart Φ E) 0 b → Φ.evalErr E y = false) := by
  constructor
  · intro x E hx hbud
    have h1 := hcomp x (KNoise.orPart Φ E) (KFormula.isBudget_mono le_rfl (Nat.zero_le b) hbud)
    rw [hx] at h1
    exact (begy_lemma_6_3 Φ E x).1 h1
  · intro y E hy hbud
    have h1 := hcomp y (KNoise.andPart Φ E) (KFormula.isBudget_mono (Nat.zero_le a) le_rfl hbud)
    rw [hy] at h1
    by_contra htrue
    have htr : Φ.evalErr E y = true := Bool.eq_true_of_not_eq_false htrue
    have h2 := (begy_lemma_6_3 Φ E y).2 htr
    rw [h1] at h2
    cases h2

/-- Depth-3 `XOR₂` formula `(x₀ ∧ ¬x₁) ∨ (¬x₀ ∧ x₁)` used for the `108`-evaluation (`27 × 4`)
`P06` witness of `Lemma 6.3` and `Lemma 6.4`. -/
def xor2Formula : KFormula 2 :=
  .or [.and [.atom ⟨0, by decide⟩ true, .atom ⟨1, by decide⟩ false],
       .and [.atom ⟨0, by decide⟩ false, .atom ⟨1, by decide⟩ true]]

private def xor2AllNoises : List KNoise :=
  [none, some 0, some 1].flatMap fun sRoot =>
  [none, some 0, some 1].flatMap fun sL =>
  [none, some 0, some 1].map fun sR =>
    .gate sRoot [.gate sL [], .gate sR []]

/-- **`P06` (`108 = 27 × 4` Concrete Witness for `Lemmas 6.3–6.4`):** Certifies across all `27`
root/child short-circuit assignments and all `4` binary inputs (`108` evaluations) that
`xor2Formula` satisfies both monotonicity inequalities of `Lemma 6.3` identically. -/
theorem begy_p06_klr_xor2_witness :
    xor2AllNoises.length = 27 ∧
    (allAssignments 2).length = 4 ∧
    (xor2AllNoises.all fun E => (allAssignments 2).all fun x =>
      (!xor2Formula.evalErr (KNoise.orPart xor2Formula E) x || xor2Formula.evalErr E x) &&
      (!xor2Formula.evalErr E x || xor2Formula.evalErr (KNoise.andPart xor2Formula E) x)) = true := by
  decide

/-! ## Section 2: Resilient KW Transform (`Props 6.5–6.6`, `Thm 6.7` / `Thm 1.2`, `Cor 6.8`) -/

/-- Boolean-function Karchmer–Wigderson relation `f x = true → f y = false → x z ≠ y z`. -/
def kwFuncRel {n : Nat} (f : Assignment n → Bool) (x y : Assignment n) (z : Fin n) : Prop :=
  f x = true → f y = false → x z ≠ y z

/-- Construct a `List KNoise` of length `m` indexed by `f (k + i)`. -/
def mkNoiseList : Nat → Nat → (Nat → KNoise) → List KNoise
  | 0, _, _ => []
  | m + 1, k, f => f k :: mkNoiseList m (k + 1) f

/-- Indexing into `mkNoiseList` returns `f (k + i)` within bounds. -/
theorem getD_mkNoiseList :
    ∀ (m k i : Nat) (f : Nat → KNoise),
      i < m → (mkNoiseList m k f).getD i .leaf = f (k + i)
  | 0, _, _, _, hi => by omega
  | _ + 1, k, 0, f, _ => by simp [mkNoiseList]
  | m + 1, k, i + 1, f, hi => by
      rw [mkNoiseList, List.getD_cons_succ]
      rw [getD_mkNoiseList m (k + 1) i f (by omega)]
      congr 1; omega

private theorem child_true_resilient_or {n : Nat} {ch : List (KFormula n)} {rem : Nat}
    {x : Assignment n}
    (hres : ∀ E : KNoise, (KFormula.or ch).IsBudget E rem 0 →
      (KFormula.or ch).evalErr E x = true) :
    ∃ j : Fin ch.length, ∀ Ec : KNoise, (ch[j]).IsBudget Ec rem 0 →
      (ch[j]).evalErr Ec x = true := by
  classical
  by_contra hnone
  push Not at hnone
  choose Ec hEc_bud hEc_false using hnone
  let E : KNoise := .gate none (mkNoiseList ch.length 0 fun i =>
    if hi : i < ch.length then Ec ⟨i, hi⟩ else .leaf)
  have hbud : (KFormula.or ch).IsBudget E rem 0 := by
    dsimp only [KFormula.IsBudget]
    have hs : E.shortAt ch.length = none := rfl
    rw [hs]
    refine isBudgetList_of_forall ch E 0 rem 0 fun i hi => ?_
    dsimp only [E, KNoise.childAt]
    rw [Nat.zero_add, getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
    simp only [hi, ↓reduceDIte]
    exact hEc_bud ⟨i, hi⟩
  have htrue := hres E hbud
  dsimp only [KFormula.evalErr] at htrue
  have hs : E.shortAt ch.length = none := rfl
  rw [hs] at htrue
  rcases exists_of_evalErrAny E 0 ch x htrue with ⟨i, hi, hci⟩
  dsimp only [E, KNoise.childAt] at hci
  rw [Nat.zero_add, getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add] at hci
  simp only [hi, ↓reduceDIte] at hci
  have hf := hEc_false ⟨i, hi⟩
  change (ch[i]).evalErr (Ec ⟨i, hi⟩) x ≠ true at hf
  exact absurd hci hf

private theorem child_true_of_and {n : Nat} {ch : List (KFormula n)} {rem : Nat}
    {x : Assignment n}
    (hres : ∀ E : KNoise, (KFormula.and ch).IsBudget E rem 0 →
      (KFormula.and ch).evalErr E x = true)
    (j : Nat) (hj : j < ch.length) (Ec : KNoise) (hEc : (ch[j]).IsBudget Ec rem 0) :
    (ch[j]).evalErr Ec x = true := by
  let E : KNoise := .gate none (mkNoiseList ch.length 0 fun i => if i = j then Ec else .leaf)
  have hbud : (KFormula.and ch).IsBudget E rem 0 := by
    dsimp only [KFormula.IsBudget]
    have hs : E.shortAt ch.length = none := rfl
    rw [hs]
    refine isBudgetList_of_forall ch E 0 rem 0 fun i hi => ?_
    dsimp only [E, KNoise.childAt]
    rw [Nat.zero_add, getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
    by_cases hij : i = j
    · subst hij; simpa using hEc
    · simp only [hij, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
  have htrue := hres E hbud
  dsimp only [KFormula.evalErr] at htrue
  have hs : E.shortAt ch.length = none := rfl
  rw [hs] at htrue
  have hmem := evalErrAll_mem_of_true E 0 ch x j hj htrue
  dsimp only [E, KNoise.childAt] at hmem
  rw [Nat.zero_add, getD_mkNoiseList ch.length 0 j _ hj, Nat.zero_add] at hmem
  simpa using hmem

private theorem child_true_of_or_short {n : Nat} {ch : List (KFormula n)} {rem : Nat}
    {x : Assignment n} (hrem : 1 ≤ rem)
    (hres : ∀ E : KNoise, (KFormula.or ch).IsBudget E rem 0 →
      (KFormula.or ch).evalErr E x = true)
    (j : Nat) (hj : j < ch.length) (Ec : KNoise) (hEc : (ch[j]).IsBudget Ec (rem - 1) 0) :
    (ch[j]).evalErr Ec x = true := by
  let E : KNoise := .gate (some j) (mkNoiseList ch.length 0 fun i => if i = j then Ec else .leaf)
  have hs : E.shortAt ch.length = some j := by simp [E, KNoise.shortAt, hj]
  have hbud : (KFormula.or ch).IsBudget E rem 0 := by
    dsimp only [KFormula.IsBudget]
    rw [hs]
    refine ⟨hrem, isBudgetList_of_forall ch E 0 (rem - 1) 0 fun i hi => ?_⟩
    dsimp only [E, KNoise.childAt]
    rw [Nat.zero_add, getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
    by_cases hij : i = j
    · subst hij; simpa using hEc
    · simp only [hij, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
  have htrue := hres E hbud
  dsimp only [KFormula.evalErr] at htrue
  rw [hs] at htrue
  dsimp only at htrue
  rw [evalErrNth_eq_getElem j ch (E.childAt j) false x hj] at htrue
  dsimp only [E, KNoise.childAt] at htrue
  rw [getD_mkNoiseList ch.length 0 j _ hj, Nat.zero_add] at htrue
  simpa using htrue

private theorem child_false_resilient_and {n : Nat} {ch : List (KFormula n)} {rem : Nat}
    {y : Assignment n}
    (hres : ∀ E : KNoise, (KFormula.and ch).IsBudget E 0 rem →
      (KFormula.and ch).evalErr E y = false) :
    ∃ j : Fin ch.length, ∀ Ec : KNoise, (ch[j]).IsBudget Ec 0 rem →
      (ch[j]).evalErr Ec y = false := by
  classical
  by_contra hnone
  push Not at hnone
  have htr : ∀ j : Fin ch.length, ∃ Ec : KNoise, (ch[j]).IsBudget Ec 0 rem ∧
      (ch[j]).evalErr Ec y = true := fun j => by
    rcases hnone j with ⟨Ec, hEb, hEf⟩
    exact ⟨Ec, hEb, Bool.eq_true_of_not_eq_false hEf⟩
  choose Ec hEc_bud hEc_true using htr
  let E : KNoise := .gate none (mkNoiseList ch.length 0 fun i =>
    if hi : i < ch.length then Ec ⟨i, hi⟩ else .leaf)
  have hbud : (KFormula.and ch).IsBudget E 0 rem := by
    dsimp only [KFormula.IsBudget]
    have hs : E.shortAt ch.length = none := rfl
    rw [hs]
    refine isBudgetList_of_forall ch E 0 0 rem fun i hi => ?_
    dsimp only [E, KNoise.childAt]
    rw [Nat.zero_add, getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
    simp only [hi, ↓reduceDIte]
    exact hEc_bud ⟨i, hi⟩
  have hfalse := hres E hbud
  have htrue : (KFormula.and ch).evalErr E y = true := by
    dsimp only [KFormula.evalErr]
    have hs : E.shortAt ch.length = none := rfl
    rw [hs]
    refine evalErrAll_of_forall E 0 ch y fun i hi => ?_
    dsimp only [E, KNoise.childAt]
    rw [Nat.zero_add, getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
    simp only [hi, ↓reduceDIte]
    exact hEc_true ⟨i, hi⟩
  rw [htrue] at hfalse
  cases hfalse

private theorem child_false_of_or {n : Nat} {ch : List (KFormula n)} {rem : Nat}
    {y : Assignment n}
    (hres : ∀ E : KNoise, (KFormula.or ch).IsBudget E 0 rem →
      (KFormula.or ch).evalErr E y = false)
    (j : Nat) (hj : j < ch.length) (Ec : KNoise) (hEc : (ch[j]).IsBudget Ec 0 rem) :
    (ch[j]).evalErr Ec y = false := by
  let E : KNoise := .gate none (mkNoiseList ch.length 0 fun i => if i = j then Ec else .leaf)
  have hbud : (KFormula.or ch).IsBudget E 0 rem := by
    dsimp only [KFormula.IsBudget]
    have hs : E.shortAt ch.length = none := rfl
    rw [hs]
    refine isBudgetList_of_forall ch E 0 0 rem fun i hi => ?_
    dsimp only [E, KNoise.childAt]
    rw [Nat.zero_add, getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
    by_cases hij : i = j
    · subst hij; simpa using hEc
    · simp only [hij, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
  have hfalse := hres E hbud
  dsimp only [KFormula.evalErr] at hfalse
  have hs : E.shortAt ch.length = none := rfl
  rw [hs] at hfalse
  by_contra hne
  have htr : (ch[j]).evalErr Ec y = true := Bool.eq_true_of_not_eq_false hne
  have hany : KFormula.evalErrAny E 0 ch y = true := by
    refine evalErrAny_of_exists E 0 ch y j hj ?_
    dsimp only [E, KNoise.childAt]
    rw [Nat.zero_add, getD_mkNoiseList ch.length 0 j _ hj, Nat.zero_add]
    simpa using htr
  rw [hany] at hfalse
  cases hfalse

private theorem child_false_of_and_short {n : Nat} {ch : List (KFormula n)} {rem : Nat}
    {y : Assignment n} (hrem : 1 ≤ rem)
    (hres : ∀ E : KNoise, (KFormula.and ch).IsBudget E 0 rem →
      (KFormula.and ch).evalErr E y = false)
    (j : Nat) (hj : j < ch.length) (Ec : KNoise) (hEc : (ch[j]).IsBudget Ec 0 (rem - 1)) :
    (ch[j]).evalErr Ec y = false := by
  let E : KNoise := .gate (some j) (mkNoiseList ch.length 0 fun i => if i = j then Ec else .leaf)
  have hs : E.shortAt ch.length = some j := by simp [E, KNoise.shortAt, hj]
  have hbud : (KFormula.and ch).IsBudget E 0 rem := by
    dsimp only [KFormula.IsBudget]
    rw [hs]
    refine ⟨hrem, isBudgetList_of_forall ch E 0 0 (rem - 1) fun i hi => ?_⟩
    dsimp only [E, KNoise.childAt]
    rw [Nat.zero_add, getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
    by_cases hij : i = j
    · subst hij; simpa using hEc
    · simp only [hij, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
  have hfalse := hres E hbud
  dsimp only [KFormula.evalErr] at hfalse
  rw [hs] at hfalse
  dsimp only at hfalse
  rw [evalErrNth_eq_getElem j ch (E.childAt j) true y hj] at hfalse
  dsimp only [E, KNoise.childAt] at hfalse
  rw [getD_mkNoiseList ch.length 0 j _ hj, Nat.zero_add] at hfalse
  simpa using hfalse

private def clampIdx (len idx : Nat) : Nat :=
  if idx < len then idx else 0

private theorem clampIdx_lt {len idx : Nat} (hlen : 0 < len) : clampIdx len idx < len := by
  dsimp only [clampIdx]
  split_ifs with h
  · exact h
  · exact hlen

private theorem clampIdx_eq_self {len idx : Nat} (h : idx < len) : clampIdx len idx = idx := by
  simp [clampIdx, h]

private noncomputable def alicePickIdx {n : Nat} (rem : Nat) (ch : List (KFormula n))
    (x : Assignment n) : Nat :=
  letI := Classical.propDecidable
  if h : ∃ j : Fin ch.length, ∀ Ec : KNoise, (ch[j]).IsBudget Ec rem 0 →
      (ch[j]).evalErr Ec x = true then
    (Classical.choose h).val
  else 0

private theorem alicePickIdx_lt {n : Nat} (rem : Nat) {ch : List (KFormula n)} (hlen : 0 < ch.length)
    (x : Assignment n) : alicePickIdx rem ch x < ch.length := by
  dsimp only [alicePickIdx]
  split_ifs with h
  · exact (Classical.choose h).isLt
  · exact hlen

private noncomputable def bobPickIdx {n : Nat} (rem : Nat) (ch : List (KFormula n))
    (y : Assignment n) : Nat :=
  letI := Classical.propDecidable
  if h : ∃ j : Fin ch.length, ∀ Ec : KNoise, (ch[j]).IsBudget Ec 0 rem →
      (ch[j]).evalErr Ec y = false then
    (Classical.choose h).val
  else 0

private theorem bobPickIdx_lt {n : Nat} (rem : Nat) {ch : List (KFormula n)} (hlen : 0 < ch.length)
    (y : Assignment n) : bobPickIdx rem ch y < ch.length := by
  dsimp only [bobPickIdx]
  split_ifs with h
  · exact (Classical.choose h).isLt
  · exact hlen

private noncomputable def replayAliceUsed {n : Nat} (a k : Nat) :
    KFormula n → List (Fin k) → Nat → Assignment n → Option (KFormula n × Nat)
  | u, [], usedA, _ => some (u, usedA)
  | .or ch, σ :: rest, usedA, x =>
      if h : 0 < ch.length then
        let j := clampIdx ch.length σ.val
        let hj : j < ch.length := clampIdx_lt h
        let pick := alicePickIdx (a - usedA) ch x
        let usedA' := if σ.val = pick then usedA else usedA + 1
        replayAliceUsed a k ch[j] rest usedA' x
      else none
  | .and ch, σ :: rest, usedA, x =>
      if h : 0 < ch.length then
        let j := clampIdx ch.length σ.val
        let hj : j < ch.length := clampIdx_lt h
        replayAliceUsed a k ch[j] rest usedA x
      else none
  | _, _ :: _, _, _ => none

private noncomputable def replayBobUsed {n : Nat} (b k : Nat) :
    KFormula n → List (Fin k) → Nat → Assignment n → Option (KFormula n × Nat)
  | u, [], usedB, _ => some (u, usedB)
  | .and ch, σ :: rest, usedB, y =>
      if h : 0 < ch.length then
        let j := clampIdx ch.length σ.val
        let hj : j < ch.length := clampIdx_lt h
        let pick := bobPickIdx (b - usedB) ch y
        let usedB' := if σ.val = pick then usedB else usedB + 1
        replayBobUsed b k ch[j] rest usedB' y
      else none
  | .or ch, σ :: rest, usedB, y =>
      if h : 0 < ch.length then
        let j := clampIdx ch.length σ.val
        let hj : j < ch.length := clampIdx_lt h
        replayBobUsed b k ch[j] rest usedB y
      else none
  | _, _ :: _, _, _ => none

private theorem replayAliceUsed_append_or {n : Nat} (a k : Nat) :
    ∀ (hist : List (Fin k)) (w : KFormula n) (baseA usedA : Nat) (x : Assignment n)
      (ch : List (KFormula n)) (hpos : 0 < ch.length) (σ : Fin k),
      replayAliceUsed a k w hist baseA x = some (.or ch, usedA) →
      replayAliceUsed a k w (hist ++ [σ]) baseA x =
        some (ch[clampIdx ch.length σ.val]'(clampIdx_lt hpos),
          if σ.val = alicePickIdx (a - usedA) ch x then usedA else usedA + 1)
  | [], w, baseA, usedA, x, ch, hpos, σ, h => by
      dsimp only [replayAliceUsed] at h
      cases h
      simp [replayAliceUsed, hpos]
  | s :: rest, .or chw, baseA, usedA, x, ch, hpos, σ, h => by
      dsimp only [replayAliceUsed] at h
      by_cases hne : 0 < chw.length
      · simp only [hne, ↓reduceDIte] at h
        simpa [List.cons_append, replayAliceUsed, hne] using
          replayAliceUsed_append_or a k rest (chw[clampIdx chw.length s.val]'(clampIdx_lt hne))
            (if s.val = alicePickIdx (a - baseA) chw x then baseA else baseA + 1)
            usedA x ch hpos σ h
      · simp only [hne, ↓reduceDIte] at h; cases h
  | s :: rest, .and chw, baseA, usedA, x, ch, hpos, σ, h => by
      dsimp only [replayAliceUsed] at h
      by_cases hne : 0 < chw.length
      · simp only [hne, ↓reduceDIte] at h
        simpa [List.cons_append, replayAliceUsed, hne] using
          replayAliceUsed_append_or a k rest (chw[clampIdx chw.length s.val]'(clampIdx_lt hne))
            baseA usedA x ch hpos σ h
      · simp only [hne, ↓reduceDIte] at h; cases h
  | _ :: _, .const _, _, _, _, _, _, _, h => by simp [replayAliceUsed] at h
  | _ :: _, .atom _ _, _, _, _, _, _, _, h => by simp [replayAliceUsed] at h

private theorem replayAliceUsed_append_and {n : Nat} (a k : Nat) :
    ∀ (hist : List (Fin k)) (w : KFormula n) (baseA usedA : Nat) (x : Assignment n)
      (ch : List (KFormula n)) (hpos : 0 < ch.length) (σ : Fin k),
      replayAliceUsed a k w hist baseA x = some (.and ch, usedA) →
      replayAliceUsed a k w (hist ++ [σ]) baseA x =
        some (ch[clampIdx ch.length σ.val]'(clampIdx_lt hpos), usedA)
  | [], w, baseA, usedA, x, ch, hpos, σ, h => by
      dsimp only [replayAliceUsed] at h
      cases h
      simp [replayAliceUsed, hpos]
  | s :: rest, .or chw, baseA, usedA, x, ch, hpos, σ, h => by
      dsimp only [replayAliceUsed] at h
      by_cases hne : 0 < chw.length
      · simp only [hne, ↓reduceDIte] at h
        simpa [List.cons_append, replayAliceUsed, hne] using
          replayAliceUsed_append_and a k rest (chw[clampIdx chw.length s.val]'(clampIdx_lt hne))
            (if s.val = alicePickIdx (a - baseA) chw x then baseA else baseA + 1)
            usedA x ch hpos σ h
      · simp only [hne, ↓reduceDIte] at h; cases h
  | s :: rest, .and chw, baseA, usedA, x, ch, hpos, σ, h => by
      dsimp only [replayAliceUsed] at h
      by_cases hne : 0 < chw.length
      · simp only [hne, ↓reduceDIte] at h
        simpa [List.cons_append, replayAliceUsed, hne] using
          replayAliceUsed_append_and a k rest (chw[clampIdx chw.length s.val]'(clampIdx_lt hne))
            baseA usedA x ch hpos σ h
      · simp only [hne, ↓reduceDIte] at h; cases h
  | _ :: _, .const _, _, _, _, _, _, _, h => by simp [replayAliceUsed] at h
  | _ :: _, .atom _ _, _, _, _, _, _, _, h => by simp [replayAliceUsed] at h

private theorem replayBobUsed_append_and {n : Nat} (b k : Nat) :
    ∀ (hist : List (Fin k)) (w : KFormula n) (baseB usedB : Nat) (y : Assignment n)
      (ch : List (KFormula n)) (hpos : 0 < ch.length) (σ : Fin k),
      replayBobUsed b k w hist baseB y = some (.and ch, usedB) →
      replayBobUsed b k w (hist ++ [σ]) baseB y =
        some (ch[clampIdx ch.length σ.val]'(clampIdx_lt hpos),
          if σ.val = bobPickIdx (b - usedB) ch y then usedB else usedB + 1)
  | [], w, baseB, usedB, y, ch, hpos, σ, h => by
      dsimp only [replayBobUsed] at h
      cases h
      simp [replayBobUsed, hpos]
  | s :: rest, .and chw, baseB, usedB, y, ch, hpos, σ, h => by
      dsimp only [replayBobUsed] at h
      by_cases hne : 0 < chw.length
      · simp only [hne, ↓reduceDIte] at h
        simpa [List.cons_append, replayBobUsed, hne] using
          replayBobUsed_append_and b k rest (chw[clampIdx chw.length s.val]'(clampIdx_lt hne))
            (if s.val = bobPickIdx (b - baseB) chw y then baseB else baseB + 1)
            usedB y ch hpos σ h
      · simp only [hne, ↓reduceDIte] at h; cases h
  | s :: rest, .or chw, baseB, usedB, y, ch, hpos, σ, h => by
      dsimp only [replayBobUsed] at h
      by_cases hne : 0 < chw.length
      · simp only [hne, ↓reduceDIte] at h
        simpa [List.cons_append, replayBobUsed, hne] using
          replayBobUsed_append_and b k rest (chw[clampIdx chw.length s.val]'(clampIdx_lt hne))
            baseB usedB y ch hpos σ h
      · simp only [hne, ↓reduceDIte] at h; cases h
  | _ :: _, .const _, _, _, _, _, _, _, h => by simp [replayBobUsed] at h
  | _ :: _, .atom _ _, _, _, _, _, _, _, h => by simp [replayBobUsed] at h

private theorem replayBobUsed_append_or {n : Nat} (b k : Nat) :
    ∀ (hist : List (Fin k)) (w : KFormula n) (baseB usedB : Nat) (y : Assignment n)
      (ch : List (KFormula n)) (hpos : 0 < ch.length) (σ : Fin k),
      replayBobUsed b k w hist baseB y = some (.or ch, usedB) →
      replayBobUsed b k w (hist ++ [σ]) baseB y =
        some (ch[clampIdx ch.length σ.val]'(clampIdx_lt hpos), usedB)
  | [], w, baseB, usedB, y, ch, hpos, σ, h => by
      dsimp only [replayBobUsed] at h
      cases h
      simp [replayBobUsed, hpos]
  | s :: rest, .and chw, baseB, usedB, y, ch, hpos, σ, h => by
      dsimp only [replayBobUsed] at h
      by_cases hne : 0 < chw.length
      · simp only [hne, ↓reduceDIte] at h
        simpa [List.cons_append, replayBobUsed, hne] using
          replayBobUsed_append_or b k rest (chw[clampIdx chw.length s.val]'(clampIdx_lt hne))
            (if s.val = bobPickIdx (b - baseB) chw y then baseB else baseB + 1)
            usedB y ch hpos σ h
      · simp only [hne, ↓reduceDIte] at h; cases h
  | s :: rest, .or chw, baseB, usedB, y, ch, hpos, σ, h => by
      dsimp only [replayBobUsed] at h
      by_cases hne : 0 < chw.length
      · simp only [hne, ↓reduceDIte] at h
        simpa [List.cons_append, replayBobUsed, hne] using
          replayBobUsed_append_or b k rest (chw[clampIdx chw.length s.val]'(clampIdx_lt hne))
            baseB usedB y ch hpos σ h
      · simp only [hne, ↓reduceDIte] at h; cases h
  | _ :: _, .const _, _, _, _, _, _, _, h => by simp [replayBobUsed] at h
  | _ :: _, .atom _ _, _, _, _, _, _, _, h => by simp [replayBobUsed] at h

private theorem maxFanIn_mem_le_maxFanInList {n : Nat} :
    ∀ (l : List (KFormula n)) (idx : Nat) (hi : idx < l.length),
      l[idx].maxFanIn ≤ KFormula.maxFanInList l
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => le_max_left _ _
  | _ :: t, idx + 1, hi =>
      le_trans (maxFanIn_mem_le_maxFanInList t idx (by simp at hi; omega)) (le_max_right _ _)

private theorem maxFanIn_and_child_le {n : Nat} {ch : List (KFormula n)} {k idx : Nat}
    (hi : idx < ch.length) (hu : (KFormula.and ch).maxFanIn ≤ k) : ch[idx].maxFanIn ≤ k :=
  le_trans (maxFanIn_mem_le_maxFanInList ch idx hi) (le_trans (le_max_right _ _) hu)

private theorem maxFanIn_or_child_le {n : Nat} {ch : List (KFormula n)} {k idx : Nat}
    (hi : idx < ch.length) (hu : (KFormula.or ch).maxFanIn ≤ k) : ch[idx].maxFanIn ≤ k :=
  le_trans (maxFanIn_mem_le_maxFanInList ch idx hi) (le_trans (le_max_right _ _) hu)

/-- Resilient KW transform helper compiling `u` over `Fin k` (`k = max 1 Φ.maxFanIn`). -/
noncomputable def kFormulaToKWAux {n : Nat} (hn : 0 < n) (root : KFormula n) (k a b : Nat)
    (hk : root.maxFanIn ≤ k) (hkpos : 0 < k) (hist : List (Fin k)) :
    (u : KFormula n) → u.maxFanIn ≤ k →
      FeedbackProto (Assignment n) (Assignment n) (Fin k) (Fin n)
  | .const _, _ => .leaf ⟨0, hn⟩
  | .atom v _, _ => .leaf v
  | .and ch, hu =>
      if hpos : 0 < ch.length then
        .bob
          (fun y =>
            let usedB := match replayBobUsed b k root hist 0 y with
              | some (_, ub) => ub
              | none => 0
            ⟨bobPickIdx (b - usedB) ch y,
              Nat.lt_of_lt_of_le (bobPickIdx_lt (b - usedB) hpos y)
                (le_trans (le_max_left _ _) hu)⟩)
          (fun σ =>
            let j := clampIdx ch.length σ.val
            have hj : j < ch.length := clampIdx_lt hpos
            have _ : sizeOf ch[j] < sizeOf (KFormula.and ch) :=
              Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem hj)) (by simp +arith)
            kFormulaToKWAux hn root k a b hk hkpos (hist ++ [σ]) ch[j]
              (maxFanIn_and_child_le hj hu))
      else .leaf ⟨0, hn⟩
  | .or ch, hu =>
      if hpos : 0 < ch.length then
        .alice
          (fun x =>
            let usedA := match replayAliceUsed a k root hist 0 x with
              | some (_, ua) => ua
              | none => 0
            ⟨alicePickIdx (a - usedA) ch x,
              Nat.lt_of_lt_of_le (alicePickIdx_lt (a - usedA) hpos x)
                (le_trans (le_max_left _ _) hu)⟩)
          (fun σ =>
            let j := clampIdx ch.length σ.val
            have hj : j < ch.length := clampIdx_lt hpos
            have _ : sizeOf ch[j] < sizeOf (KFormula.or ch) :=
              Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem hj)) (by simp +arith)
            kFormulaToKWAux hn root k a b hk hkpos (hist ++ [σ]) ch[j]
              (maxFanIn_or_child_le hj hu))
      else .leaf ⟨0, hn⟩
termination_by u _ => sizeOf u
decreasing_by
  all_goals
    exact Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem ‹_›)) (by simp +arith)

private theorem kFormulaToKWAux_depth_aux {n : Nat} (hn : 0 < n) (root : KFormula n) (k a b : Nat)
    (hk : root.maxFanIn ≤ k) (hkpos : 0 < k) :
    ∀ (d : Nat) (u : KFormula n) (hu : u.maxFanIn ≤ k) (hist : List (Fin k)),
      sizeOf u ≤ d →
      (kFormulaToKWAux hn root k a b hk hkpos hist u hu).depth ≤ u.depth
  | 0, u, _, _, hsz => by
      have hpos : 0 < sizeOf u := by cases u <;> simp +arith
      omega
  | d + 1, .const _, _, hist, _ => by
      unfold kFormulaToKWAux
      simp [FeedbackProto.depth, KFormula.depth]
  | d + 1, .atom _ _, _, hist, _ => by
      unfold kFormulaToKWAux
      simp [FeedbackProto.depth, KFormula.depth]
  | d + 1, .and ch, hu, hist, hsz => by
      unfold kFormulaToKWAux
      split_ifs with hpos
      · dsimp only [FeedbackProto.depth]
        have hsup : Finset.univ.sup (fun σ : Fin k =>
            (kFormulaToKWAux hn root k a b hk hkpos (hist ++ [σ])
              (ch[clampIdx ch.length σ.val]'(clampIdx_lt hpos))
              (maxFanIn_and_child_le (clampIdx_lt hpos) hu)).depth) ≤
            KFormula.depthList ch := by
          refine Finset.sup_le fun σ _ => ?_
          have hj : clampIdx ch.length σ.val < ch.length := clampIdx_lt hpos
          have hlt : sizeOf (ch[clampIdx ch.length σ.val]'hj) < sizeOf (KFormula.and ch) :=
            Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem hj)) (by simp +arith)
          exact le_trans
            (kFormulaToKWAux_depth_aux hn root k a b hk hkpos d _ _ (hist ++ [σ]) (by omega))
            (KFormula.depth_child_le_depthList ch hj)
        have hne : ch.isEmpty = false := by
          cases ch with
          | nil => simp at hpos
          | cons _ _ => rfl
        dsimp only [KFormula.depth]; rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.add_le_add_right hsup 1
      · simp [FeedbackProto.depth, Nat.zero_le]
  | d + 1, .or ch, hu, hist, hsz => by
      unfold kFormulaToKWAux
      split_ifs with hpos
      · dsimp only [FeedbackProto.depth]
        have hsup : Finset.univ.sup (fun σ : Fin k =>
            (kFormulaToKWAux hn root k a b hk hkpos (hist ++ [σ])
              (ch[clampIdx ch.length σ.val]'(clampIdx_lt hpos))
              (maxFanIn_or_child_le (clampIdx_lt hpos) hu)).depth) ≤
            KFormula.depthList ch := by
          refine Finset.sup_le fun σ _ => ?_
          have hj : clampIdx ch.length σ.val < ch.length := clampIdx_lt hpos
          have hlt : sizeOf (ch[clampIdx ch.length σ.val]'hj) < sizeOf (KFormula.or ch) :=
            Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem hj)) (by simp +arith)
          exact le_trans
            (kFormulaToKWAux_depth_aux hn root k a b hk hkpos d _ _ (hist ++ [σ]) (by omega))
            (KFormula.depth_child_le_depthList ch hj)
        have hne : ch.isEmpty = false := by
          cases ch with
          | nil => simp at hpos
          | cons _ _ => rfl
        dsimp only [KFormula.depth]; rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.add_le_add_right hsup 1
      · simp [FeedbackProto.depth, Nat.zero_le]

private theorem kFormulaToKWAux_depth {n : Nat} (hn : 0 < n) (root : KFormula n) (k a b : Nat)
    (hk : root.maxFanIn ≤ k) (hkpos : 0 < k) (hist : List (Fin k))
    (u : KFormula n) (hu : u.maxFanIn ≤ k) :
    (kFormulaToKWAux hn root k a b hk hkpos hist u hu).depth ≤ u.depth :=
  kFormulaToKWAux_depth_aux hn root k a b hk hkpos (sizeOf u) u hu hist le_rfl

private theorem kFormulaToKWAux_correct_aux {n : Nat} (hn : 0 < n) (root : KFormula n) (k a b : Nat)
    (hk : root.maxFanIn ≤ k) (hkpos : 0 < k) :
    ∀ (d : Nat) (u : KFormula n) (hu : u.maxFanIn ≤ k) (hist : List (Fin k))
      (E : NoisePattern (Fin k)) (x y : Assignment n)
      (usedA usedB remA remB : Nat),
      sizeOf u ≤ d →
      replayAliceUsed a k root hist 0 x = some (u, usedA) →
      replayBobUsed b k root hist 0 y = some (u, usedB) →
      usedA ≤ a → usedB ≤ b → remA ≤ a - usedA → remB ≤ b - usedB →
      (∀ Eu : KNoise, u.IsBudget Eu (a - usedA) 0 → u.evalErr Eu x = true) →
      (∀ Eu : KNoise, u.IsBudget Eu 0 (b - usedB) → u.evalErr Eu y = false) →
      (kFormulaToKWAux hn root k a b hk hkpos hist u hu).IsPathABBudget E remA remB hist →
      let res := ((kFormulaToKWAux hn root k a b hk hkpos hist u hu).execFrom E x y hist).1
      x res ≠ y res
  | 0, u, _, _, _, _, _, _, _, _, _, hsz, _, _, _, _, _, _, _, _, _ => by
      have hpos : 0 < sizeOf u := by cases u <;> simp +arith
      omega
  | d + 1, .const c, hu, hist, E, x, y, usedA, usedB, remA, remB,
      _, _, _, _, _, _, _, hx, hy, _ => by
      have hx' := hx .leaf (KFormula.isBudget_leaf _ _ _)
      have hy' := hy .leaf (KFormula.isBudget_leaf _ _ _)
      rw [KFormula.evalErr_leaf] at hx' hy'
      dsimp only [KFormula.eval] at hx' hy'
      rw [hx'] at hy'; cases hy'
  | d + 1, .atom v pos, hu, hist, E, x, y, usedA, usedB, remA, remB,
      _, _, _, _, _, _, _, hx, hy, _ => by
      have hx' := hx .leaf (KFormula.isBudget_leaf _ _ _)
      have hy' := hy .leaf (KFormula.isBudget_leaf _ _ _)
      rw [KFormula.evalErr_leaf] at hx' hy'
      dsimp only [KFormula.eval] at hx' hy'
      unfold kFormulaToKWAux
      dsimp only [FeedbackProto.execFrom]
      cases hxv : x v <;> cases hyv : y v <;> cases pos <;> simp_all
  | d + 1, .or ch, hu, hist, E, x, y, usedA, usedB, remA, remB,
      hsz, hRA, hRB, huA, huB, hrA, hrB, hx, hy, hbud => by
      have hpos : 0 < ch.length := by
        by_contra h0
        have hnil : ch = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        have hx' := hx .leaf (KFormula.isBudget_leaf _ _ _)
        rw [KFormula.evalErr_leaf] at hx'
        cases hx'
      unfold kFormulaToKWAux
      simp only [hpos, ↓reduceDIte]
      have hall_ch := child_true_resilient_or hx
      have hpick_mem : ∀ Ec : KNoise,
          (ch[alicePickIdx (a - usedA) ch x]'(alicePickIdx_lt (a - usedA) hpos x)).IsBudget
            Ec (a - usedA) 0 →
          (ch[alicePickIdx (a - usedA) ch x]'(alicePickIdx_lt (a - usedA) hpos x)).evalErr Ec x =
            true := by
        have hp_def : alicePickIdx (a - usedA) ch x =
            (Classical.choose hall_ch).val := by
          dsimp only [alicePickIdx]
          simp only [hall_ch, ↓reduceDIte]
        simpa [hp_def] using Classical.choose_spec hall_ch
      rw [FeedbackProto.execFrom]
      unfold kFormulaToKWAux at hbud
      simp only [hpos, ↓reduceDIte] at hbud
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.IsPathABBudget, hE] at hbud
          dsimp only
          simp only [hRA]
          let σ : Fin k := ⟨alicePickIdx (a - usedA) ch x,
            Nat.lt_of_lt_of_le (alicePickIdx_lt (a - usedA) hpos x)
              (le_trans (le_max_left _ _) hu)⟩
          have hclamp : clampIdx ch.length σ.val = alicePickIdx (a - usedA) ch x :=
            clampIdx_eq_self (alicePickIdx_lt (a - usedA) hpos x)
          have hj : clampIdx ch.length σ.val < ch.length := clampIdx_lt hpos
          have hlt : sizeOf (ch[clampIdx ch.length σ.val]'hj) < sizeOf (KFormula.or ch) :=
            Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem hj)) (by simp +arith)
          have hRA' := replayAliceUsed_append_or a k hist root 0 usedA x ch hpos σ hRA
          have hsame : (if σ.val = alicePickIdx (a - usedA) ch x then usedA else usedA + 1) =
              usedA := by simp [σ]
          rw [hsame] at hRA'
          have hRB' := replayBobUsed_append_or b k hist root 0 usedB y ch hpos σ hRB
          have hx_c : ∀ Ec, (ch[clampIdx ch.length σ.val]'hj).IsBudget Ec (a - usedA) 0 →
              (ch[clampIdx ch.length σ.val]'hj).evalErr Ec x = true := by
            intro Ec hEc
            simp only [hclamp] at hEc ⊢
            exact hpick_mem Ec hEc
          have hy_c : ∀ Ec, (ch[clampIdx ch.length σ.val]'hj).IsBudget Ec 0 (b - usedB) →
              (ch[clampIdx ch.length σ.val]'hj).evalErr Ec y = false :=
            fun Ec hEc => child_false_of_or hy _ hj Ec hEc
          exact kFormulaToKWAux_correct_aux hn root k a b hk hkpos d
            (ch[clampIdx ch.length σ.val]'hj) (maxFanIn_or_child_le hj hu)
            (hist ++ [σ]) E x y usedA usedB remA remB (by omega) hRA' hRB' huA huB hrA hrB
            hx_c hy_c (by simpa [σ] using hbud σ)
      | some σ' =>
          simp only [FeedbackProto.IsPathABBudget, hE] at hbud
          rcases hbud with ⟨hrem1, hb_eq, hb_ne⟩
          dsimp only
          let σ : Fin k := ⟨alicePickIdx (a - usedA) ch x,
            Nat.lt_of_lt_of_le (alicePickIdx_lt (a - usedA) hpos x)
              (le_trans (le_max_left _ _) hu)⟩
          let j' := clampIdx ch.length σ'.val
          have hj' : j' < ch.length := clampIdx_lt hpos
          have hlt : sizeOf (ch[j']'hj') < sizeOf (KFormula.or ch) :=
            Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem hj')) (by simp +arith)
          have hRA' := replayAliceUsed_append_or a k hist root 0 usedA x ch hpos σ' hRA
          have hRB' := replayBobUsed_append_or b k hist root 0 usedB y ch hpos σ' hRB
          have hy_c : ∀ Ec, (ch[j']'hj').IsBudget Ec 0 (b - usedB) →
              (ch[j']'hj').evalErr Ec y = false :=
            fun Ec hEc => child_false_of_or hy j' hj' Ec hEc
          by_cases hcor : σ' = σ
          · have hval : σ'.val = alicePickIdx (a - usedA) ch x := by
              rw [hcor]
            have hsame : (if σ'.val = alicePickIdx (a - usedA) ch x then usedA else usedA + 1) =
                usedA := by simp [hval]
            rw [hsame] at hRA'
            have hx_c : ∀ Ec, (ch[j']'hj').IsBudget Ec (a - usedA) 0 →
                (ch[j']'hj').evalErr Ec x = true := by
              intro Ec hEc
              have hj_eq : j' = alicePickIdx (a - usedA) ch x := by
                dsimp only [j']; rw [hval]; exact clampIdx_eq_self (alicePickIdx_lt _ hpos _)
              simp only [hj_eq] at hEc ⊢
              exact hpick_mem Ec hEc
            have hb_sub : (kFormulaToKWAux hn root k a b hk hkpos
                (hist ++ [σ']) (ch[j']'hj') (maxFanIn_or_child_le hj' hu)).IsPathABBudget
                E (remA - 1) remB (hist ++ [σ']) := by
              simpa [← hcor] using hb_eq
            exact kFormulaToKWAux_correct_aux hn root k a b hk hkpos d (ch[j']'hj')
              (maxFanIn_or_child_le hj' hu) (hist ++ [σ']) E x y usedA usedB (remA - 1) remB
              (by omega) hRA' hRB' huA huB (by omega) hrB hx_c hy_c hb_sub
          · have hval : σ'.val ≠ alicePickIdx (a - usedA) ch x := by
              intro hv; apply hcor; ext; exact hv
            have hdiff : (if σ'.val = alicePickIdx (a - usedA) ch x then usedA else usedA + 1) =
                usedA + 1 := by simp [hval]
            rw [hdiff] at hRA'
            have ha_pos : 1 ≤ a - usedA := by omega
            have hsub_eq : a - (usedA + 1) = (a - usedA) - 1 := by omega
            have hx_c : ∀ Ec, (ch[j']'hj').IsBudget Ec (a - (usedA + 1)) 0 →
                (ch[j']'hj').evalErr Ec x = true := by
              intro Ec hEc
              rw [hsub_eq] at hEc
              exact child_true_of_or_short ha_pos hx j' hj' Ec hEc
            exact kFormulaToKWAux_correct_aux hn root k a b hk hkpos d (ch[j']'hj')
              (maxFanIn_or_child_le hj' hu) (hist ++ [σ']) E x y (usedA + 1) usedB (remA - 1) remB
              (by omega) hRA' hRB' (by omega) huB (by omega) hrB hx_c hy_c hb_eq
  | d + 1, .and ch, hu, hist, E, x, y, usedA, usedB, remA, remB,
      hsz, hRA, hRB, huA, huB, hrA, hrB, hx, hy, hbud => by
      have hpos : 0 < ch.length := by
        by_contra h0
        have hnil : ch = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        have hy' := hy .leaf (KFormula.isBudget_leaf _ _ _)
        rw [KFormula.evalErr_leaf] at hy'
        cases hy'
      unfold kFormulaToKWAux
      simp only [hpos, ↓reduceDIte]
      have hall_ch := child_false_resilient_and hy
      have hpick_mem : ∀ Ec : KNoise,
          (ch[bobPickIdx (b - usedB) ch y]'(bobPickIdx_lt (b - usedB) hpos y)).IsBudget
            Ec 0 (b - usedB) →
          (ch[bobPickIdx (b - usedB) ch y]'(bobPickIdx_lt (b - usedB) hpos y)).evalErr Ec y =
            false := by
        have hp_def : bobPickIdx (b - usedB) ch y =
            (Classical.choose hall_ch).val := by
          dsimp only [bobPickIdx]
          simp only [hall_ch, ↓reduceDIte]
        simpa [hp_def] using Classical.choose_spec hall_ch
      rw [FeedbackProto.execFrom]
      unfold kFormulaToKWAux at hbud
      simp only [hpos, ↓reduceDIte] at hbud
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.IsPathABBudget, hE] at hbud
          dsimp only
          simp only [hRB]
          let σ : Fin k := ⟨bobPickIdx (b - usedB) ch y,
            Nat.lt_of_lt_of_le (bobPickIdx_lt (b - usedB) hpos y)
              (le_trans (le_max_left _ _) hu)⟩
          have hclamp : clampIdx ch.length σ.val = bobPickIdx (b - usedB) ch y :=
            clampIdx_eq_self (bobPickIdx_lt (b - usedB) hpos y)
          have hj : clampIdx ch.length σ.val < ch.length := clampIdx_lt hpos
          have hlt : sizeOf (ch[clampIdx ch.length σ.val]'hj) < sizeOf (KFormula.and ch) :=
            Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem hj)) (by simp +arith)
          have hRA' := replayAliceUsed_append_and a k hist root 0 usedA x ch hpos σ hRA
          have hRB' := replayBobUsed_append_and b k hist root 0 usedB y ch hpos σ hRB
          have hsame : (if σ.val = bobPickIdx (b - usedB) ch y then usedB else usedB + 1) =
              usedB := by simp [σ]
          rw [hsame] at hRB'
          have hx_c : ∀ Ec, (ch[clampIdx ch.length σ.val]'hj).IsBudget Ec (a - usedA) 0 →
              (ch[clampIdx ch.length σ.val]'hj).evalErr Ec x = true :=
            fun Ec hEc => child_true_of_and hx _ hj Ec hEc
          have hy_c : ∀ Ec, (ch[clampIdx ch.length σ.val]'hj).IsBudget Ec 0 (b - usedB) →
              (ch[clampIdx ch.length σ.val]'hj).evalErr Ec y = false := by
            intro Ec hEc
            simp only [hclamp] at hEc ⊢
            exact hpick_mem Ec hEc
          exact kFormulaToKWAux_correct_aux hn root k a b hk hkpos d
            (ch[clampIdx ch.length σ.val]'hj) (maxFanIn_and_child_le hj hu)
            (hist ++ [σ]) E x y usedA usedB remA remB (by omega) hRA' hRB' huA huB hrA hrB
            hx_c hy_c (by simpa [σ] using hbud σ)
      | some σ' =>
          simp only [FeedbackProto.IsPathABBudget, hE] at hbud
          rcases hbud with ⟨hrem1, hb_eq, hb_ne⟩
          dsimp only
          let σ : Fin k := ⟨bobPickIdx (b - usedB) ch y,
            Nat.lt_of_lt_of_le (bobPickIdx_lt (b - usedB) hpos y)
              (le_trans (le_max_left _ _) hu)⟩
          let j' := clampIdx ch.length σ'.val
          have hj' : j' < ch.length := clampIdx_lt hpos
          have hlt : sizeOf (ch[j']'hj') < sizeOf (KFormula.and ch) :=
            Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem hj')) (by simp +arith)
          have hRA' := replayAliceUsed_append_and a k hist root 0 usedA x ch hpos σ' hRA
          have hRB' := replayBobUsed_append_and b k hist root 0 usedB y ch hpos σ' hRB
          have hx_c : ∀ Ec, (ch[j']'hj').IsBudget Ec (a - usedA) 0 →
              (ch[j']'hj').evalErr Ec x = true :=
            fun Ec hEc => child_true_of_and hx j' hj' Ec hEc
          by_cases hcor : σ' = σ
          · have hval : σ'.val = bobPickIdx (b - usedB) ch y := by
              rw [hcor]
            have hsame : (if σ'.val = bobPickIdx (b - usedB) ch y then usedB else usedB + 1) =
                usedB := by simp [hval]
            rw [hsame] at hRB'
            have hy_c : ∀ Ec, (ch[j']'hj').IsBudget Ec 0 (b - usedB) →
                (ch[j']'hj').evalErr Ec y = false := by
              intro Ec hEc
              have hj_eq : j' = bobPickIdx (b - usedB) ch y := by
                dsimp only [j']; rw [hval]; exact clampIdx_eq_self (bobPickIdx_lt _ hpos _)
              simp only [hj_eq] at hEc ⊢
              exact hpick_mem Ec hEc
            have hb_sub : (kFormulaToKWAux hn root k a b hk hkpos
                (hist ++ [σ']) (ch[j']'hj') (maxFanIn_and_child_le hj' hu)).IsPathABBudget
                E remA (remB - 1) (hist ++ [σ']) := by
              simpa [← hcor] using hb_eq
            exact kFormulaToKWAux_correct_aux hn root k a b hk hkpos d (ch[j']'hj')
              (maxFanIn_and_child_le hj' hu) (hist ++ [σ']) E x y usedA usedB remA (remB - 1)
              (by omega) hRA' hRB' huA huB hrA (by omega) hx_c hy_c hb_sub
          · have hval : σ'.val ≠ bobPickIdx (b - usedB) ch y := by
              intro hv; apply hcor; ext; exact hv
            have hdiff : (if σ'.val = bobPickIdx (b - usedB) ch y then usedB else usedB + 1) =
                usedB + 1 := by simp [hval]
            rw [hdiff] at hRB'
            have hb_pos : 1 ≤ b - usedB := by omega
            have hsub_eq : b - (usedB + 1) = (b - usedB) - 1 := by omega
            have hy_c : ∀ Ec, (ch[j']'hj').IsBudget Ec 0 (b - (usedB + 1)) →
                (ch[j']'hj').evalErr Ec y = false := by
              intro Ec hEc
              rw [hsub_eq] at hEc
              exact child_false_of_and_short hb_pos hy j' hj' Ec hEc
            exact kFormulaToKWAux_correct_aux hn root k a b hk hkpos d (ch[j']'hj')
              (maxFanIn_and_child_le hj' hu) (hist ++ [σ']) E x y usedA (usedB + 1) remA (remB - 1)
              (by omega) hRA' hRB' huA (by omega) hrA (by omega) hx_c hy_c hb_eq

private theorem kFormulaToKWAux_correct {n : Nat} (hn : 0 < n) (root : KFormula n) (k a b : Nat)
    (hk : root.maxFanIn ≤ k) (hkpos : 0 < k)
    (u : KFormula n) (hu : u.maxFanIn ≤ k) (hist : List (Fin k))
    (E : NoisePattern (Fin k)) (x y : Assignment n)
    (usedA usedB remA remB : Nat)
    (hRA : replayAliceUsed a k root hist 0 x = some (u, usedA))
    (hRB : replayBobUsed b k root hist 0 y = some (u, usedB))
    (huA : usedA ≤ a) (huB : usedB ≤ b) (hrA : remA ≤ a - usedA) (hrB : remB ≤ b - usedB)
    (hx : ∀ Eu : KNoise, u.IsBudget Eu (a - usedA) 0 → u.evalErr Eu x = true)
    (hy : ∀ Eu : KNoise, u.IsBudget Eu 0 (b - usedB) → u.evalErr Eu y = false)
    (hbud : (kFormulaToKWAux hn root k a b hk hkpos hist u hu).IsPathABBudget E remA remB hist) :
    let res := ((kFormulaToKWAux hn root k a b hk hkpos hist u hu).execFrom E x y hist).1
    x res ≠ y res :=
  kFormulaToKWAux_correct_aux hn root k a b hk hkpos (sizeOf u) u hu hist E x y
    usedA usedB remA remB le_rfl hRA hRB huA huB hrA hrB hx hy hbud

private theorem begy_prop_6_5_sigma {n : Nat} (hn : 0 < n) (Φ : KFormula n)
    (f : Assignment n → Bool) (a b k : Nat) (hk : Φ.maxFanIn ≤ k) (hkpos : 0 < k)
    (hcomp : Φ.ComputesDespite f a b) :
    ∃ π : FeedbackProto (Assignment n) (Assignment n) (Fin k) (Fin n),
      π.depth ≤ Φ.depth ∧ π.SolvesRelDespite (kwFuncRel f) a b := by
  refine ⟨kFormulaToKWAux hn Φ k a b hk hkpos [] Φ hk,
    kFormulaToKWAux_depth hn Φ k a b hk hkpos [] Φ hk, ?_⟩
  intro x y E hbud hx hy
  have hx_root : ∀ Eu : KNoise, Φ.IsBudget Eu (a - 0) 0 → Φ.evalErr Eu x = true :=
    fun Eu hEu => by
      have h1 := hcomp x Eu (KFormula.isBudget_mono (by simp) (Nat.zero_le b) hEu)
      rw [hx] at h1; exact h1
  have hy_root : ∀ Eu : KNoise, Φ.IsBudget Eu 0 (b - 0) → Φ.evalErr Eu y = false :=
    fun Eu hEu => by
      have h1 := hcomp y Eu (KFormula.isBudget_mono (Nat.zero_le a) (by simp) hEu)
      rw [hy] at h1; exact h1
  exact kFormulaToKWAux_correct hn Φ k a b hk hkpos Φ hk [] E x y 0 0 a b rfl rfl
    (Nat.zero_le a) (Nat.zero_le b) (by simp) (by simp) hx_root hy_root hbud

/-- **`Proposition 6.5` (`BEGY '19` Resilient Karchmer–Wigderson Transform):**
Any `(a, b)`-short-circuit resilient `KFormula n` of depth `d` and max fan-in `k` (`k' = max 1 Φ.maxFanIn`)
compiles to a `FeedbackProto` over `Fin k'` of depth `≤ d` solving `kwFuncRel f` against
`(a, b)`-corruptions. -/
theorem begy_prop_6_5 {n : Nat} (hn : 0 < n) (Φ : KFormula n) (f : Assignment n → Bool)
    (a b : Nat) (hcomp : Φ.ComputesDespite f a b) :
    ∃ π : FeedbackProto (Assignment n) (Assignment n) (Fin (max 1 Φ.maxFanIn)) (Fin n),
      π.depth ≤ Φ.depth ∧ π.SolvesRelDespite (kwFuncRel f) a b :=
  begy_prop_6_5_sigma hn Φ f a b (max 1 Φ.maxFanIn) (le_max_right _ _)
    (Nat.lt_of_lt_of_le (by decide) (le_max_left 1 _)) hcomp

/-- **`Proposition 6.6` (`BEGY '19` Resilient KW Protocol for `PARITY_n`):**
Any `(a, b)`-short-circuit resilient `KFormula n` computing `vecParity` yields (via `Φ.negate`) a
`FeedbackProto` over `Fin (max 1 Φ.maxFanIn)` of depth `≤ Φ.depth` solving `kwParGame n` against
`(b, a)`-corruptions. -/
theorem begy_prop_6_6 {n : Nat} (hn : 0 < n) (Φ : KFormula n) (a b : Nat)
    (hcomp : Φ.ComputesDespite vecParity a b) :
    ∃ π : FeedbackProto (Assignment n) (Assignment n) (Fin (max 1 Φ.maxFanIn)) (Fin n),
      π.depth ≤ Φ.depth ∧ π.SolvesRelDespite (kwParGame n) b a := by
  have hneg_comp : Φ.negate.ComputesDespite (fun x => !(vecParity x)) b a := by
    intro x E hbud
    rw [KFormula.evalErr_negate, hcomp x E ((Φ.isBudget_negate_iff E a b).mp hbud)]
  rcases begy_prop_6_5_sigma hn Φ.negate (fun x => !(vecParity x)) b a (max 1 Φ.maxFanIn)
      (by rw [Φ.maxFanIn_negate]; exact le_max_right _ _)
      (Nat.lt_of_lt_of_le (by decide) (le_max_left 1 _)) hneg_comp with
    ⟨π, hdep, hsol⟩
  rw [Φ.depth_negate] at hdep
  refine ⟨π, hdep, ?_⟩
  intro x y E hbud hx hy
  exact hsol x y E hbud (by simp [hx]) (by simp [hy])

private theorem isPathABBudget_mono {X Y Sigma Out : Type} :
    ∀ (p : FeedbackProto X Y Sigma Out) (E : NoisePattern Sigma) (hist : List Sigma)
      {a₀ a₁ b₀ b₁ : Nat}, a₀ ≤ a₁ → b₀ ≤ b₁ →
      p.IsPathABBudget E a₀ b₀ hist → p.IsPathABBudget E a₁ b₁ hist
  | .leaf _, _, _, _, _, _, _, _, _, _ => trivial
  | .alice _ next, E, hist, a₀, a₁, b₀, b₁, ha, hb, h => by
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.IsPathABBudget, hE] at h ⊢
          exact fun σ => isPathABBudget_mono (next σ) E (hist ++ [σ]) ha hb (h σ)
      | some σ' =>
          simp only [FeedbackProto.IsPathABBudget, hE] at h ⊢
          exact ⟨by omega, isPathABBudget_mono (next σ') E (hist ++ [σ']) (by omega) hb h.2.1,
            fun σ hs => isPathABBudget_mono (next σ) E (hist ++ [σ]) ha hb (h.2.2 σ hs)⟩
  | .bob _ next, E, hist, a₀, a₁, b₀, b₁, ha, hb, h => by
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.IsPathABBudget, hE] at h ⊢
          exact fun σ => isPathABBudget_mono (next σ) E (hist ++ [σ]) ha hb (h σ)
      | some σ' =>
          simp only [FeedbackProto.IsPathABBudget, hE] at h ⊢
          exact ⟨by omega, isPathABBudget_mono (next σ') E (hist ++ [σ']) ha (by omega) h.2.1,
            fun σ hs => isPathABBudget_mono (next σ) E (hist ++ [σ]) ha hb (h.2.2 σ hs)⟩

/-- **`Theorem 6.7` (`BEGY '19` Constant-Fan-In Formula `1/5` Short-Circuit Converse):**
For `n ≥ 13`, no `KFormula n` with `(2 * max 1 Φ.maxFanIn) ^ (6 * Φ.depth + 24) < 2 ^ (5 * n)`
can compute `vecParity` despite `(⌈Φ.depth / 5⌉, ⌈Φ.depth / 5⌉)` short-circuit corruptions. -/
theorem begy_theorem_6_7 {n : Nat} (hn : 13 ≤ n) (Φ : KFormula n)
    (hbound : (2 * max 1 Φ.maxFanIn) ^ (6 * Φ.depth + 24) < 2 ^ (5 * n)) :
    ¬ Φ.ComputesDespite vecParity ((Φ.depth + 4) / 5) ((Φ.depth + 4) / 5) := by
  intro hcomp
  rcases begy_prop_6_6 (by omega) Φ ((Φ.depth + 4) / 5) ((Φ.depth + 4) / 5) hcomp with
    ⟨π, hdep, hsol⟩
  have hpi_le : (π.depth + 4) / 5 ≤ (Φ.depth + 4) / 5 := by omega
  have hsol_pi : π.SolvesRelDespite (kwParGame n) ((π.depth + 4) / 5) ((π.depth + 4) / 5) :=
    fun x y E hbud => hsol x y E (isPathABBudget_mono π E [] hpi_le hpi_le hbud)
  have hcard : Fintype.card (Fin (max 1 Φ.maxFanIn)) = max 1 Φ.maxFanIn := Fintype.card_fin _
  have hsigma : 1 ≤ Fintype.card (Fin (max 1 Φ.maxFanIn)) := by
    rw [hcard]; exact le_max_left _ _
  have hexp : 5 * (6 * ((π.depth + 4) / 5)) ≤ 6 * Φ.depth + 24 := by omega
  have hbase_pos : 1 ≤ 2 * max 1 Φ.maxFanIn := by omega
  have hpow5 : ((((2 * Fintype.card (Fin (max 1 Φ.maxFanIn))) ^
      (2 * ((π.depth + 4) / 5))) ^ 3) ^ 5) < (2 ^ n) ^ 5 := by
    calc ((((2 * Fintype.card (Fin (max 1 Φ.maxFanIn))) ^ (2 * ((π.depth + 4) / 5))) ^ 3) ^ 5)
        = (2 * max 1 Φ.maxFanIn) ^ (5 * (6 * ((π.depth + 4) / 5))) := by
            rw [hcard, ← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (2 * max 1 Φ.maxFanIn) ^ (6 * Φ.depth + 24) :=
            Nat.pow_le_pow_right hbase_pos hexp
      _ < 2 ^ (5 * n) := hbound
      _ = (2 ^ n) ^ 5 := by rw [← pow_mul, mul_comm n 5]
  have hcube : ((2 * Fintype.card (Fin (max 1 Φ.maxFanIn))) ^ (2 * ((π.depth + 4) / 5))) ^ 3 <
      2 ^ n := by
    by_contra hle
    have hge := Nat.pow_le_pow_left (Nat.not_lt.mp hle) 5
    omega
  exact begy_theorem_3_4_general hn hsigma π hcube hsol_pi

/-- **`Theorem 1.2` (`BEGY '19` Optimal `1/5` Short-Circuit Impossibility for De Morgan Formulas):**
Any `(⌈F.depth / 5⌉, ⌈F.depth / 5⌉)`-short-circuit resilient binary `DeMorganFormula n` computing
`vecParity` on `n ≥ 13` bits requires depth `12 * F.depth + 48 ≥ 5 * n`. -/
theorem begy_theorem_1_2 {n : Nat} (hn : 13 ≤ n) (F : DeMorganFormula n)
    (hres : (KFormula.ofDeMorgan F).ComputesDespite vecParity
      ((F.depth + 4) / 5) ((F.depth + 4) / 5)) :
    5 * n ≤ 12 * F.depth + 48 := by
  by_contra hlt
  have hfan : max 1 (KFormula.ofDeMorgan F).maxFanIn ≤ 2 := by
    have := KFormula.maxFanIn_ofDeMorgan F; omega
  have hbound : (2 * max 1 (KFormula.ofDeMorgan F).maxFanIn) ^
      (6 * (KFormula.ofDeMorgan F).depth + 24) < 2 ^ (5 * n) := by
    calc (2 * max 1 (KFormula.ofDeMorgan F).maxFanIn) ^
          (6 * (KFormula.ofDeMorgan F).depth + 24)
        ≤ (2 * 2) ^ (6 * F.depth + 24) := by
            rw [KFormula.depth_ofDeMorgan]
            exact Nat.pow_le_pow_left (by omega) _
      _ = (2 ^ 2) ^ (6 * F.depth + 24) := by norm_num
      _ = 2 ^ (12 * F.depth + 48) := by rw [← pow_mul]; congr 1; ring
      _ < 2 ^ (5 * n) := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [← KFormula.depth_ofDeMorgan F] at hres
  exact begy_theorem_6_7 hn (KFormula.ofDeMorgan F) hbound hres

private theorem leafSize_pos_of_nonDegenerate {n : Nat} :
    ∀ (Φ : KFormula n), Φ.NonDegenerate → 1 ≤ Φ.leafSize
  | .const _, _ => le_rfl
  | .atom _ _, _ => le_rfl
  | .and ch, hnd => by
      dsimp only [KFormula.NonDegenerate] at hnd
      cases ch with
      | nil => simp at hnd
      | cons c _ =>
          have hc := leafSize_pos_of_nonDegenerate c (nonDegenerateList_mem hnd.2 c List.mem_cons_self)
          dsimp only [KFormula.leafSize, KFormula.leafSizeList]
          omega
  | .or ch, hnd => by
      dsimp only [KFormula.NonDegenerate] at hnd
      cases ch with
      | nil => simp at hnd
      | cons c _ =>
          have hc := leafSize_pos_of_nonDegenerate c (nonDegenerateList_mem hnd.2 c List.mem_cons_self)
          dsimp only [KFormula.leafSize, KFormula.leafSizeList]
          omega

private theorem leafSize_ge_pow_of_computesDespite {n : Nat} (hn : 2 ≤ n) :
    ∀ (r : Nat) (Φ : KFormula n),
      Φ.NonDegenerate → Φ.ComputesDespite vecParity r r → 2 ^ r ≤ Φ.leafSize
  | 0, Φ, hnd, _ => by
      simpa only [pow_zero] using leafSize_pos_of_nonDegenerate Φ hnd
  | r + 1, .const c, _, hcomp => by
      have h0 := hcomp (fun _ => false) .leaf (KFormula.isBudget_leaf _ _ _)
      have h1 := hcomp (fun k => decide (k = ⟨0, by omega⟩)) .leaf (KFormula.isBudget_leaf _ _ _)
      rw [KFormula.evalErr_leaf] at h0 h1
      have hp0 : vecParity (fun _ : Fin n => false) = false := vecParity_zero n
      have hp1 : vecParity (fun k : Fin n => decide (k = ⟨0, by omega⟩)) = true := by
        dsimp only [vecParity]
        have hm := List.mem_finRange (⟨0, by omega⟩ : Fin n)
        have hd := List.nodup_finRange n
        suffices h : ∀ (l : List (Fin n)) (b : Bool), l.Nodup →
            l.foldl (fun acc k => xor acc (decide (k = ⟨0, by omega⟩))) b =
              xor b (decide ((⟨0, by omega⟩ : Fin n) ∈ l)) by
          simpa [hm] using h (List.finRange n) false hd
        intro l; induction l with
        | nil => intro b _; simp
        | cons a t ih =>
            intro b hnd; rw [List.nodup_cons] at hnd
            rw [List.foldl_cons, ih _ hnd.2]
            by_cases ha : a = ⟨0, by omega⟩
            · subst ha; simp [hnd.1]
            · simp [ha, Ne.symm ha]
      dsimp only [KFormula.eval] at h0 h1
      rw [hp0] at h0; rw [hp1] at h1; rw [h0] at h1; cases h1
  | r + 1, .atom v pos, _, hcomp => by
      let w : Fin n := ⟨if v.val = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hw : w ≠ v := by
        intro heq; have := congrArg Fin.val heq; dsimp [w] at this; split_ifs at this <;> omega
      let x0 : Assignment n := fun _ => false
      let x1 : Assignment n := fun k => decide (k = w)
      have h0 := hcomp x0 .leaf (KFormula.isBudget_leaf _ _ _)
      have h1 := hcomp x1 .leaf (KFormula.isBudget_leaf _ _ _)
      rw [KFormula.evalErr_leaf] at h0 h1
      have hv_eq : (KFormula.atom v pos).eval x0 = (KFormula.atom v pos).eval x1 := by
        dsimp only [KFormula.eval, x0, x1]
        have hne : v ≠ w := hw.symm
        simp [hne]
      rw [h0, h1] at hv_eq
      have hp0 : vecParity x0 = false := vecParity_zero n
      have hp1 : vecParity x1 = true := by
        dsimp only [vecParity, x1]
        have hm := List.mem_finRange w
        have hd := List.nodup_finRange n
        suffices h : ∀ (l : List (Fin n)) (b : Bool), l.Nodup →
            l.foldl (fun acc k => xor acc (decide (k = w))) b = xor b (decide (w ∈ l)) by
          simpa [hm] using h (List.finRange n) false hd
        intro l; induction l with
        | nil => intro b _; simp
        | cons a t ih =>
            intro b hnd; rw [List.nodup_cons] at hnd
            rw [List.foldl_cons, ih _ hnd.2]
            by_cases ha : a = w
            · subst ha; simp [hnd.1]
            · simp [ha, Ne.symm ha]
      rw [hp0, hp1] at hv_eq; cases hv_eq
  | r + 1, .and ch, hnd, hcomp => by
      dsimp only [KFormula.NonDegenerate] at hnd
      rcases hnd with ⟨hlen, hchl⟩
      cases ch with
      | nil => simp at hlen
      | cons c0 ch1 =>
          cases ch1 with
          | nil => simp at hlen
          | cons c1 rest =>
              let l : List (KFormula n) := c0 :: c1 :: rest
              have hsub : ∀ (i : Nat) (hi : i < l.length),
                  l[i].ComputesDespite vecParity r r := by
                intro i hi x Ec hEc
                let E : KNoise := .gate (some i) (mkNoiseList l.length 0 fun j =>
                  if j = i then Ec else .leaf)
                have hs : E.shortAt l.length = some i := by
                  simp [E, KNoise.shortAt, hi]
                have hbud : (KFormula.and l).IsBudget E (r + 1) (r + 1) := by
                  dsimp only [KFormula.IsBudget]
                  rw [hs]
                  refine ⟨by omega, isBudgetList_of_forall _ E 0 (r + 1) r fun j hj => ?_⟩
                  dsimp only [E, KNoise.childAt]
                  rw [Nat.zero_add, getD_mkNoiseList _ 0 j _ hj, Nat.zero_add]
                  by_cases hji : j = i
                  · subst hji; simp only [↓reduceIte]; exact KFormula.isBudget_mono (by omega) le_rfl hEc
                  · simp only [hji, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
                have heq := hcomp x E hbud
                change (KFormula.and l).evalErr E x = vecParity x at heq
                dsimp only [KFormula.evalErr] at heq
                rw [hs] at heq
                dsimp only at heq
                rw [evalErrNth_eq_getElem i l (E.childAt i) true x hi] at heq
                dsimp only [E, KNoise.childAt] at heq
                rw [getD_mkNoiseList _ 0 i _ hi, Nat.zero_add] at heq
                simpa using heq
              have h0 := leafSize_ge_pow_of_computesDespite hn r c0
                (nonDegenerateList_mem hchl c0 List.mem_cons_self) (hsub 0 (by simp [l]))
              have h1 := leafSize_ge_pow_of_computesDespite hn r c1
                (nonDegenerateList_mem hchl c1 (by simp)) (hsub 1 (by simp [l]))
              dsimp only [KFormula.leafSize, KFormula.leafSizeList]
              rw [Nat.pow_succ]; omega
  | r + 1, .or ch, hnd, hcomp => by
      dsimp only [KFormula.NonDegenerate] at hnd
      rcases hnd with ⟨hlen, hchl⟩
      cases ch with
      | nil => simp at hlen
      | cons c0 ch1 =>
          cases ch1 with
          | nil => simp at hlen
          | cons c1 rest =>
              let l : List (KFormula n) := c0 :: c1 :: rest
              have hsub : ∀ (i : Nat) (hi : i < l.length),
                  l[i].ComputesDespite vecParity r r := by
                intro i hi x Ec hEc
                let E : KNoise := .gate (some i) (mkNoiseList l.length 0 fun j =>
                  if j = i then Ec else .leaf)
                have hs : E.shortAt l.length = some i := by
                  simp [E, KNoise.shortAt, hi]
                have hbud : (KFormula.or l).IsBudget E (r + 1) (r + 1) := by
                  dsimp only [KFormula.IsBudget]
                  rw [hs]
                  refine ⟨by omega, isBudgetList_of_forall _ E 0 r (r + 1) fun j hj => ?_⟩
                  dsimp only [E, KNoise.childAt]
                  rw [Nat.zero_add, getD_mkNoiseList _ 0 j _ hj, Nat.zero_add]
                  by_cases hji : j = i
                  · subst hji; simp only [↓reduceIte]; exact KFormula.isBudget_mono le_rfl (by omega) hEc
                  · simp only [hji, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
                have heq := hcomp x E hbud
                change (KFormula.or l).evalErr E x = vecParity x at heq
                dsimp only [KFormula.evalErr] at heq
                rw [hs] at heq
                dsimp only at heq
                rw [evalErrNth_eq_getElem i l (E.childAt i) false x hi] at heq
                dsimp only [E, KNoise.childAt] at heq
                rw [getD_mkNoiseList _ 0 i _ hi, Nat.zero_add] at heq
                simpa using heq
              have h0 := leafSize_ge_pow_of_computesDespite hn r c0
                (nonDegenerateList_mem hchl c0 List.mem_cons_self) (hsub 0 (by simp [l]))
              have h1 := leafSize_ge_pow_of_computesDespite hn r c1
                (nonDegenerateList_mem hchl c1 (by simp)) (hsub 1 (by simp [l]))
              dsimp only [KFormula.leafSize, KFormula.leafSizeList]
              rw [Nat.pow_succ]; omega

/-- **`Corollary 6.8` (`BEGY '19` Exponential Formula-Size Lower Bound for `PARITY_n`):**
Any non-degenerate `(Φ.depth / 5, Φ.depth / 5)`-resilient `KFormula n` for `vecParity` (`n ≥ 2`)
satisfies `Φ.leafSize ≥ 2 ^ (Φ.depth / 5)`. -/
theorem begy_corollary_6_8 {n : Nat} (hn : 2 ≤ n) (Φ : KFormula n)
    (hnd : Φ.NonDegenerate)
    (hcomp : Φ.ComputesDespite vecParity (Φ.depth / 5) (Φ.depth / 5)) :
    2 ^ (Φ.depth / 5) ≤ Φ.leafSize :=
  leafSize_ge_pow_of_computesDespite hn (Φ.depth / 5) Φ hnd hcomp

/-! ## Section 3: Reverse KLR Transform (`Prop 6.9`, `Lem 6.10`) & `CommProtocol → BinAltProto` -/

end PNP.BEGY19ConstAlphabetFormulaCore
