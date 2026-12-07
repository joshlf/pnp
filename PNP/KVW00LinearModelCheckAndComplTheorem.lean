/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KVW00CTLToWeakATACore
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Linear-Time Product Model Checking, Boolean Closure, and Sharpness Witnesses (KVW 2000)

This module completes the main algorithmic and closure theorems of Orna Kupferman, Moshe Y. Vardi,
and Pierre Wolper, *An automata-theoretic approach to branching-time model checking* (J. ACM
47(2):312–360, March 2000, `doi:10.1145/333979.333987`, Sections 3.2, 4.1–4.2):

1. **1-Letter Product WATA Reduction (`productWATA`, `productWATA_accepts_iff`):**
   Given a finite serial Kripke structure `K` and weak alternating tree automaton `A`, builds the
   explicit 1-letter weak alternating tree automaton `productWATA K A s₀ : WATA Unit` of exact
   state count `A.numStates * K.numStates` and proves that `K, s₀ ⊨ A` if and only if
   `productWATA K A s₀` accepts the unique 1-letter infinite unary tree `KripkeStruct.unitKripke`.
2. **Exact Linear Product-Stratum Accounting (`card_productVertex`, `totalStratumProductCard_eq`):**
   Proves that the product game graph `Fin A.numStates × Fin K.numStates` has cardinality
   `A.numStates * K.numStates` and that the sum of per-stratum fixpoint bounds across all strata
   `0 .. A.maxRank` is literally `A.numStates * K.numStates` (not `|A|² * |K|` or `2^|A|`).
3. **Executable Bottom-Up Product Model Checker (`decideWATAProduct`, `decideCTLviaWATA`):**
   Memoized table-backed bottom-up stratum fixpoint evaluator with exact soundness and
   completeness (`wata_product_model_check_iff : decideWATAProduct K A s = true ↔ A.Accepts K s`,
   `decideCTLviaWATA_iff : decideCTLviaWATA K s φ = true ↔ evalCTL K s φ`), plus exact product
   size bound `(productWATA K (ctlToWATA φ) s).numStates ≤ φ.formulaSize * K.numStates`.
4. **Linear-Size Complementation and Boolean Closure (`wata_complement`, `wata_union`,
   `wata_intersection`, `wata_boolean_closure_linear`):**
   Exact complementation in `|A|` states, union in `|A| + |B| + 1` states, and intersection in
   `|A| + |B| + 1` states, contrasting with the exponential complementation blowup of
   nondeterministic tree automata.
5. **Sharpness Counterexamples & Kernel-Checked `rfl` Witnesses:**
   - Reversed stratum polarity breaks `EF` and `EG` on 1-state cyclic Kripke structures
     (`ef_polarity_swap_unsound`, `eg_polarity_swap_unsound`).
   - Naive Büchi dualization fails on a 2-state non-weak alternating automaton
     (`nonweak_buchi_naive_dual_fails`), isolating the exact necessity of weak stratification.
   - Branching vs. linear and `AG EF p` vs. `AF AG p` concrete Kripke witnesses verified by `rfl`
     through `decideCTLviaWATA` and `wata_complement` (`kripkeAGEF_witness`, `kripkeAFAG_witness`,
     `kripkeBranch_witness`).

## Prior Art Credit

The reduction of branching-time model checking to 1-letter weak alternating automaton emptiness
in linear time `O(|K| * |A|)` and linear-size Boolean closure of weak alternating tree automata
are due to Bernholtz–Vardi–Wolper (1994) and Kupferman–Vardi–Wolper (J. ACM 47(2), 2000,
Theorems 3.2, 3.3, 4.1, and 4.2).
-/

namespace PNP.KVW00LinearModelCheckAndComplTheorem

open PNP.KVW00AltTreeAutomataCore PNP.KVW00CTLToWeakATACore

/-! ## Section 1: 1-Letter Product `WATA` Reduction (`K × A`) -/

/-- Encodes a product pair `(q, s) : Fin n × Fin m` into `Fin (n * m)` via `q * m + s`. -/
def encodeProd {n m : Nat} (q : Fin n) (s : Fin m) : Fin (n * m) :=
  ⟨q.val * m + s.val, by
    have h1 : q.val + 1 ≤ n := q.isLt
    have h2 : (q.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega⟩

/-- Decodes an index `v : Fin (n * m)` back to `Fin n × Fin m` when `0 < m`. -/
def decodeProd {n m : Nat} (hm : 0 < m) (v : Fin (n * m)) : Fin n × Fin m :=
  (⟨v.val / m, (Nat.div_lt_iff_lt_mul hm).mpr v.isLt⟩,
   ⟨v.val % m, Nat.mod_lt v.val hm⟩)

/-- `decodeProd` is a left inverse to `encodeProd`. -/
theorem decodeProd_encodeProd {n m : Nat} (hm : 0 < m) (q : Fin n) (s : Fin m) :
    decodeProd hm (encodeProd q s) = (q, s) := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · show (q.val * m + s.val) / m = q.val
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s.isLt, Nat.add_zero]
  · show (q.val * m + s.val) % m = s.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]

/-- `encodeProd` is a left inverse to `decodeProd`. -/
theorem encodeProd_decodeProd {n m : Nat} (hm : 0 < m) (v : Fin (n * m)) :
    encodeProd (decodeProd hm v).1 (decodeProd hm v).2 = v := by
  apply Fin.ext
  show v.val / m * m + v.val % m = v.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod v.val m

/-- `encodeProd` is injective on `Fin n × Fin m`. -/
theorem encodeProd_injective {n m : Nat} (q₁ q₂ : Fin n) (s₁ s₂ : Fin m)
    (h : encodeProd q₁ s₁ = encodeProd q₂ s₂) : q₁ = q₂ ∧ s₁ = s₂ := by
  have hm : 0 < m := Nat.zero_lt_of_lt s₁.isLt
  have hdec := congrArg (decodeProd hm) h
  rw [decodeProd_encodeProd, decodeProd_encodeProd] at hdec
  exact Prod.mk.inj hdec

/-- The 1-letter product weak alternating tree automaton `K × A` starting at `(A.init, s₀)`
(KVW00 Section 3.2): states are `Fin (A.numStates * K.numStates)`, ranks and stratum polarities
are inherited directly from `A`, and modal transitions expand `box` to finite conjunction and
`diamond` to finite disjunction over `K.succ s`. -/
def productWATA {AP : Type} (K : KripkeStruct AP) (A : WATA AP)
    (s₀ : Fin K.numStates) : WATA Unit :=
  let hm : 0 < K.numStates := Nat.zero_lt_of_lt s₀.isLt
  { numStates := A.numStates * K.numStates
    init := encodeProd A.init s₀
    accepting := fun v => A.accepting (decodeProd hm v).1
    delta := fun v _ =>
      let p := decodeProd hm v
      (A.delta p.1 (K.label p.2)).bind fun m =>
        match m with
        | .here q' => .var (.here (encodeProd q' p.2))
        | .box q' => PosBool.conjList ((K.succ p.2).map fun s' => .var (.box (encodeProd q' s')))
        | .diamond q' =>
            PosBool.disjList ((K.succ p.2).map fun s' => .var (.diamond (encodeProd q' s')))
    rank := fun v => A.rank (decodeProd hm v).1
    stratumAcc := A.stratumAcc
    accepting_eq := fun v => A.accepting_eq (decodeProd hm v).1
    weak := fun v _ => by
      dsimp only
      rw [PosBool.allVars_bind]
      refine PosBool.allVars_mono (fun m hwm => ?_) (A.weak (decodeProd hm v).1
        (K.label (decodeProd hm v).2))
      cases m with
      | here q' =>
        simp only [PosBool.AllVars, decodeProd_encodeProd]
        exact hwm
      | box q' =>
        rw [PosBool.allVars_conjList]
        intro f hf
        obtain ⟨s', _, rfl⟩ := List.mem_map.mp hf
        simp only [PosBool.AllVars, decodeProd_encodeProd]
        exact hwm
      | diamond q' =>
        rw [PosBool.allVars_disjList]
        intro f hf
        obtain ⟨s', _, rfl⟩ := List.mem_map.mp hf
        simp only [PosBool.AllVars, decodeProd_encodeProd]
        exact hwm }

/-- Exact state count of the 1-letter product automaton: `|K × A| = |A| * |K|`. -/
@[simp] theorem productWATA_numStates {AP : Type} (K : KripkeStruct AP) (A : WATA AP)
    (s₀ : Fin K.numStates) :
    (productWATA K A s₀).numStates = A.numStates * K.numStates := rfl

/-- Exact stratum cardinality of `productWATA K A s₀`: each stratum `r` contains exactly
`stratumCard A r * K.numStates` product states. -/
theorem stratumCard_productWATA {AP : Type} (K : KripkeStruct AP) (A : WATA AP)
    (s₀ : Fin K.numStates) (r : Nat) :
    stratumCard (productWATA K A s₀) r = stratumCard A r * K.numStates := by
  have hm : 0 < K.numStates := Nat.zero_lt_of_lt s₀.isLt
  rw [← card_stratumFinset A K r]
  have hnd : ((List.finRange (productWATA K A s₀).numStates).filter
      fun v => (productWATA K A s₀).rank v == r).Nodup :=
    (List.nodup_finRange _).filter _
  rw [stratumCard, ← List.toFinset_card_of_nodup hnd]
  apply Finset.card_bij (fun (v : Fin (productWATA K A s₀).numStates) _ => decodeProd hm v)
  · intro v hv
    have hmem := List.mem_toFinset.mp hv
    rw [List.mem_filter] at hmem
    have hreq : A.rank (decodeProd hm v).1 = r := beq_iff_eq.mp hmem.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreq⟩
  · intro v₁ _ v₂ _ heq
    have h1 := congrArg (fun p : Fin A.numStates × Fin K.numStates => encodeProd p.1 p.2) heq
    exact (encodeProd_decodeProd hm v₁).symm.trans (h1.trans (encodeProd_decodeProd hm v₂))
  · intro p hp
    have hreq : A.rank p.1 = r := (Finset.mem_filter.mp hp).2
    refine ⟨(encodeProd p.1 p.2 : Fin (productWATA K A s₀).numStates), ?_,
      decodeProd_encodeProd hm p.1 p.2⟩
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, beq_iff_eq.mpr (by
      show A.rank (decodeProd hm (encodeProd p.1 p.2)).1 = r
      rw [decodeProd_encodeProd]
      exact hreq)⟩)

/-- One-step evaluation of `productWATA` on `unitKripke` matches `evalStep` of `A` on `K`. -/
private theorem evalStep_productWATA {AP : Type} (K : KripkeStruct AP) (A : WATA AP)
    (s₀ : Fin K.numStates) (q : Fin A.numStates) (s : Fin K.numStates)
    (vP : Fin (productWATA K A s₀).numStates × Fin KripkeStruct.unitKripke.numStates → Bool)
    (vA : Fin A.numStates × Fin K.numStates → Bool)
    (hagree : ∀ q' s', vP (encodeProd q' s', ⟨0, Nat.zero_lt_one⟩) = vA (q', s')) :
    evalStep KripkeStruct.unitKripke ⟨0, Nat.zero_lt_one⟩ vP
      ((productWATA K A s₀).delta (encodeProd q s) (KripkeStruct.unitKripke.label ⟨0, Nat.zero_lt_one⟩)) =
    evalStep K s vA (A.delta q (K.label s)) := by
  have hm : 0 < K.numStates := Nat.zero_lt_of_lt s₀.isLt
  show evalStep KripkeStruct.unitKripke ⟨0, Nat.zero_lt_one⟩ vP
      ((A.delta (decodeProd hm (encodeProd q s)).1
        (K.label (decodeProd hm (encodeProd q s)).2)).bind _) = _
  rw [decodeProd_encodeProd]
  unfold evalStep
  refine (PosBool.eval_bind _ (A.delta q (K.label s)) _).trans ?_
  apply PosBool.eval_congr
  intro m _
  cases m with
  | here q' => exact hagree q' s
  | box q' =>
    refine (PosBool.eval_conjList _ _).trans ((List.all_map ..).trans ?_)
    congr 1; funext s'
    simp only [KripkeStruct.unitKripke, List.all_cons, List.all_nil, Bool.and_true]
    exact hagree q' s'
  | diamond q' =>
    refine (PosBool.eval_disjList _ _).trans ((List.any_map ..).trans ?_)
    congr 1; funext s'
    simp only [KripkeStruct.unitKripke, List.any_cons, List.any_nil, Bool.or_false]
    exact hagree q' s'

/-- Stratum-by-stratum `solveUpTo` of `productWATA K A s₀` on `unitKripke` agrees identically
with `solveUpTo` of `A` on `K`. -/
theorem solveUpTo_productWATA {AP : Type} (K : KripkeStruct AP) (A : WATA AP)
    (s₀ : Fin K.numStates) :
    ∀ r q s,
      solveUpTo (productWATA K A s₀) KripkeStruct.unitKripke r
        (encodeProd q s, ⟨0, Nat.zero_lt_one⟩) =
      solveUpTo A K r (q, s) := by
  have hm : 0 < K.numStates := Nat.zero_lt_of_lt s₀.isLt
  have hiter : ∀ r
      (prevP : Fin (productWATA K A s₀).numStates × Fin KripkeStruct.unitKripke.numStates → Bool)
      (prevA : Fin A.numStates × Fin K.numStates → Bool),
      (∀ q s, prevP (encodeProd q s, ⟨0, Nat.zero_lt_one⟩) = prevA (q, s)) →
      ∀ initVal k q s,
        stratumIter (productWATA K A s₀) KripkeStruct.unitKripke r prevP initVal k
          (encodeProd q s, ⟨0, Nat.zero_lt_one⟩) =
        stratumIter A K r prevA initVal k (q, s) := by
    intro r prevP prevA hprev initVal k
    induction k with
    | zero =>
      intro q s
      have hrank : (productWATA K A s₀).rank (encodeProd q s) = A.rank q := by
        show A.rank (decodeProd hm (encodeProd q s)).1 = A.rank q
        rw [decodeProd_encodeProd]
      simp only [stratumIter, hrank]
      split_ifs
      · exact hprev q s
      · rfl
      · rfl
    | succ k ih =>
      intro q s
      have hrank : (productWATA K A s₀).rank (encodeProd q s) = A.rank q := by
        show A.rank (decodeProd hm (encodeProd q s)).1 = A.rank q
        rw [decodeProd_encodeProd]
      simp only [stratumIter, stratumStep, hrank]
      split_ifs
      · exact hprev q s
      · exact evalStep_productWATA K A s₀ q s _ _ ih
      · rfl
  intro r
  induction r with
  | zero =>
    intro q s
    change stratumIter (productWATA K A s₀) KripkeStruct.unitKripke 0 _
        (A.stratumAcc 0) (stratumCard (productWATA K A s₀) 0 * 1) _ =
      stratumIter A K 0 _ (A.stratumAcc 0) (stratumCard A 0 * K.numStates) _
    rw [stratumCard_productWATA, Nat.mul_one]
    exact hiter 0 _ _ (fun _ _ => rfl) _ _ q s
  | succ r ih =>
    intro q s
    change stratumIter (productWATA K A s₀) KripkeStruct.unitKripke (r + 1)
        (solveUpTo (productWATA K A s₀) KripkeStruct.unitKripke r)
        (A.stratumAcc (r + 1)) (stratumCard (productWATA K A s₀) (r + 1) * 1) _ =
      stratumIter A K (r + 1) (solveUpTo A K r)
        (A.stratumAcc (r + 1)) (stratumCard A (r + 1) * K.numStates) _
    rw [stratumCard_productWATA, Nat.mul_one]
    exact hiter (r + 1) _ _ ih _ _ q s

/-- **1-Letter Emptiness Reduction for Weak Alternating Tree Automata (KVW00 Theorem 3.3):**
A `WATA` `A` accepts `(K, s₀)` if and only if the 1-letter product automaton `productWATA K A s₀`
of size `|A| * |K|` accepts the canonical 1-state loop structure `KripkeStruct.unitKripke`. -/
theorem productWATA_accepts_iff {AP : Type} (K : KripkeStruct AP) (A : WATA AP)
    (s₀ : Fin K.numStates) :
    (productWATA K A s₀).Accepts KripkeStruct.unitKripke ⟨0, Nat.zero_lt_one⟩ ↔
      A.Accepts K s₀ := by
  have hm : 0 < K.numStates := Nat.zero_lt_of_lt s₀.isLt
  have hrank : (productWATA K A s₀).rank (productWATA K A s₀).init = A.rank A.init := by
    show A.rank (decodeProd hm (encodeProd A.init s₀)).1 = A.rank A.init
    rw [decodeProd_encodeProd]
  have h1 := solveUpTo_iff_wataAcceptsFrom (productWATA K A s₀) KripkeStruct.unitKripke
    (A.rank A.init) ((productWATA K A s₀).init, ⟨0, Nat.zero_lt_one⟩) (Nat.le_of_eq hrank)
  have h2 := solveUpTo_iff_wataAcceptsFrom A K (A.rank A.init) (A.init, s₀) (Nat.le_refl _)
  dsimp only at h1 h2
  rw [WATA.Accepts, WATA.Accepts, ← h1, ← h2]
  show solveUpTo (productWATA K A s₀) KripkeStruct.unitKripke (A.rank A.init)
      (encodeProd A.init s₀, ⟨0, Nat.zero_lt_one⟩) = true ↔ _
  rw [solveUpTo_productWATA]

/-! ## Section 2: Product Game Graph Size & Exact Stratum-Sum Bound -/

/-- Vertices of the product game graph `A × K`. -/
abbrev ProductVertex {AP : Type} (K : KripkeStruct AP) (A : WATA AP) : Type :=
  Fin A.numStates × Fin K.numStates

/-- The product game graph has exact cardinality `|A| * |K|`. -/
theorem card_productVertex {AP : Type} (K : KripkeStruct AP) (A : WATA AP) :
    Fintype.card (ProductVertex K A) = A.numStates * K.numStates := by
  simp [ProductVertex]

/-- Total fixpoint round budget summed across all strata `0 .. A.maxRank`. -/
def totalStratumProductCard {AP : Type} (A : WATA AP) (K : KripkeStruct AP) : Nat :=
  ((List.range (A.maxRank + 1)).map fun r => stratumCard A r * K.numStates).sum

private theorem sum_filter_eq_length {α : Type} (l : List α) (f : α → Nat) :
    ∀ M, (∀ x ∈ l, f x < M) →
      ((List.range M).map fun r => (l.filter fun x => f x == r).length).sum = l.length := by
  intro M
  induction l with
  | nil =>
    intro _
    simp
  | cons a l ih =>
    intro hM
    have ha : f a < M := hM a List.mem_cons_self
    have hl : ∀ x ∈ l, f x < M := fun x hx => hM x (List.mem_cons_of_mem a hx)
    have hsplit : ∀ r, ((a :: l).filter fun x => f x == r).length =
        (if f a == r then 1 else 0) + (l.filter fun x => f x == r).length := by
      intro r
      simp only [List.filter_cons]
      cases hfa : (f a == r) <;> simp [Nat.add_comm]
    have hmap : ((List.range M).map fun r => ((a :: l).filter fun x => f x == r).length).sum =
        ((List.range M).map fun r => if f a == r then 1 else 0).sum +
        ((List.range M).map fun r => (l.filter fun x => f x == r).length).sum := by
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro r _
      exact hsplit r
    have hind : ∀ N k, ((List.range N).map fun r => if k == r then 1 else 0).sum =
        if k < N then 1 else 0 := by
      intro N k
      induction N with
      | zero => simp
      | succ N ihN =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, ihN]
        by_cases hk : k < N
        · have hne : (k == N) = false := beq_false_of_ne (by omega)
          have hk1 : k < N + 1 := by omega
          simp [hk, hk1, hne]
        · by_cases hkeq : k = N
          · subst hkeq
            simp
          · have hne : (k == N) = false := beq_false_of_ne hkeq
            have hnot1 : ¬ k < N + 1 := by omega
            simp [hk, hnot1, hne]
    rw [hmap, hind M (f a), ih hl]
    simp [ha, Nat.add_comm]

/-- **Exact Linear Total Stratum Work (`totalStratumProductCard_eq`):**
Summing the per-stratum product cardinalities `stratumCard A r * K.numStates` over all strata
`0 .. A.maxRank` yields literally `A.numStates * K.numStates`. -/
theorem totalStratumProductCard_eq {AP : Type} (A : WATA AP) (K : KripkeStruct AP) :
    totalStratumProductCard A K = A.numStates * K.numStates := by
  unfold totalStratumProductCard
  have hmul : ∀ (xs : List Nat) (c : Nat), (xs.map (· * c)).sum = xs.sum * c := by
    intro xs c
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.add_mul]
  have hrew : ((List.range (A.maxRank + 1)).map fun r => stratumCard A r * K.numStates) =
      ((List.range (A.maxRank + 1)).map fun r => stratumCard A r).map (· * K.numStates) := by
    rw [List.map_map]
    rfl
  rw [hrew, hmul]
  congr 1
  have hsum := sum_filter_eq_length (List.finRange A.numStates) A.rank (A.maxRank + 1)
    (fun q _ => Nat.lt_succ_of_le (A.rank_le_maxRank q))
  simpa [stratumCard, List.length_finRange] using hsum

/-! ## Section 3: Executable Table-Backed Bottom-Up Product Model Checker -/

/-- Reads entry `(q, s)` from a 2D Boolean table indexed by `(q.val, s.val)`. -/
def rowGet {n m : Nat} (tbl : List (List Bool)) (q : Fin n) (s : Fin m) : Bool :=
  (tbl.getD q.val []).getD s.val false

/-- Tabulates a function `f : Fin n × Fin m → Bool` into a concrete `List (List Bool)` matrix
so repeated lookups during bottom-up fixpoint evaluation are `O(1)` table reads rather than
re-evaluating earlier strata. -/
def tabulate2 (n m : Nat) (f : Fin n × Fin m → Bool) : List (List Bool) :=
  (List.finRange n).map fun q => (List.finRange m).map fun s => f (q, s)

private theorem getD_map_finRange {α : Type} (d : α) (n : Nat) (f : Fin n → α) (i : Fin n) :
    ((List.finRange n).map f).getD i.val d = f i := by
  have hlen : i.val < ((List.finRange n).map f).length := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp

/-- Reading back from `tabulate2` recovers `f` identically. -/
theorem rowGet_tabulate2 {n m : Nat} (f : Fin n × Fin m → Bool) (q : Fin n) (s : Fin m) :
    rowGet (tabulate2 n m f) q s = f (q, s) := by
  unfold rowGet tabulate2
  rw [getD_map_finRange [] n _ q, getD_map_finRange false m _ s]

/-- Table-backed stratum fixpoint iteration matching `stratumIter`. -/
def stratumIterTable {AP : Type} (A : WATA AP) (K : KripkeStruct AP) (r : Nat)
    (prevTbl : List (List Bool)) (initVal : Bool) : Nat → List (List Bool)
  | 0 =>
      tabulate2 A.numStates K.numStates fun p =>
        if A.rank p.1 < r then rowGet prevTbl p.1 p.2
        else if A.rank p.1 = r then initVal
        else false
  | k + 1 =>
      let curTbl := stratumIterTable A K r prevTbl initVal k
      tabulate2 A.numStates K.numStates fun p =>
        if A.rank p.1 < r then rowGet prevTbl p.1 p.2
        else if A.rank p.1 = r then
          evalStep K p.2 (fun u => rowGet curTbl u.1 u.2) (A.delta p.1 (K.label p.2))
        else false

/-- `stratumIterTable` agrees entry-by-entry with `stratumIter`. -/
theorem rowGet_stratumIterTable {AP : Type} (A : WATA AP) (K : KripkeStruct AP) (r : Nat)
    (prevTbl : List (List Bool)) (prev : Fin A.numStates × Fin K.numStates → Bool)
    (hprev : ∀ q s, rowGet prevTbl q s = prev (q, s)) (initVal : Bool) :
    ∀ k q s,
      rowGet (stratumIterTable A K r prevTbl initVal k) q s =
        stratumIter A K r prev initVal k (q, s) := by
  intro k
  induction k with
  | zero =>
    intro q s
    simp only [stratumIterTable, rowGet_tabulate2, stratumIter]
    split_ifs
    · exact hprev q s
    · rfl
    · rfl
  | succ k ih =>
    intro q s
    simp only [stratumIterTable, rowGet_tabulate2, stratumIter, stratumStep]
    split_ifs
    · exact hprev q s
    · have hfun : (fun u : Fin A.numStates × Fin K.numStates =>
          rowGet (stratumIterTable A K r prevTbl initVal k) u.1 u.2) =
          stratumIter A K r prev initVal k := by
        funext ⟨q', s'⟩; exact ih q' s'
      rw [hfun]
    · rfl

/-- Memoized bottom-up stratum solver returning the full `|A| × |K|` Boolean table up to
stratum `r`. -/
def solveUpToTable {AP : Type} (A : WATA AP) (K : KripkeStruct AP) : Nat → List (List Bool)
  | 0 => stratumIterTable A K 0 [] (A.stratumAcc 0) (stratumCard A 0 * K.numStates)
  | r + 1 =>
      let prevTbl := solveUpToTable A K r
      stratumIterTable A K (r + 1) prevTbl (A.stratumAcc (r + 1))
        (stratumCard A (r + 1) * K.numStates)

/-- `solveUpToTable` agrees entry-by-entry with `solveUpTo`. -/
theorem rowGet_solveUpToTable {AP : Type} (A : WATA AP) (K : KripkeStruct AP) :
    ∀ r q s, rowGet (solveUpToTable A K r) q s = solveUpTo A K r (q, s) := by
  intro r
  induction r with
  | zero =>
    intro q s
    exact rowGet_stratumIterTable A K 0 [] (fun _ => false)
      (fun _ _ => by simp [rowGet]) (A.stratumAcc 0) _ q s
  | succ r ih =>
    intro q s
    exact rowGet_stratumIterTable A K (r + 1) (solveUpToTable A K r) (solveUpTo A K r)
      ih (A.stratumAcc (r + 1)) _ q s

/-- **Executable Bottom-Up `WATA` Product Model Checker (`decideWATAProduct`):**
Evaluates all strata up to `A.rank A.init` on the product `A × K` via `solveUpToTable` and reads
off entry `(A.init, s)`. -/
def decideWATAProduct {AP : Type} (K : KripkeStruct AP) (A : WATA AP)
    (s : Fin K.numStates) : Bool :=
  rowGet (solveUpToTable A K (A.rank A.init)) A.init s

/-- **Exact Soundness and Completeness of `decideWATAProduct` (KVW00 Theorem 3.3):**
`decideWATAProduct K A s = true ↔ A.Accepts K s`. -/
theorem wata_product_model_check_iff {AP : Type} (K : KripkeStruct AP) (A : WATA AP)
    (s : Fin K.numStates) :
    decideWATAProduct K A s = true ↔ A.Accepts K s := by
  rw [decideWATAProduct, rowGet_solveUpToTable]
  exact solveUpTo_iff_wataAcceptsFrom A K (A.rank A.init) (A.init, s) (Nat.le_refl _)

/-- Executable duality: `decideWATAProduct` on `A.dual` returns the exact Boolean negation. -/
theorem decideWATAProduct_dual {AP : Type} (K : KripkeStruct AP) (A : WATA AP)
    (s : Fin K.numStates) :
    decideWATAProduct K A.dual s = !decideWATAProduct K A s := by
  rw [decideWATAProduct, decideWATAProduct, rowGet_solveUpToTable, rowGet_solveUpToTable]
  exact solveUpTo_dual A K (A.rank A.init) (A.init, s) (Nat.le_refl _)

/-- **Executable `CTL` Model Checker via Linear-Size `WATA` Product (`decideCTLviaWATA`):**
Compiles `φ` to `ctlToWATA φ` (`≤ φ.formulaSize` states) and solves the product `K × A`. -/
def decideCTLviaWATA {AP : Type} (K : KripkeStruct AP) (s : Fin K.numStates)
    (φ : CTLFormula AP) : Bool :=
  decideWATAProduct K (ctlToWATA φ) s

/-- **End-to-End Soundness and Completeness of `decideCTLviaWATA` (KVW00 Theorem 4.2):**
For every finite serial Kripke structure `K`, state `s`, and `CTL` formula `φ`,
`decideCTLviaWATA K s φ = true` if and only if `evalCTL K s φ`. -/
theorem decideCTLviaWATA_iff {AP : Type} (K : KripkeStruct AP) (s : Fin K.numStates)
    (φ : CTLFormula AP) :
    decideCTLviaWATA K s φ = true ↔ evalCTL K s φ :=
  (wata_product_model_check_iff K (ctlToWATA φ) s).trans (ctlToWATA_correct K s φ).symm

/-- **Linear Product Size Bound for `CTL` Model Checking:**
The product automaton `productWATA K (ctlToWATA φ) s` has at most `φ.formulaSize * K.numStates`
states (and total stratum-product cardinality at most `φ.formulaSize * K.numStates`). -/
theorem decideCTLviaWATA_product_size {AP : Type} (K : KripkeStruct AP) (s : Fin K.numStates)
    (φ : CTLFormula AP) :
    (productWATA K (ctlToWATA φ) s).numStates ≤ φ.formulaSize * K.numStates ∧
    totalStratumProductCard (ctlToWATA φ) K ≤ φ.formulaSize * K.numStates := by
  rw [productWATA_numStates, totalStratumProductCard_eq]
  have h := Nat.mul_le_mul_right K.numStates (ctlToWATA_numStates_le φ)
  exact ⟨h, h⟩

/-! ## Section 4: Linear-Size Complementation and Boolean Closure -/

/-- Linear-size complementation of a `WATA` via dualization (`|wata_complement A| = |A|`). -/
def wata_complement {AP : Type} (A : WATA AP) : WATA AP :=
  A.dual

/-- Complementation preserves exact state count. -/
@[simp] theorem wata_complement_numStates {AP : Type} (A : WATA AP) :
    (wata_complement A).numStates = A.numStates := rfl

/-- Exact complementation semantics for `wata_complement`. -/
theorem wata_complement_accepts_iff {AP : Type} (A : WATA AP) (K : KripkeStruct AP)
    (s : Fin K.numStates) :
    (wata_complement A).Accepts K s ↔ ¬ A.Accepts K s :=
  wata_dual_complementation A K s

/-- Linear-size union of two `WATA`s (`|wata_union A B| = |A| + |B| + 1`). -/
def wata_union {AP : Type} (A B : WATA AP) : WATA AP :=
  A.addTopBinary B false
    (fun _ => .or (.var (.here (liftBinLeft A.init))) (.var (.here (liftBinRight B.init))))
    (fun _ => ⟨Nat.lt_add_right B.numStates A.init.isLt, Nat.add_lt_add_left B.init.isLt A.numStates⟩)

/-- Exact linear state count of `wata_union`. -/
@[simp] theorem wata_union_numStates {AP : Type} (A B : WATA AP) :
    (wata_union A B).numStates = A.numStates + B.numStates + 1 := rfl

/-- Exact union semantics for `wata_union`. -/
theorem wata_union_accepts_iff {AP : Type} (A B : WATA AP) (K : KripkeStruct AP)
    (s : Fin K.numStates) :
    (wata_union A B).Accepts K s ↔ A.Accepts K s ∨ B.Accepts K s := by
  rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
  have hL : (wata_union A B).AcceptsFrom K (liftBinLeft (m := B.numStates) A.init) s ↔
      A.Accepts K s := by
    dsimp only [wata_union]
    exact WATA.addTopBinary_acceptsFrom_left _ _ K _ _
  have hR : (wata_union A B).AcceptsFrom K (liftBinRight (n := A.numStates) B.init) s ↔
      B.Accepts K s := by
    dsimp only [wata_union]
    exact WATA.addTopBinary_acceptsFrom_right _ _ K _ _
  have hn1 : ¬ (A.numStates + B.numStates < A.numStates) := by omega
  simp only [wata_union, WATA.addTopBinary, topStateBin, hn1, Nat.lt_irrefl, ↓reduceDIte,
    StepSat, PosBool.Sat] at hL hR ⊢
  rw [hL, hR]

/-- Linear-size intersection of two `WATA`s (`|wata_intersection A B| = |A| + |B| + 1`). -/
def wata_intersection {AP : Type} (A B : WATA AP) : WATA AP :=
  A.addTopBinary B false
    (fun _ => .and (.var (.here (liftBinLeft A.init))) (.var (.here (liftBinRight B.init))))
    (fun _ => ⟨Nat.lt_add_right B.numStates A.init.isLt, Nat.add_lt_add_left B.init.isLt A.numStates⟩)

/-- Exact linear state count of `wata_intersection`. -/
@[simp] theorem wata_intersection_numStates {AP : Type} (A B : WATA AP) :
    (wata_intersection A B).numStates = A.numStates + B.numStates + 1 := rfl

/-- Exact intersection semantics for `wata_intersection`. -/
theorem wata_intersection_accepts_iff {AP : Type} (A B : WATA AP) (K : KripkeStruct AP)
    (s : Fin K.numStates) :
    (wata_intersection A B).Accepts K s ↔ A.Accepts K s ∧ B.Accepts K s := by
  rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
  have hL : (wata_intersection A B).AcceptsFrom K (liftBinLeft (m := B.numStates) A.init) s ↔
      A.Accepts K s := by
    dsimp only [wata_intersection]
    exact WATA.addTopBinary_acceptsFrom_left _ _ K _ _
  have hR : (wata_intersection A B).AcceptsFrom K (liftBinRight (n := A.numStates) B.init) s ↔
      B.Accepts K s := by
    dsimp only [wata_intersection]
    exact WATA.addTopBinary_acceptsFrom_right _ _ K _ _
  have hn1 : ¬ (A.numStates + B.numStates < A.numStates) := by omega
  simp only [wata_intersection, WATA.addTopBinary, topStateBin, hn1, Nat.lt_irrefl, ↓reduceDIte,
    StepSat, PosBool.Sat] at hL hR ⊢
  rw [hL, hR]

/-- **Linear-Size Boolean Closure Package for `WATA` (KVW00 Section 3):**
Bundles linear-size complementation (`|A|`), union (`|A| + |B| + 1`), intersection
(`|A| + |B| + 1`), and De Morgan equivalence on all finite serial Kripke structures. -/
theorem wata_boolean_closure_linear {AP : Type} (A B : WATA AP) (K : KripkeStruct AP)
    (s : Fin K.numStates) :
    ((wata_complement A).numStates = A.numStates ∧
      ((wata_complement A).Accepts K s ↔ ¬ A.Accepts K s)) ∧
    ((wata_union A B).numStates = A.numStates + B.numStates + 1 ∧
      ((wata_union A B).Accepts K s ↔ A.Accepts K s ∨ B.Accepts K s)) ∧
    ((wata_intersection A B).numStates = A.numStates + B.numStates + 1 ∧
      ((wata_intersection A B).Accepts K s ↔ A.Accepts K s ∧ B.Accepts K s)) ∧
    ((wata_complement (wata_union A B)).Accepts K s ↔
      (wata_intersection (wata_complement A) (wata_complement B)).Accepts K s) := by
  refine ⟨⟨rfl, wata_complement_accepts_iff A K s⟩,
    ⟨rfl, wata_union_accepts_iff A B K s⟩,
    ⟨rfl, wata_intersection_accepts_iff A B K s⟩, ?_⟩
  rw [wata_complement_accepts_iff, wata_union_accepts_iff, wata_intersection_accepts_iff,
    wata_complement_accepts_iff, wata_complement_accepts_iff]
  exact not_or

/-! ## Section 5: Sharpness Counterexamples & Kernel-Checked `rfl` Witnesses -/

/-- 1-state self-loop Kripke structure where the sole atomic proposition `()` is `false`. -/
def kripkeFalseLoop : KripkeStruct Unit where
  numStates := 1
  succ := fun _ => [⟨0, Nat.zero_lt_one⟩]
  label := fun _ _ => false
  serial := fun _ => Nat.zero_lt_one

/-- 1-state self-loop Kripke structure where the sole atomic proposition `()` is `true`. -/
def kripkeTrueLoop : KripkeStruct Unit :=
  KripkeStruct.unitKripke

/-- Broken `EF p` automaton obtained by flipping ONLY the top stratum polarity of
`ctlToWATA (.ef (.atom ()))` from rejecting (`false`) to accepting (`true`). -/
def efFlippedWATA : WATA Unit :=
  let A := ctlNNFToWATA (CTLNNF.atom ())
  A.addTopUnary true
    (fun _ => .or (.var (.here (liftLeft1 A.init))) (.var (.diamond (topState1 A.numStates))))
    (fun _ => ⟨A.init.isLt, trivial⟩)

/-- Broken `EG p` automaton obtained by flipping ONLY the top stratum polarity of
`ctlToWATA (.eg (.atom ()))` from accepting (`true`) to rejecting (`false`). -/
def egFlippedWATA : WATA Unit :=
  let A := ctlNNFToWATA (CTLNNF.atom ())
  A.addTopUnary false
    (fun _ => .and (.var (.here (liftLeft1 A.init))) (.var (.diamond (topState1 A.numStates))))
    (fun _ => ⟨A.init.isLt, trivial⟩)

/-- Kernel-checked witness: the true `EF p` automaton rejects `kripkeFalseLoop`. -/
theorem ef_correct_on_falseLoop_rfl :
    decideCTLviaWATA kripkeFalseLoop ⟨0, Nat.zero_lt_one⟩ (.ef (.atom ())) = false := rfl

/-- Kernel-checked witness: flipping `EF`'s stratum polarity to accepting causes a false positive
on the cyclic structure `kripkeFalseLoop`. -/
theorem ef_flipped_accepts_falseLoop_rfl :
    decideWATAProduct kripkeFalseLoop efFlippedWATA ⟨0, Nat.zero_lt_one⟩ = true := rfl

/-- **Sharpness Counterexample 1a (`EF` stratum polarity is strictly required):**
On the 1-state false self-loop `kripkeFalseLoop`, `EF p` is false yet swapping its top stratum
polarity to accepting makes the automaton accept. -/
theorem ef_polarity_swap_unsound :
    ¬ evalCTL kripkeFalseLoop ⟨0, Nat.zero_lt_one⟩ (.ef (.atom ())) ∧
    efFlippedWATA.Accepts kripkeFalseLoop ⟨0, Nat.zero_lt_one⟩ := by
  refine ⟨?_, (wata_product_model_check_iff kripkeFalseLoop efFlippedWATA ⟨0, Nat.zero_lt_one⟩).mp
    ef_flipped_accepts_falseLoop_rfl⟩
  intro h
  have hd := (decideCTLviaWATA_iff kripkeFalseLoop ⟨0, Nat.zero_lt_one⟩ (.ef (.atom ()))).mpr h
  rw [ef_correct_on_falseLoop_rfl] at hd
  exact Bool.noConfusion hd

/-- Kernel-checked witness: the true `EG p` automaton accepts `kripkeTrueLoop`. -/
theorem eg_correct_on_trueLoop_rfl :
    decideCTLviaWATA kripkeTrueLoop ⟨0, Nat.zero_lt_one⟩ (.eg (.atom ())) = true := rfl

/-- Kernel-checked witness: flipping `EG`'s stratum polarity to rejecting causes a false negative
on `kripkeTrueLoop`. -/
theorem eg_flipped_rejects_trueLoop_rfl :
    decideWATAProduct kripkeTrueLoop egFlippedWATA ⟨0, Nat.zero_lt_one⟩ = false := rfl

/-- **Sharpness Counterexample 1b (`EG` stratum polarity is strictly required):**
On the 1-state true self-loop `kripkeTrueLoop`, `EG p` is true yet swapping its top stratum
polarity to rejecting makes the automaton reject. -/
theorem eg_polarity_swap_unsound :
    evalCTL kripkeTrueLoop ⟨0, Nat.zero_lt_one⟩ (.eg (.atom ())) ∧
    ¬ egFlippedWATA.Accepts kripkeTrueLoop ⟨0, Nat.zero_lt_one⟩ := by
  refine ⟨(decideCTLviaWATA_iff kripkeTrueLoop ⟨0, Nat.zero_lt_one⟩ (.eg (.atom ()))).mp
    eg_correct_on_trueLoop_rfl, ?_⟩
  intro h
  have hd := (wata_product_model_check_iff kripkeTrueLoop egFlippedWATA ⟨0, Nat.zero_lt_one⟩).mpr h
  rw [eg_flipped_rejects_trueLoop_rfl] at hd
  exact Bool.noConfusion hd

/-- A 2-state **non-weak** Büchi alternating tree automaton alternating between an accepting
state `0` and a rejecting state `1` in a single 2-cycle (`q₀ ↔ q₁`). -/
def nonWeakToggleATA : ATA Unit where
  numStates := 2
  init := ⟨0, by decide⟩
  accepting := fun q => q.val == 0
  delta := fun q _ =>
    if q.val = 0 then .var (.diamond ⟨1, by decide⟩)
    else .var (.diamond ⟨0, by decide⟩)

/-- Naive syntactic dual of a general Büchi `ATA` (dualizes transitions and flips `accepting`,
while keeping the Büchi acceptance condition rather than switching to co-Büchi). -/
def naiveATADual {AP : Type} (A : ATA AP) : ATA AP where
  numStates := A.numStates
  init := A.init
  accepting := fun q => !A.accepting q
  delta := fun q σ => (A.delta q σ).dual.map Move.dual

/-- **Sharpness Counterexample 2 (Weak stratification is strictly required for dualization
complementation):**
On the non-weak 2-cycle `nonWeakToggleATA`, every play visits both state `0` (accepting) and
state `1` (rejecting) infinitely often, so BOTH `nonWeakToggleATA` and `naiveATADual
nonWeakToggleATA` Büchi-accept `kripkeTrueLoop` — demonstrating why naive Büchi dualization
fails without KVW00's weak stratification invariant. -/
theorem nonweak_buchi_naive_dual_fails :
    ATAAccepts nonWeakToggleATA kripkeTrueLoop ⟨0, Nat.zero_lt_one⟩ ∧
    ATAAccepts (naiveATADual nonWeakToggleATA) kripkeTrueLoop ⟨0, Nat.zero_lt_one⟩ := by
  let s0 : Fin kripkeTrueLoop.numStates := ⟨0, Nat.zero_lt_one⟩
  let toggleNext : Fin 2 → Fin 2
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨_ + 1, _⟩ => ⟨0, by decide⟩
  have hs0_mem : s0 ∈ kripkeTrueLoop.succ s0 := List.mem_singleton.mpr rfl
  constructor
  · let σ : Strategy nonWeakToggleATA kripkeTrueLoop := fun h v' =>
      match h with
      | [] => False
      | v :: _ => v' = (toggleNext v.1, s0)
    refine ⟨σ, ?_, ?_⟩
    · intro h v _
      rcases v with ⟨⟨qv, hqv⟩, s⟩
      have hslt : s.val < 1 := s.isLt
      have hs : s = s0 := Fin.ext (by change s.val = 0; omega)
      subst hs
      match qv, hqv with
      | 0, _ =>
        refine ⟨⟨s0, hs0_mem, rfl⟩, ?_⟩
        intro v' hv'
        subst hv'
        exact Or.inr ⟨hs0_mem, Or.inr (List.mem_singleton.mpr rfl)⟩
      | 1, _ =>
        refine ⟨⟨s0, hs0_mem, rfl⟩, ?_⟩
        intro v' hv'
        subst hv'
        exact Or.inr ⟨hs0_mem, Or.inr (List.mem_singleton.mpr rfl)⟩
      | n + 2, h => exact absurd (show n + 2 < 2 from h) (Nat.not_lt.mpr (Nat.le_add_left 2 n))
    · intro π hπ k
      have hstep : ∀ i, (π (i + 1)).1 = toggleNext (π i).1 := by
        intro i
        have hi := hπ.2 i
        have hpi : playPrefix π i =
            π i :: (match i with | 0 => [] | m + 1 => playPrefix π m) := by
          cases i <;> rfl
        rw [hpi] at hi
        exact congrArg Prod.fst hi
      rcases hq : (π k).1 with ⟨qv, hqv⟩
      match qv, hqv with
      | 0, _ => exact ⟨k, Nat.le_refl k, by simp [nonWeakToggleATA, hq]⟩
      | 1, _ =>
        refine ⟨k + 1, Nat.le_succ k, ?_⟩
        have h1 : (π (k + 1)).1 = ⟨0, by decide⟩ := by rw [hstep k, hq]; rfl
        simp [nonWeakToggleATA, h1]
      | n + 2, h => exact absurd (show n + 2 < 2 from h) (Nat.not_lt.mpr (Nat.le_add_left 2 n))
  · let σ : Strategy (naiveATADual nonWeakToggleATA) kripkeTrueLoop := fun h v' =>
      match h with
      | [] => False
      | v :: _ => v' = (toggleNext v.1, s0)
    refine ⟨σ, ?_, ?_⟩
    · intro h v _
      rcases v with ⟨⟨qv, hqv⟩, s⟩
      have hslt : s.val < 1 := s.isLt
      have hs : s = s0 := Fin.ext (by change s.val = 0; omega)
      subst hs
      match qv, hqv with
      | 0, _ =>
        refine ⟨fun s' _ => ?_, ?_⟩
        · have hs'lt : s'.val < 1 := s'.isLt
          have hs' : s' = s0 := Fin.ext (by change s'.val = 0; omega)
          subst hs'
          rfl
        · intro v' hv'
          subst hv'
          exact Or.inr ⟨hs0_mem, Or.inl (List.mem_singleton.mpr rfl)⟩
      | 1, _ =>
        refine ⟨fun s' _ => ?_, ?_⟩
        · have hs'lt : s'.val < 1 := s'.isLt
          have hs' : s' = s0 := Fin.ext (by change s'.val = 0; omega)
          subst hs'
          rfl
        · intro v' hv'
          subst hv'
          exact Or.inr ⟨hs0_mem, Or.inl (List.mem_singleton.mpr rfl)⟩
      | n + 2, h => exact absurd (show n + 2 < 2 from h) (Nat.not_lt.mpr (Nat.le_add_left 2 n))
    · intro π hπ k
      have hstep : ∀ i, (π (i + 1)).1 = toggleNext (π i).1 := by
        intro i
        have hi := hπ.2 i
        have hpi : playPrefix π i =
            π i :: (match i with | 0 => [] | m + 1 => playPrefix π m) := by
          cases i <;> rfl
        rw [hpi] at hi
        exact congrArg Prod.fst hi
      rcases hq : (π k).1 with ⟨qv, hqv⟩
      match qv, hqv with
      | 0, _ =>
        refine ⟨k + 1, Nat.le_succ k, ?_⟩
        have h1 : (π (k + 1)).1 = ⟨1, by decide⟩ := by rw [hstep k, hq]; rfl
        simp [naiveATADual, nonWeakToggleATA, h1]
      | 1, _ => exact ⟨k, Nat.le_refl k, by simp [naiveATADual, nonWeakToggleATA, hq]⟩
      | n + 2, h => exact absurd (show n + 2 < 2 from h) (Nat.not_lt.mpr (Nat.le_add_left 2 n))

/-! ### Branching-Time `AG EF p` vs. `AF AG p` & Branching Fork Witnesses -/

/-- 2-state resettable loop Kripke structure separating `AG EF p` from `AF AG p`:
state `0` (`p = false`) transitions to `[0, 1]`; state `1` (`p = true`) transitions back to `[0]`. -/
def kripkeAGEF : KripkeStruct Unit where
  numStates := 2
  succ := fun s =>
    if s.val = 0 then [⟨0, by decide⟩, ⟨1, by decide⟩] else [⟨0, by decide⟩]
  label := fun s _ => s.val == 1
  serial := fun s => by
    by_cases h : s.val = 0 <;> simp [h]

/-- 2-state latch Kripke structure satisfying both `AF AG p` and `AG EF p`:
state `0` (`p = false`) transitions to `[1]`; state `1` (`p = true`) self-loops `[1]`. -/
def kripkeAFAG : KripkeStruct Unit where
  numStates := 2
  succ := fun _ => [⟨1, by decide⟩]
  label := fun s _ => s.val == 1
  serial := fun _ => Nat.zero_lt_one

/-- 3-state branching fork Kripke structure separating existential and universal branching
modalities (`EF`/`AF`, `EX`/`AX`, `EU`/`AU`): state `0` (`p = false`) branches to `[1, 2]`,
state `1` (`p = true`) self-loops, state `2` (`p = false`) self-loops. -/
def kripkeBranch : KripkeStruct Unit where
  numStates := 3
  succ := fun s =>
    if s.val = 0 then [⟨1, by decide⟩, ⟨2, by decide⟩]
    else if s.val = 1 then [⟨1, by decide⟩]
    else [⟨2, by decide⟩]
  label := fun s _ => s.val == 1
  serial := fun s => by
    by_cases h0 : s.val = 0
    · simp [h0]
    · by_cases h1 : s.val = 1 <;> simp [h0, h1]

/-- Kernel-checked `rfl` witness: `kripkeAGEF, 0 ⊨ AG EF p`. -/
theorem kripkeAGEF_agef_rfl :
    decideCTLviaWATA kripkeAGEF ⟨0, by decide⟩ (.ag (.ef (.atom ()))) = true := rfl

/-- Kernel-checked `rfl` witness: `kripkeAGEF, 0 ⊭ AF AG p`. -/
theorem kripkeAGEF_afag_rfl :
    decideCTLviaWATA kripkeAGEF ⟨0, by decide⟩ (.af (.ag (.atom ()))) = false := rfl

/-- Kernel-checked `rfl` complement witness: dual of `ctlToWATA (AG EF p)` rejects `kripkeAGEF`. -/
theorem kripkeAGEF_compl_agef_rfl :
    decideWATAProduct kripkeAGEF (wata_complement (ctlToWATA (.ag (.ef (.atom ())))))
      ⟨0, by decide⟩ = false := rfl

/-- Kernel-checked `rfl` complement witness: dual of `ctlToWATA (AF AG p)` accepts `kripkeAGEF`. -/
theorem kripkeAGEF_compl_afag_rfl :
    decideWATAProduct kripkeAGEF (wata_complement (ctlToWATA (.af (.ag (.atom ())))))
      ⟨0, by decide⟩ = true := rfl

/-- **Semantic `AG EF p` vs. `AF AG p` Separation Witness:**
Verified by kernel reduction through `decideCTLviaWATA` and `wata_dual_complementation`. -/
theorem kripkeAGEF_witness :
    evalCTL kripkeAGEF ⟨0, by decide⟩ (.ag (.ef (.atom ()))) ∧
    ¬ evalCTL kripkeAGEF ⟨0, by decide⟩ (.af (.ag (.atom ()))) ∧
    (wata_complement (ctlToWATA (.af (.ag (.atom ()))))).Accepts kripkeAGEF ⟨0, by decide⟩ := by
  refine ⟨(decideCTLviaWATA_iff _ _ _).mp kripkeAGEF_agef_rfl, ?_,
    (wata_product_model_check_iff _ _ _).mp kripkeAGEF_compl_afag_rfl⟩
  intro h
  have hd := (decideCTLviaWATA_iff _ _ _).mpr h
  rw [kripkeAGEF_afag_rfl] at hd
  exact Bool.noConfusion hd

/-- Kernel-checked `rfl` witness: `kripkeAFAG, 0 ⊨ AF AG p ∧ AG EF p`. -/
theorem kripkeAFAG_both_rfl :
    decideCTLviaWATA kripkeAFAG ⟨0, by decide⟩ (.af (.ag (.atom ()))) = true ∧
    decideCTLviaWATA kripkeAFAG ⟨0, by decide⟩ (.ag (.ef (.atom ()))) = true :=
  ⟨rfl, rfl⟩

/-- Semantic latch witness: `kripkeAFAG, 0` satisfies both `AF AG p` and `AG EF p`. -/
theorem kripkeAFAG_witness :
    evalCTL kripkeAFAG ⟨0, by decide⟩ (.af (.ag (.atom ()))) ∧
    evalCTL kripkeAFAG ⟨0, by decide⟩ (.ag (.ef (.atom ()))) :=
  ⟨(decideCTLviaWATA_iff _ _ _).mp kripkeAFAG_both_rfl.1,
   (decideCTLviaWATA_iff _ _ _).mp kripkeAFAG_both_rfl.2⟩

/-- Kernel-checked `rfl` branching-fork witnesses separating `EF`/`AF`, `EX AG`/`AX EF`, and
`EU`/`AU`. -/
theorem kripkeBranch_rfl :
    decideCTLviaWATA kripkeBranch ⟨0, by decide⟩ (.ef (.atom ())) = true ∧
    decideCTLviaWATA kripkeBranch ⟨0, by decide⟩ (.af (.atom ())) = false ∧
    decideCTLviaWATA kripkeBranch ⟨0, by decide⟩ (.ex (.ag (.atom ()))) = true ∧
    decideCTLviaWATA kripkeBranch ⟨0, by decide⟩ (.ax (.ef (.atom ()))) = false ∧
    decideCTLviaWATA kripkeBranch ⟨0, by decide⟩ (.eu (.neg (.atom ())) (.atom ())) = true ∧
    decideCTLviaWATA kripkeBranch ⟨0, by decide⟩ (.au (.neg (.atom ())) (.atom ())) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Semantic branching-fork separation theorem lifted from `kripkeBranch_rfl`. -/
theorem kripkeBranch_witness :
    evalCTL kripkeBranch ⟨0, by decide⟩ (.ef (.atom ())) ∧
    ¬ evalCTL kripkeBranch ⟨0, by decide⟩ (.af (.atom ())) ∧
    evalCTL kripkeBranch ⟨0, by decide⟩ (.ex (.ag (.atom ()))) ∧
    ¬ evalCTL kripkeBranch ⟨0, by decide⟩ (.ax (.ef (.atom ()))) ∧
    evalCTL kripkeBranch ⟨0, by decide⟩ (.eu (.neg (.atom ())) (.atom ())) ∧
    ¬ evalCTL kripkeBranch ⟨0, by decide⟩ (.au (.neg (.atom ())) (.atom ())) := by
  refine ⟨(decideCTLviaWATA_iff _ _ _).mp kripkeBranch_rfl.1, ?_,
    (decideCTLviaWATA_iff _ _ _).mp kripkeBranch_rfl.2.2.1, ?_,
    (decideCTLviaWATA_iff _ _ _).mp kripkeBranch_rfl.2.2.2.2.1, ?_⟩
  · intro h; have hd := (decideCTLviaWATA_iff _ _ _).mpr h
    rw [kripkeBranch_rfl.2.1] at hd; exact Bool.noConfusion hd
  · intro h; have hd := (decideCTLviaWATA_iff _ _ _).mpr h
    rw [kripkeBranch_rfl.2.2.2.1] at hd; exact Bool.noConfusion hd
  · intro h; have hd := (decideCTLviaWATA_iff _ _ _).mpr h
    rw [kripkeBranch_rfl.2.2.2.2.2] at hd; exact Bool.noConfusion hd

end PNP.KVW00LinearModelCheckAndComplTheorem
