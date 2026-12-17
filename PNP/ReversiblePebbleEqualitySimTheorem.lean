/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import PNP.ReversiblePebbleTransducerCore

/-!
# Equality-Test Elimination for Reversible Pebble Transducers (`Theorem 3.1` & `Appendix B`)

This module formalizes the compilation of a `k`-pebble transducer with pebble-equality tests
(`k-PT=`) into an equivalent basic `k`-pebble transducer (`k-PT`, free of `pebEq` tests) with
`n * 2^{k^2}` states following:

- Luc Dartois, Paul Gastin, Loïc Germerie Guizouarn, and Shankaranarayanan Krishna,
  *"Reversible Pebble Transducers"*, `arXiv:2506.11334` (CONCUR 2025), Section 3 (`Theorem 3.1`)
  and Appendix B (`Lemmas B.1–B.7`).

## Main Components & Repaired Details

1. **Matrix & Bitvector Abstractions (`EqMat`, `HeadVec`, `allMatrices`, `headGuard`):**
   Explicit `Fin k → Fin k → Bool` equality-relation matrices and `Fin k → Bool` head-coincidence
   bitvectors with exact cardinality `|Q × EqMat k| = |Q| * 2^{k^2}`, together with the Bell-sum
   exact valid-matrix counter confirming `24 > 4^2` at `k = 4`.
2. **Invariants `I1–I5` & Repaired Transition Semantics (`BasicConsistent`, `applyMatOp`):**
   Formalizes consistency invariants `I1–I5` (`BasicConsistent`), Boolean guard evaluation
   (`evalMatTest`), and repaired stack operations (`applyMatOp`, restoring preserved sub-matrix
   entries `α_{i,j}` and symmetric `α'_{j,n}` entries on `drop n`).
3. **Abstraction Map `(phi1, phi2)` & `Lemmas B.1–B.4`:**
   Constructs `phi1`, `phi2`, proves preservation of `I1–I5` (`basicConsistent_phi`), guard/op
   commutation (`evalMatTest_phi`, `opConsistent_phi`, `applyMatOp_phi`), canonical witness
   realization (`cfgWitness_of_basicConsistent`), and exact relational simulation (`basicSim_rel`).
4. **Determinism, Reverse-Determinism, and `Theorem 3.1` (`Lemmas B.5–B.6`):**
   Proves unconditional determinism preservation (`basicSim_isDet`), injective matrix-predecessor
   recovery (`applyMatOp_injective`), global reverse-determinism preservation (`basicSim_isRevDet`)
   via canonical witnesses (`cfgWitness`), exact state bound `|Q| * 2^{k^2}`, and an explicit
   unreachable-matrix counterexample showing why naive same-configuration guard transfer fails at
   `peb' = [5, 7], h' = 9`.
-/

set_option autoImplicit false

namespace PNP.ReversiblePebbleEqualitySimTheorem

open PNP.ReversiblePebbleTransducerCore

/-! ## Section 1: Equality Matrices, Head Bitvectors, and Exact Enumerators -/

/-- Matrix `α ∈ {0, 1}^{k × k}` tracking pebble presence (`α i i`) and pairwise pebble
coincidence (`α i j`) (`Section 3`). -/
abbrev EqMat (k : ℕ) : Type := Fin k → Fin k → Bool

/-- Bitvector `b ∈ {0, 1}^k` recording whether the reading head coincides with each pebble `i`. -/
abbrev HeadVec (k : ℕ) : Type := Fin k → Bool

/-- Zero equality matrix representing an empty pebble stack. -/
def zeroMat (k : ℕ) : EqMat k := fun _ _ => false

/-- Enumerates all functions `Fin n → β` from a list covering `β`. -/
def allFuns {β : Type} (vals : List β) : (n : ℕ) → List (Fin n → β)
  | 0 => [fun i => i.elim0]
  | n + 1 =>
      (allFuns vals n).flatMap fun f =>
        vals.map fun x => fun i => if h : i.val < n then f ⟨i.val, h⟩ else x

/-- Every function `Fin n → β` belongs to `allFuns vals n` when `vals` covers `β`. -/
theorem mem_allFuns {β : Type} (vals : List β) (hvals : ∀ y : β, y ∈ vals) :
    ∀ (n : ℕ) (g : Fin n → β), g ∈ allFuns vals n := by
  intro n
  induction n with
  | zero =>
      intro g
      simp only [allFuns, List.mem_singleton]
      funext i; exact i.elim0
  | succ n ih =>
      intro g
      simp only [allFuns, List.mem_flatMap, List.mem_map]
      refine ⟨fun i => g ⟨i.val, by omega⟩, ih _, g ⟨n, Nat.lt_succ_self n⟩, hvals _, ?_⟩
      funext i
      by_cases h : i.val < n
      · simp [h]
      · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
        simp [heq]

/-- Complete computable list of all `2^k` head bitvectors `HeadVec k`. -/
def allHeadVecs (k : ℕ) : List (HeadVec k) :=
  allFuns [false, true] k

/-- Every `b : HeadVec k` appears in `allHeadVecs k`. -/
theorem mem_allHeadVecs {k : ℕ} (b : HeadVec k) : b ∈ allHeadVecs k :=
  mem_allFuns [false, true] (fun y => by cases y <;> simp) k b

/-- Complete computable list of all `2^{k^2}` Boolean matrices `EqMat k`. -/
def allMatrices (k : ℕ) : List (EqMat k) :=
  allFuns (allHeadVecs k) k

/-- Every `α : EqMat k` appears in `allMatrices k`. -/
theorem mem_allMatrices {k : ℕ} (α : EqMat k) : α ∈ allMatrices k :=
  mem_allFuns (allHeadVecs k) mem_allHeadVecs k α

/-- Exact state-space cardinality of `Q × EqMat k`: `|Q| * 2^{k^2}` (`Theorem 3.1`). -/
theorem card_state_prod_eqMat (Q : Type) [Fintype Q] (k : ℕ) :
    Fintype.card (Q × EqMat k) = Fintype.card Q * 2 ^ (k * k) := by
  rw [Fintype.card_prod, Fintype.card_pi]
  simp [Fintype.card_bool, Finset.prod_const, Nat.pow_mul]

private def bellDot (n : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | j, b :: bs => Nat.choose n j * b + bellDot n (j + 1) bs

private def bellVec : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
      let prev := bellVec n
      prev ++ [bellDot n 0 prev]

/-- Exact Bell number `B(n)` counting partitions of an `n`-element set. -/
def bellNumber (n : ℕ) : ℕ :=
  (bellVec n).getLast (by cases n <;> simp [bellVec])

/-- Exact count `1 + ∑_{j=1}^k B(j)` of valid `I1`/`I4`/`I5`-consistent matrices in `EqMat k`. -/
def validEquivMatCount : ℕ → ℕ
  | 0 => 1
  | k + 1 => validEquivMatCount k + bellNumber (k + 1)

/-- Concrete Bell-sum counts `[1, 2, 4, 9, 24, 76]` for `k = 0..5`, refuting the intro's `O(n k^2)`
claim at `k = 4` (`24 > 16 = 4^2`). -/
theorem validEquivMatCount_small :
    validEquivMatCount 0 = 1 ∧ validEquivMatCount 1 = 2 ∧ validEquivMatCount 2 = 4 ∧
      validEquivMatCount 3 = 9 ∧ validEquivMatCount 4 = 24 ∧ validEquivMatCount 5 = 76 ∧
      4 * 4 < validEquivMatCount 4 := by
  decide

/-! ## Section 2: Basic Guards, Consistency Invariants (`I1–I5`), and Repaired Operations -/

/-- Basic `k`-pebble guard asserting that pebble `i` is on the head iff `b i = true`. -/
def headGuard {k : ℕ} (b : HeadVec k) : PebTest k :=
  (List.finRange k).foldr
    (fun i acc => .and (if b i then .headEq i else .not (.headEq i)) acc) .tt

/-- `headGuard b` contains no `pebEq` atoms and is therefore basic. -/
theorem headGuard_isBasic {k : ℕ} (b : HeadVec k) : (headGuard b).IsBasic := by
  have hgen : ∀ l : List (Fin k),
      (l.foldr (fun i acc => PebTest.and (if b i then .headEq i else .not (.headEq i)) acc) .tt).IsBasic := by
    intro l
    induction l with
    | nil => simp [PebTest.IsBasic, PebTest.isBasic]
    | cons i _ ih =>
        simp only [PebTest.IsBasic] at ih ⊢
        cases hi : b i <;> simp [PebTest.isBasic, hi, ih]
  exact hgen (List.finRange k)

/-- Abstraction `Phi_2(peb, h)` capturing which pebbles coincide with head position `h`. -/
def phi2 (k : ℕ) (peb : List ℕ) (h : ℕ) : HeadVec k := fun i =>
  if hi : i.val < peb.length then decide (peb[i.val]'hi = h) else false

/-- Abstraction `Phi_1(peb)` capturing dropped pebbles and pairwise coincidences. -/
def phi1 (k : ℕ) (peb : List ℕ) : EqMat k := fun i j =>
  if hi : i.val < peb.length then
    if hj : j.val < peb.length then decide (peb[i.val]'hi = peb[j.val]'hj) else false
  else false

/-- Empty pebble stack maps under `phi1` to `zeroMat k`. -/
@[simp] theorem phi1_nil (k : ℕ) : phi1 k [] = zeroMat k := by
  funext i j; simp [phi1, zeroMat]

/-- Empty pebble stack maps under `phi2` to the all-`false` vector. -/
@[simp] theorem phi2_zero (k : ℕ) (h : ℕ) : phi2 k [] h = fun _ => false := by
  funext i; simp [phi2]

/-- Satisfaction of a `foldr PebTest.and .tt` guard reduces to satisfaction of each conjunct. -/
private theorem sat_foldr_and {k : ℕ} (peb : List ℕ) (h : ℕ) (f : Fin k → PebTest k)
    (l : List (Fin k)) :
    PebTest.sat peb h (l.foldr (fun i acc => .and (f i) acc) .tt) = true ↔
      ∀ i ∈ l, PebTest.sat peb h (f i) = true := by
  induction l with
  | nil => simp [PebTest.sat]
  | cons a rest ih =>
      simp only [List.foldr_cons, PebTest.sat_and, Bool.and_eq_true, List.mem_cons]
      rw [ih]
      constructor
      · rintro ⟨ha, hrest⟩ i (rfl | hi)
        · exact ha
        · exact hrest i hi
      · intro hforall
        exact ⟨hforall a (Or.inl rfl), fun i hi => hforall i (Or.inr hi)⟩

/-- `(headGuard b).sat peb h = true` if and only if `phi2 k peb h = b`. -/
theorem sat_headGuard_iff {k : ℕ} {peb : List ℕ} {h : ℕ} {b : HeadVec k} :
    (headGuard b).sat peb h = true ↔ phi2 k peb h = b := by
  unfold headGuard
  rw [sat_foldr_and]
  constructor
  · intro hforall
    funext i
    have hi := hforall i (List.mem_finRange i)
    by_cases hij : i.val < peb.length <;> cases hbi : b i
    · simp only [hbi, ↓reduceIte, PebTest.sat, PebTest.sat_not, hij, ↓reduceDIte,
        Bool.false_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hi
      have hne : peb[i.val] ≠ h := Ne.symm hi
      simp [phi2, hij, hne]
    · simp only [hbi, ↓reduceIte, PebTest.sat, hij, ↓reduceDIte, decide_eq_true_eq] at hi
      simp [phi2, hij, hi.symm]
    · simp [phi2, hij]
    · simp [hbi, PebTest.sat, hij] at hi
  · intro hphi i _
    have hi : phi2 k peb h i = b i := congrFun hphi i
    by_cases hij : i.val < peb.length <;> cases hbi : b i
    · simp only [hbi, phi2, hij, ↓reduceDIte, decide_eq_false_iff_not] at hi
      have hne : h ≠ peb[i.val] := Ne.symm hi
      simp [PebTest.sat, PebTest.sat_not, hij, hne]
    · simp only [hbi, phi2, hij, ↓reduceDIte, decide_eq_true_eq] at hi
      simp [PebTest.sat, hij, hi.symm]
    · simp [PebTest.sat, PebTest.sat_not, hij]
    · simp [hbi, phi2, hij] at hi

/-- Consistency invariants `I1–I5` relating an equality matrix `α` and head bitvector `b`
(`Appendix B`). -/
def BasicConsistent {k : ℕ} (α : EqMat k) (b : HeadVec k) : Prop :=
  (∀ i j ℓ : Fin k, α i j = α j i ∧ (α i j = true → α j ℓ = true → α i ℓ = true)) ∧
  (∀ i : Fin k, b i = true → α i i = true) ∧
  (∀ i j : Fin k, b i = true → b j = true → α i j = true) ∧
  (∀ i j : Fin k, α i j = true → α i i = true ∧ α j j = true ∧ b i = b j) ∧
  (∀ i j : Fin k, i.val < j.val → α j j = true → α i i = true)

/-- Executable Boolean decision procedure for `BasicConsistent α b`. -/
def basicConsistentb {k : ℕ} (α : EqMat k) (b : HeadVec k) : Bool :=
  (List.finRange k).all fun i =>
    (!b i || α i i) &&
    (List.finRange k).all fun j =>
      (α i j == α j i) &&
      (!(b i && b j) || α i j) &&
      (!α i j || (α i i && α j j && (b i == b j))) &&
      (!(decide (i.val < j.val) && α j j) || α i i) &&
      (List.finRange k).all fun ℓ => !(α i j && α j ℓ) || α i ℓ

/-- Exact equivalence between executable `basicConsistentb` and `BasicConsistent`. -/
theorem basicConsistentb_eq_true_iff {k : ℕ} (α : EqMat k) (b : HeadVec k) :
    basicConsistentb α b = true ↔ BasicConsistent α b := by
  simp only [basicConsistentb, BasicConsistent, List.all_eq_true, List.mem_finRange,
    forall_true_left, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j ℓ
      refine ⟨(h i).2 j |>.1.1.1.1, fun hij hjℓ => ?_⟩
      rcases ((h i).2 j).2 ℓ with hf | hok
      · simp [hij, hjℓ] at hf
      · exact hok
    · intro i hbi
      rcases (h i).1 with hf | ha
      · simp [hbi] at hf
      · exact ha
    · intro i j hbi hbj
      rcases ((h i).2 j).1.1.1.2 with hf | ha
      · simp [hbi, hbj] at hf
      · exact ha
    · intro i j hij
      rcases ((h i).2 j).1.1.2 with hf | ⟨⟨h1, h2⟩, h3⟩
      · simp [hij] at hf
      · exact ⟨h1, h2, h3⟩
    · intro i j hij hjj
      rcases ((h i).2 j).1.2 with hf | ha
      · simp [hij, hjj] at hf
      · exact ha
  · rintro ⟨h1, h2, h3, h4, h5⟩ i
    refine ⟨?_, fun j => ⟨⟨⟨⟨(h1 i j j).1, ?_⟩, ?_⟩, ?_⟩, fun ℓ => ?_⟩⟩
    · cases hbi : b i
      · left; rfl
      · right; exact h2 i hbi
    · by_cases hboth : b i = true ∧ b j = true
      · exact Or.inr (h3 i j hboth.1 hboth.2)
      · left; cases hbi : b i <;> cases hbj : b j <;> simp_all
    · cases hij : α i j
      · left; rfl
      · right; exact ⟨⟨(h4 i j hij).1, (h4 i j hij).2.1⟩, (h4 i j hij).2.2⟩
    · by_cases hcond : i.val < j.val ∧ α j j = true
      · exact Or.inr (h5 i j hcond.1 hcond.2)
      · left; cases hjj : α j j <;> simp_all
    · by_cases hboth : α i j = true ∧ α j ℓ = true
      · exact Or.inr ((h1 i j ℓ).2 hboth.1 hboth.2)
      · left; cases h12 : α i j <;> cases h23 : α j ℓ <;> simp_all

/-- Evaluates any pebble guard `φ : PebTest k` against abstraction `(α, b)` (`Appendix B`). -/
def evalMatTest {k : ℕ} (α : EqMat k) (b : HeadVec k) : PebTest k → Bool
  | .tt => true
  | .ff => false
  | .headEq i => b i
  | .pebEq i j => α i j
  | .not ψ => !evalMatTest α b ψ
  | .and ψ₁ ψ₂ => evalMatTest α b ψ₁ && evalMatTest α b ψ₂

/-- Checks whether `op` is enabled under abstraction `(α, b)` (`Appendix B`). -/
def opConsistent {k : ℕ} (op : PebOp k) (α : EqMat k) (b : HeadVec k) : Bool :=
  match op with
  | .nop => true
  | .drop n => !(α n n) && if h : 0 < n.val then α ⟨n.val - 1, by omega⟩ ⟨n.val - 1, by omega⟩ else true
  | .lift n => b n && if h : n.val + 1 < k then !(α ⟨n.val + 1, h⟩ ⟨n.val + 1, h⟩) else true

/-- Computes the updated equality matrix `op(α, b)` (`Appendix B`, with `drop` preserving
`α_{i,j}` for `i, j < n` and symmetric `α'_{j,n} = b_j` for `j < n`). -/
def applyMatOp {k : ℕ} (op : PebOp k) (α : EqMat k) (b : HeadVec k) : EqMat k :=
  match op with
  | .nop => α
  | .drop n => fun i j =>
      if i.val < n.val ∧ j.val < n.val then α i j
      else if i.val = n.val ∧ j.val = n.val then true
      else if i.val = n.val ∧ j.val < n.val then b j
      else if j.val = n.val ∧ i.val < n.val then b i
      else false
  | .lift n => fun i j =>
      if i.val < n.val ∧ j.val < n.val then α i j else false

/-! ## Section 3: Simulation Construction `basicSim` and `Lemmas B.1–B.4` -/

/-- Compiles a `k-PT=` `A` into a basic `k-PT` (`basicSim A`) with state space `Q × EqMat k`
(`Theorem 3.1`). -/
def basicSim {Q α Γ : Type} (k : ℕ) (A : PebTransducer Q α Γ k) :
    PebTransducer (Q × EqMat k) α Γ k where
  dir s := A.dir s.1
  start := (A.start, zeroMat k)
  accept := (A.accept, zeroMat k)
  trans :=
    A.trans.flatMap fun t =>
      (allMatrices k).flatMap fun mat =>
        (allHeadVecs k).filterMap fun b =>
          if basicConsistentb mat b && evalMatTest mat b t.test && opConsistent t.op mat b then
            some
              { src := (t.src, mat)
                sym := t.sym
                test := headGuard b
                op := t.op
                out := t.out
                dst := (t.dst, applyMatOp t.op mat b) }
          else
            none

/-- `basicSim k A` contains only basic guards (`headGuard b`, free of `pebEq`). -/
theorem basicSim_isBasic {Q α Γ : Type} (k : ℕ) (A : PebTransducer Q α Γ k) :
    (basicSim k A).IsBasic := by
  intro t' ht'
  simp only [basicSim, List.mem_flatMap, List.mem_filterMap] at ht'
  rcases ht' with ⟨t, _, mat, _, b, _, hcond⟩
  split_ifs at hcond
  simp only [Option.some.injEq] at hcond
  subst hcond
  exact headGuard_isBasic b

/-- `basicSim` preserves canonical endpoint conventions whenever `A` does. -/
theorem basicSim_isCanonical {Q α Γ : Type} {k : ℕ} {A : PebTransducer Q α Γ k}
    (hCan : A.IsCanonicalEndpoints) : (basicSim k A).IsCanonicalEndpoints := by
  refine ⟨hCan.1, hCan.2.1, fun h => hCan.2.2.1 (congrArg Prod.fst h), ?_⟩
  intro t' ht'
  simp only [basicSim, List.mem_flatMap, List.mem_filterMap] at ht'
  rcases ht' with ⟨t, ht, _, _, _, _, hcond⟩
  split_ifs at hcond
  simp only [Option.some.injEq] at hcond; subst hcond
  exact ⟨fun h => (hCan.2.2.2 t ht).1 (congrArg Prod.fst h),
    fun h => (hCan.2.2.2 t ht).2 (congrArg Prod.fst h)⟩

/-- `basicSim` preserves single-output transitions (`IsSingleOutput`). -/
theorem basicSim_isSingleOutput {Q α Γ : Type} {k : ℕ} {A : PebTransducer Q α Γ k}
    (hOut : A.IsSingleOutput) : (basicSim k A).IsSingleOutput := by
  intro t' ht'
  simp only [basicSim, List.mem_flatMap, List.mem_filterMap] at ht'
  rcases ht' with ⟨t, ht, _, _, _, _, hcond⟩
  split_ifs at hcond
  simp only [Option.some.injEq] at hcond; subst hcond; exact hOut t ht

/-- `basicSim` preserves stationary pebble-operation targets (`IsStaticPebOps`). -/
theorem basicSim_isStaticPebOps {Q α Γ : Type} {k : ℕ} {A : PebTransducer Q α Γ k}
    (hSt : A.IsStaticPebOps) : (basicSim k A).IsStaticPebOps := by
  intro t' ht' hne
  simp only [basicSim, List.mem_flatMap, List.mem_filterMap] at ht'
  rcases ht' with ⟨t, ht, _, _, _, _, hcond⟩
  split_ifs at hcond
  simp only [Option.some.injEq] at hcond; subst hcond; exact hSt t ht hne

/-- **Appendix B, Lemma B.1 (`basicConsistent_phi`):** `(phi1 k peb, phi2 k peb h)` always
satisfies invariants `I1–I5`. -/
theorem basicConsistent_phi (k : ℕ) (peb : List ℕ) (h : ℕ) :
    BasicConsistent (phi1 k peb) (phi2 k peb h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j ℓ
    refine ⟨?_, ?_⟩
    · by_cases hi : i.val < peb.length <;> by_cases hj : j.val < peb.length <;>
        simp [phi1, hi, hj, eq_comm]
    · intro hij hjℓ
      by_cases hi : i.val < peb.length <;> by_cases hj : j.val < peb.length <;>
        by_cases hℓ : ℓ.val < peb.length <;> simp_all [phi1]
  · intro i hbi
    by_cases hi : i.val < peb.length <;> simp_all [phi1, phi2]
  · intro i j hbi hbj
    by_cases hi : i.val < peb.length <;> by_cases hj : j.val < peb.length <;>
      simp_all [phi1, phi2]
  · intro i j hij
    by_cases hi : i.val < peb.length <;> by_cases hj : j.val < peb.length <;>
      simp_all [phi1, phi2]
  · intro i j hij hjj
    by_cases hj : j.val < peb.length
    · have hi : i.val < peb.length := by omega
      simp [phi1, hi]
    · simp [phi1, hj] at hjj

/-- **Appendix B, Lemma B.2(a) (`evalMatTest_phi`):** guard satisfaction under `(phi1, phi2)`
agrees identically with `PebTest.sat peb h φ`. -/
theorem evalMatTest_phi {k : ℕ} {peb : List ℕ} (h : ℕ) (φ : PebTest k) :
    evalMatTest (phi1 k peb) (phi2 k peb h) φ = φ.sat peb h := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | headEq i =>
      by_cases hi : i.val < peb.length <;> simp [evalMatTest, phi2, PebTest.sat, hi, eq_comm]
  | pebEq i j =>
      by_cases hi : i.val < peb.length <;> by_cases hj : j.val < peb.length <;>
        simp [evalMatTest, phi1, PebTest.sat, hi, hj]
  | not _ ih => simp [evalMatTest, PebTest.sat_not, ih]
  | and _ _ ih₁ ih₂ => simp [evalMatTest, PebTest.sat_and, ih₁, ih₂]

/-- **Appendix B, Lemma B.2(b) (`opConsistent_phi`):** operation enabling under `(phi1, phi2)`
agrees with `op.enabled peb h` whenever `peb.length ≤ k`. -/
theorem opConsistent_phi {k : ℕ} {peb : List ℕ} (hlen : peb.length ≤ k) (h : ℕ) (op : PebOp k) :
    opConsistent op (phi1 k peb) (phi2 k peb h) = op.enabled peb h := by
  cases op with
  | nop => rfl
  | drop n =>
      dsimp only [opConsistent, PebOp.enabled]
      have hn : ¬(n.val < peb.length) ↔ peb.length ≤ n.val := by omega
      by_cases h0 : 0 < n.val
      · have hpred : n.val - 1 < peb.length ↔ n.val ≤ peb.length := by omega
        by_cases hle : peb.length = n.val
        · simp [phi1, h0, hle]
        · by_cases hlt : n.val < peb.length <;> simp [phi1, h0, hlt] <;> omega
      · have hz : n.val = 0 := by omega
        by_cases hlen0 : peb.length = 0
        · simp [phi1, hz, hlen0]
        · simp [phi1, hz, hlen0]; omega
  | lift n =>
      dsimp only [opConsistent, PebOp.enabled]
      by_cases hns : n.val + 1 < k
      · by_cases hpeb : n.val < peb.length
        · by_cases hnxt : n.val + 1 < peb.length
          · (simp [phi1, phi2, hns, hpeb, hnxt]; omega)
          · have heq : peb.length = n.val + 1 := by omega
            simp [phi1, phi2, hns, heq, eq_comm]
        · simp [phi2, hns, hpeb]
      · have heq_iff : peb.length = n.val + 1 ↔ n.val < peb.length := by omega
        by_cases hpeb : n.val < peb.length
        · have heq : peb.length = n.val + 1 := heq_iff.mpr hpeb
          simp [phi2, hns, heq, eq_comm]
        · simp [phi2, hns, hpeb]

/-- **Appendix B, Lemma B.2(c) (`applyMatOp_phi`):** `applyMatOp` commutes with `phi1` whenever
`op.enabled peb h = true`. -/
theorem applyMatOp_phi {k : ℕ} {peb : List ℕ} {h : ℕ} {op : PebOp k}
    (hen : op.enabled peb h = true) :
    applyMatOp op (phi1 k peb) (phi2 k peb h) = phi1 k (op.apply peb h) := by
  cases op with
  | nop => rfl
  | drop n =>
      simp only [PebOp.enabled, decide_eq_true_eq] at hen
      funext i j
      dsimp only [applyMatOp, PebOp.apply]
      have hlen_app : (peb ++ [h]).length = n.val + 1 := by simp [hen]
      by_cases hij : i.val < n.val ∧ j.val < n.val
      · have hi1 : i.val < peb.length := by omega
        have hj1 : j.val < peb.length := by omega
        simp only [hij.1, hij.2, and_self, ↓reduceIte, phi1, hi1, hj1, ↓reduceDIte,
          hlen_app, show i.val < n.val + 1 by omega, show j.val < n.val + 1 by omega,
          List.getElem_append_left hi1, List.getElem_append_left hj1]
      · by_cases hee : i.val = n.val ∧ j.val = n.val
        · simp [hee.1, hee.2, phi1, hen]
        · by_cases hil : i.val = n.val ∧ j.val < n.val
          · have hj1 : j.val < peb.length := by omega
            have hgi : (peb ++ [h])[n.val]'(by simp [hen]) = h := by
              rw [List.getElem_append_right (by omega)]; simp [hen]
            have hgj : (peb ++ [h])[j.val]'(by simp [hen]; omega) = peb[j.val]'hj1 :=
              List.getElem_append_left hj1
            have hjl1 : j.val < n.val + 1 := by omega
            have hne_nj : n.val ≠ j.val := by omega
            simp [hil.1, hil.2, phi2, phi1, hen, hgi, hgj, hjl1, hne_nj, eq_comm]
          · by_cases hjl : j.val = n.val ∧ i.val < n.val
            · have hi1 : i.val < peb.length := by omega
              have hgi : (peb ++ [h])[i.val]'(by simp [hen]; omega) = peb[i.val]'hi1 :=
                List.getElem_append_left hi1
              have hgj : (peb ++ [h])[n.val]'(by simp [hen]) = h := by
                rw [List.getElem_append_right (by omega)]; simp [hen]
              have hil1 : i.val < n.val + 1 := by omega
              have hne_in : i.val ≠ n.val := by omega
              simp [hjl.1, hjl.2, phi2, phi1, hen, hgi, hgj, hil1, hne_in]
            · simp only [hij, hee, hil, hjl, ↓reduceIte, phi1]
              split_ifs <;> first | rfl | (exfalso; omega)
  | lift n =>
      simp only [PebOp.enabled] at hen
      split_ifs at hen with hℓ
      simp only [decide_eq_true_eq] at hen
      funext i j
      dsimp only [applyMatOp, PebOp.apply]
      have hlen_dl : peb.dropLast.length = n.val := by simp [hen.1]
      by_cases hij : i.val < n.val ∧ j.val < n.val
      · have hi1 : i.val < peb.length := by omega
        have hj1 : j.val < peb.length := by omega
        simp [hij.1, hij.2, phi1, hi1, hj1, hlen_dl, List.getElem_dropLast]
      · simp only [hij, ↓reduceIte, phi1]
        split_ifs <;> first | rfl | (exfalso; omega)

/-! ## Section 4: Canonical Configuration Witness (`Lemma B.3`) & Simulation (`Lemma B.4`) -/

/-- Returns the least `j < n` with `p j = true`, or `n` if no such `j` exists. -/
private def firstTrue (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      let r := firstTrue p n
      if r < n then r else if p n then n else n + 1

private theorem firstTrue_le (p : ℕ → Bool) (n : ℕ) : firstTrue p n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      dsimp only [firstTrue]
      split_ifs <;> omega

private theorem firstTrue_lt_iff (p : ℕ → Bool) (n : ℕ) :
    firstTrue p n < n ↔ ∃ j < n, p j = true := by
  induction n with
  | zero => simp [firstTrue]
  | succ n ih =>
      dsimp only [firstTrue]
      split_ifs with hr hp
      · constructor
        · intro _; rcases ih.mp hr with ⟨j, hj, hjp⟩; exact ⟨j, by omega, hjp⟩
        · intro _; omega
      · constructor
        · intro _; exact ⟨n, Nat.lt_succ_self n, hp⟩
        · intro _; omega
      · constructor
        · intro hlt; omega
        · rintro ⟨j, hj, hjp⟩
          by_cases hjn : j < n
          · have hlt : firstTrue p n < n := ih.mpr ⟨j, hjn, hjp⟩
            exact (hr hlt).elim
          · have heq : j = n := by omega
            subst heq
            simp [hjp] at hp

private theorem getElem_of_dropLast_eq {α : Type} {l₁ l₂ : List α} (heq : l₁.dropLast = l₂)
    {idx : ℕ} (h₂ : idx < l₂.length) (h₁ : idx < l₁.length) :
    l₁[idx]'h₁ = l₂[idx]'h₂ := by
  subst heq
  exact (List.getElem_dropLast h₂).symm

private theorem getElem_of_append_singleton_eq {α : Type} {l₁ l₂ : List α} {a : α}
    (heq : l₁ ++ [a] = l₂) {idx : ℕ} (h₁ : idx < l₁.length) (h₂ : idx < l₂.length) :
    l₁[idx]'h₁ = l₂[idx]'h₂ := by
  subst heq
  exact (List.getElem_append_left h₁).symm

private theorem firstTrue_spec (p : ℕ → Bool) {n : ℕ} :
    ∀ {j : ℕ}, j < n → p j = true →
      firstTrue p n < n ∧ p (firstTrue p n) = true ∧ ∀ i < firstTrue p n, p i = false := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
      intro j hj hp
      dsimp only [firstTrue]
      split_ifs with hr hp'
      · rcases (firstTrue_lt_iff p n).mp hr with ⟨m, hm, hpm⟩
        rcases ih hm hpm with ⟨hlt, hpt, hmin⟩
        exact ⟨by omega, hpt, hmin⟩
      · refine ⟨by omega, hp', fun i hi => ?_⟩
        by_contra hne
        have hit : p i = true := by cases h : p i <;> simp_all
        have hlt : firstTrue p n < n := (firstTrue_lt_iff p n).mpr ⟨i, hi, hit⟩
        exact hr hlt
      · exfalso
        by_cases hjn : j < n
        · exact hr ((firstTrue_lt_iff p n).mpr ⟨j, hjn, hp⟩)
        · have heq : j = n := by omega
          subst heq
          simp [hp] at hp'

private theorem firstTrue_all_false {p : ℕ → Bool} {n : ℕ} (h : ¬ firstTrue p n < n) :
    ∀ j < n, p j = false := by
  intro j hj
  by_contra hne
  have hjt : p j = true := by cases h' : p j <;> simp_all
  exact h ((firstTrue_lt_iff p n).mpr ⟨j, hj, hjt⟩)

private theorem firstTrue_congr {p₁ p₂ : ℕ → Bool} (n : ℕ) (h : ∀ j < n, p₁ j = p₂ j) :
    firstTrue p₁ n = firstTrue p₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have ih' := ih (fun j hj => h j (by omega))
      have hn := h n (Nat.lt_succ_self n)
      simp only [firstTrue, ih', hn]

-- Canonical equivalence-class representative index for `BasicConsistent`.
private def repOf {k : ℕ} (α : EqMat k) (i : Fin k) : ℕ :=
  firstTrue (fun j => if hj : j < k then α i ⟨j, hj⟩ else false) k

private theorem repOf_lt {k : ℕ} (α : EqMat k) (i : Fin k) (hii : α i i = true) :
    repOf α i < k :=
  (firstTrue_spec _ i.isLt (by simpa using hii)).1

private theorem repOf_eq_iff {k : ℕ} {α : EqMat k} {b : HeadVec k} (hbc : BasicConsistent α b)
    {i₁ i₂ : Fin k} (h1 : α i₁ i₁ = true) (h2 : α i₂ i₂ = true) :
    repOf α i₁ = repOf α i₂ ↔ α i₁ i₂ = true := by
  rcases hbc with ⟨hI1, _, _, _, _⟩
  have hr1 := firstTrue_spec (fun j => if hj : j < k then α i₁ ⟨j, hj⟩ else false) i₁.isLt
    (by simpa using h1)
  have hr2 := firstTrue_spec (fun j => if hj : j < k then α i₂ ⟨j, hj⟩ else false) i₂.isLt
    (by simpa using h2)
  rcases hr1 with ⟨hlt1, hsat1_raw, _⟩
  rcases hr2 with ⟨hlt2, hsat2_raw, _⟩
  change repOf α i₁ < k at hlt1
  change repOf α i₂ < k at hlt2
  have hsat1 : α i₁ ⟨repOf α i₁, hlt1⟩ = true := by
    have hlt1' : (firstTrue (fun j => if hj : j < k then α i₁ ⟨j, hj⟩ else false) k) < k := hlt1
    simp only [hlt1', ↓reduceDIte] at hsat1_raw
    exact hsat1_raw
  have hsat2 : α i₂ ⟨repOf α i₂, hlt2⟩ = true := by
    have hlt2' : (firstTrue (fun j => if hj : j < k then α i₂ ⟨j, hj⟩ else false) k) < k := hlt2
    simp only [hlt2', ↓reduceDIte] at hsat2_raw
    exact hsat2_raw
  constructor
  · intro heq
    have hsat2' : α i₂ ⟨repOf α i₁, hlt1⟩ = true := by
      convert hsat2 using 2
      exact Fin.ext heq
    have hsym := (hI1 i₂ ⟨repOf α i₁, hlt1⟩ i₂).1
    have hsym' : α ⟨repOf α i₁, hlt1⟩ i₂ = true := by rw [← hsym]; exact hsat2'
    exact (hI1 i₁ ⟨repOf α i₁, hlt1⟩ i₂).2 hsat1 hsym'
  · intro h12
    unfold repOf
    apply firstTrue_congr
    intro j hj
    simp only [hj, ↓reduceDIte]
    have h12' : α i₂ i₁ = true := by rw [← (hI1 i₁ i₂ i₁).1]; exact h12
    cases hx : α i₁ ⟨j, hj⟩
    · cases hy : α i₂ ⟨j, hj⟩
      · rfl
      · have hcontra := (hI1 i₁ i₂ ⟨j, hj⟩).2 h12 hy
        simp [hx] at hcontra
    · exact ((hI1 i₂ i₁ ⟨j, hj⟩).2 h12' hx).symm

-- Prefix length of active pebbles under `BasicConsistent`.
private def pebLen {k : ℕ} (α : EqMat k) : ℕ :=
  firstTrue (fun i => if hi : i < k then !(α ⟨i, hi⟩ ⟨i, hi⟩) else false) k

private theorem pebLen_le {k : ℕ} (α : EqMat k) : pebLen α ≤ k :=
  firstTrue_le _ k

private theorem lt_pebLen_iff {k : ℕ} {α : EqMat k} {b : HeadVec k}
    (hbc : BasicConsistent α b) (i : Fin k) :
    i.val < pebLen α ↔ α i i = true := by
  rcases hbc with ⟨_, _, _, _, hI5⟩
  by_cases hlt : pebLen α < k
  · have hm : pebLen α < k ∧ (if hi : pebLen α < k then !(α ⟨pebLen α, hi⟩ ⟨pebLen α, hi⟩)
        else false) = true ∧ ∀ j < pebLen α, (if hj : j < k then !(α ⟨j, hj⟩ ⟨j, hj⟩)
        else false) = false := by
      rcases (firstTrue_lt_iff _ k).mp hlt with ⟨j, hj, hjp⟩
      exact firstTrue_spec _ hj hjp
    rcases hm with ⟨_, hzero, hprev⟩
    simp only [hlt, ↓reduceDIte, Bool.not_eq_true'] at hzero
    constructor
    · intro hi
      have hp := hprev i.val hi
      simpa [i.isLt] using hp
    · intro hii
      by_contra hge
      have hne : pebLen α ≠ i.val := fun h => by
        have : α ⟨pebLen α, hlt⟩ ⟨pebLen α, hlt⟩ = α i i := by congr 1 <;> exact Fin.ext h
        simp [hzero, hii] at this
      have hlt_val : (⟨pebLen α, hlt⟩ : Fin k).val < i.val := by dsimp; omega
      have hcontra := hI5 ⟨pebLen α, hlt⟩ i hlt_val hii
      simp [hzero] at hcontra
  · have heq : pebLen α = k := Nat.le_antisymm (pebLen_le α) (Nat.not_lt.mp hlt)
    have hall := firstTrue_all_false hlt i.val i.isLt
    simp only [i.isLt, ↓reduceDIte, Bool.not_eq_false'] at hall
    simp [heq, i.isLt, hall]

/-- Constructive canonical configuration `(peb, h)` realizing `(α, b)` (`Appendix B, Lemma B.3`). -/
def cfgWitness {k : ℕ} (α : EqMat k) (b : HeadVec k) : List ℕ × ℕ :=
  let peb := (List.range (pebLen α)).map fun j =>
    if hj : j < k then repOf α ⟨j, hj⟩ else 0
  let hIdx := firstTrue (fun j => if hj : j < k then b ⟨j, hj⟩ else false) k
  let h := if hh : hIdx < k then repOf α ⟨hIdx, hh⟩ else k
  (peb, h)

/-- **Appendix B, Lemma B.3 (`cfgWitness_of_basicConsistent`):** every `BasicConsistent` pair
`(α, b)` is realized by a concrete stack `peb` (`peb.length ≤ k`) and head `h`. -/
theorem cfgWitness_of_basicConsistent {k : ℕ} {α : EqMat k} {b : HeadVec k}
    (hbc : BasicConsistent α b) :
    (cfgWitness α b).1.length ≤ k ∧
      phi1 k (cfgWitness α b).1 = α ∧ phi2 k (cfgWitness α b).1 (cfgWitness α b).2 = b := by
  rcases hbc with ⟨hI1, hI2, hI3, hI4, hI5⟩
  have hbcAll : BasicConsistent α b := ⟨hI1, hI2, hI3, hI4, hI5⟩
  dsimp only [cfgWitness]
  set peb := (List.range (pebLen α)).map fun j =>
    if hj : j < k then repOf α ⟨j, hj⟩ else 0
  set hIdx := firstTrue (fun j => if hj : j < k then b ⟨j, hj⟩ else false) k
  set h := if hh : hIdx < k then repOf α ⟨hIdx, hh⟩ else k
  have hlen : peb.length = pebLen α := by simp [peb]
  have hlen_le : peb.length ≤ k := hlen ▸ pebLen_le α
  have hpeb_get : ∀ (i : Fin k) (hi : i.val < peb.length),
      peb[i.val]'hi = repOf α i := by
    intro i _
    simp only [peb, List.getElem_map, List.getElem_range, i.isLt, ↓reduceDIte]
  refine ⟨hlen_le, ?_, ?_⟩
  · funext i j
    dsimp only [phi1]
    by_cases hi : i.val < peb.length <;> by_cases hj : j.val < peb.length
    · have hii : α i i = true := (lt_pebLen_iff hbcAll i).mp (hlen ▸ hi)
      have hjj : α j j = true := (lt_pebLen_iff hbcAll j).mp (hlen ▸ hj)
      simp only [hi, hj, ↓reduceDIte, hpeb_get i hi, hpeb_get j hj]
      apply Bool.eq_iff_iff.mpr
      simpa using repOf_eq_iff hbcAll hii hjj
    · have hjj : α j j = false := by
        cases hj' : α j j
        · rfl
        · have hjlen : j.val < peb.length := hlen ▸ (lt_pebLen_iff hbcAll j).mpr hj'
          exact (hj hjlen).elim
      have hij : α i j = false := by
        cases h' : α i j
        · rfl
        · have := (hI4 i j h').2.1
          simp [hjj] at this
      simp [hi, hj, hij]
    · have hii : α i i = false := by
        cases hi' : α i i
        · rfl
        · have hilen : i.val < peb.length := hlen ▸ (lt_pebLen_iff hbcAll i).mpr hi'
          exact (hi hilen).elim
      have hij : α i j = false := by
        cases h' : α i j
        · rfl
        · have := (hI4 i j h').1
          simp [hii] at this
      simp [hi, hij]
    · have hii : α i i = false := by
        cases hi' : α i i
        · rfl
        · have hilen : i.val < peb.length := hlen ▸ (lt_pebLen_iff hbcAll i).mpr hi'
          exact (hi hilen).elim
      have hij : α i j = false := by
        cases h' : α i j
        · rfl
        · have := (hI4 i j h').1
          simp [hii] at this
      simp [hi, hij]
  · funext i
    dsimp only [phi2]
    by_cases hh : hIdx < k
    · have hspec : hIdx < k ∧ (if hj : hIdx < k then b ⟨hIdx, hj⟩ else false) = true := by
        rcases (firstTrue_lt_iff _ k).mp hh with ⟨m, hm, hbm⟩
        set pb := fun j => if hj : j < k then b ⟨j, hj⟩ else false
        exact ⟨hh, (firstTrue_spec pb hm hbm).2.1⟩
      have hb_hIdx : b ⟨hIdx, hh⟩ = true := by simpa [hh] using hspec.2
      have ha_hIdx : α ⟨hIdx, hh⟩ ⟨hIdx, hh⟩ = true := hI2 ⟨hIdx, hh⟩ hb_hIdx
      have hh_eq : h = repOf α ⟨hIdx, hh⟩ := by simp [h, hh]
      by_cases hi : i.val < peb.length
      · have hii : α i i = true := (lt_pebLen_iff hbcAll i).mp (hlen ▸ hi)
        simp only [hi, ↓reduceDIte, hpeb_get i hi, hh_eq]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_iff, repOf_eq_iff hbcAll hii ha_hIdx]
        constructor
        · intro hai
          have h4 := (hI4 i ⟨hIdx, hh⟩ hai).2.2
          rw [h4, hb_hIdx]
        · intro hbi
          exact hI3 i ⟨hIdx, hh⟩ hbi hb_hIdx
      · have hii : α i i = false := by
          cases hi' : α i i
          · rfl
          · have hilen : i.val < peb.length := hlen ▸ (lt_pebLen_iff hbcAll i).mpr hi'
            exact (hi hilen).elim
        have hbi : b i = false := by
          cases hb' : b i
          · rfl
          · have := hI2 i hb'
            simp [hii] at this
        simp [hi, hbi]
    · have hall := firstTrue_all_false hh i.val i.isLt
      have hbi : b i = false := by simpa [i.isLt] using hall
      have hh_eq : h = k := by simp [h, hh]
      by_cases hi : i.val < peb.length
      · have hii : α i i = true := (lt_pebLen_iff hbcAll i).mp (hlen ▸ hi)
        have hlt_k : repOf α i < k := repOf_lt α i hii
        simp only [hi, ↓reduceDIte, hpeb_get i hi, hh_eq, hbi]
        exact decide_eq_false (Nat.ne_of_lt hlt_k)
      · simp [hi, hbi]

private theorem mem_basicSim_trans_iff {Q α Γ : Type} {k : ℕ} {A : PebTransducer Q α Γ k}
    {t' : PebTrans (Q × EqMat k) α Γ k} :
    t' ∈ (basicSim k A).trans ↔
      ∃ t ∈ A.trans, ∃ mat : EqMat k, ∃ b : HeadVec k,
        BasicConsistent mat b ∧ evalMatTest mat b t.test = true ∧
          opConsistent t.op mat b = true ∧
          t' =
            { src := (t.src, mat)
              sym := t.sym
              test := headGuard b
              op := t.op
              out := t.out
              dst := (t.dst, applyMatOp t.op mat b) } := by
  simp only [basicSim, List.mem_flatMap, List.mem_filterMap, mem_allMatrices, mem_allHeadVecs,
    true_and]
  constructor
  · rintro ⟨t, ht, mat, b, hcond⟩
    split_ifs at hcond with hc
    simp only [Bool.and_eq_true, basicConsistentb_eq_true_iff] at hc
    simp only [Option.some.injEq] at hcond
    exact ⟨t, ht, mat, b, hc.1.1, hc.1.2, hc.2, hcond.symm⟩
  · rintro ⟨t, ht, mat, b, hbc, hev, hop, heq⟩
    refine ⟨t, ht, mat, b, ?_⟩
    have hc : (basicConsistentb mat b && evalMatTest mat b t.test && opConsistent t.op mat b) = true := by
      simp only [Bool.and_eq_true, basicConsistentb_eq_true_iff]
      exact ⟨⟨hbc, hev⟩, hop⟩
    simp [hc]
    exact heq.symm

/-- Lifts a configuration of `A` to `basicSim k A` by attaching `phi1 k peb`. -/
def liftCfg {Q : Type} {k n : ℕ} (c : PebTransducer.Cfg Q k n) :
    PebTransducer.Cfg (Q × EqMat k) k n :=
  { state := (c.state, phi1 k (c.peb.map Fin.val))
    peb := c.peb
    head := c.head }

/-- Lifting `A.initCfg u` yields `(basicSim k A).initCfg u`. -/
@[simp] theorem liftCfg_init {Q α Γ : Type} {k : ℕ} (A : PebTransducer Q α Γ k) (u : List α) :
    liftCfg (A.initCfg u) = (basicSim k A).initCfg u := by
  simp [liftCfg, PebTransducer.initCfg, basicSim, phi1_nil]

/-- Lifting `A.acceptCfg u` yields `(basicSim k A).acceptCfg u`. -/
@[simp] theorem liftCfg_accept {Q α Γ : Type} {k : ℕ} (A : PebTransducer Q α Γ k) (u : List α) :
    liftCfg (A.acceptCfg u) = (basicSim k A).acceptCfg u := by
  simp [liftCfg, PebTransducer.acceptCfg, basicSim, phi1_nil]

/-- Every step of `A` with `c₁.peb.length ≤ k` lifts along `phi1` to a step of `basicSim k A`. -/
theorem basicSim_step_of_step {Q α Γ : Type} {k : ℕ} {A : PebTransducer Q α Γ k}
    {u : List α} {c₁ c₂ : PebTransducer.Cfg Q k u.length} {t : PebTrans Q α Γ k}
    (hlen : c₁.peb.length ≤ k) (hs : A.Step u c₁ t c₂) :
    ∃ t', (basicSim k A).Step u (liftCfg c₁) t' (liftCfg c₂) ∧ t'.out = t.out := by
  rcases hs with ⟨ht, hsrc, hsym, hen, hc2⟩
  set peb₁ := c₁.peb.map Fin.val
  have hpeb_len : peb₁.length ≤ k := by simpa [peb₁] using hlen
  set mat := phi1 k peb₁
  set b := phi2 k peb₁ c₁.head.val
  have hbc : BasicConsistent mat b := basicConsistent_phi k peb₁ c₁.head.val
  simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq] at hen
  have hev : evalMatTest mat b t.test = true := by
    simpa [mat, b, evalMatTest_phi c₁.head.val t.test] using hen.1.2
  have hop : opConsistent t.op mat b = true := by
    simpa [mat, b, opConsistent_phi hpeb_len c₁.head.val t.op] using hen.2
  let t' : PebTrans (Q × EqMat k) α Γ k :=
    { src := (t.src, mat), sym := t.sym, test := headGuard b, op := t.op, out := t.out,
      dst := (t.dst, applyMatOp t.op mat b) }
  refine ⟨t', ⟨mem_basicSim_trans_iff.mpr ⟨t, ht, mat, b, hbc, hev, hop, rfl⟩, ?_, hsym, ?_, ?_⟩, rfl⟩
  · exact Prod.ext hsrc rfl
  · simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hen.1.1, sat_headGuard_iff.mpr rfl⟩, hen.2⟩
  · have hmat2 : phi1 k (c₂.peb.map Fin.val) = applyMatOp t.op mat b := by
      have hm : c₂.peb.map Fin.val = t.op.apply peb₁ c₁.head.val := by
        have hpeb2 : c₂.peb = t.op.applyFin c₁.peb c₁.head := by rw [hc2]
        rw [hpeb2, PebOp.applyFin_map_val]
      rw [hm, applyMatOp_phi hen.2]
    have hst : c₂.state = t.dst := by rw [hc2]
    have hpb : c₂.peb = t.op.applyFin c₁.peb c₁.head := by rw [hc2]
    have hhd : c₂.head = moveHead (A.dir t.dst) c₁.head := by rw [hc2]
    simp only [liftCfg, basicSim, t', PebTransducer.Cfg.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨hst, hmat2⟩, hpb, hhd⟩

/-- Every step of `basicSim k A` from a `(phi1)`-invariant configuration projects to a step of `A`
and preserves the `phi1` invariant and stack bound `≤ k`. -/
theorem step_of_basicSim_step {Q α Γ : Type} {k : ℕ} {A : PebTransducer Q α Γ k}
    {u : List α} {c₁' c₂' : PebTransducer.Cfg (Q × EqMat k) k u.length}
    {t' : PebTrans (Q × EqMat k) α Γ k}
    (hlen : c₁'.peb.length ≤ k)
    (hinv : c₁'.state.2 = phi1 k (c₁'.peb.map Fin.val))
    (hs : (basicSim k A).Step u c₁' t' c₂') :
    c₂'.peb.length ≤ k ∧ c₂'.state.2 = phi1 k (c₂'.peb.map Fin.val) ∧
      ∃ t, A.Step u ⟨c₁'.state.1, c₁'.peb, c₁'.head⟩ t ⟨c₂'.state.1, c₂'.peb, c₂'.head⟩ ∧
        t'.out = t.out := by
  rcases hs with ⟨ht', hsrc', hsym', hen', hc2'⟩
  rcases mem_basicSim_trans_iff.mp ht' with ⟨t, ht, mat, b, _, hev, _, hteq⟩
  subst hteq
  simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq,
    sat_headGuard_iff] at hen'
  have hpeb_len : (c₁'.peb.map Fin.val).length ≤ k := by simpa using hlen
  have hmat : mat = phi1 k (c₁'.peb.map Fin.val) := by
    have h2 := congrArg Prod.snd hsrc'
    dsimp at h2
    exact h2.symm.trans hinv
  have hb : b = phi2 k (c₁'.peb.map Fin.val) c₁'.head.val := hen'.1.2.symm
  have hsat : t.test.sat (c₁'.peb.map Fin.val) c₁'.head.val = true := by
    rw [← evalMatTest_phi, ← hmat, ← hb]; exact hev
  have hstepA : A.Step u ⟨c₁'.state.1, c₁'.peb, c₁'.head⟩ t ⟨c₂'.state.1, c₂'.peb, c₂'.head⟩ := by
    refine ⟨ht, congrArg Prod.fst hsrc', hsym', ?_, ?_⟩
    · simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hen'.1.1, hsat⟩, hen'.2⟩
    · have hst : c₂'.state.1 = t.dst := congrArg (fun c => c.state.1) hc2'
      have hpb : c₂'.peb = t.op.applyFin c₁'.peb c₁'.head := congrArg PebTransducer.Cfg.peb hc2'
      have hhd : c₂'.head = moveHead (A.dir t.dst) c₁'.head :=
        congrArg PebTransducer.Cfg.head hc2'
      simp only [PebTransducer.Cfg.mk.injEq]
      exact ⟨hst, hpb, hhd⟩
  have hlen2 : c₂'.peb.length ≤ k := hstepA.dst_peb_length_le
  have hinv2 : c₂'.state.2 = phi1 k (c₂'.peb.map Fin.val) := by
    have hpb : c₂'.peb.map Fin.val = t.op.apply (c₁'.peb.map Fin.val) c₁'.head.val := by
      have hpb' : c₂'.peb = t.op.applyFin c₁'.peb c₁'.head := congrArg PebTransducer.Cfg.peb hc2'
      rw [hpb', PebOp.applyFin_map_val]
    have hst2 : c₂'.state.2 = applyMatOp t.op mat b := congrArg (fun c => c.state.2) hc2'
    rw [hst2, hpb, hmat, hb, applyMatOp_phi hen'.2]
  exact ⟨hlen2, hinv2, t, hstepA, rfl⟩

/-- Forward multi-step run simulation from `A` to `basicSim k A`. -/
theorem basicSim_run_of_run {Q α Γ : Type} {k : ℕ} {A : PebTransducer Q α Γ k}
    {u : List α} {c₁ c₂ : PebTransducer.Cfg Q k u.length} {v : List Γ}
    (hlen : c₁.peb.length ≤ k) (hrun : A.Run u c₁ c₂ v) :
    (basicSim k A).Run u (liftCfg c₁) (liftCfg c₂) v := by
  induction hrun with
  | nil c => exact PebTransducer.Run.nil _
  | @step c₁ c₂ c₃ t v hs hr ih =>
      obtain ⟨t', hs', hout⟩ := basicSim_step_of_step hlen hs
      have hlen2 : c₂.peb.length ≤ k := hs.dst_peb_length_le
      have hrest := ih hlen2
      rw [← hout]
      exact PebTransducer.Run.step hs' hrest

/-- Backward multi-step run projection from `basicSim k A` to `A` preserving `(phi1)` invariant. -/
theorem run_of_basicSim_run {Q α Γ : Type} {k : ℕ} {A : PebTransducer Q α Γ k}
    {u : List α} {c₁' c₂' : PebTransducer.Cfg (Q × EqMat k) k u.length} {v : List Γ}
    (hlen : c₁'.peb.length ≤ k)
    (hinv : c₁'.state.2 = phi1 k (c₁'.peb.map Fin.val))
    (hrun : (basicSim k A).Run u c₁' c₂' v) :
    A.Run u ⟨c₁'.state.1, c₁'.peb, c₁'.head⟩ ⟨c₂'.state.1, c₂'.peb, c₂'.head⟩ v := by
  induction hrun with
  | nil c => exact PebTransducer.Run.nil _
  | @step c₁' c₂' c₃' t' v hs' hr' ih =>
      rcases step_of_basicSim_step hlen hinv hs' with ⟨hlen2, hinv2, t, hs, hout⟩
      have hrest := ih hlen2 hinv2
      rw [hout]
      exact PebTransducer.Run.step hs hrest

/-- **Appendix B, Lemma B.4 (`basicSim_rel`):** `basicSim k A` computes the exact same relation
`rel` as `A`. -/
theorem basicSim_rel {Q α Γ : Type} (k : ℕ) (A : PebTransducer Q α Γ k) :
    (basicSim k A).rel = A.rel := by
  ext ⟨u, v⟩
  simp only [PebTransducer.mem_rel_iff, PebTransducer.AcceptingRun]
  constructor
  · intro hrun
    have hlen0 : ((basicSim k A).initCfg u).peb.length ≤ k := by
      simp [PebTransducer.initCfg]
    have hinv0 :
        ((basicSim k A).initCfg u).state.2 = phi1 k (((basicSim k A).initCfg u).peb.map Fin.val) := by
      simp [PebTransducer.initCfg, basicSim, phi1_nil]
    have hproj := run_of_basicSim_run hlen0 hinv0 hrun
    have hstart : (⟨((basicSim k A).initCfg u).state.1, ((basicSim k A).initCfg u).peb,
        ((basicSim k A).initCfg u).head⟩ : PebTransducer.Cfg Q k u.length) = A.initCfg u := by
      simp [PebTransducer.initCfg, basicSim]
    have hacc : (⟨((basicSim k A).acceptCfg u).state.1, ((basicSim k A).acceptCfg u).peb,
        ((basicSim k A).acceptCfg u).head⟩ : PebTransducer.Cfg Q k u.length) = A.acceptCfg u := by
      simp [PebTransducer.acceptCfg, basicSim]
    rwa [hstart, hacc] at hproj
  · intro hrun
    have hlen0 : (A.initCfg u).peb.length ≤ k := by simp [PebTransducer.initCfg]
    have hsim := basicSim_run_of_run hlen0 hrun
    rwa [liftCfg_init, liftCfg_accept] at hsim

/-! ## Section 5: Determinism, Reverse-Determinism (`Lemmas B.5–B.6`), & `Theorem 3.1` -/

/-- **Appendix B, Lemma B.5 (`basicSim_isDet`):** determinism of `A` lifts unconditionally to
`basicSim k A`. -/
theorem basicSim_isDet {Q α Γ : Type} {k : ℕ} {A : PebTransducer Q α Γ k}
    (hDet : A.IsDet) : (basicSim k A).IsDet := by
  intro t₁' ht₁' t₂' ht₂' hsrc hsym ⟨peb, h, he₁, he₂⟩
  rcases mem_basicSim_trans_iff.mp ht₁' with ⟨t₁, ht₁, mat₁, b₁, hbc₁, hev₁, _, hteq₁⟩
  rcases mem_basicSim_trans_iff.mp ht₂' with ⟨t₂, ht₂, mat₂, b₂, hbc₂, hev₂, _, hteq₂⟩
  subst hteq₁; subst hteq₂
  have hsrcA : t₁.src = t₂.src := congrArg Prod.fst hsrc
  have hmat : mat₁ = mat₂ := congrArg Prod.snd hsrc
  subst hmat
  simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq,
    sat_headGuard_iff] at he₁ he₂
  have hb : b₁ = b₂ := he₁.1.2.symm.trans he₂.1.2
  subst hb
  rcases cfgWitness_of_basicConsistent hbc₁ with ⟨hw_le, hphi1, hphi2⟩
  set pw := (cfgWitness mat₁ b₁).1
  set hw := (cfgWitness mat₁ b₁).2
  have heA₁ : PebTransducer.enabledAt pw hw t₁ = true := by
    simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hw_le, ?_⟩, ?_⟩
    · rw [← evalMatTest_phi, hphi1, hphi2]; exact hev₁
    · rw [← opConsistent_phi hw_le hw t₁.op, hphi1, hphi2]
      exact ‹opConsistent t₁.op mat₁ b₁ = true›
  have heA₂ : PebTransducer.enabledAt pw hw t₂ = true := by
    simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hw_le, ?_⟩, ?_⟩
    · rw [← evalMatTest_phi, hphi1, hphi2]; exact hev₂
    · rw [← opConsistent_phi hw_le hw t₂.op, hphi1, hphi2]
      exact ‹opConsistent t₂.op mat₁ b₁ = true›
  have ht_eq : t₁ = t₂ := hDet t₁ ht₁ t₂ ht₂ hsrcA hsym ⟨pw, hw, heA₁, heA₂⟩
  subst ht_eq
  rfl

/-- Under `BasicConsistent` and `opConsistent`, `(applyMatOp op α b, op, b)` uniquely recovers
the predecessor matrix `α`. -/
theorem applyMatOp_injective {k : ℕ} {op : PebOp k} {α₁ α₂ : EqMat k} {b : HeadVec k}
    (hbc₁ : BasicConsistent α₁ b) (hbc₂ : BasicConsistent α₂ b)
    (hop₁ : opConsistent op α₁ b = true) (hop₂ : opConsistent op α₂ b = true)
    (heq : applyMatOp op α₁ b = applyMatOp op α₂ b) : α₁ = α₂ := by
  cases op with
  | nop => exact heq
  | drop n =>
      rcases hbc₁ with ⟨_, _, _, hI4_1, hI5_1⟩
      rcases hbc₂ with ⟨_, _, _, hI4_2, hI5_2⟩
      simp only [opConsistent, Bool.and_eq_true, Bool.not_eq_true'] at hop₁ hop₂
      have ha1_n : α₁ n n = false := hop₁.1
      have ha2_n : α₂ n n = false := hop₂.1
      have hzero₁ : ∀ x : Fin k, n.val ≤ x.val → α₁ x x = false := by
        intro x hx
        by_cases hlt : n.val < x.val
        · cases hx' : α₁ x x
          · rfl
          · have := hI5_1 n x hlt hx'; simp [ha1_n] at this
        · have hx_eq : x = n := Fin.ext (by omega)
          simpa [hx_eq] using ha1_n
      have hzero₂ : ∀ x : Fin k, n.val ≤ x.val → α₂ x x = false := by
        intro x hx
        by_cases hlt : n.val < x.val
        · cases hx' : α₂ x x
          · rfl
          · have := hI5_2 n x hlt hx'; simp [ha2_n] at this
        · have hx_eq : x = n := Fin.ext (by omega)
          simpa [hx_eq] using ha2_n
      funext i j
      by_cases hij : i.val < n.val ∧ j.val < n.val
      · have hcell := congrFun (congrFun heq i) j
        simpa [applyMatOp, hij.1, hij.2] using hcell
      · by_cases hi : n.val ≤ i.val
        · have hi1 := hzero₁ i hi
          have hi2 := hzero₂ i hi
          have h1 : α₁ i j = false := by
            cases h : α₁ i j with | false => rfl | true => exact absurd (hI4_1 i j h).1 (by simp [hi1])
          have h2 : α₂ i j = false := by
            cases h : α₂ i j with | false => rfl | true => exact absurd (hI4_2 i j h).1 (by simp [hi2])
          exact h1.trans h2.symm
        · have hj : n.val ≤ j.val := by omega
          have hj1 := hzero₁ j hj
          have hj2 := hzero₂ j hj
          have h1 : α₁ i j = false := by
            cases h : α₁ i j with | false => rfl | true => exact absurd (hI4_1 i j h).2.1 (by simp [hj1])
          have h2 : α₂ i j = false := by
            cases h : α₂ i j with | false => rfl | true => exact absurd (hI4_2 i j h).2.1 (by simp [hj2])
          exact h1.trans h2.symm
  | lift n =>
      rcases hbc₁ with ⟨hI1_1, hI2_1, hI3_1, hI4_1, hI5_1⟩
      rcases hbc₂ with ⟨hI1_2, hI2_2, hI3_2, hI4_2, hI5_2⟩
      simp only [opConsistent, Bool.and_eq_true] at hop₁ hop₂
      have hbn : b n = true := hop₁.1
      have ha1_n : α₁ n n = true := hI2_1 n hbn
      have ha2_n : α₂ n n = true := hI2_2 n hbn
      have hzero₁ : ∀ x : Fin k, n.val + 1 ≤ x.val → α₁ x x = false := by
        intro x hx
        have hns : n.val + 1 < k := by omega
        have hnp1 : α₁ ⟨n.val + 1, hns⟩ ⟨n.val + 1, hns⟩ = false := by
          simpa [hns] using hop₁.2
        by_cases hlt : n.val + 1 < x.val
        · cases hx' : α₁ x x
          · rfl
          · have hlt_v : (⟨n.val + 1, hns⟩ : Fin k).val < x.val := hlt
            have := hI5_1 ⟨n.val + 1, hns⟩ x hlt_v hx'; simp [hnp1] at this
        · have hx_eq : x = ⟨n.val + 1, hns⟩ := Fin.ext (by dsimp only; omega)
          simpa [hx_eq] using hnp1
      have hzero₂ : ∀ x : Fin k, n.val + 1 ≤ x.val → α₂ x x = false := by
        intro x hx
        have hns : n.val + 1 < k := by omega
        have hnp1 : α₂ ⟨n.val + 1, hns⟩ ⟨n.val + 1, hns⟩ = false := by
          simpa [hns] using hop₂.2
        by_cases hlt : n.val + 1 < x.val
        · cases hx' : α₂ x x
          · rfl
          · have hlt_v : (⟨n.val + 1, hns⟩ : Fin k).val < x.val := hlt
            have := hI5_2 ⟨n.val + 1, hns⟩ x hlt_v hx'; simp [hnp1] at this
        · have hx_eq : x = ⟨n.val + 1, hns⟩ := Fin.ext (by dsimp only; omega)
          simpa [hx_eq] using hnp1
      funext i j
      by_cases hij : i.val < n.val ∧ j.val < n.val
      · have hcell := congrFun (congrFun heq i) j
        simpa [applyMatOp, hij.1, hij.2] using hcell
      · by_cases hi_big : n.val + 1 ≤ i.val
        · have hi1 := hzero₁ i hi_big
          have hi2 := hzero₂ i hi_big
          have h1 : α₁ i j = false := by
            cases h : α₁ i j with | false => rfl | true => exact absurd (hI4_1 i j h).1 (by simp [hi1])
          have h2 : α₂ i j = false := by
            cases h : α₂ i j with | false => rfl | true => exact absurd (hI4_2 i j h).1 (by simp [hi2])
          exact h1.trans h2.symm
        · by_cases hj_big : n.val + 1 ≤ j.val
          · have hj1 := hzero₁ j hj_big
            have hj2 := hzero₂ j hj_big
            have h1 : α₁ i j = false := by
              cases h : α₁ i j with | false => rfl | true => exact absurd (hI4_1 i j h).2.1 (by simp [hj1])
            have h2 : α₂ i j = false := by
              cases h : α₂ i j with | false => rfl | true => exact absurd (hI4_2 i j h).2.1 (by simp [hj2])
            exact h1.trans h2.symm
          · have hi_le : i.val ≤ n.val := by omega
            have hj_le : j.val ≤ n.val := by omega
            by_cases hin : i = n <;> by_cases hjn : j = n
            · rw [hin, hjn]; exact ha1_n.trans ha2_n.symm
            · rw [hin]
              have ha1_iff : α₁ n j = b j := by
                apply Bool.eq_iff_iff.mpr
                constructor
                · intro hnj; exact (hI4_1 n j hnj).2.2.symm.trans hbn
                · intro hbj; exact hI3_1 n j hbn hbj
              have ha2_iff : α₂ n j = b j := by
                apply Bool.eq_iff_iff.mpr
                constructor
                · intro hnj; exact (hI4_2 n j hnj).2.2.symm.trans hbn
                · intro hbj; exact hI3_2 n j hbn hbj
              exact ha1_iff.trans ha2_iff.symm
            · rw [hjn]
              have hsym1 : α₁ i n = α₁ n i := (hI1_1 i n n).1
              have hsym2 : α₂ i n = α₂ n i := (hI1_2 i n n).1
              have ha1_iff : α₁ n i = b i := by
                apply Bool.eq_iff_iff.mpr
                constructor
                · intro hni; exact (hI4_1 n i hni).2.2.symm.trans hbn
                · intro hbi; exact hI3_1 n i hbn hbi
              have ha2_iff : α₂ n i = b i := by
                apply Bool.eq_iff_iff.mpr
                constructor
                · intro hni; exact (hI4_2 n i hni).2.2.symm.trans hbn
                · intro hbi; exact hI3_2 n i hbn hbi
              rw [hsym1, hsym2, ha1_iff, ha2_iff]
            · exfalso
              have : i.val < n.val ∧ j.val < n.val :=
                ⟨lt_of_le_of_ne hi_le (fun h => hin (Fin.ext h)),
                 lt_of_le_of_ne hj_le (fun h => hjn (Fin.ext h))⟩
              exact hij this

-- Helper: a `(nop, lift m)` pair cannot co-rev-enable in `basicSim` when `A.IsRevDet`.
private theorem basicSim_revDet_nop_lift {Q α Γ : Type} {k : ℕ} {A : PebTransducer Q α Γ k}
    (hRev : A.IsRevDet) {t₁ t₂ : PebTrans Q α Γ k} (ht₁ : t₁ ∈ A.trans) (ht₂ : t₂ ∈ A.trans)
    {mat₁ mat₂ : EqMat k} {b₁ b₂ : HeadVec k}
    (_hbc₁ : BasicConsistent mat₁ b₁) (hbc₂ : BasicConsistent mat₂ b₂)
    (hev₁ : evalMatTest mat₁ b₁ t₁.test = true) (hev₂ : evalMatTest mat₂ b₂ t₂.test = true)
    (hop₂ : opConsistent t₂.op mat₂ b₂ = true)
    (hdst : t₁.dst = t₂.dst) (hsym : t₁.sym = t₂.sym)
    {m : Fin k} (hop1_eq : t₁.op = .nop) (hop2_eq : t₂.op = .lift m)
    (hmat_eq : applyMatOp .nop mat₁ b₁ = applyMatOp (.lift m) mat₂ b₂)
    {peb' : List ℕ} {h' : ℕ} {peb₁ peb₂ : List ℕ}
    (hb1_eq : phi2 k peb₁ h' = b₁) (happ1 : PebOp.apply peb₁ h' (.nop : PebOp k) = peb')
    (hb2_eq : phi2 k peb₂ h' = b₂) (hen2 : (PebOp.lift m).enabled peb₂ h' = true)
    (happ2 : (PebOp.lift m).apply peb₂ h' = peb') : False := by
  have hpeb1 : peb₁ = peb' := by simpa [PebOp.apply] using happ1
  rw [← hpeb1] at happ2
  simp only [PebOp.enabled] at hen2
  split_ifs at hen2 with hℓ
  simp only [decide_eq_true_eq] at hen2
  have hpeb2_len : peb₂.length = m.val + 1 := hen2.1
  have hpeb1_eq : peb₂.dropLast = peb₁ := by simpa [PebOp.apply] using happ2
  have hpeb1_len : peb₁.length = m.val := by
    rw [← hpeb1_eq, List.length_dropLast, hpeb2_len]; simp
  rcases cfgWitness_of_basicConsistent hbc₂ with ⟨hL2_le, hL2_phi1, hL2_phi2⟩
  set L₂ := (cfgWitness mat₂ b₂).1
  set h₂ := (cfgWitness mat₂ b₂).2
  have hL2_en : (PebOp.lift m).enabled L₂ h₂ = true := by
    rw [← opConsistent_phi hL2_le h₂ (.lift m), hL2_phi1, hL2_phi2]
    simpa [hop2_eq] using hop₂
  have hL2_en' := hL2_en
  simp only [PebOp.enabled] at hL2_en'
  split_ifs at hL2_en' with hℓ'
  simp only [decide_eq_true_eq] at hL2_en'
  have hL2_len : L₂.length = m.val + 1 := hL2_en'.1
  set L' := L₂.dropLast
  have hL'_len : L'.length = m.val := by
    simp [L', hL2_len]
  have hL'_le : L'.length ≤ k := by omega
  have hL'_phi1 : phi1 k L' = mat₁ := by
    funext i j
    have hmat_cell := congrFun (congrFun hmat_eq i) j
    dsimp only [applyMatOp] at hmat_cell
    dsimp only [phi1]
    by_cases hij : i.val < m.val ∧ j.val < m.val
    · have hi1 : i.val < L'.length := by omega
      have hj1 : j.val < L'.length := by omega
      have hi2 : i.val < L₂.length := by omega
      have hj2 : j.val < L₂.length := by omega
      have hget1 : L'[i.val]'hi1 = L₂[i.val]'hi2 := List.getElem_dropLast hi1
      have hget2 : L'[j.val]'hj1 = L₂[j.val]'hj2 := List.getElem_dropLast hj1
      have hm2 : (phi1 k L₂) i j = mat₂ i j := congrFun (congrFun hL2_phi1 i) j
      simp only [phi1, hi2, hj2, ↓reduceDIte] at hm2
      simp only [hij.1, hij.2, and_self, ↓reduceIte] at hmat_cell
      simp only [hi1, hj1, ↓reduceDIte, hget1, hget2, hm2, hmat_cell]
    · have hni : ¬ (i.val < L'.length ∧ j.val < L'.length) := by omega
      simp only [hij, ↓reduceIte] at hmat_cell
      rw [← hmat_cell]
      split_ifs <;> first | rfl | (exfalso; omega)
  have hL'_phi2 : phi2 k L' h₂ = b₁ := by
    funext i
    dsimp only [phi2]
    by_cases hi : i.val < m.val
    · have hi1 : i.val < L'.length := by omega
      have hi2 : i.val < L₂.length := by omega
      have hget : L'[i.val]'hi1 = L₂[i.val]'hi2 := List.getElem_dropLast hi1
      have hm2 : (phi2 k L₂ h₂) i = b₂ i := congrFun hL2_phi2 i
      simp only [phi2, hi2, ↓reduceDIte] at hm2
      have hpeb1_lt : i.val < peb₁.length := by omega
      have hpeb2_lt : i.val < peb₂.length := by omega
      have hgetp : peb₂[i.val]'hpeb2_lt = peb₁[i.val]'hpeb1_lt :=
        getElem_of_dropLast_eq hpeb1_eq hpeb1_lt hpeb2_lt
      have hb1_i := congrFun hb1_eq i
      have hb2_i := congrFun hb2_eq i
      simp only [phi2, hpeb1_lt, hpeb2_lt, ↓reduceDIte] at hb1_i hb2_i
      have hbi_eq : b₂ i = b₁ i := by rw [← hb2_i, hgetp, hb1_i]
      rw [hbi_eq] at hm2
      simpa [hi1, hget] using hm2
    · have hni : ¬ i.val < L'.length := by omega
      have hnp : ¬ i.val < peb₁.length := by omega
      have hb1_i := congrFun hb1_eq i
      simp only [phi2, hnp, ↓reduceDIte] at hb1_i
      simp [hni, ← hb1_i]
  have hr1 : PebTransducer.revEnabledAt L' h₂ t₁ = true := by
    rw [PebTransducer.revEnabledAt_iff_exists_enabledAt]
    refine ⟨L', ?_, ?_⟩
    · simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq,
        hop1_eq, PebOp.enabled, and_true]
      refine ⟨hL'_le, ?_⟩
      rw [← evalMatTest_phi, hL'_phi1, hL'_phi2]; exact hev₁
    · simp [hop1_eq, PebOp.apply]
  have hr2 : PebTransducer.revEnabledAt L' h₂ t₂ = true := by
    rw [PebTransducer.revEnabledAt_iff_exists_enabledAt]
    refine ⟨L₂, ?_, ?_⟩
    · simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hL2_le, ?_⟩, by simpa [hop2_eq] using hL2_en⟩
      rw [← evalMatTest_phi, hL2_phi1, hL2_phi2]; exact hev₂
    · simp [hop2_eq, PebOp.apply, L']
  have hteq : t₁ = t₂ := hRev t₁ ht₁ t₂ ht₂ hdst hsym ⟨L', h₂, hr1, hr2⟩
  have hop_eq := congrArg PebTrans.op hteq
  rw [hop1_eq, hop2_eq] at hop_eq
  cases hop_eq

-- Helper: a `(drop n, nop)` pair cannot co-rev-enable in `basicSim` when `A.IsRevDet`.
private theorem basicSim_revDet_drop_nop {Q α Γ : Type} {k : ℕ} {A : PebTransducer Q α Γ k}
    (hRev : A.IsRevDet) {t₁ t₂ : PebTrans Q α Γ k} (ht₁ : t₁ ∈ A.trans) (ht₂ : t₂ ∈ A.trans)
    {mat₁ mat₂ : EqMat k} {b₁ b₂ : HeadVec k}
    (hbc₁ : BasicConsistent mat₁ b₁)
    (hev₁ : evalMatTest mat₁ b₁ t₁.test = true) (hev₂ : evalMatTest mat₂ b₂ t₂.test = true)
    (hop₁ : opConsistent t₁.op mat₁ b₁ = true)
    (hdst : t₁.dst = t₂.dst) (hsym : t₁.sym = t₂.sym)
    {n : Fin k} (hop1_eq : t₁.op = .drop n) (hop2_eq : t₂.op = .nop)
    (hmat_eq : applyMatOp (.drop n) mat₁ b₁ = applyMatOp .nop mat₂ b₂)
    {peb' : List ℕ} {h' : ℕ} {peb₁ peb₂ : List ℕ}
    (hb1_eq : phi2 k peb₁ h' = b₁) (hen1 : (PebOp.drop n).enabled peb₁ h' = true)
    (happ1 : (PebOp.drop n).apply peb₁ h' = peb')
    (hb2_eq : phi2 k peb₂ h' = b₂) (happ2 : PebOp.apply peb₂ h' (.nop : PebOp k) = peb') :
    False := by
  have hpeb2 : peb₂ = peb' := by simpa [PebOp.apply] using happ2
  rw [← hpeb2] at happ1
  simp only [PebOp.enabled, decide_eq_true_eq] at hen1
  have hpeb1_len : peb₁.length = n.val := hen1
  have hpeb2_eq : peb₁ ++ [h'] = peb₂ := by simpa [PebOp.apply] using happ1
  rcases cfgWitness_of_basicConsistent hbc₁ with ⟨hL1_le, hL1_phi1, hL1_phi2⟩
  set L₁ := (cfgWitness mat₁ b₁).1
  set h₁ := (cfgWitness mat₁ b₁).2
  have hL1_en : (PebOp.drop n).enabled L₁ h₁ = true := by
    rw [← opConsistent_phi hL1_le h₁ (.drop n), hL1_phi1, hL1_phi2]
    simpa [hop1_eq] using hop₁
  have hL1_len : L₁.length = n.val := by simpa [PebOp.enabled] using hL1_en
  set L' := L₁ ++ [h₁]
  have hL'_le : L'.length ≤ k := by simp [L', hL1_len]; omega
  have hL'_phi1 : phi1 k L' = mat₂ := by
    change phi1 k ((PebOp.drop n).apply L₁ h₁) = mat₂
    rw [← applyMatOp_phi hL1_en, hL1_phi1, hL1_phi2]
    simpa [applyMatOp] using hmat_eq
  have hL'_phi2 : phi2 k L' h₁ = b₂ := by
    funext i
    dsimp only [phi2]
    have hb2_i := congrFun hb2_eq i
    rw [← hpeb2_eq] at hb2_i
    dsimp only [phi2] at hb2_i
    by_cases hi : i.val < n.val
    · have hiL : i.val < L₁.length := by omega
      have hiL' : i.val < L'.length := by simp [L', hL1_len]; omega
      have hip1 : i.val < peb₁.length := by omega
      have hip' : i.val < (peb₁ ++ [h']).length := by simp [hpeb1_len]; omega
      have hm1 : (phi2 k L₁ h₁) i = b₁ i := congrFun hL1_phi2 i
      have hb1_i := congrFun hb1_eq i
      simp only [phi2, hiL, hip1, ↓reduceDIte] at hm1 hb1_i
      simp only [hip', ↓reduceDIte, List.getElem_append_left hip1] at hb2_i
      simp only [hiL', ↓reduceDIte]
      rw [List.getElem_append_left hiL, hm1, ← hb1_i, hb2_i]
    · by_cases hin : i.val = n.val
      · have hiL' : i.val < L'.length := by simp [L', hL1_len, hin]
        have hip' : i.val < (peb₁ ++ [h']).length := by simp [hpeb1_len, hin]
        have hgetL : L'[i.val]'hiL' = h₁ := by
          have : L₁.length ≤ i.val := by omega
          simp [L', hL1_len, hin]
        have hgetp : (peb₁ ++ [h'])[i.val]'hip' = h' := by
          have : peb₁.length ≤ i.val := by omega
          simp [hpeb1_len, hin]
        simp only [hip', ↓reduceDIte, hgetp, decide_true] at hb2_i
        simp only [hiL', ↓reduceDIte, hgetL, decide_true, ← hb2_i]
      · have hniL : ¬ i.val < L'.length := by simp [L', hL1_len]; omega
        have hnip : ¬ i.val < (peb₁ ++ [h']).length := by simp [hpeb1_len]; omega
        simp only [hnip, ↓reduceDIte] at hb2_i
        simp [hniL, ← hb2_i]
  have hr1 : PebTransducer.revEnabledAt L' h₁ t₁ = true := by
    rw [PebTransducer.revEnabledAt_iff_exists_enabledAt]
    refine ⟨L₁, ?_, ?_⟩
    · simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hL1_le, ?_⟩, by simpa [hop1_eq] using hL1_en⟩
      rw [← evalMatTest_phi, hL1_phi1, hL1_phi2]; exact hev₁
    · simp [hop1_eq, PebOp.apply, L']
  have hr2 : PebTransducer.revEnabledAt L' h₁ t₂ = true := by
    rw [PebTransducer.revEnabledAt_iff_exists_enabledAt]
    refine ⟨L', ?_, ?_⟩
    · simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq,
        hop2_eq, PebOp.enabled, and_true]
      refine ⟨hL'_le, ?_⟩
      rw [← evalMatTest_phi, hL'_phi1, hL'_phi2]; exact hev₂
    · simp [hop2_eq, PebOp.apply]
  have hteq : t₁ = t₂ := hRev t₁ ht₁ t₂ ht₂ hdst hsym ⟨L', h₁, hr1, hr2⟩
  have hop_eq := congrArg PebTrans.op hteq
  rw [hop1_eq, hop2_eq] at hop_eq
  cases hop_eq

-- Helper: a `(drop n, lift m)` pair cannot co-rev-enable in `basicSim` when `A.IsRevDet`.
private theorem basicSim_revDet_drop_lift {Q α Γ : Type} {k : ℕ} {A : PebTransducer Q α Γ k}
    (hRev : A.IsRevDet) {t₁ t₂ : PebTrans Q α Γ k} (ht₁ : t₁ ∈ A.trans) (ht₂ : t₂ ∈ A.trans)
    {mat₁ mat₂ : EqMat k} {b₁ b₂ : HeadVec k}
    (hbc₁ : BasicConsistent mat₁ b₁) (hbc₂ : BasicConsistent mat₂ b₂)
    (hev₁ : evalMatTest mat₁ b₁ t₁.test = true) (hev₂ : evalMatTest mat₂ b₂ t₂.test = true)
    (hop₁ : opConsistent t₁.op mat₁ b₁ = true) (hop₂ : opConsistent t₂.op mat₂ b₂ = true)
    (hdst : t₁.dst = t₂.dst) (hsym : t₁.sym = t₂.sym)
    {n m : Fin k} (hop1_eq : t₁.op = .drop n) (hop2_eq : t₂.op = .lift m)
    (hmat_eq : applyMatOp (.drop n) mat₁ b₁ = applyMatOp (.lift m) mat₂ b₂)
    {peb' : List ℕ} {h' : ℕ} {peb₁ peb₂ : List ℕ}
    (hb1_eq : phi2 k peb₁ h' = b₁) (hen1 : (PebOp.drop n).enabled peb₁ h' = true)
    (happ1 : (PebOp.drop n).apply peb₁ h' = peb')
    (hb2_eq : phi2 k peb₂ h' = b₂) (hen2 : (PebOp.lift m).enabled peb₂ h' = true)
    (happ2 : (PebOp.lift m).apply peb₂ h' = peb') : False := by
  simp only [PebOp.enabled, decide_eq_true_eq] at hen1
  simp only [PebOp.enabled] at hen2
  split_ifs at hen2 with hℓ
  simp only [decide_eq_true_eq] at hen2
  have hpeb'_eq1 : peb₁ ++ [h'] = peb' := by simpa [PebOp.apply] using happ1
  have hpeb'_eq2 : peb₂.dropLast = peb' := by simpa [PebOp.apply] using happ2
  have hlen1 : peb'.length = n.val + 1 := by rw [← hpeb'_eq1]; simp [hen1]
  have hlen2 : peb'.length = m.val := by rw [← hpeb'_eq2, List.length_dropLast, hen2.1]; simp
  have hm_eq : m.val = n.val + 1 := by omega
  rcases cfgWitness_of_basicConsistent hbc₂ with ⟨hL2_le, hL2_phi1, hL2_phi2⟩
  set L₂ := (cfgWitness mat₂ b₂).1
  set h₂ := (cfgWitness mat₂ b₂).2
  have hL2_en : (PebOp.lift m).enabled L₂ h₂ = true := by
    rw [← opConsistent_phi hL2_le h₂ (.lift m), hL2_phi1, hL2_phi2]
    simpa [hop2_eq] using hop₂
  have hL2_en' := hL2_en
  simp only [PebOp.enabled] at hL2_en'
  split_ifs at hL2_en' with hℓ'
  simp only [decide_eq_true_eq] at hL2_en'
  have hL2_len : L₂.length = n.val + 2 := by rw [hL2_en'.1, hm_eq]
  set L' := L₂.dropLast
  set L₁ := L'.dropLast
  have hL'_len : L'.length = n.val + 1 := by simp [L', hL2_len]
  have hL1_len : L₁.length = n.val := by simp [L₁, hL'_len]
  have hL1_le : L₁.length ≤ k := by rw [hL1_len]; omega
  have hb2_n : b₂ n = true := by
    have hb2_i := congrFun hb2_eq n
    have hpeb2_n : n.val < peb₂.length := by omega
    have hpeb'_n : n.val < peb'.length := by omega
    have hg1 : peb₂[n.val]'hpeb2_n = peb'[n.val]'hpeb'_n :=
      getElem_of_dropLast_eq hpeb'_eq2 hpeb'_n hpeb2_n
    have hg2 : peb'[n.val]'hpeb'_n = h' := by
      have hp1 : peb₁.length < peb'.length := by omega
      have hlast : peb'[peb₁.length]'hp1 = h' := by
        have := congrArg (fun l => l[peb₁.length]?) hpeb'_eq1
        simp [hen1] at this
        have hs : peb'[peb₁.length]? = some h' := by simp [← hpeb'_eq1]
        have hs2 : peb'[peb₁.length]? = some (peb'[peb₁.length]'hp1) := List.getElem?_eq_getElem hp1
        exact Option.some.inj (hs2.symm.trans hs)
      convert hlast using 2
      exact hen1.symm
    simp only [phi2, hpeb2_n, ↓reduceDIte, hg1, hg2, decide_true] at hb2_i
    exact hb2_i.symm
  have hL2_n : L₂[n.val]'(by omega) = h₂ := by
    have hm2 := congrFun hL2_phi2 n
    simp [phi2, hL2_len, hb2_n] at hm2
    exact hm2
  have hL'_eq : L₁ ++ [h₂] = L' := by
    have hne : L' ≠ [] := by intro h; simp [h] at hL'_len
    have hlast : L'.getLast hne = h₂ := by
      rw [List.getLast_eq_getElem]
      have hidx : L'.length - 1 < L'.length := by omega
      have hdl : L'[L'.length - 1]'hidx = L₂[L'.length - 1]'(by omega) := List.getElem_dropLast hidx
      have hidx_eq : L'.length - 1 = n.val := by omega
      have hL2_eq : L₂[L'.length - 1]'(by omega) = L₂[n.val]'(by omega) := by congr 1
      exact hdl.trans (hL2_eq.trans hL2_n)
    dsimp only [L₁]
    rw [← hlast]
    exact List.dropLast_append_getLast hne
  have hL1_phi1 : phi1 k L₁ = mat₁ := by
    have hzero₁ : ∀ x : Fin k, n.val ≤ x.val → mat₁ x x = false := by
      rcases hbc₁ with ⟨_, _, _, _, hI5_1⟩
      have hop1' : opConsistent (.drop n) mat₁ b₁ = true := by simpa [hop1_eq] using hop₁
      simp only [opConsistent, Bool.and_eq_true, Bool.not_eq_true'] at hop1'
      intro x hx
      by_cases hlt : n.val < x.val
      · cases hx' : mat₁ x x
        · rfl
        · have := hI5_1 n x hlt hx'; simp [hop1'.1] at this
      · have hx_eq : x = n := Fin.ext (by omega)
        simpa [hx_eq] using hop1'.1
    funext i j
    by_cases hij : i.val < n.val ∧ j.val < n.val
    · have hi1 : i.val < L₁.length := by omega
      have hj1 : j.val < L₁.length := by omega
      have hi' : i.val < L'.length := by omega
      have hj' : j.val < L'.length := by omega
      have hi2 : i.val < L₂.length := by omega
      have hj2 : j.val < L₂.length := by omega
      have hget1 : L₁[i.val]'hi1 = L₂[i.val]'hi2 :=
        (List.getElem_dropLast hi1).trans (List.getElem_dropLast hi')
      have hget2 : L₁[j.val]'hj1 = L₂[j.val]'hj2 :=
        (List.getElem_dropLast hj1).trans (List.getElem_dropLast hj')
      have hm2 : (phi1 k L₂) i j = mat₂ i j := congrFun (congrFun hL2_phi1 i) j
      simp only [phi1, hi2, hj2, ↓reduceDIte] at hm2
      have hmat_cell := congrFun (congrFun hmat_eq i) j
      simp only [applyMatOp, hij.1, hij.2, and_self, ↓reduceIte,
        show i.val < m.val by omega, show j.val < m.val by omega] at hmat_cell
      simp only [phi1, hi1, hj1, ↓reduceDIte, hget1, hget2, hm2, ← hmat_cell]
    · have hni1 : ¬ (i.val < L₁.length ∧ j.val < L₁.length) := by omega
      have hm1_false : mat₁ i j = false := by
        rcases hbc₁ with ⟨_, _, _, hI4_1, _⟩
        by_cases hi : n.val ≤ i.val
        · have hi0 := hzero₁ i hi
          cases h' : mat₁ i j with | false => rfl | true => exact absurd (hI4_1 i j h').1 (by simp [hi0])
        · have hj0 := hzero₁ j (by omega)
          cases h' : mat₁ i j with | false => rfl | true => exact absurd (hI4_1 i j h').2.1 (by simp [hj0])
      simp only [phi1, hm1_false]
      split_ifs <;> first | rfl | (exfalso; omega)
  have hL1_phi2 : phi2 k L₁ h₂ = b₁ := by
    funext i
    dsimp only [phi2]
    have hb1_i := congrFun hb1_eq i
    dsimp only [phi2] at hb1_i
    by_cases hi : i.val < n.val
    · have hi1 : i.val < L₁.length := by omega
      have hi' : i.val < L'.length := by omega
      have hi2 : i.val < L₂.length := by omega
      have hgetL : L₁[i.val]'hi1 = L₂[i.val]'hi2 :=
        (List.getElem_dropLast hi1).trans (List.getElem_dropLast hi')
      have hm2 : (phi2 k L₂ h₂) i = b₂ i := congrFun hL2_phi2 i
      simp only [phi2, hi2, ↓reduceDIte] at hm2
      have hip1 : i.val < peb₁.length := by omega
      have hip' : i.val < peb'.length := by omega
      have hip2 : i.val < peb₂.length := by omega
      have hgetp : peb₁[i.val]'hip1 = peb₂[i.val]'hip2 :=
        (getElem_of_append_singleton_eq hpeb'_eq1 hip1 hip').trans
          (getElem_of_dropLast_eq hpeb'_eq2 hip' hip2).symm
      have hb2_i := congrFun hb2_eq i
      simp only [phi2, hip2, ↓reduceDIte] at hb2_i
      simp only [hip1, ↓reduceDIte] at hb1_i
      rw [← hb2_i, ← hgetp] at hm2
      simp only [hi1, ↓reduceDIte, hgetL, hm2, hb1_i]
    · have hni1 : ¬ i.val < L₁.length := by omega
      have hnip1 : ¬ i.val < peb₁.length := by omega
      simp only [hnip1, ↓reduceDIte] at hb1_i
      simp [hni1, ← hb1_i]
  have hr1 : PebTransducer.revEnabledAt L' h₂ t₁ = true := by
    rw [PebTransducer.revEnabledAt_iff_exists_enabledAt]
    refine ⟨L₁, ?_, ?_⟩
    · simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq,
        hop1_eq, PebOp.enabled, hL1_len, decide_true, and_true]
      refine ⟨show n.val ≤ k by omega, ?_⟩
      rw [← evalMatTest_phi, hL1_phi1, hL1_phi2]; exact hev₁
    · simpa [hop1_eq, PebOp.apply] using hL'_eq
  have hr2 : PebTransducer.revEnabledAt L' h₂ t₂ = true := by
    rw [PebTransducer.revEnabledAt_iff_exists_enabledAt]
    refine ⟨L₂, ?_, ?_⟩
    · simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hL2_le, ?_⟩, by simpa [hop2_eq] using hL2_en⟩
      rw [← evalMatTest_phi, hL2_phi1, hL2_phi2]; exact hev₂
    · simp [hop2_eq, PebOp.apply, L']
  have hteq : t₁ = t₂ := hRev t₁ ht₁ t₂ ht₂ hdst hsym ⟨L', h₂, hr1, hr2⟩
  have hop_eq := congrArg PebTrans.op hteq
  rw [hop1_eq, hop2_eq] at hop_eq
  cases hop_eq

/-- **Appendix B, Lemma B.6 (`basicSim_isRevDet`):** reverse-determinism of `A` lifts globally
and unconditionally to `basicSim k A` (via canonical witnesses `cfgWitness` and
`applyMatOp_injective`). -/
theorem basicSim_isRevDet {Q α Γ : Type} {k : ℕ} {A : PebTransducer Q α Γ k}
    (hRev : A.IsRevDet) : (basicSim k A).IsRevDet := by
  intro t₁' ht₁' t₂' ht₂' hdst hsym ⟨peb', h', hr₁, hr₂⟩
  rcases mem_basicSim_trans_iff.mp ht₁' with ⟨t₁, ht₁, mat₁, b₁, hbc₁, hev₁, hop₁, hteq₁⟩
  rcases mem_basicSim_trans_iff.mp ht₂' with ⟨t₂, ht₂, mat₂, b₂, hbc₂, hev₂, hop₂, hteq₂⟩
  subst hteq₁; subst hteq₂
  have hdstA : t₁.dst = t₂.dst := congrArg Prod.fst hdst
  have hmat_eq : applyMatOp t₁.op mat₁ b₁ = applyMatOp t₂.op mat₂ b₂ := congrArg Prod.snd hdst
  rw [PebTransducer.revEnabledAt_iff_exists_enabledAt] at hr₁ hr₂
  rcases hr₁ with ⟨peb₁, hen1, happ1⟩
  rcases hr₂ with ⟨peb₂, hen2, happ2⟩
  simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq,
    sat_headGuard_iff] at hen1 hen2
  cases hop1_c : t₁.op with
  | nop =>
      cases hop2_c : t₂.op with
      | nop =>
          have hpeb1 : peb₁ = peb' := by simpa [hop1_c, PebOp.apply] using happ1
          have hpeb2 : peb₂ = peb' := by simpa [hop2_c, PebOp.apply] using happ2
          have hb : b₁ = b₂ := by rw [← hen1.1.2, ← hen2.1.2, hpeb1, hpeb2]
          subst hb
          have hmat : mat₁ = mat₂ := by simpa [hop1_c, hop2_c, applyMatOp] using hmat_eq
          subst hmat
          rcases cfgWitness_of_basicConsistent hbc₁ with ⟨hL_le, hphi1, hphi2⟩
          set Lw := (cfgWitness mat₁ b₁).1
          set hw := (cfgWitness mat₁ b₁).2
          have hr1A : PebTransducer.revEnabledAt Lw hw t₁ = true := by
            rw [PebTransducer.revEnabledAt_iff_exists_enabledAt]
            refine ⟨Lw, ?_, ?_⟩
            · simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq,
                hop1_c, PebOp.enabled, and_true]
              refine ⟨hL_le, ?_⟩
              rw [← evalMatTest_phi, hphi1, hphi2]; exact hev₁
            · simp [hop1_c, PebOp.apply]
          have hr2A : PebTransducer.revEnabledAt Lw hw t₂ = true := by
            rw [PebTransducer.revEnabledAt_iff_exists_enabledAt]
            refine ⟨Lw, ?_, ?_⟩
            · simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq,
                hop2_c, PebOp.enabled, and_true]
              refine ⟨hL_le, ?_⟩
              rw [← evalMatTest_phi, hphi1, hphi2]; exact hev₂
            · simp [hop2_c, PebOp.apply]
          have hteq : t₁ = t₂ := hRev t₁ ht₁ t₂ ht₂ hdstA hsym ⟨Lw, hw, hr1A, hr2A⟩
          subst hteq; rfl
      | drop n₂ =>
          exact (basicSim_revDet_drop_nop hRev ht₂ ht₁ hbc₂ hev₂ hev₁
            hop₂ hdstA.symm hsym.symm hop2_c hop1_c
            (by simpa [hop1_c, hop2_c] using hmat_eq.symm)
            hen2.1.2 (by simpa [hop2_c] using hen2.2) (by simpa [hop2_c] using happ2)
            hen1.1.2 (by simpa [hop1_c] using happ1)).elim
      | lift m₂ =>
          exact (basicSim_revDet_nop_lift hRev ht₁ ht₂ hbc₁ hbc₂ hev₁ hev₂ hop₂
            hdstA hsym hop1_c hop2_c (by simpa [hop1_c, hop2_c] using hmat_eq)
            hen1.1.2 (by simpa [hop1_c] using happ1)
            hen2.1.2 (by simpa [hop2_c] using hen2.2) (by simpa [hop2_c] using happ2)).elim
  | drop n₁ =>
      cases hop2_c : t₂.op with
      | nop =>
          exact (basicSim_revDet_drop_nop hRev ht₁ ht₂ hbc₁ hev₁ hev₂
            hop₁ hdstA hsym hop1_c hop2_c (by simpa [hop1_c, hop2_c] using hmat_eq)
            hen1.1.2 (by simpa [hop1_c] using hen1.2) (by simpa [hop1_c] using happ1)
            hen2.1.2 (by simpa [hop2_c] using happ2)).elim
      | drop n₂ =>
          have he1' : (PebOp.drop n₁).enabled peb₁ h' = true := by simpa [hop1_c] using hen1.2
          have he2' : (PebOp.drop n₂).enabled peb₂ h' = true := by simpa [hop2_c] using hen2.2
          simp only [PebOp.enabled, decide_eq_true_eq] at he1' he2'
          have hap1' : peb₁ ++ [h'] = peb' := by simpa [hop1_c, PebOp.apply] using happ1
          have hap2' : peb₂ ++ [h'] = peb' := by simpa [hop2_c, PebOp.apply] using happ2
          have hn_eq : n₁ = n₂ := Fin.ext (by
            have h1 := congrArg List.length hap1'
            have h2 := congrArg List.length hap2'
            simp [he1', he2'] at h1 h2
            omega)
          subst hn_eq
          have hpeb_eq : peb₁ = peb₂ := by
            have := congrArg List.dropLast (hap1'.trans hap2'.symm)
            simpa using this
          have hb : b₁ = b₂ := by rw [← hen1.1.2, ← hen2.1.2, hpeb_eq]
          subst hb
          have hmat : mat₁ = mat₂ := applyMatOp_injective hbc₁ hbc₂
            (by simpa [hop1_c] using hop₁) (by simpa [hop2_c] using hop₂)
            (by simpa [hop1_c, hop2_c] using hmat_eq)
          subst hmat
          rcases cfgWitness_of_basicConsistent hbc₁ with ⟨hL_le, hphi1, hphi2⟩
          set Lw := (cfgWitness mat₁ b₁).1
          set hw := (cfgWitness mat₁ b₁).2
          have hLw_en : (PebOp.drop n₁).enabled Lw hw = true := by
            rw [← opConsistent_phi hL_le hw (.drop n₁), hphi1, hphi2]
            simpa [hop1_c] using hop₁
          have hLw_app_le : (Lw ++ [hw]).length ≤ k := by
            have hlen : Lw.length = n₁.val := by simpa [PebOp.enabled] using hLw_en
            simp [hlen]; omega
          have hr1A : PebTransducer.revEnabledAt (Lw ++ [hw]) hw t₁ = true := by
            rw [PebTransducer.revEnabledAt_iff_exists_enabledAt]
            refine ⟨Lw, ?_, by simp [hop1_c, PebOp.apply]⟩
            simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨hL_le, by rw [← evalMatTest_phi, hphi1, hphi2]; exact hev₁⟩,
              by simpa [hop1_c] using hLw_en⟩
          have hr2A : PebTransducer.revEnabledAt (Lw ++ [hw]) hw t₂ = true := by
            rw [PebTransducer.revEnabledAt_iff_exists_enabledAt]
            refine ⟨Lw, ?_, by simp [hop2_c, PebOp.apply]⟩
            simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨hL_le, by rw [← evalMatTest_phi, hphi1, hphi2]; exact hev₂⟩,
              by simpa [hop2_c] using hLw_en⟩
          have hteq : t₁ = t₂ := hRev t₁ ht₁ t₂ ht₂ hdstA hsym ⟨Lw ++ [hw], hw, hr1A, hr2A⟩
          subst hteq; rfl
      | lift m₂ =>
          exact (basicSim_revDet_drop_lift hRev ht₁ ht₂ hbc₁ hbc₂ hev₁ hev₂ hop₁ hop₂
            hdstA hsym hop1_c hop2_c (by simpa [hop1_c, hop2_c] using hmat_eq)
            hen1.1.2 (by simpa [hop1_c] using hen1.2) (by simpa [hop1_c] using happ1)
            hen2.1.2 (by simpa [hop2_c] using hen2.2) (by simpa [hop2_c] using happ2)).elim
  | lift m₁ =>
      cases hop2_c : t₂.op with
      | nop =>
          exact (basicSim_revDet_nop_lift hRev ht₂ ht₁ hbc₂ hbc₁ hev₂ hev₁
            hop₁ hdstA.symm hsym.symm hop2_c hop1_c
            (by simpa [hop1_c, hop2_c] using hmat_eq.symm)
            hen2.1.2 (by simpa [hop2_c] using happ2)
            hen1.1.2 (by simpa [hop1_c] using hen1.2) (by simpa [hop1_c] using happ1)).elim
      | drop n₂ =>
          exact (basicSim_revDet_drop_lift hRev ht₂ ht₁ hbc₂ hbc₁ hev₂ hev₁
            hop₂ hop₁ hdstA.symm hsym.symm hop2_c hop1_c
            (by simpa [hop1_c, hop2_c] using hmat_eq.symm)
            hen2.1.2 (by simpa [hop2_c] using hen2.2) (by simpa [hop2_c] using happ2)
            hen1.1.2 (by simpa [hop1_c] using hen1.2) (by simpa [hop1_c] using happ1)).elim
      | lift m₂ =>
          have he1' : (PebOp.lift m₁).enabled peb₁ h' = true := by simpa [hop1_c] using hen1.2
          have he2' : (PebOp.lift m₂).enabled peb₂ h' = true := by simpa [hop2_c] using hen2.2
          simp only [PebOp.enabled] at he1' he2'
          (split_ifs at he1' with hℓ1; split_ifs at he2' with hℓ2)
          simp only [decide_eq_true_eq] at he1' he2'
          have hap1' : peb₁.dropLast = peb' := by simpa [hop1_c, PebOp.apply] using happ1
          have hap2' : peb₂.dropLast = peb' := by simpa [hop2_c, PebOp.apply] using happ2
          have hm_eq : m₁ = m₂ := Fin.ext (by
            have h1 : peb'.length = m₁.val := by rw [← hap1', List.length_dropLast, he1'.1]; simp
            have h2 : peb'.length = m₂.val := by rw [← hap2', List.length_dropLast, he2'.1]; simp
            omega)
          subst hm_eq
          have hpeb_eq : peb₁ = peb₂ := by
            have hne1 : peb₁ ≠ [] := by intro h; simp [h] at he1'
            have hne2 : peb₂ ≠ [] := by intro h; simp [h] at he2'
            have hl1 : peb₁.getLast hne1 = h' := by
              rw [List.getLast_eq_getElem]
              have hidx : peb₁.length - 1 = m₁.val := by omega
              have hg : peb₁[peb₁.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne1) Nat.zero_lt_one) =
                  peb₁[m₁.val]'hℓ1 := by congr 1
              exact hg.trans he1'.2.symm
            have hl2 : peb₂.getLast hne2 = h' := by
              rw [List.getLast_eq_getElem]
              have hidx : peb₂.length - 1 = m₁.val := by omega
              have hg : peb₂[peb₂.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne2) Nat.zero_lt_one) =
                  peb₂[m₁.val]'hℓ2 := by congr 1
              exact hg.trans he2'.2.symm
            rw [← List.dropLast_append_getLast hne1, ← List.dropLast_append_getLast hne2,
              hap1', hap2', hl1, hl2]
          have hb : b₁ = b₂ := by rw [← hen1.1.2, ← hen2.1.2, hpeb_eq]
          subst hb
          have hmat : mat₁ = mat₂ := applyMatOp_injective hbc₁ hbc₂
            (by simpa [hop1_c] using hop₁) (by simpa [hop2_c] using hop₂)
            (by simpa [hop1_c, hop2_c] using hmat_eq)
          subst hmat
          rcases cfgWitness_of_basicConsistent hbc₁ with ⟨hL_le, hphi1, hphi2⟩
          set Lw := (cfgWitness mat₁ b₁).1
          set hw := (cfgWitness mat₁ b₁).2
          have hLw_en : (PebOp.lift m₁).enabled Lw hw = true := by
            rw [← opConsistent_phi hL_le hw (.lift m₁), hphi1, hphi2]
            simpa [hop1_c] using hop₁
          have hr1A : PebTransducer.revEnabledAt Lw.dropLast hw t₁ = true := by
            rw [PebTransducer.revEnabledAt_iff_exists_enabledAt]
            refine ⟨Lw, ?_, by simp [hop1_c, PebOp.apply]⟩
            simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨hL_le, by rw [← evalMatTest_phi, hphi1, hphi2]; exact hev₁⟩,
              by simpa [hop1_c] using hLw_en⟩
          have hr2A : PebTransducer.revEnabledAt Lw.dropLast hw t₂ = true := by
            rw [PebTransducer.revEnabledAt_iff_exists_enabledAt]
            refine ⟨Lw, ?_, ?_⟩
            · simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hL_le, by rw [← evalMatTest_phi, hphi1, hphi2]; exact hev₂⟩,
                by simpa [hop2_c] using hLw_en⟩
            · simp [hop2_c, PebOp.apply]
          have hteq : t₁ = t₂ := hRev t₁ ht₁ t₂ ht₂ hdstA hsym ⟨Lw.dropLast, hw, hr1A, hr2A⟩
          subst hteq; rfl

/-- Reversibility of `A` lifts unconditionally to `basicSim k A` (`Theorem 3.1`). -/
theorem basicSim_isReversible {Q α Γ : Type} {k : ℕ} {A : PebTransducer Q α Γ k}
    (hRev : A.IsReversible) : (basicSim k A).IsReversible :=
  ⟨basicSim_isDet hRev.1, basicSim_isRevDet hRev.2⟩

/-- **Main Theorem 3.1 (`basicSim_thm`):** compiling a reversible `k-PT=` `A` yields an equivalent
basic reversible `k-PT` (`basicSim k A`) on state space `Q × EqMat k` (`|Q| * 2^{k^2}` states)
preserving canonical endpoints, single-output transitions, and stationary pebble-operation
targets. -/
theorem basicSim_thm {Q α Γ : Type} [Fintype Q] {k : ℕ} {A : PebTransducer Q α Γ k}
    (hRev : A.IsReversible) (hCan : A.IsCanonicalEndpoints)
    (hOut : A.IsSingleOutput) (hSt : A.IsStaticPebOps) :
    (basicSim k A).IsBasic ∧
      (basicSim k A).IsReversible ∧
      (basicSim k A).IsCanonicalEndpoints ∧
      (basicSim k A).IsSingleOutput ∧
      (basicSim k A).IsStaticPebOps ∧
      (basicSim k A).rel = A.rel ∧
      Fintype.card (Q × EqMat k) = Fintype.card Q * 2 ^ (k * k) :=
  ⟨basicSim_isBasic k A, basicSim_isReversible hRev, basicSim_isCanonical hCan,
   basicSim_isSingleOutput hOut, basicSim_isStaticPebOps hSt, basicSim_rel k A,
   card_state_prod_eqMat Q k⟩

/-- Unreachable-matrix witness (`k = 3`, `peb' = [5, 7]`, `h' = 9`, `α' = phi1 3 [5, 5]`):
naive same-configuration reverse transfer from `(basicSim 3 A)` back to `A` at `(peb', h')` fails
because `t'` (using `headGuard (fun _ => false)`) is reverse-enabled at `([5, 7], 9)` while `t`
(requiring `pebEq 0 1`) is not. -/
theorem sameCfg_revEnabled_fails_on_unreachable_example :
    let t : PebTrans (Fin 2) Unit Unit 3 :=
      { src := 0, sym := none, test := .pebEq ⟨0, by decide⟩ ⟨1, by decide⟩,
        op := .nop, out := [], dst := 1 }
    let b : HeadVec 3 := fun _ => false
    let t' : PebTrans (Fin 2 × EqMat 3) Unit Unit 3 :=
      { src := (0, phi1 3 [5, 5]), sym := none, test := headGuard b,
        op := .nop, out := [], dst := (1, phi1 3 [5, 5]) }
    PebTransducer.revEnabledAt [5, 7] 9 t' = true ∧
      PebTransducer.revEnabledAt [5, 7] 9 t = false := by
  constructor
  · rw [PebTransducer.revEnabledAt_iff_exists_enabledAt]
    refine ⟨[5, 7], ?_, rfl⟩
    simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq,
      sat_headGuard_iff, PebOp.enabled, and_true]
    refine ⟨by decide, ?_⟩
    funext i; decide +revert
  · cases h : PebTransducer.revEnabledAt [5, 7] 9
        ({ src := 0, sym := none, test := .pebEq ⟨0, by decide⟩ ⟨1, by decide⟩,
           op := .nop, out := [], dst := 1 } : PebTrans (Fin 2) Unit Unit 3)
    · rfl
    · rw [PebTransducer.revEnabledAt_iff_exists_enabledAt] at h
      rcases h with ⟨peb, hen, happ⟩
      simp only [PebTransducer.enabledAt, Bool.and_eq_true, decide_eq_true_eq,
        PebOp.apply] at hen happ
      subst happ
      simp [PebTest.sat] at hen
