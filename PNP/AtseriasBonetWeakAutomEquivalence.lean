/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WeakAutomatabilityAndReflectionCore
import PNP.Res2ProvesResolutionReflection

/-!
# Atserias–Bonet Weak Automatability Equivalence for `DAGRes` and `Res(k)`

Formalizes the Atserias–Bonet (*ICALP 2002* / *Information and Computation* 2004) `k`-extension
translation and its synthesis with `Res(2)` reflection refutations to establish the exact
equivalence between weak automatability of `DAGRes`, weak automatability of `Res(k)` for every
`k ≥ 1`, and polynomial feasible interpolation for `Res(2)` (together with all `Res(k)` and
`AC⁰`-Frege consequences):

1. **Extension Variables and Formula (`allTerms`, `ext`, `kExtCNF`):**
   - Enumerates all `k`-DNF terms `allTerms k n` (size `T ≤ (2n + 1)^k`), introduces one positive
     extension variable `extVar k t` per term, lifts `F` to `n + T` variables, and adjoins the
     polynomial-size extension clauses `ext k n` (`LitIn`, `Sub`, `Conj`, `Contra`).
   - Proves satisfiability preservation (`kExtCNF_sat_of_sat`).
2. **Polynomial-Size Proof Translation (`resK_to_dagRes`):**
   - Translates every `ResKProof k F` into a `DAGResProof (kExtCNF k F)` of size
     `≤ 4 * (π.symbolSize + 1)^2` by translating each `Res(k)` rule (`axiomClause`, `weaken`,
     `andIntro`, `cut`) into a short sequence of DAG-Resolution steps over `transDNF k`.
3. **Circuit Substitution and Weak-Automatability Transfer (`weaklyAutomatable_resK_of_dagRes`):**
   - Pulls back a separating circuit along the affine substitution `extCodeSubst k n m`.
4. **Reflection Ladder, Exact Equivalence, & `AC⁰`-Frege Collapse (`Section 4`):**
   - Proves `WeaklyAutomatable dagResSystem ↔ AdmitsPolyFeasibleInterpolation (resKSystem 2)`,
     `WeaklyAutomatable (resKSystem k) ↔ WeaklyAutomatable dagResSystem` for all `k ≥ 1`,
     `AdmitsPolyFeasibleInterpolation (resKSystem (k + 1)) → WeaklyAutomatable (resKSystem k)`,
     and the `AC⁰`-Frege feasible interpolation consequence.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AtseriasBonetWeakAutomEquivalence

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize (DAGResStep DAGResProof dagStepsValid negLit)
open PNP.BoundedDepthFregeAndInterpolation (InterpCircuit InterpWire InterpGate
  CNFProofSystem dagResSystem)
open PNP.ResKCoreAndHierarchy (ResKTerm ResKDNF isKDNF isKDNF_eq_true_iff
  termSubBool termSubBool_eq_true_iff ResKStep ResKProof resKStepsValid
  resKStepsValid_isKDNF_inv dnfSize length_lt_dnfSize resKStepsSymbolSize
  length_le_resKStepsSymbolSize dnfSize_le_resKStepsSymbolSize resKSystem
  clauseToDNF)
open PNP.WeakAutomatabilityAndReflectionCore (codeVarCount codeIdxNat codeIdx
  codeIdxNat_lt codeIdxNat_div codeIdxNat_mod codeIdxNat_parity cnfCode
  cnfCode_codeIdx InputWire circuitSubst circuitSubst_eval circuitSubst_size
  circuitSubst_wf substAssign WeaklyAutomatable)

/-! ## Section 1: Term Enumeration, Extension Variables, and `k`-Extension Formula -/

/-- Find the first index of `x` in `xs` using `DecidableEq`. -/
private def findPos {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else findPos x ys + 1

private theorem findPos_lt_of_mem {α : Type} [DecidableEq α] {x : α} :
    ∀ {xs : List α}, x ∈ xs → findPos x xs < xs.length
  | [], h => by cases h
  | y :: ys, h => by
      dsimp only [findPos, List.length_cons]
      split_ifs with heq
      · exact Nat.zero_lt_succ _
      · rcases List.mem_cons.mp h with rfl | hys
        · exact absurd rfl heq
        · exact Nat.succ_lt_succ (findPos_lt_of_mem hys)

private theorem getElem?_findPos_of_mem {α : Type} [DecidableEq α] {x : α} :
    ∀ {xs : List α}, x ∈ xs → xs[findPos x xs]? = some x
  | [], h => by cases h
  | y :: ys, h => by
      dsimp only [findPos]
      split_ifs with heq
      · subst heq; rfl
      · rcases List.mem_cons.mp h with rfl | hys
        · exact absurd rfl heq
        · exact getElem?_findPos_of_mem hys

private theorem length_flatMap_le_mul {α β : Type} (xs : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hx := hB x List.mem_cons_self
      have hxs := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
      omega

/-- All `2 * n` propositional literals over `n` variables. -/
def allLits (n : Nat) : List (Lit n) :=
  (List.finRange n).flatMap fun v => [⟨v, true⟩, ⟨v, false⟩]

/-- Every literal over `n` variables belongs to `allLits n`. -/
theorem mem_allLits {n : Nat} (l : Lit n) : l ∈ allLits n := by
  refine List.mem_flatMap.mpr ⟨l.var, List.mem_finRange _, ?_⟩
  rcases l with ⟨v, (_ | _)⟩
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_self

/-- `allLits n` has exact length `2 * n`. -/
theorem allLits_length (n : Nat) : (allLits n).length = 2 * n := by
  dsimp only [allLits]
  have hm : ∀ (vs : List (Fin n)),
      (vs.flatMap fun v => ([⟨v, true⟩, ⟨v, false⟩] : List (Lit n))).length = 2 * vs.length := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_cons,
          List.length_nil, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  rw [hm, List.length_finRange]

/-- Enumeration of all `k`-DNF terms (literal lists of length at most `k`) over `n` variables. -/
def allTerms (k n : Nat) : List (ResKTerm n) :=
  match k with
  | 0 => [[]]
  | k' + 1 => [] :: (allLits n).flatMap fun l => (allTerms k' n).map fun t => l :: t

/-- The empty term belongs to `allTerms k n` for every `k` and `n`. -/
theorem nil_mem_allTerms (k n : Nat) : ([] : ResKTerm n) ∈ allTerms k n := by
  cases k <;> simp [allTerms]

/-- `allTerms k n` is always nonempty (`1 ≤ (allTerms k n).length`). -/
theorem one_le_allTerms_length (k n : Nat) : 1 ≤ (allTerms k n).length :=
  List.length_pos_of_mem (nil_mem_allTerms k n)

/-- Every term of length at most `k` belongs to `allTerms k n`. -/
theorem mem_allTerms_of_length_le :
    ∀ {k n : Nat} {t : ResKTerm n}, t.length ≤ k → t ∈ allTerms k n
  | 0, _, t, hlen => by
      cases t with
      | nil => exact List.mem_cons_self
      | cons _ _ => simp at hlen
  | k' + 1, n, t, hlen => by
      cases t with
      | nil => exact List.mem_cons_self
      | cons l t' =>
          refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l, mem_allLits l, ?_⟩)
          refine List.mem_map.mpr ⟨t', mem_allTerms_of_length_le ?_, rfl⟩
          simp only [List.length_cons] at hlen
          omega

/-- Every term in `allTerms k n` has length at most `k`. -/
theorem length_le_of_mem_allTerms :
    ∀ {k n : Nat} {t : ResKTerm n}, t ∈ allTerms k n → t.length ≤ k
  | 0, _, t, ht => by
      rcases List.mem_singleton.mp ht with rfl
      exact Nat.le_refl 0
  | k' + 1, n, t, ht => by
      rcases List.mem_cons.mp ht with rfl | hrest
      · exact Nat.zero_le _
      · obtain ⟨l, _, hmap⟩ := List.mem_flatMap.mp hrest
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hmap
        have ih := length_le_of_mem_allTerms ht'
        simp only [List.length_cons]
        omega

/-- Exponential-in-`k` / polynomial-in-`n` bound `(allTerms k n).length ≤ (2 * n + 1) ^ k`. -/
theorem allTerms_length_le (k n : Nat) : (allTerms k n).length ≤ (2 * n + 1) ^ k := by
  induction k with
  | zero => simp [allTerms]
  | succ k' ih =>
      dsimp only [allTerms]
      rw [List.length_cons]
      have hflat := length_flatMap_le_mul (allLits n)
        (fun l => (allTerms k' n).map fun t => l :: t) (allTerms k' n).length
        (fun _ _ => by rw [List.length_map])
      rw [allLits_length] at hflat
      have h1 : 1 ≤ (2 * n + 1) ^ k' := Nat.one_le_pow _ _ (by omega)
      have h2 : 2 * n * (allTerms k' n).length ≤ 2 * n * (2 * n + 1) ^ k' :=
        Nat.mul_le_mul_left _ ih
      have hpow : (2 * n + 1) ^ (k' + 1) = (2 * n + 1) ^ k' + 2 * n * (2 * n + 1) ^ k' := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.mul_comm ((2 * n + 1) ^ k')]
      omega

/-- Polynomial-in-`n` bound `(allTerms k n).length ≤ 2 ^ k * (n + 1) ^ k`. -/
theorem allTerms_length_poly (k n : Nat) : (allTerms k n).length ≤ 2 ^ k * (n + 1) ^ k := by
  have h1 := allTerms_length_le k n
  have h2 : (2 * n + 1) ^ k ≤ (2 * (n + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
  rw [Nat.mul_pow] at h2
  exact Nat.le_trans h1 h2

/-- The extension variable index in `Fin (n + (allTerms k n).length)` assigned to `t`. -/
def extVar (k : Nat) {n : Nat} (t : ResKTerm n) : Fin (n + (allTerms k n).length) :=
  if h : findPos t (allTerms k n) < (allTerms k n).length then
    ⟨n + findPos t (allTerms k n), Nat.add_lt_add_left h n⟩
  else
    ⟨n, Nat.lt_add_of_pos_right (one_le_allTerms_length k n)⟩

/-- For every `t ∈ allTerms k n`, `extVar k t` sits at `n + findPos t (allTerms k n)`. -/
theorem extVar_val_of_mem {k n : Nat} {t : ResKTerm n} (ht : t ∈ allTerms k n) :
    (extVar k t).val = n + findPos t (allTerms k n) := by
  have hlt := findPos_lt_of_mem ht
  simp [extVar, hlt]

/-- Every extension variable has index at least `n`. -/
theorem extVar_ge (k : Nat) {n : Nat} (t : ResKTerm n) : n ≤ (extVar k t).val := by
  dsimp only [extVar]
  split_ifs
  · exact Nat.le_add_right _ _
  · exact Nat.le_refl _

/-- `extVar k` is injective on `allTerms k n`. -/
theorem extVar_inj_of_mem {k n : Nat} {t₁ t₂ : ResKTerm n}
    (h₁ : t₁ ∈ allTerms k n) (h₂ : t₂ ∈ allTerms k n) (heq : extVar k t₁ = extVar k t₂) :
    t₁ = t₂ := by
  have hval : (extVar k t₁).val = (extVar k t₂).val := congrArg Fin.val heq
  rw [extVar_val_of_mem h₁, extVar_val_of_mem h₂] at hval
  have hpos : findPos t₁ (allTerms k n) = findPos t₂ (allTerms k n) := by omega
  have hg₁ := getElem?_findPos_of_mem h₁
  have hg₂ := getElem?_findPos_of_mem h₂
  rw [hpos] at hg₁
  rw [hg₁] at hg₂
  injection hg₂

/-- Lift an original literal over `n` variables into the extended variable space `n + T`. -/
def liftLit (k : Nat) {n : Nat} (l : Lit n) : Lit (n + (allTerms k n).length) :=
  ⟨⟨l.var.val, Nat.lt_of_lt_of_le l.var.isLt (Nat.le_add_right n _)⟩, l.sign⟩

/-- Lift a clause over `n` variables into the extended variable space `n + T`. -/
def liftClause (k : Nat) {n : Nat} (c : Clause n) : Clause (n + (allTerms k n).length) :=
  c.map (liftLit k)

/-- Translate a `Res(k)` DNF line into a clause of positive extension literals. -/
def transDNF (k : Nat) {n : Nat} (F : ResKDNF n) : Clause (n + (allTerms k n).length) :=
  F.map fun t => ⟨extVar k t, true⟩

/-- Translating the empty DNF yields the empty clause. -/
@[simp] theorem transDNF_nil (k n : Nat) : transDNF k ([] : ResKDNF n) = [] := rfl

/-- Translating a cons DNF prepends the positive extension literal of the head term. -/
@[simp] theorem transDNF_cons (k : Nat) {n : Nat} (t : ResKTerm n) (F : ResKDNF n) :
    transDNF k (t :: F) = ⟨extVar k t, true⟩ :: transDNF k F := rfl

/-- Translating a concatenation of DNFs distributes over `++`. -/
@[simp] theorem transDNF_append (k : Nat) {n : Nat} (F₁ F₂ : ResKDNF n) :
    transDNF k (F₁ ++ F₂) = transDNF k F₁ ++ transDNF k F₂ :=
  List.map_append

/-- A term `t ∈ F` gives rise to `⟨extVar k t, true⟩ ∈ transDNF k F`. -/
theorem mem_transDNF_of_mem {k n : Nat} {t : ResKTerm n} {F : ResKDNF n} (ht : t ∈ F) :
    ⟨extVar k t, true⟩ ∈ transDNF k F :=
  List.mem_map.mpr ⟨t, ht, rfl⟩

/-- `LitIn` clause for literal `l`: `¬l ∨ e_[l]`. -/
def extLitInClause (k : Nat) {n : Nat} (l : Lit n) : Clause (n + (allTerms k n).length) :=
  [negLit (liftLit k l), ⟨extVar k [l], true⟩]

/-- All `LitIn` extension clauses over `n` variables. -/
def extLitIn (k n : Nat) : CNF (n + (allTerms k n).length) :=
  (allLits n).map (extLitInClause k)

/-- `Sub` clause for terms `t` and `s`: `¬e_t ∨ e_s` (when `s ⊆ t`). -/
def extSubClause (k : Nat) {n : Nat} (t s : ResKTerm n) : Clause (n + (allTerms k n).length) :=
  [⟨extVar k t, false⟩, ⟨extVar k s, true⟩]

/-- All `Sub` extension clauses over `allTerms k n`. -/
def extSub (k n : Nat) : CNF (n + (allTerms k n).length) :=
  (allTerms k n).flatMap fun t =>
    ((allTerms k n).filter (fun s => termSubBool s t)).map (extSubClause k t)

/-- `Conj` clause for `t₁, t₂, t`: `¬e_{t₁} ∨ ¬e_{t₂} ∨ e_t`. -/
def extConjClause (k : Nat) {n : Nat} (t₁ t₂ t : ResKTerm n) :
    Clause (n + (allTerms k n).length) :=
  [⟨extVar k t₁, false⟩, ⟨extVar k t₂, false⟩, ⟨extVar k t, true⟩]

/-- All `Conj` extension clauses over `allTerms k n`. -/
def extConj (k n : Nat) : CNF (n + (allTerms k n).length) :=
  (allTerms k n).flatMap fun t₁ =>
    (allTerms k n).flatMap fun t₂ =>
      ((allTerms k n).filter fun t => t.all fun l => decide (l ∈ t₁) || decide (l ∈ t₂)).map
        (extConjClause k t₁ t₂)

/-- `Contra` clause for `t` and `l ∈ t`: `¬e_t ∨ ¬e_[¬l]`. -/
def extContraClause (k : Nat) {n : Nat} (t : ResKTerm n) (l : Lit n) :
    Clause (n + (allTerms k n).length) :=
  [⟨extVar k t, false⟩, ⟨extVar k [negLit l], false⟩]

/-- All `Contra` extension clauses over `allTerms k n`. -/
def extContra (k n : Nat) : CNF (n + (allTerms k n).length) :=
  (allTerms k n).flatMap fun t => t.map (extContraClause k t)

/-- The complete `k`-extension clause bank `ext k n`. -/
def ext (k n : Nat) : CNF (n + (allTerms k n).length) :=
  extLitIn k n ++ extSub k n ++ extConj k n ++ extContra k n

/-- The `k`-extension CNF formula `T_k(F) = F.map liftClause ++ ext k n`. -/
def kExtCNF (k : Nat) {n : Nat} (F : CNF n) : CNF (n + (allTerms k n).length) :=
  F.map (liftClause k) ++ ext k n

/-- Clause-count upper bound for `ext k n`: polynomial in `n` for fixed `k`. -/
theorem ext_length_le (k n : Nat) (hk : 1 ≤ k) :
    (ext k n).length ≤ (4 + k) * 2 ^ (3 * k) * (n + 1) ^ (3 * k) := by
  let T := (allTerms k n).length
  have hT : T ≤ 2 ^ k * (n + 1) ^ k := allTerms_length_poly k n
  have h1T : 1 ≤ T := one_le_allTerms_length k n
  have hlit : (extLitIn k n).length = 2 * n := by
    rw [extLitIn, List.length_map, allLits_length]
  have hsub : (extSub k n).length ≤ T * T := by
    refine length_flatMap_le_mul _ _ T fun t _ => ?_
    rw [List.length_map]
    exact List.length_filter_le _ _
  have hconj : (extConj k n).length ≤ T * (T * T) := by
    refine length_flatMap_le_mul _ _ (T * T) fun t₁ _ => ?_
    refine length_flatMap_le_mul _ _ T fun t₂ _ => ?_
    rw [List.length_map]
    exact List.length_filter_le _ _
  have hcontra : (extContra k n).length ≤ T * k := by
    refine length_flatMap_le_mul _ _ k fun t ht => ?_
    rw [List.length_map]
    exact length_le_of_mem_allTerms ht
  have hle_k : T ≤ T * T := Nat.le_mul_of_pos_right T h1T
  have hT2_T3 : T * T ≤ T * (T * T) := Nat.le_mul_of_pos_left _ h1T
  have hpowT : T * (T * T) ≤ 2 ^ (3 * k) * (n + 1) ^ (3 * k) := by
    have hmul := Nat.mul_le_mul hT (Nat.mul_le_mul hT hT)
    have ha : 2 ^ k * (n + 1) ^ k * (2 ^ k * (n + 1) ^ k * (2 ^ k * (n + 1) ^ k)) =
        2 ^ (3 * k) * (n + 1) ^ (3 * k) := by
      have h2 : 2 ^ k * (2 ^ k * 2 ^ k) = 2 ^ (3 * k) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      have hn : (n + 1) ^ k * ((n + 1) ^ k * (n + 1) ^ k) = (n + 1) ^ (3 * k) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      calc 2 ^ k * (n + 1) ^ k * (2 ^ k * (n + 1) ^ k * (2 ^ k * (n + 1) ^ k))
          = (2 ^ k * (2 ^ k * 2 ^ k)) * ((n + 1) ^ k * ((n + 1) ^ k * (n + 1) ^ k)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ = 2 ^ (3 * k) * (n + 1) ^ (3 * k) := by rw [h2, hn]
    omega
  have hn_pow : n ≤ 2 ^ (3 * k) * (n + 1) ^ (3 * k) := by
    have h1 : 1 ≤ 2 ^ (3 * k) := Nat.one_le_pow _ _ (by omega)
    have h2 : n + 1 ≤ (n + 1) ^ (3 * k) := by
      calc n + 1 = (n + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + 1) ^ (3 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n + 1 ≤ 2 ^ (3 * k) * (n + 1) ^ (3 * k) :=
      Nat.le_trans h2 (Nat.le_mul_of_pos_left _ h1)
    omega
  have hk_pow : T * k ≤ k * 2 ^ (3 * k) * (n + 1) ^ (3 * k) := by
    have hTk : T ≤ 2 ^ (3 * k) * (n + 1) ^ (3 * k) := Nat.le_trans hle_k (Nat.le_trans hT2_T3 hpowT)
    have := Nat.mul_le_mul_left k hTk
    calc T * k = k * T := Nat.mul_comm T k
      _ ≤ k * (2 ^ (3 * k) * (n + 1) ^ (3 * k)) := this
      _ = k * 2 ^ (3 * k) * (n + 1) ^ (3 * k) := (Nat.mul_assoc _ _ _).symm
  have hext : (ext k n).length =
      (extLitIn k n).length + (extSub k n).length +
      (extConj k n).length + (extContra k n).length := by
    simp only [ext, List.length_append]
  rw [hext, hlit]
  have h4k : (4 + k) * 2 ^ (3 * k) * (n + 1) ^ (3 * k) =
      4 * (2 ^ (3 * k) * (n + 1) ^ (3 * k)) + k * 2 ^ (3 * k) * (n + 1) ^ (3 * k) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 4]
  omega

/-! ## Section 2: Satisfiability Preservation under `k`-Extension -/

/-- Extend an assignment `α` on `n` variables to `n + T` variables by evaluating each term `t`. -/
def extendAssign (k : Nat) {n : Nat} (α : Assignment n) :
    Assignment (n + (allTerms k n).length) := fun v =>
  if h : v.val < n then α ⟨v.val, h⟩
  else match GetElem?.getElem? (allTerms k n) (v.val - n) with
    | some t => t.eval α
    | none => false

private theorem liftLit_eval_extendAssign (k : Nat) {n : Nat} (α : Assignment n) (l : Lit n) :
    (liftLit k l).eval (extendAssign k α) = l.eval α := by
  dsimp only [PNP.PigeonholeTreeResolution.Lit.eval, liftLit, extendAssign]
  split_ifs with h
  · rfl
  · exact absurd l.var.isLt h

private theorem extVar_eval_extendAssign {k n : Nat} (α : Assignment n) {t : ResKTerm n}
    (ht : t ∈ allTerms k n) : extendAssign k α (extVar k t) = t.eval α := by
  dsimp only [extendAssign]
  split_ifs with h
  · exact absurd h (Nat.not_lt.mpr (extVar_ge k t))
  · rw [extVar_val_of_mem ht, Nat.add_sub_cancel_left]
    change (match GetElem?.getElem? (allTerms k n) (findPos t (allTerms k n)) with
      | some t => t.eval α
      | none => false) = t.eval α
    rw [getElem?_findPos_of_mem ht]

/-- **Satisfiability preservation:** every model of `F` extends to a model of `kExtCNF k F`. -/
theorem kExtCNF_sat_of_sat {k n : Nat} (hk : 1 ≤ k) (F : CNF n) {α : Assignment n}
    (hα : F.eval α = true) : (kExtCNF k F).eval (extendAssign k α) = true := by
  rw [PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff]
  intro c hc
  rw [kExtCNF, List.mem_append] at hc
  rcases hc with hF | hext
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hF
    have hc₀_ev := (PNP.PigeonholeTreeResolution.CNF.eval_eq_true_iff F α).mp hα c₀ hc₀
    obtain ⟨l, hl, hlev⟩ := (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff c₀ α).mp hc₀_ev
    exact (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mpr
      ⟨liftLit k l, List.mem_map.mpr ⟨l, hl, rfl⟩, by rw [liftLit_eval_extendAssign, hlev]⟩
  · simp only [ext, List.mem_append] at hext
    rcases hext with ((hlit | hsub) | hconj) | hcontra
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hlit
      have hl_mem : [l] ∈ allTerms k n := mem_allTerms_of_length_le hk
      cases hlev : l.eval α with
      | false =>
          refine (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mpr
            ⟨negLit (liftLit k l), List.mem_cons_self, ?_⟩
          rw [PNP.ResKCoreAndHierarchy.Lit.eval_negLit, liftLit_eval_extendAssign, hlev]
          rfl
      | true =>
          refine (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mpr
            ⟨⟨extVar k [l], true⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          rw [PNP.PigeonholeTreeResolution.Lit.eval, extVar_eval_extendAssign α hl_mem]
          simpa using hlev
    · obtain ⟨t, ht, hmap⟩ := List.mem_flatMap.mp hsub
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmap
      obtain ⟨hs_mem, hsub_st⟩ := List.mem_filter.mp hs
      cases htev : t.eval α with
      | false =>
          refine (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mpr
            ⟨⟨extVar k t, false⟩, List.mem_cons_self, ?_⟩
          simp [PNP.PigeonholeTreeResolution.Lit.eval, extVar_eval_extendAssign α ht, htev]
      | true =>
          have hsev := PNP.ResKCoreAndHierarchy.ResKTerm.eval_of_sub
            (termSubBool_eq_true_iff.mp hsub_st) htev
          refine (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mpr
            ⟨⟨extVar k s, true⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          simp [PNP.PigeonholeTreeResolution.Lit.eval, extVar_eval_extendAssign α hs_mem, hsev]
    · obtain ⟨t₁, ht₁, h1⟩ := List.mem_flatMap.mp hconj
      obtain ⟨t₂, ht₂, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
      obtain ⟨ht_mem, htl⟩ := List.mem_filter.mp ht
      cases ht₁ev : t₁.eval α with
      | false =>
          refine (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mpr
            ⟨⟨extVar k t₁, false⟩, List.mem_cons_self, ?_⟩
          simp [PNP.PigeonholeTreeResolution.Lit.eval, extVar_eval_extendAssign α ht₁, ht₁ev]
      | true =>
          cases ht₂ev : t₂.eval α with
          | false =>
              refine (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mpr
                ⟨⟨extVar k t₂, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
              simp [PNP.PigeonholeTreeResolution.Lit.eval, extVar_eval_extendAssign α ht₂, ht₂ev]
          | true =>
              have htev : t.eval α = true := by
                rw [PNP.ResKCoreAndHierarchy.ResKTerm.eval_eq_true_iff] at ht₁ev ht₂ev ⊢
                intro l hl
                have hall := List.all_eq_true.mp htl l hl
                rcases Bool.or_eq_true _ _ |>.mp hall with h1' | h2'
                · exact ht₁ev l (of_decide_eq_true h1')
                · exact ht₂ev l (of_decide_eq_true h2')
              refine (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mpr
                ⟨⟨extVar k t, true⟩,
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
              simp [PNP.PigeonholeTreeResolution.Lit.eval, extVar_eval_extendAssign α ht_mem, htev]
    · obtain ⟨t, ht, hmap⟩ := List.mem_flatMap.mp hcontra
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hmap
      have hnl_mem : [negLit l] ∈ allTerms k n := mem_allTerms_of_length_le hk
      cases htev : t.eval α with
      | false =>
          refine (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mpr
            ⟨⟨extVar k t, false⟩, List.mem_cons_self, ?_⟩
          rw [PNP.PigeonholeTreeResolution.Lit.eval, extVar_eval_extendAssign α ht, htev]
          rfl
      | true =>
          have hl_ev : l.eval α = true :=
            (PNP.ResKCoreAndHierarchy.ResKTerm.eval_eq_true_iff t α).mp htev l hl
          have hnl_ev : PNP.ResKCoreAndHierarchy.ResKTerm.eval [negLit l] α = false := by
            simp [PNP.ResKCoreAndHierarchy.Lit.eval_negLit, hl_ev]
          refine (PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff _ _).mpr
            ⟨⟨extVar k [negLit l], false⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          rw [PNP.PigeonholeTreeResolution.Lit.eval, extVar_eval_extendAssign α hnl_mem, hnl_ev]
          rfl

/-! ## Section 3: Translating `Res(k)` Refutations to DAG Resolution over `kExtCNF` -/

/-- Reachability invariant: `lines` is the list of clauses produced by a valid `DAGResStep` trace. -/
def DAGReach {n : Nat} (cnf : CNF n) (lines : List (Clause n)) : Prop :=
  ∃ steps : List (DAGResStep n),
    dagStepsValid cnf [] steps = true ∧ steps.map DAGResStep.clause = lines

private theorem dagStepsValid_append_local {n : Nat} (cnf : CNF n)
    (prev : List (Clause n)) (s₁ s₂ : List (DAGResStep n)) :
    dagStepsValid cnf prev (s₁ ++ s₂) =
      (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [dagStepsValid]
  | cons s ss ih =>
      simp only [List.cons_append, List.map_cons, dagStepsValid, ih, Bool.and_assoc]
      congr 2
      rw [List.append_assoc, List.singleton_append]

private theorem dagReach_nil {n : Nat} (cnf : CNF n) : DAGReach cnf [] :=
  ⟨[], rfl, rfl⟩

private theorem dagReach_push {n : Nat} {cnf : CNF n} {lines : List (Clause n)}
    (h : DAGReach cnf lines) (s : DAGResStep n) (hv : s.isValid cnf lines = true) :
    DAGReach cnf (lines ++ [s.clause]) := by
  obtain ⟨steps, hval, hmap⟩ := h
  refine ⟨steps ++ [s], ?_, by simp [hmap]⟩
  rw [dagStepsValid_append_local, hval, Bool.true_and, List.nil_append, hmap]
  dsimp only [dagStepsValid]
  rw [hv]; rfl

private theorem dagReach_axiom {n : Nat} {cnf : CNF n} {lines : List (Clause n)}
    (h : DAGReach cnf lines) {c : Clause n} (hc : c ∈ cnf) :
    DAGReach cnf (lines ++ [c]) :=
  dagReach_push h (.axiomClause c) (decide_eq_true hc)

private theorem dagReach_weaken {n : Nat} {cnf : CNF n} {lines : List (Clause n)}
    (h : DAGReach cnf lines) {c₀ c : Clause n} (hc₀ : c₀ ∈ lines)
    (hsub : ∀ l ∈ c₀, l ∈ c) :
    DAGReach cnf (lines ++ [c]) := by
  refine dagReach_push h (.weaken (findPos c₀ lines) c) ?_
  dsimp only [DAGResStep.isValid]
  rw [getElem?_findPos_of_mem hc₀, List.all_eq_true]
  exact fun l hl => decide_eq_true (hsub l hl)

private theorem dagReach_resolve {n : Nat} {cnf : CNF n} {lines : List (Clause n)}
    (h : DAGReach cnf lines) (v : Fin n) {cL cR c : Clause n}
    (hcL : cL ∈ lines) (hcR : cR ∈ lines)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hsubL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hsubR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c) :
    DAGReach cnf (lines ++ [c]) := by
  refine dagReach_push h (.resolve v (findPos cL lines) (findPos cR lines) c) ?_
  dsimp only [DAGResStep.isValid]
  rw [getElem?_findPos_of_mem hcL, getElem?_findPos_of_mem hcR]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  exact ⟨⟨⟨hvL, hvR⟩, hsubL⟩, hsubR⟩

private theorem mem_extLitIn {k n : Nat} (l : Lit n) :
    extLitInClause k l ∈ ext k n := by
  simp only [ext, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨l, mem_allLits l, rfl⟩)))

private theorem mem_extSub {k n : Nat} {t s : ResKTerm n}
    (ht : t ∈ allTerms k n) (hs : s ∈ allTerms k n) (hsub : termSubBool s t = true) :
    extSubClause k t s ∈ ext k n := by
  simp only [ext, List.mem_append]
  refine Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨s, ?_, rfl⟩⟩)))
  exact List.mem_filter.mpr ⟨hs, hsub⟩

private theorem mem_extConj {k n : Nat} {t₁ t₂ t : ResKTerm n}
    (ht₁ : t₁ ∈ allTerms k n) (ht₂ : t₂ ∈ allTerms k n) (ht : t ∈ allTerms k n)
    (hl : t.all (fun l => decide (l ∈ t₁) || decide (l ∈ t₂)) = true) :
    extConjClause k t₁ t₂ t ∈ ext k n := by
  simp only [ext, List.mem_append]
  refine Or.inl (Or.inr (List.mem_flatMap.mpr ⟨t₁, ht₁, List.mem_flatMap.mpr ⟨t₂, ht₂, ?_⟩⟩))
  exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, hl⟩, rfl⟩

private theorem mem_extContra {k n : Nat} {t : ResKTerm n} {l : Lit n}
    (ht : t ∈ allTerms k n) (hl : l ∈ t) :
    extContraClause k t l ∈ ext k n := by
  simp only [ext, List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨l, hl, rfl⟩⟩)

private theorem translate_axiom_loop {k n : Nat} (F : CNF n) :
    ∀ (rest acc : Clause n) (lines : List (Clause (n + (allTerms k n).length))),
      DAGReach (kExtCNF k F) lines →
      (acc.map (fun l => ⟨extVar k [l], true⟩) ++ liftClause k rest) ∈ lines →
      ∃ extra : List (Clause (n + (allTerms k n).length)),
        DAGReach (kExtCNF k F) (lines ++ extra) ∧
        transDNF k (clauseToDNF (acc ++ rest)) ∈ lines ++ extra ∧
        extra.length ≤ 2 * rest.length
  | [], acc, lines, hreach, hmem => by
      refine ⟨[], by simpa using hreach, ?_, Nat.zero_le _⟩
      rw [List.append_nil, List.append_nil]
      dsimp only [transDNF, clauseToDNF]
      rw [List.map_map]
      simpa [Function.comp_def, liftClause] using hmem
  | l :: rest, acc, lines, hreach, hmem => by
      have hax_mem : extLitInClause k l ∈ kExtCNF k F :=
        List.mem_append_right _ (mem_extLitIn l)
      have hreach1 := dagReach_axiom hreach hax_mem
      let lines1 := lines ++ [extLitInClause k l]
      let cur := acc.map (fun l' => ⟨extVar k [l'], true⟩) ++ liftClause k (l :: rest)
      let nxt := (acc ++ [l]).map (fun l' => ⟨extVar k [l'], true⟩) ++ liftClause k rest
      have hcur_mem : cur ∈ lines1 := List.mem_append_left _ hmem
      have hl_ax_mem : extLitInClause k l ∈ lines1 := List.mem_append_right _ List.mem_cons_self
      have hnxl_eq : nxt =
          acc.map (fun l' => ⟨extVar k [l'], true⟩) ++
            (⟨extVar k [l], true⟩ :: liftClause k rest) := by
        simp [nxt, List.map_append, List.append_assoc]
      have hcur_eq : cur =
          acc.map (fun l' => ⟨extVar k [l'], true⟩) ++
            (liftLit k l :: liftClause k rest) := rfl
      have hreach2 : DAGReach (kExtCNF k F) (lines1 ++ [nxt]) := by
        cases hsign : l.sign with
        | true =>
            have hll : liftLit k l = ⟨(liftLit k l).var, true⟩ := by
              dsimp only [liftLit]; rw [hsign]
            have hneg : negLit (liftLit k l) = ⟨(liftLit k l).var, false⟩ := by
              dsimp only [negLit, liftLit]; rw [hsign]; rfl
            refine dagReach_resolve hreach1 (liftLit k l).var hcur_mem hl_ax_mem ?_ ?_ ?_ ?_
            · rw [hcur_eq, ← hll]
              exact List.mem_append_right _ List.mem_cons_self
            · dsimp only [extLitInClause]; rw [← hneg]
              exact List.mem_cons_self
            · intro lt hlt
              rw [hcur_eq, List.mem_append, List.mem_cons] at hlt
              rcases hlt with hacc | (rfl | htail)
              · exact Or.inr (hnxl_eq ▸ List.mem_append_left _ hacc)
              · exact Or.inl hll
              · exact Or.inr (hnxl_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ htail))
            · intro lt hlt
              rcases List.mem_cons.mp hlt with rfl | hrest
              · exact Or.inl hneg
              · obtain rfl := List.mem_singleton.mp hrest
                exact Or.inr (hnxl_eq ▸ List.mem_append_right _ List.mem_cons_self)
        | false =>
            have hll : liftLit k l = ⟨(liftLit k l).var, false⟩ := by
              dsimp only [liftLit]; rw [hsign]
            have hneg : negLit (liftLit k l) = ⟨(liftLit k l).var, true⟩ := by
              dsimp only [negLit, liftLit]; rw [hsign]; rfl
            refine dagReach_resolve hreach1 (liftLit k l).var hl_ax_mem hcur_mem ?_ ?_ ?_ ?_
            · dsimp only [extLitInClause]; rw [← hneg]
              exact List.mem_cons_self
            · rw [hcur_eq, ← hll]
              exact List.mem_append_right _ List.mem_cons_self
            · intro lt hlt
              rcases List.mem_cons.mp hlt with rfl | hrest
              · exact Or.inl hneg
              · obtain rfl := List.mem_singleton.mp hrest
                exact Or.inr (hnxl_eq ▸ List.mem_append_right _ List.mem_cons_self)
            · intro lt hlt
              rw [hcur_eq, List.mem_append, List.mem_cons] at hlt
              rcases hlt with hacc | (rfl | htail)
              · exact Or.inr (hnxl_eq ▸ List.mem_append_left _ hacc)
              · exact Or.inl hll
              · exact Or.inr (hnxl_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ htail))
      have hnxt_mem : nxt ∈ lines1 ++ [nxt] := List.mem_append_right _ List.mem_cons_self
      obtain ⟨extra', hreach', hmem', hlen'⟩ :=
        translate_axiom_loop F rest (acc ++ [l]) (lines1 ++ [nxt]) hreach2 hnxt_mem
      refine ⟨[extLitInClause k l, nxt] ++ extra', ?_, ?_, ?_⟩
      · simpa [lines1, List.append_assoc] using hreach'
      · simpa [lines1, List.append_assoc] using hmem'
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega

private theorem translate_weaken_loop {k n : Nat} (F : CNF n) (F' : ResKDNF n)
    (hF'K : isKDNF k F' = true) :
    ∀ (todo : ResKDNF n) (lines : List (Clause (n + (allTerms k n).length))),
      DAGReach (kExtCNF k F) lines →
      isKDNF k todo = true →
      (∀ t ∈ todo, ∃ s ∈ F', termSubBool s t = true) →
      (transDNF k F' ++ transDNF k todo) ∈ lines →
      ∃ extra : List (Clause (n + (allTerms k n).length)),
        DAGReach (kExtCNF k F) (lines ++ extra) ∧
        transDNF k F' ∈ lines ++ extra ∧
        extra.length ≤ 2 * todo.length
  | [], lines, hreach, _, _, hmem => by
      refine ⟨[], by simpa using hreach, ?_, Nat.zero_le _⟩
      simpa using hmem
  | t :: rest, lines, hreach, htodoK, hsub, hmem => by
      have ht_len : t.length ≤ k := isKDNF_eq_true_iff.mp htodoK t List.mem_cons_self
      have ht_all : t ∈ allTerms k n := mem_allTerms_of_length_le ht_len
      obtain ⟨s, hsF', hst⟩ := hsub t List.mem_cons_self
      have hs_len : s.length ≤ k := isKDNF_eq_true_iff.mp hF'K s hsF'
      have hs_all : s ∈ allTerms k n := mem_allTerms_of_length_le hs_len
      have hsub_mem : extSubClause k t s ∈ kExtCNF k F :=
        List.mem_append_right _ (mem_extSub ht_all hs_all hst)
      have hreach1 := dagReach_axiom hreach hsub_mem
      let lines1 := lines ++ [extSubClause k t s]
      let cur := transDNF k F' ++ transDNF k (t :: rest)
      let nxt := transDNF k F' ++ transDNF k rest
      have hcur_mem : cur ∈ lines1 := List.mem_append_left _ hmem
      have hax_mem : extSubClause k t s ∈ lines1 := List.mem_append_right _ List.mem_cons_self
      have hreach2 : DAGReach (kExtCNF k F) (lines1 ++ [nxt]) := by
        refine dagReach_resolve hreach1 (extVar k t) hcur_mem hax_mem ?_ ?_ ?_ ?_
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_cons_self
        · intro lt hlt
          dsimp only [cur] at hlt
          rw [transDNF_cons, List.mem_append, List.mem_cons] at hlt
          rcases hlt with hF | (rfl | hrest)
          · exact Or.inr (List.mem_append_left _ hF)
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_right _ hrest)
        · intro lt hlt
          rcases List.mem_cons.mp hlt with rfl | hrest
          · exact Or.inl rfl
          · obtain rfl := List.mem_singleton.mp hrest
            exact Or.inr (List.mem_append_left _ (mem_transDNF_of_mem hsF'))
      have hnxt_mem : nxt ∈ lines1 ++ [nxt] := List.mem_append_right _ List.mem_cons_self
      have hrestK : isKDNF k rest = true :=
        isKDNF_eq_true_iff.mpr fun u hu =>
          isKDNF_eq_true_iff.mp htodoK u (List.mem_cons_of_mem _ hu)
      obtain ⟨extra', hreach', hmem', hlen'⟩ :=
        translate_weaken_loop F F' hF'K rest (lines1 ++ [nxt]) hreach2 hrestK
          (fun u hu => hsub u (List.mem_cons_of_mem _ hu)) hnxt_mem
      refine ⟨[extSubClause k t s, nxt] ++ extra', ?_, ?_, ?_⟩
      · simpa [lines1, List.append_assoc] using hreach'
      · simpa [lines1, List.append_assoc] using hmem'
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega

private theorem translate_cut_loop {k n : Nat} (hk : 1 ≤ k) (F : CNF n) (t : ResKTerm n)
    (ht_len : t.length ≤ k) (F' : ResKDNF n) :
    ∀ (todo : ResKDNF n) (lines : List (Clause (n + (allTerms k n).length))),
      DAGReach (kExtCNF k F) lines →
      (∀ u ∈ todo, (∃ l ∈ t, u = [negLit l]) ∨ u ∈ F') →
      ((⟨extVar k t, false⟩ :: transDNF k F') ++ transDNF k todo) ∈ lines →
      ∃ extra : List (Clause (n + (allTerms k n).length)),
        DAGReach (kExtCNF k F) (lines ++ extra) ∧
        (⟨extVar k t, false⟩ :: transDNF k F') ∈ lines ++ extra ∧
        extra.length ≤ 2 * todo.length
  | [], lines, hreach, _, hmem => by
      refine ⟨[], by simpa using hreach, ?_, Nat.zero_le _⟩
      simpa using hmem
  | u :: rest, lines, hreach, hu_prop, hmem => by
      let base := (⟨extVar k t, false⟩ : Lit (n + (allTerms k n).length)) :: transDNF k F'
      let cur := base ++ transDNF k (u :: rest)
      let nxt := base ++ transDNF k rest
      by_cases huF : u ∈ F'
      · have hreach1 : DAGReach (kExtCNF k F) (lines ++ [nxt]) := by
          refine dagReach_weaken hreach hmem fun lt hlt => ?_
          change lt ∈ base ++ (⟨extVar k u, true⟩ :: transDNF k rest) at hlt
          rcases List.mem_append.mp hlt with hbase | hright
          · exact List.mem_append_left _ hbase
          · rcases List.mem_cons.mp hright with rfl | hrest
            · exact List.mem_append_left _ (List.mem_cons_of_mem _ (mem_transDNF_of_mem huF))
            · exact List.mem_append_right _ hrest
        have hnxt_mem : nxt ∈ lines ++ [nxt] := List.mem_append_right _ List.mem_cons_self
        obtain ⟨extra', hreach', hmem', hlen'⟩ :=
          translate_cut_loop hk F t ht_len F' rest (lines ++ [nxt]) hreach1
            (fun w hw => hu_prop w (List.mem_cons_of_mem _ hw)) hnxt_mem
        refine ⟨[nxt] ++ extra', ?_, ?_, ?_⟩
        · simpa [List.append_assoc] using hreach'
        · simpa [List.append_assoc] using hmem'
        · simp only [List.length_append, List.length_cons, List.length_nil]
          omega
      · have hu_lit : ∃ l ∈ t, u = [negLit l] := by
          rcases hu_prop u List.mem_cons_self with hlit | hF
          · exact hlit
          · exact absurd hF huF
        obtain ⟨l, hl, rfl⟩ := hu_lit
        have ht_all : t ∈ allTerms k n := mem_allTerms_of_length_le ht_len
        have hax_mem : extContraClause k t l ∈ kExtCNF k F :=
          List.mem_append_right _ (mem_extContra ht_all hl)
        have hreach1 := dagReach_axiom hreach hax_mem
        let lines1 := lines ++ [extContraClause k t l]
        have hcur_mem : cur ∈ lines1 := List.mem_append_left _ hmem
        have hax_in : extContraClause k t l ∈ lines1 := List.mem_append_right _ List.mem_cons_self
        have hreach2 : DAGReach (kExtCNF k F) (lines1 ++ [nxt]) := by
          refine dagReach_resolve hreach1 (extVar k [negLit l]) hcur_mem hax_in ?_ ?_ ?_ ?_
          · exact List.mem_append_right _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · intro lt hlt
            change lt ∈ base ++ (⟨extVar k [negLit l], true⟩ :: transDNF k rest) at hlt
            rcases List.mem_append.mp hlt with hbase | hright
            · exact Or.inr (List.mem_append_left _ hbase)
            · rcases List.mem_cons.mp hright with rfl | hrest
              · exact Or.inl rfl
              · exact Or.inr (List.mem_append_right _ hrest)
          · intro lt hlt
            rcases List.mem_cons.mp hlt with rfl | hrest
            · exact Or.inr (List.mem_append_left _ List.mem_cons_self)
            · obtain rfl := List.mem_singleton.mp hrest
              exact Or.inl rfl
        have hnxt_mem : nxt ∈ lines1 ++ [nxt] := List.mem_append_right _ List.mem_cons_self
        obtain ⟨extra', hreach', hmem', hlen'⟩ :=
          translate_cut_loop hk F t ht_len F' rest (lines1 ++ [nxt]) hreach2
            (fun w hw => hu_prop w (List.mem_cons_of_mem _ hw)) hnxt_mem
        refine ⟨[extContraClause k t l, nxt] ++ extra', ?_, ?_, ?_⟩
        · simpa [lines1, List.append_assoc] using hreach'
        · simpa [lines1, List.append_assoc] using hmem'
        · simp only [List.length_append, List.length_cons, List.length_nil]
          omega

private theorem translate_resKStep {k n : Nat} (hk : 1 ≤ k) (F : CNF n)
    {prev : List (ResKDNF n)} {lines : List (Clause (n + (allTerms k n).length))}
    (hreach : DAGReach (kExtCNF k F) lines)
    (hprevK : ∀ G ∈ prev, isKDNF k G = true)
    (hprevMem : ∀ G ∈ prev, transDNF k G ∈ lines)
    {s : ResKStep n} (hv : s.isValid k F prev = true)
    {maxG : Nat} (hmax : ∀ G ∈ prev, G.length ≤ maxG) :
    ∃ extra : List (Clause (n + (allTerms k n).length)),
      DAGReach (kExtCNF k F) (lines ++ extra) ∧
      transDNF k s.dnf ∈ lines ++ extra ∧
      extra.length ≤ 2 * s.dnf.length + 2 * maxG + 3 := by
  cases s with
  | axiomClause c =>
      dsimp only [ResKStep.isValid] at hv
      have hc : c ∈ F := of_decide_eq_true ((Bool.and_eq_true _ _).mp hv).2
      have hc_mem : liftClause k c ∈ kExtCNF k F :=
        List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      have hreach1 := dagReach_axiom hreach hc_mem
      have hstart : ([].map (fun l => ⟨extVar k [l], true⟩) ++ liftClause k c) ∈
          lines ++ [liftClause k c] :=
        List.mem_append_right _ List.mem_cons_self
      obtain ⟨extra', hreach', hmem', hlen'⟩ :=
        translate_axiom_loop F c [] (lines ++ [liftClause k c]) hreach1 hstart
      refine ⟨[liftClause k c] ++ extra', ?_, ?_, ?_⟩
      · simpa [List.append_assoc] using hreach'
      · simpa [ResKStep.dnf, List.append_assoc] using hmem'
      · have hcl : c.length = (clauseToDNF c).length := by simp [clauseToDNF]
        dsimp only [ResKStep.dnf]
        simp only [List.length_append, List.length_singleton]
        omega
  | weaken idx F' =>
      dsimp only [ResKStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          simp only [Bool.and_eq_true] at hv
          have hG_mem_prev : G ∈ prev := List.mem_of_getElem? hget
          have hG_K : isKDNF k G = true := hprevK G hG_mem_prev
          have hG_lines : transDNF k G ∈ lines := hprevMem G hG_mem_prev
          let start := transDNF k F' ++ transDNF k G
          have hreach1 : DAGReach (kExtCNF k F) (lines ++ [start]) := by
            refine dagReach_weaken hreach hG_lines fun lt hlt => ?_
            exact List.mem_append_right _ hlt
          have hstart_mem : start ∈ lines ++ [start] := List.mem_append_right _ List.mem_cons_self
          have hsub : ∀ t ∈ G, ∃ s ∈ F', termSubBool s t = true := fun t ht =>
            List.any_eq_true.mp (List.all_eq_true.mp hv.2 t ht)
          obtain ⟨extra', hreach', hmem', hlen'⟩ :=
            translate_weaken_loop F F' hv.1 G (lines ++ [start]) hreach1 hG_K hsub hstart_mem
          have hGlen : G.length ≤ maxG := hmax G hG_mem_prev
          refine ⟨[start] ++ extra', ?_, ?_, ?_⟩
          · simpa [List.append_assoc] using hreach'
          · simpa [ResKStep.dnf, List.append_assoc] using hmem'
          · simp only [List.length_append, List.length_singleton]
            omega
  | andIntro i₁ i₂ t₁ t₂ t F' =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hv
              obtain ⟨⟨⟨⟨⟨⟨hFK, ht₁G₁⟩, ht₂G₂⟩, htF'⟩, htl⟩, hG₁sub⟩, hG₂sub⟩ := hv
              have hG₁_mem := List.mem_of_getElem? h1
              have hG₂_mem := List.mem_of_getElem? h2
              have ht₁_all : t₁ ∈ allTerms k n :=
                mem_allTerms_of_length_le (isKDNF_eq_true_iff.mp (hprevK G₁ hG₁_mem) t₁ ht₁G₁)
              have ht₂_all : t₂ ∈ allTerms k n :=
                mem_allTerms_of_length_le (isKDNF_eq_true_iff.mp (hprevK G₂ hG₂_mem) t₂ ht₂G₂)
              have ht_all : t ∈ allTerms k n :=
                mem_allTerms_of_length_le (isKDNF_eq_true_iff.mp hFK t htF')
              have htl_all : t.all (fun l => decide (l ∈ t₁) || decide (l ∈ t₂)) = true :=
                List.all_eq_true.mpr fun l hl => by
                  rcases htl l hl with h | h
                  · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true h))
                  · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true h))
              have hax_mem : extConjClause k t₁ t₂ t ∈ kExtCNF k F :=
                List.mem_append_right _ (mem_extConj ht₁_all ht₂_all ht_all htl_all)
              have hreach1 := dagReach_axiom hreach hax_mem
              let lines1 := lines ++ [extConjClause k t₁ t₂ t]
              let mid := (⟨extVar k t₂, false⟩ : Lit (n + (allTerms k n).length)) :: transDNF k F'
              have hG₁_lines : transDNF k G₁ ∈ lines1 :=
                List.mem_append_left _ (hprevMem G₁ hG₁_mem)
              have hax_in : extConjClause k t₁ t₂ t ∈ lines1 :=
                List.mem_append_right _ List.mem_cons_self
              have hreach2 : DAGReach (kExtCNF k F) (lines1 ++ [mid]) := by
                refine dagReach_resolve hreach1 (extVar k t₁) hG₁_lines hax_in ?_ ?_ ?_ ?_
                · exact mem_transDNF_of_mem ht₁G₁
                · exact List.mem_cons_self
                · intro lt hlt
                  obtain ⟨s, hsG₁, rfl⟩ := List.mem_map.mp hlt
                  rcases hG₁sub s hsG₁ with rfl | hsF'
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_cons_of_mem _ (mem_transDNF_of_mem hsF'))
                · intro lt hlt
                  rcases List.mem_cons.mp hlt with rfl | hrest
                  · exact Or.inl rfl
                  · rcases List.mem_cons.mp hrest with rfl | hrest2
                    · exact Or.inr List.mem_cons_self
                    · obtain rfl := List.mem_singleton.mp hrest2
                      exact Or.inr (List.mem_cons_of_mem _ (mem_transDNF_of_mem htF'))
              let lines2 := lines1 ++ [mid]
              have hG₂_lines : transDNF k G₂ ∈ lines2 :=
                List.mem_append_left _ (List.mem_append_left _ (hprevMem G₂ hG₂_mem))
              have hmid_in : mid ∈ lines2 := List.mem_append_right _ List.mem_cons_self
              have hreach3 : DAGReach (kExtCNF k F) (lines2 ++ [transDNF k F']) := by
                refine dagReach_resolve hreach2 (extVar k t₂) hG₂_lines hmid_in ?_ ?_ ?_ ?_
                · exact mem_transDNF_of_mem ht₂G₂
                · exact List.mem_cons_self
                · intro lt hlt
                  obtain ⟨s, hsG₂, rfl⟩ := List.mem_map.mp hlt
                  rcases hG₂sub s hsG₂ with rfl | hsF'
                  · exact Or.inl rfl
                  · exact Or.inr (mem_transDNF_of_mem hsF')
                · intro lt hlt
                  rcases List.mem_cons.mp hlt with rfl | hrest
                  · exact Or.inl rfl
                  · exact Or.inr hrest
              refine ⟨[extConjClause k t₁ t₂ t, mid, transDNF k F'], ?_, ?_, ?_⟩
              · simpa [lines2, lines1, List.append_assoc] using hreach3
              · simp [ResKStep.dnf, lines2, lines1]
              · simp only [List.length_cons, List.length_nil]
                omega
  | cut i₁ i₂ t F' =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true, List.any_eq_true] at hv
              obtain ⟨⟨⟨_, ht_len⟩, hG₁sub⟩, hG₂sub⟩ := hv
              have hG₁_mem := List.mem_of_getElem? h1
              have hG₂_mem := List.mem_of_getElem? h2
              by_cases htG₁ : t ∈ G₁
              · let base := (⟨extVar k t, false⟩ : Lit (n + (allTerms k n).length)) :: transDNF k F'
                let start := base ++ transDNF k G₂
                have hreach1 : DAGReach (kExtCNF k F) (lines ++ [start]) := by
                  refine dagReach_weaken hreach (hprevMem G₂ hG₂_mem) fun lt hlt => ?_
                  exact List.mem_append_right _ hlt
                have hstart_mem : start ∈ lines ++ [start] :=
                  List.mem_append_right _ List.mem_cons_self
                have hu_prop : ∀ u ∈ G₂, (∃ l ∈ t, u = [negLit l]) ∨ u ∈ F' := fun u hu => by
                  rcases hG₂sub u hu with ⟨l, hl, rfl⟩ | hF'
                  · exact Or.inl ⟨l, hl, rfl⟩
                  · exact Or.inr hF'
                obtain ⟨extra', hreach2, hbase_mem, hlen'⟩ :=
                  translate_cut_loop hk F t ht_len F' G₂ (lines ++ [start]) hreach1 hu_prop hstart_mem
                have hG₁_in : transDNF k G₁ ∈ (lines ++ [start]) ++ extra' :=
                  List.mem_append_left _ (List.mem_append_left _ (hprevMem G₁ hG₁_mem))
                have hreach3 : DAGReach (kExtCNF k F)
                    (((lines ++ [start]) ++ extra') ++ [transDNF k F']) := by
                  refine dagReach_resolve hreach2 (extVar k t) hG₁_in hbase_mem ?_ ?_ ?_ ?_
                  · exact mem_transDNF_of_mem htG₁
                  · exact List.mem_cons_self
                  · intro lt hlt
                    obtain ⟨s, hsG₁, rfl⟩ := List.mem_map.mp hlt
                    rcases hG₁sub s hsG₁ with rfl | hsF'
                    · exact Or.inl rfl
                    · exact Or.inr (mem_transDNF_of_mem hsF')
                  · intro lt hlt
                    rcases List.mem_cons.mp hlt with rfl | hrest
                    · exact Or.inl rfl
                    · exact Or.inr hrest
                have hG₂len : G₂.length ≤ maxG := hmax G₂ hG₂_mem
                refine ⟨[start] ++ extra' ++ [transDNF k F'], ?_, ?_, ?_⟩
                · simpa [List.append_assoc] using hreach3
                · simp [ResKStep.dnf]
                · simp only [List.length_append, List.length_singleton]
                  omega
              · have hreach1 : DAGReach (kExtCNF k F) (lines ++ [transDNF k F']) := by
                  refine dagReach_weaken hreach (hprevMem G₁ hG₁_mem) fun lt hlt => ?_
                  obtain ⟨s, hsG₁, rfl⟩ := List.mem_map.mp hlt
                  rcases hG₁sub s hsG₁ with rfl | hsF'
                  · exact absurd hsG₁ htG₁
                  · exact mem_transDNF_of_mem hsF'
                refine ⟨[transDNF k F'], hreach1, ?_, ?_⟩
                · simp [ResKStep.dnf]
                · simp only [List.length_singleton]; omega

private theorem translate_resKSteps {k n : Nat} (hk : 1 ≤ k) (F : CNF n) (maxG : Nat) :
    ∀ (ss : List (ResKStep n)) (prev : List (ResKDNF n))
      (lines : List (Clause (n + (allTerms k n).length))),
      DAGReach (kExtCNF k F) lines →
      (∀ G ∈ prev, isKDNF k G = true) →
      (∀ G ∈ prev, transDNF k G ∈ lines) →
      (∀ G ∈ prev, G.length ≤ maxG) →
      (∀ s ∈ ss, s.dnf.length ≤ maxG) →
      resKStepsValid k F prev ss = true →
      ∃ extra : List (Clause (n + (allTerms k n).length)),
        DAGReach (kExtCNF k F) (lines ++ extra) ∧
        (∀ s ∈ ss, transDNF k s.dnf ∈ lines ++ extra) ∧
        extra.length ≤ ss.length * (4 * maxG + 3)
  | [], _, lines, hreach, _, _, _, _, _ =>
      ⟨[], by simpa using hreach, fun _ hs => False.elim (by cases hs), Nat.zero_le _⟩
  | s :: ss, prev, lines, hreach, hprevK, hprevMem, hmaxPrev, hmaxSS, hv => by
      simp only [resKStepsValid, Bool.and_eq_true] at hv
      have hsK : isKDNF k s.dnf = true := ResKStep.isKDNF_of_valid hv.1
      have hsLen : s.dnf.length ≤ maxG := hmaxSS s List.mem_cons_self
      obtain ⟨extra1, hreach1, hsMem1, hlen1⟩ :=
        translate_resKStep hk F hreach hprevK hprevMem hv.1 hmaxPrev
      have hprevK' : ∀ G ∈ prev ++ [s.dnf], isKDNF k G = true := fun G hG => by
        rcases List.mem_append.mp hG with h1 | h2
        · exact hprevK G h1
        · obtain rfl := List.mem_singleton.mp h2; exact hsK
      have hprevMem' : ∀ G ∈ prev ++ [s.dnf], transDNF k G ∈ lines ++ extra1 := fun G hG => by
        rcases List.mem_append.mp hG with h1 | h2
        · exact List.mem_append_left _ (hprevMem G h1)
        · obtain rfl := List.mem_singleton.mp h2; exact hsMem1
      have hmaxPrev' : ∀ G ∈ prev ++ [s.dnf], G.length ≤ maxG := fun G hG => by
        rcases List.mem_append.mp hG with h1 | h2
        · exact hmaxPrev G h1
        · obtain rfl := List.mem_singleton.mp h2; exact hsLen
      obtain ⟨extra2, hreach2, hsMem2, hlen2⟩ :=
        translate_resKSteps hk F maxG ss (prev ++ [s.dnf]) (lines ++ extra1)
          hreach1 hprevK' hprevMem' hmaxPrev' (fun s' hs' => hmaxSS s' (List.mem_cons_of_mem _ hs'))
          hv.2
      refine ⟨extra1 ++ extra2, ?_, fun s' hs' => ?_, ?_⟩
      · simpa [List.append_assoc] using hreach2
      · rcases List.mem_cons.mp hs' with rfl | hss
        · simpa [List.append_assoc] using List.mem_append_left extra2 hsMem1
        · simpa [List.append_assoc] using hsMem2 s' hss
      · rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

/-- **Polynomial proof translation (`Res(k) ↦ DAGRes` on `kExtCNF`):**
Every `ResKProof k F` translates into a `DAGResProof (kExtCNF k F)` of size
`≤ 4 * (π.symbolSize + 1) ^ 2`. -/
theorem resK_to_dagRes {k n : Nat} (hk : 1 ≤ k) {F : CNF n} (π : ResKProof k F) :
    ∃ δ : DAGResProof (kExtCNF k F), δ.size ≤ 4 * (π.symbolSize + 1) ^ 2 := by
  have hmax : ∀ s ∈ π.steps, s.dnf.length ≤ π.symbolSize := fun s hs => by
    have h1 : s.dnf.length < dnfSize s.dnf := length_lt_dnfSize s.dnf
    have h2 : dnfSize s.dnf ≤ resKStepsSymbolSize π.steps := dnfSize_le_resKStepsSymbolSize hs
    dsimp only [ResKProof.symbolSize]
    omega
  obtain ⟨extra, hreach, hmem, hlen⟩ :=
    translate_resKSteps hk F π.symbolSize π.steps [] []
      (dagReach_nil _) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      hmax π.valid
  have hlast_mem : transDNF k (π.steps.getLast π.nonempty).dnf ∈ [] ++ extra :=
    hmem (π.steps.getLast π.nonempty) (List.getLast_mem π.nonempty)
  rw [π.last_nil, transDNF_nil] at hlast_mem
  have hreach_fin : DAGReach (kExtCNF k F) (extra ++ [[]]) :=
    dagReach_weaken (by simpa using hreach) hlast_mem (fun _ h => by cases h)
  obtain ⟨steps, hval, hmap⟩ := hreach_fin
  have hne : steps ≠ [] := fun h => by
    have hl := congrArg List.length hmap
    simp [h] at hl
  have hlast : (steps.getLast hne).clause = [] := by
    have hl : (steps.map DAGResStep.clause).getLast (by simp [hne]) =
        (extra ++ [[]]).getLast (by simp) := by
      congr 1
    rw [List.getLast_map] at hl
    simpa using hl
  refine ⟨⟨steps, hval, hne, hlast⟩, ?_⟩
  have hsteps_len : steps.length = extra.length + 1 := by
    have hl := congrArg List.length hmap
    simpa using hl
  have hpi_len : π.steps.length ≤ π.symbolSize := by
    have h := length_le_resKStepsSymbolSize π.steps
    dsimp only [ResKProof.symbolSize]
    omega
  have hbound : π.steps.length * (4 * π.symbolSize + 3) + 1 ≤ 4 * (π.symbolSize + 1) ^ 2 := by
    have h1 : π.steps.length ≤ π.symbolSize + 1 := by omega
    have h2 : 4 * π.symbolSize + 3 ≤ 4 * (π.symbolSize + 1) := by omega
    have hmul := Nat.mul_le_mul h1 h2
    have hsq : 4 * (π.symbolSize + 1) ^ 2 = (π.symbolSize + 1) * (4 * (π.symbolSize + 1)) := by
      rw [Nat.pow_two]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hpos : 1 ≤ π.symbolSize + 1 := by omega
    nlinarith
  dsimp only [DAGResProof.size]
  omega

/-! ## Section 4: Input-Wire Substitution and Weak Automatability Transfer -/

/-- Input-wire substitution mapping code bits of `kExtCNF k F` (over `n + T` variables and
`m + |ext|` clauses) to code bits of `F` (over `n` variables and `m` clauses) and constants for the
fixed extension clauses `ext k n`. -/
def extCodeSubst (k n m : Nat) :
    Fin (codeVarCount (n + (allTerms k n).length) (m + (ext k n).length)) →
      InputWire (codeVarCount n m) := fun v =>
  let N := n + (allTerms k n).length
  let j := v.val / 2 / N
  let i := v.val / 2 % N
  let b := (v.val % 2 == 1)
  if h : j < m then
    if hi : i < n then
      .lit (codeIdx ⟨j, h⟩ ⟨i, hi⟩ b) true
    else
      .const false
  else
    have hN : 0 < N := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0)
      (Nat.le_trans (one_le_allTerms_length k n) (Nat.le_add_left _ _))
    .const (decide ((⟨⟨i, Nat.mod_lt _ hN⟩, b⟩ : Lit N) ∈ (ext k n).getD (j - m) []))

private theorem mem_liftClause_iff {k n : Nat} {c : Clause n}
    {i : Fin (n + (allTerms k n).length)} {b : Bool} :
    (⟨i, b⟩ : Lit (n + (allTerms k n).length)) ∈ liftClause k c ↔
      ∃ hi : i.val < n, (⟨⟨i.val, hi⟩, b⟩ : Lit n) ∈ c := by
  dsimp only [liftClause]
  rw [List.mem_map]
  constructor
  · rintro ⟨l, hl, heq⟩
    have hiv : (liftLit k l).var = i := congrArg Lit.var heq
    have hbs : (liftLit k l).sign = b := congrArg Lit.sign heq
    have hi : i.val < n := by
      have hval := congrArg Fin.val hiv
      dsimp only [liftLit] at hval
      rw [← hval]
      exact l.var.isLt
    refine ⟨hi, ?_⟩
    have hl_eq : l = ⟨⟨i.val, hi⟩, b⟩ := by
      cases l with
      | mk v s =>
          have hv : v = ⟨i.val, hi⟩ := Fin.ext (by
            have hval := congrArg Fin.val hiv
            dsimp only [liftLit] at hval
            exact hval)
          subst hv
          dsimp only [liftLit] at hbs
          subst hbs
          rfl
    exact hl_eq ▸ hl
  · rintro ⟨hi, hl⟩
    refine ⟨⟨⟨i.val, hi⟩, b⟩, hl, ?_⟩
    rfl

private theorem getD_kExtCNF_lt {k n m : Nat} {F : CNF n} (hm : F.length = m) {j : Nat}
    (hj : j < m) : (kExtCNF k F).getD j [] = liftClause k (F.getD j []) := by
  have hjF : j < F.length := hm ▸ hj
  have hjL : j < (F.map (liftClause k)).length := by simpa using hjF
  dsimp only [kExtCNF]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; exact Nat.lt_of_lt_of_le hjL (Nat.le_add_right _ _))]
  rw [List.getElem_append_left hjL, List.getElem_map, List.getD_eq_getElem _ _ hjF]

private theorem getD_kExtCNF_ge {k n m : Nat} {F : CNF n} (hm : F.length = m) {j : Nat}
    (hj : ¬ j < m) : (kExtCNF k F).getD j [] = (ext k n).getD (j - m) [] := by
  have hlen : (F.map (liftClause k)).length = m := by simp [hm]
  have hge : m ≤ j := Nat.le_of_not_lt hj
  dsimp only [kExtCNF]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (hlen ▸ hge), hlen]

/-- **Code-equivalence lemma:** substituting `extCodeSubst k n m` on `cnfCode F m` computes the
exact bit code of `kExtCNF k F`. -/
theorem substAssign_extCodeSubst (k : Nat) {n m : Nat} (F : CNF n) (hm : F.length = m) :
    substAssign (extCodeSubst k n m) (cnfCode F m) =
      cnfCode (kExtCNF k F) (m + (ext k n).length) := by
  funext v
  have hN : 0 < n + (allTerms k n).length := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0)
    (Nat.le_trans (one_le_allTerms_length k n) (Nat.le_add_left _ _))
  dsimp only [substAssign, extCodeSubst, cnfCode]
  simp only [hN, ↓reduceDIte]
  by_cases hj : v.val / 2 / (n + (allTerms k n).length) < m
  · simp only [hj, ↓reduceDIte]
    by_cases hi : v.val / 2 % (n + (allTerms k n).length) < n
    · simp only [hi, ↓reduceDIte, InputWire.eval]
      rw [cnfCode_codeIdx, getD_kExtCNF_lt hm hj]
      cases hmem : decide ((⟨⟨v.val / 2 % (n + (allTerms k n).length), hi⟩,
          v.val % 2 == 1⟩ : Lit n) ∈ F.getD (v.val / 2 / (n + (allTerms k n).length)) []) with
      | true =>
          have h1 : (⟨⟨v.val / 2 % (n + (allTerms k n).length), hi⟩, v.val % 2 == 1⟩ : Lit n) ∈
              F.getD (v.val / 2 / (n + (allTerms k n).length)) [] :=
            of_decide_eq_true hmem
          have h2 : (⟨⟨v.val / 2 % (n + (allTerms k n).length), Nat.mod_lt _ hN⟩,
              v.val % 2 == 1⟩ : Lit (n + (allTerms k n).length)) ∈
              liftClause k (F.getD (v.val / 2 / (n + (allTerms k n).length)) []) :=
            mem_liftClause_iff.mpr ⟨hi, h1⟩
          rw [decide_eq_true h2]
          rfl
      | false =>
          have h1 : ¬ ((⟨⟨v.val / 2 % (n + (allTerms k n).length), hi⟩,
              v.val % 2 == 1⟩ : Lit n) ∈ F.getD (v.val / 2 / (n + (allTerms k n).length)) []) := by
            intro hmem'
            rw [decide_eq_true hmem'] at hmem
            cases hmem
          have h2 : ¬ ((⟨⟨v.val / 2 % (n + (allTerms k n).length), Nat.mod_lt _ hN⟩,
              v.val % 2 == 1⟩ : Lit (n + (allTerms k n).length)) ∈
              liftClause k (F.getD (v.val / 2 / (n + (allTerms k n).length)) [])) := by
            intro hmem'
            obtain ⟨_, hmem''⟩ := mem_liftClause_iff.mp hmem'
            exact h1 hmem''
          rw [decide_eq_false h2]
          rfl
    · simp only [hi, ↓reduceDIte, InputWire.eval, getD_kExtCNF_lt hm hj]
      have h2 : ¬ ((⟨⟨v.val / 2 % (n + (allTerms k n).length), Nat.mod_lt _ hN⟩,
          v.val % 2 == 1⟩ : Lit (n + (allTerms k n).length)) ∈
          liftClause k (F.getD (v.val / 2 / (n + (allTerms k n).length)) [])) := by
        intro hmem'
        obtain ⟨hi', _⟩ := mem_liftClause_iff.mp hmem'
        exact hi hi'
      rw [decide_eq_false h2]
  · simp only [hj, ↓reduceDIte, InputWire.eval, getD_kExtCNF_ge hm hj]

/-- **Atserias–Bonet `k`-extension theorem (*ICALP 2002* / *Information and Computation* 2004):**
If general DAG Resolution is weakly automatable, then `Res(k)` (`resKSystem k`) is weakly
automatable for every `k ≥ 1`. -/
theorem weaklyAutomatable_resK_of_dagRes (k : Nat) (hk : 1 ≤ k) :
    WeaklyAutomatable dagResSystem → WeaklyAutomatable (resKSystem k) := by
  intro hWA
  obtain ⟨cD, dD, hD⟩ := hWA
  let C := (4 + k) * 2 ^ (3 * k) + 2 ^ k + 7
  refine ⟨cD * C ^ dD, 3 * k * dD, fun n m s => ?_⟩
  let T := (allTerms k n).length
  let M := (ext k n).length
  let s' := 4 * (s + 1) ^ 2
  obtain ⟨D, hWF, hsz, hsat, href⟩ := hD (n + T) (m + M) s'
  let σ := extCodeSubst k n m
  refine ⟨circuitSubst D σ, circuitSubst_wf hWF σ, ?_, ?_, ?_⟩
  · have hT : T ≤ 2 ^ k * (n + 1) ^ k := allTerms_length_poly k n
    have hM : M ≤ (4 + k) * 2 ^ (3 * k) * (n + 1) ^ (3 * k) := ext_length_le k n hk
    let X := n + m + s + 1
    have hX : 1 ≤ X := by dsimp only [X]; omega
    have hpow_k : (n + 1) ^ k ≤ X ^ (3 * k) := by
      have h1 : (n + 1) ^ k ≤ X ^ k := Nat.pow_le_pow_left (by dsimp only [X]; omega) k
      have h2 : X ^ k ≤ X ^ (3 * k) := Nat.pow_le_pow_right hX (by omega)
      exact Nat.le_trans h1 h2
    have hpow_3k : (n + 1) ^ (3 * k) ≤ X ^ (3 * k) :=
      Nat.pow_le_pow_left (by dsimp only [X]; omega) (3 * k)
    have hpow_1 : X ≤ X ^ (3 * k) := by
      calc X = X ^ 1 := (Nat.pow_one X).symm
        _ ≤ X ^ (3 * k) := Nat.pow_le_pow_right hX (by omega)
    have hpow_2 : (s + 1) ^ 2 ≤ X ^ (3 * k) := by
      have h1 : (s + 1) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by dsimp only [X]; omega) 2
      have h2 : X ^ 2 ≤ X ^ (3 * k) := Nat.pow_le_pow_right hX (by omega)
      exact Nat.le_trans h1 h2
    have hT_bound : T ≤ 2 ^ k * X ^ (3 * k) :=
      Nat.le_trans hT (Nat.mul_le_mul_left _ hpow_k)
    have hM_bound : M ≤ (4 + k) * 2 ^ (3 * k) * X ^ (3 * k) :=
      Nat.le_trans hM (Nat.mul_le_mul_left _ hpow_3k)
    have hs'_bound : s' ≤ 4 * X ^ (3 * k) := Nat.mul_le_mul_left 4 hpow_2
    have h1_bound : 1 ≤ X ^ (3 * k) := Nat.one_le_pow _ _ hX
    have hsum : (n + T) + (m + M) + s' + 1 ≤ C * X ^ (3 * k) := by
      have hnm : n + m + 1 ≤ X := by dsimp only [X]; omega
      have hnm' : n + m + 1 ≤ X ^ (3 * k) := Nat.le_trans hnm hpow_1
      have hC_eq : C * X ^ (3 * k) =
          (4 + k) * 2 ^ (3 * k) * X ^ (3 * k) + 2 ^ k * X ^ (3 * k) + 7 * X ^ (3 * k) := by
        dsimp only [C]
        rw [Nat.add_mul, Nat.add_mul]
      omega
    have hpow := Nat.pow_le_pow_left hsum dD
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    calc (circuitSubst D σ).size = D.size := circuitSubst_size D σ
      _ ≤ cD * ((n + T) + (m + M) + s' + 1) ^ dD := hsz
      _ ≤ cD * (C ^ dD * X ^ (3 * k * dD)) := Nat.mul_le_mul_left cD hpow
      _ = cD * C ^ dD * X ^ (3 * k * dD) := (Nat.mul_assoc _ _ _).symm
  · intro F hm ⟨α, hα⟩
    rw [circuitSubst_eval, substAssign_extCodeSubst k F hm]
    refine hsat (kExtCNF k F) ?_ ⟨extendAssign k α, kExtCNF_sat_of_sat hk F hα⟩
    simp [kExtCNF, hm, M]
  · intro F hm π hπ
    rw [circuitSubst_eval, substAssign_extCodeSubst k F hm]
    obtain ⟨δ, hδ⟩ := resK_to_dagRes hk π
    refine href (kExtCNF k F) (by simp [kExtCNF, hm, M]) δ ?_
    have hpi' : (π.symbolSize + 1) ^ 2 ≤ (s + 1) ^ 2 :=
      Nat.pow_le_pow_left (Nat.succ_le_succ hπ) 2
    exact Nat.le_trans hδ (Nat.mul_le_mul_left 4 hpi')


/-! ## Section 4: Reflection Ladder, Exact Equivalence, and `AC⁰`-Frege Collapse -/

section WeakAutomatabilityEquivalence

open PNP.DAGResolutionWidthSize (dedupLits mem_dedupLits clauseWidth clauseWidth_le_two_mul)
open PNP.BoundedDepthFregeAndInterpolation (AdmitsPolyFeasibleInterpolation)
open PNP.BussFregePHP (cnfSize)
open PNP.ResKCoreAndHierarchy (dagRes_to_res1_poly dagRes_to_res1_poly_symbolSize
  resK_p_simulates_le resK_p_simulates_in_ac0Frege)
open PNP.ParisWilkieAC0FregeIndependence (ac0PKFregeSystem)
open PNP.WeakAutomatabilityAndReflectionCore (short_reflection_plus_feasible_interp_implies_weaklyAutomatable
  feasibleInterpolation_of_weaklyAutomatable_resK feasibleInterpolation_of_pSimulates_resK)
open PNP.Res2ProvesResolutionReflection (resKReflectionSplit resKSucc_proves_resK_reflection_poly
  dagResReflectionSplit res2_proves_dagRes_reflection_poly)

private def dedupCNF {n : Nat} (F : CNF n) : CNF n :=
  F.map dedupLits

private theorem dedupCNF_length {n : Nat} (F : CNF n) : (dedupCNF F).length = F.length :=
  List.length_map _

private theorem dedupClause_eval {n : Nat} (c : Clause n) (α : Assignment n) :
    PNP.PigeonholeTreeResolution.Clause.eval (dedupLits c) α =
      PNP.PigeonholeTreeResolution.Clause.eval c α := by
  apply Bool.eq_iff_iff.mpr
  simp only [PNP.PigeonholeTreeResolution.Clause.eval_eq_true_iff]
  exact ⟨fun ⟨l, hl, hlt⟩ => ⟨l, mem_dedupLits.mp hl, hlt⟩,
    fun ⟨l, hl, hlt⟩ => ⟨l, mem_dedupLits.mpr hl, hlt⟩⟩

private theorem dedupCNF_eval {n : Nat} (F : CNF n) (α : Assignment n) :
    (dedupCNF F).eval α = F.eval α := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      show PNP.PigeonholeTreeResolution.CNF.eval (dedupLits c :: dedupCNF cs) α =
        PNP.PigeonholeTreeResolution.CNF.eval (c :: cs) α
      simp only [PNP.PigeonholeTreeResolution.CNF.eval, List.all_cons]
      rw [dedupClause_eval]
      exact congrArg (_ && ·) ih

private theorem getD_dedupCNF {n : Nat} (F : CNF n) (j : Nat) :
    (dedupCNF F).getD j [] = dedupLits (F.getD j []) := by
  induction F generalizing j with
  | nil => cases j <;> rfl
  | cons c cs ih =>
      cases j with
      | zero => rfl
      | succ j' => simpa [dedupCNF] using ih j'

private theorem cnfCode_dedupCNF {n m : Nat} (F : CNF n) :
    cnfCode (dedupCNF F) m = cnfCode F m := by
  funext v
  unfold cnfCode
  split_ifs with hn
  · rw [getD_dedupCNF]
    exact decide_eq_decide.mpr mem_dedupLits
  · rfl

private theorem cnfSize_dedupCNF_le {n : Nat} (F : CNF n) :
    cnfSize (dedupCNF F) ≤ F.length * (2 * n + 1) := by
  induction F with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
      have hw : (dedupLits c).length ≤ 2 * n := clauseWidth_le_two_mul c
      change (dedupLits c).length + 1 + cnfSize (dedupCNF cs) ≤
        (cs.length + 1) * (2 * n + 1)
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem forall₂_append {α : Type} {R : α → α → Prop} {l₁ l₂ r₁ r₂ : List α}
    (h1 : List.Forall₂ R l₁ l₂) (h2 : List.Forall₂ R r₁ r₂) :
    List.Forall₂ R (l₁ ++ r₁) (l₂ ++ r₂) := by
  induction h1 with
  | nil => simpa using h2
  | cons h _ ih => exact List.Forall₂.cons h ih

private theorem forall₂_getElem? {α : Type} {R : α → α → Prop} {l₁ l₂ : List α}
    (hrel : List.Forall₂ R l₁ l₂) (idx : Nat) :
    match l₁[idx]?, l₂[idx]? with
    | some c, some c' => R c c'
    | none, none => True
    | _, _ => False := by
  induction idx generalizing l₁ l₂ with
  | zero => cases hrel <;> simp [*]
  | succ idx ih =>
      cases hrel with
      | nil => simp
      | cons _ hrest => simpa using ih hrest

private def dedupDAGStep {n : Nat} : DAGResStep n → DAGResStep n
  | .axiomClause c => .axiomClause (dedupLits c)
  | .weaken idx c => .weaken idx c
  | .resolve v iL iR c => .resolve v iL iR c

private theorem mem_dedupDAGStep_clause_iff {n : Nat} (s : DAGResStep n) (lt : Lit n) :
    lt ∈ (dedupDAGStep s).clause ↔ lt ∈ s.clause := by
  cases s with
  | axiomClause c => simpa [dedupDAGStep, DAGResStep.clause] using mem_dedupLits
  | weaken _ _ | resolve _ _ _ _ => rfl

private theorem dedupDAGSteps_valid {n : Nat} (F : CNF n) :
    ∀ (ss : List (DAGResStep n)) (prev prev' : List (Clause n)),
      List.Forall₂ (fun c c' => ∀ lt, lt ∈ c ↔ lt ∈ c') prev prev' →
      dagStepsValid F prev ss = true →
      dagStepsValid (dedupCNF F) prev' (ss.map dedupDAGStep) = true
  | [], _, _, _, _ => rfl
  | s :: ss, prev, prev', hrel, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have hstep : (dedupDAGStep s).isValid (dedupCNF F) prev' = true := by
        cases s with
        | axiomClause c =>
            have hc : c ∈ F := of_decide_eq_true hv.1
            exact decide_eq_true (List.mem_map.mpr ⟨c, hc, rfl⟩)
        | weaken idx c =>
            dsimp only [DAGResStep.isValid, dedupDAGStep] at hv ⊢
            have hg := forall₂_getElem? hrel idx
            cases h0 : prev[idx]? with
            | none => simp [h0] at hv
            | some c0 =>
                rw [h0] at hv hg
                cases h0' : prev'[idx]? with
                | none => simp [h0'] at hg
                | some c0' =>
                    rw [h0'] at hg
                    simp only [List.all_eq_true, decide_eq_true_eq] at hv ⊢
                    intro lt hlt
                    exact hv.1 lt ((hg lt).mpr hlt)
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid, dedupDAGStep] at hv ⊢
            have hgL := forall₂_getElem? hrel iL
            have hgR := forall₂_getElem? hrel iR
            cases hL : prev[iL]? with
            | none => simp [hL] at hv
            | some cL =>
                rw [hL] at hv hgL
                cases hR : prev[iR]? with
                | none => simp [hR] at hv
                | some cR =>
                    rw [hR] at hv hgR
                    cases hL' : prev'[iL]? with
                    | none => simp [hL'] at hgL
                    | some cL' =>
                        rw [hL'] at hgL
                        cases hR' : prev'[iR]? with
                        | none => simp [hR'] at hgR
                        | some cR' =>
                            rw [hR'] at hgR
                            simp only [Bool.and_eq_true, decide_eq_true_eq,
                              List.all_eq_true, Bool.or_eq_true] at hv ⊢
                            refine ⟨⟨⟨(hgL _).mp hv.1.1.1.1, (hgR _).mp hv.1.1.1.2⟩,
                              fun lt hlt => hv.1.1.2 lt ((hgL lt).mpr hlt)⟩,
                              fun lt hlt => hv.1.2 lt ((hgR lt).mpr hlt)⟩
      have hrel' : List.Forall₂ (fun c c' => ∀ lt, lt ∈ c ↔ lt ∈ c')
          (prev ++ [s.clause]) (prev' ++ [(dedupDAGStep s).clause]) :=
        forall₂_append hrel (List.Forall₂.cons
          (fun lt => (mem_dedupDAGStep_clause_iff s lt).symm) List.Forall₂.nil)
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
      exact ⟨hstep, dedupDAGSteps_valid F ss _ _ hrel' hv.2⟩

private def dedupDAGProof {n : Nat} {F : CNF n} (δ : DAGResProof F) :
    DAGResProof (dedupCNF F) where
  steps := δ.steps.map dedupDAGStep
  valid := dedupDAGSteps_valid F δ.steps [] [] List.Forall₂.nil δ.valid
  nonempty := fun h => δ.nonempty (List.map_eq_nil_iff.mp h)
  last_nil := by
    have hlast : (δ.steps.map dedupDAGStep).getLast (fun h => δ.nonempty (List.map_eq_nil_iff.mp h)) =
        dedupDAGStep (δ.steps.getLast δ.nonempty) :=
      List.getLast_map (f := dedupDAGStep) (fun h => δ.nonempty (List.map_eq_nil_iff.mp h))
    rw [hlast]
    have hnil := δ.last_nil
    cases hst : δ.steps.getLast δ.nonempty with
    | axiomClause c =>
        rw [hst] at hnil
        dsimp only [DAGResStep.clause] at hnil
        subst hnil
        rfl
    | weaken idx c =>
        rw [hst] at hnil
        exact hnil
    | resolve v iL iR c =>
        rw [hst] at hnil
        exact hnil

/-- **`Res(k + 1)` feasible interpolation yields weak automatability of `Res(k)`:**
by Pudlák's (*JSL* 2003) reflection–interpolation bridge applied to the explicit polynomial-size
`Res(k + 1)` refutation of `resKReflectionSplit k hk`. -/
theorem resKSucc_feasible_interp_implies_weaklyAutomatable_resK (k : Nat) (hk : 1 ≤ k) :
    AdmitsPolyFeasibleInterpolation (resKSystem (k + 1)) → WeaklyAutomatable (resKSystem k) :=
  fun hFI => short_reflection_plus_feasible_interp_implies_weaklyAutomatable
    hFI (resKReflectionSplit k hk) (resKSucc_proves_resK_reflection_poly k hk)

/-- **Atserias–Bonet reflection-to-weak-automatability bridge:** if `Res(2)` admits polynomial
feasible interpolation, then general DAG Resolution (`dagResSystem`) is weakly automatable. -/
theorem res2_feasible_interp_implies_weaklyAutomatable_dagRes :
    AdmitsPolyFeasibleInterpolation (resKSystem 2) → WeaklyAutomatable dagResSystem :=
  fun hFI => short_reflection_plus_feasible_interp_implies_weaklyAutomatable
    hFI dagResReflectionSplit res2_proves_dagRes_reflection_poly

/-- **Base equivalence direction (`Res(1)` to `DAGRes`):** weak automatability of `Res(1)` implies
weak automatability of `dagResSystem` by deduplicating clauses in `F` to bound `cnfSize` within
`m * (2n + 1)` while preserving `cnfCode`, satisfiability, and `DAGResProof` size. -/
theorem weaklyAutomatable_dagRes_of_res1 :
    WeaklyAutomatable (resKSystem 1) → WeaklyAutomatable dagResSystem := by
  rintro ⟨cR, dR, hR⟩
  refine ⟨cR * 16 ^ dR, 3 * dR, fun n m s => ?_⟩
  let X := n + m + s + 1
  let s' := 15 * X ^ 3
  obtain ⟨D, hWF, hsz, hsat, href⟩ := hR n m s'
  refine ⟨D, hWF, ?_, ?_, ?_⟩
  · have hX : 1 ≤ X := by dsimp only [X]; omega
    have hX3 : n + m + 1 ≤ X ^ 3 := by
      have hn : n + m + 1 ≤ X := by dsimp only [X]; omega
      calc n + m + 1 ≤ X ^ 1 := by simpa using hn
        _ ≤ X ^ 3 := Nat.pow_le_pow_right hX (by omega)
    have hsum : n + m + s' + 1 ≤ 16 * X ^ 3 := by dsimp only [s']; omega
    have hpow := Nat.pow_le_pow_left hsum dR
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    calc D.size ≤ cR * (n + m + s' + 1) ^ dR := hsz
      _ ≤ cR * (16 ^ dR * X ^ (3 * dR)) := Nat.mul_le_mul_left cR hpow
      _ = cR * 16 ^ dR * X ^ (3 * dR) := (Nat.mul_assoc _ _ _).symm
  · intro F hm ⟨α, hα⟩
    rw [← cnfCode_dedupCNF F]
    refine hsat (dedupCNF F) (by rw [dedupCNF_length, hm]) ⟨α, ?_⟩
    rw [dedupCNF_eval]
    exact hα
  · intro F hm δ hδ
    rw [← cnfCode_dedupCNF F]
    let δ' := dedupDAGProof δ
    let π := dagRes_to_res1_poly δ'
    refine href (dedupCNF F) (by rw [dedupCNF_length, hm]) π ?_
    have hδsz : δ'.size ≤ s := by
      dsimp only [δ', dedupDAGProof, DAGResProof.size]
      rw [List.length_map]
      exact hδ
    have hc : cnfSize (dedupCNF F) ≤ m * (2 * n + 1) := by
      rw [← hm]; exact cnfSize_dedupCNF_le F
    have hpi := dagRes_to_res1_poly_symbolSize δ'
    have hX : 1 ≤ X := by dsimp only [X]; omega
    have hmn : m * n ≤ X ^ 2 := by
      have hmX : m ≤ X := by dsimp only [X]; omega
      have hnX : n ≤ X := by dsimp only [X]; omega
      calc m * n ≤ X * X := Nat.mul_le_mul hmX hnX
        _ = X ^ 2 := (Nat.pow_two X).symm
    have hX2 : X ≤ X ^ 2 := by
      calc X = X ^ 1 := (Nat.pow_one X).symm
        _ ≤ X ^ 2 := Nat.pow_le_pow_right hX (by omega)
    have hmX : m ≤ X := by dsimp only [X]; omega
    have hnX : n ≤ X := by dsimp only [X]; omega
    have hpoly_eq : 2 * (m * (2 * n + 1)) + 8 * n + 2 = 4 * (m * n) + 2 * m + 8 * n + 2 := by
      ring
    have hsub : 2 * cnfSize (dedupCNF F) + 8 * n + 2 ≤ 14 * X ^ 2 := by
      have h1 : 2 * cnfSize (dedupCNF F) ≤ 2 * (m * (2 * n + 1)) := Nat.mul_le_mul_left 2 hc
      omega
    have hsX : δ'.size ≤ X := by dsimp only [X]; omega
    have hprod : δ'.size * (2 * cnfSize (dedupCNF F) + 8 * n + 2) ≤ 14 * X ^ 3 := by
      calc δ'.size * (2 * cnfSize (dedupCNF F) + 8 * n + 2)
          ≤ X * (14 * X ^ 2) := Nat.mul_le_mul hsX hsub
        _ = 14 * X ^ 3 := by ring
    have h1X3 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hX
    have hpi_bound : π.symbolSize ≤ 14 * X ^ 3 + 1 := Nat.le_trans hpi (Nat.add_le_add_right hprod 1)
    show π.symbolSize ≤ s'
    dsimp only [s']
    omega

/-- **Downward collapse from weak automatability of `Res(k)` (`k ≥ 1`):** weak automatability of
`resKSystem k` implies weak automatability of `dagResSystem` for every `k ≥ 1` (by deduplicated
simulation for `k = 1`, and via feasible interpolation of `Res(2)` plus `Res(2)` reflection for
`k ≥ 2`). -/
theorem weaklyAutomatable_dagRes_of_resK (k : Nat) (hk : 1 ≤ k) :
    WeaklyAutomatable (resKSystem k) → WeaklyAutomatable dagResSystem := by
  intro hW
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · exact weaklyAutomatable_dagRes_of_res1 hW
  · have hFIk := feasibleInterpolation_of_weaklyAutomatable_resK k hk hW
    have hFI2 := feasibleInterpolation_of_pSimulates_resK 2 hFIk (resK_p_simulates_le hk2)
    exact res2_feasible_interp_implies_weaklyAutomatable_dagRes hFI2

/-- **Atserias–Bonet full weak-automatability collapse across all `Res(k)` (`k ≥ 1`):**
`Res(k)` is weakly automatable if and only if general DAG Resolution is weakly automatable. -/
theorem weaklyAutomatable_resK_iff_dagRes (k : Nat) (hk : 1 ≤ k) :
    WeaklyAutomatable (resKSystem k) ↔ WeaklyAutomatable dagResSystem :=
  ⟨weaklyAutomatable_dagRes_of_resK k hk, weaklyAutomatable_resK_of_dagRes k hk⟩

/-- **Atserias–Bonet main equivalence (*ICALP 2002* / *Information and Computation* 2004,
Theorem 3.3 / Corollary 3.4):** general DAG Resolution is weakly automatable if and only if
`Res(2)` admits polynomial feasible interpolation. -/
theorem dagRes_weakly_automatable_iff_res2_feasible_interpolation :
    WeaklyAutomatable dagResSystem ↔ AdmitsPolyFeasibleInterpolation (resKSystem 2) := by
  constructor
  · intro hW
    exact feasibleInterpolation_of_weaklyAutomatable_resK 2 (by omega)
      (weaklyAutomatable_resK_of_dagRes 2 (by omega) hW)
  · exact res2_feasible_interp_implies_weaklyAutomatable_dagRes

/-- **Transfer across the entire constant-width `Res(k)` hierarchy:** `Res(2)` admits polynomial
feasible interpolation if and only if every `Res(k)` (`k ≥ 1`) is simultaneously weakly automatable
and admits polynomial feasible interpolation. -/
theorem res2_feasible_interp_iff_all_resK_weaklyAutomatable_and_feasible_interp :
    AdmitsPolyFeasibleInterpolation (resKSystem 2) ↔
      (∀ k : Nat, 1 ≤ k →
        WeaklyAutomatable (resKSystem k) ∧ AdmitsPolyFeasibleInterpolation (resKSystem k)) := by
  constructor
  · intro hFI2 k hk
    have hD := res2_feasible_interp_implies_weaklyAutomatable_dagRes hFI2
    have hW := weaklyAutomatable_resK_of_dagRes k hk hD
    exact ⟨hW, feasibleInterpolation_of_weaklyAutomatable_resK k hk hW⟩
  · intro hAll
    exact (hAll 2 (by omega)).2

/-- **`AC⁰`-Frege feasible interpolation collapses `DAGRes` and all `Res(k)`:** if constant-depth
Frege at any depth `d ≥ 1` admits polynomial feasible interpolation, then `dagResSystem` is weakly
automatable and every `Res(k)` (`k ≥ 1`) is both weakly automatable and admits polynomial feasible
interpolation. -/
theorem ac0Frege_feasible_interp_implies_all_resK_weaklyAutomatable (d : Nat) (hd : 1 ≤ d) :
    AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) →
      WeaklyAutomatable dagResSystem ∧
      (∀ k : Nat, 1 ≤ k →
        WeaklyAutomatable (resKSystem k) ∧ AdmitsPolyFeasibleInterpolation (resKSystem k)) := by
  intro hAC0
  have hFI2 : AdmitsPolyFeasibleInterpolation (resKSystem 2) :=
    feasibleInterpolation_of_pSimulates_resK 2 hAC0 (resK_p_simulates_in_ac0Frege 2 d hd)
  exact ⟨res2_feasible_interp_implies_weaklyAutomatable_dagRes hFI2,
    res2_feasible_interp_iff_all_resK_weaklyAutomatable_and_feasible_interp.mp hFI2⟩

/-- **Synthesis of the Atserias–Bonet weak-automatability equivalence:** bundles the exact
`DAGRes ↔ Res(2)`-interpolation characterization, `Res(k) ↔ DAGRes` collapse for every `k ≥ 1`,
the inductive `Res(k + 1) ⊢_poly Ref(Res(k))` step, and the `AC⁰`-Frege implication. -/
theorem atserias_bonet_weak_automatability_equivalence_synthesis :
    (WeaklyAutomatable dagResSystem ↔ AdmitsPolyFeasibleInterpolation (resKSystem 2)) ∧
    (∀ k : Nat, 1 ≤ k → (WeaklyAutomatable (resKSystem k) ↔ WeaklyAutomatable dagResSystem)) ∧
    (∀ k : Nat, 1 ≤ k →
      AdmitsPolyFeasibleInterpolation (resKSystem (k + 1)) → WeaklyAutomatable (resKSystem k)) ∧
    (∀ d : Nat, 1 ≤ d →
      AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) →
        WeaklyAutomatable dagResSystem ∧
        (∀ k : Nat, 1 ≤ k →
          WeaklyAutomatable (resKSystem k) ∧ AdmitsPolyFeasibleInterpolation (resKSystem k))) :=
  ⟨dagRes_weakly_automatable_iff_res2_feasible_interpolation,
   weaklyAutomatable_resK_iff_dagRes,
   resKSucc_feasible_interp_implies_weaklyAutomatable_resK,
   ac0Frege_feasible_interp_implies_all_resK_weaklyAutomatable⟩

end WeakAutomatabilityEquivalence

end PNP.AtseriasBonetWeakAutomEquivalence
