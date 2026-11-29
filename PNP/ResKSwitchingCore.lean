/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResKCoreAndHierarchy

/-!
# `k`-DNF Decision-Tree-to-Width Reduction & `(k + 1)`-Block Switching Lemma

This module formalizes the two core combinatorial lower-bound engines for Krajíček's `k`-DNF
Resolution proof system `Res(k)` (`ResKProof k cnf`, Segerlind–Buss–Impagliazzo *FOCS 2002* /
*SIAM J. Comput.* 2004; Esteban–Galesi–Messner *CCC 2002*), proved `100%` constructively and
without `Classical.choice` (`[propext, Quot.sound]`):

## Main Components

1. **Section 1 (Partial Restrictions, Decision Trees, & DT-Height-to-Width Reduction):**
   - Defines partial restrictions `PartialRes n`, restricted CNFs `applyResCNF`, restricted DNFs
     `applyResDNF`, binary decision trees `ResKDT n`, path-pruned zero-leaf clauses
     `zeroBranchClauses`, and proves Segerlind–Buss–Impagliazzo Corollary 5.2
     (`resK_dt_height_to_dagRes_width`): if every line of `π : ResKProof k cnf` under restriction
     `ρ` is computed by a decision tree of height at most `h`, then `applyResCNF ρ cnf` admits a
     general `DAGResProof` of width at most `max (cnfWidth (applyResCNF ρ cnf)) (3 * h)`.

2. **Section 2 (`(k + 1)`-Block Restriction Space & `k`-DNF Switching Lemma):**
   - Defines `(k + 1)`-coordinate variable blocks `blockVar m k`, single-block outcomes
     `SingleBlockOutcome k`, product spaces `restrictedOutcomesFrom m k` / `allBlockOutcomes m k`,
     exact Fubini conditioning across arbitrary block subsets, computable decision-tree existence
     `hasDTBool`, maximal block-disjoint term packings, and `resK_switching_lemma`: for every
     `r ≤ k`, every `r`-DNF `F` over `m * (k + 1)` variables, and every parameter `s : Nat`,
     `2 ^ s * countTrue (notHasDT (resKSwitchConst r k * s) F) (allBlockOutcomes m k) ≤
      (allBlockOutcomes m k).length`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ResKSwitchingCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy

/-! ## Section 1: Partial Restrictions, Decision Trees, & DT-Height-to-Width Reduction -/

/-- A partial Boolean restriction over `n` variables (`none` = free, `some b` = fixed to `b`). -/
abbrev PartialRes (n : Nat) := Fin n → Option Bool

/-- Update a partial restriction `ρ` at variable `v` to `some b`. -/
def setRes {n : Nat} (ρ : PartialRes n) (v : Fin n) (b : Bool) : PartialRes n :=
  fun u => if u = v then some b else ρ u

/-- Patch a total assignment `a` with fixed values from `ρ`. -/
def patchAssign {n : Nat} (ρ : PartialRes n) (a : Assignment n) : Assignment n :=
  fun v => (ρ v).getD (a v)

/-- Check whether literal `l` is forced to `true` by partial restriction `ρ`. -/
def litSatBy {n : Nat} (ρ : PartialRes n) (l : Lit n) : Bool :=
  match ρ l.var with
  | some b => b == l.sign
  | none => false

/-- Check whether literal `l` is forced to `false` by partial restriction `ρ`. -/
def litKilledBy {n : Nat} (ρ : PartialRes n) (l : Lit n) : Bool :=
  match ρ l.var with
  | some b => b != l.sign
  | none => false

/-- Restrict a single CNF clause `c` under `ρ`: `none` if satisfied, otherwise drop killed literals. -/
def applyResClause {n : Nat} (ρ : PartialRes n) (c : Clause n) : Option (Clause n) :=
  if c.any (litSatBy ρ) then none
  else some (c.filter (fun l => !(litKilledBy ρ l)))

/-- Restrict a CNF `cnf` under `ρ` by dropping satisfied clauses and shrinking remaining ones. -/
def applyResCNF {n : Nat} (ρ : PartialRes n) (cnf : CNF n) : CNF n :=
  cnf.filterMap (applyResClause ρ)

/-- Restrict a conjunctive term `t` under `ρ`: `none` if killed, otherwise drop satisfied literals. -/
def applyResTerm {n : Nat} (ρ : PartialRes n) (t : ResKTerm n) : Option (ResKTerm n) :=
  if t.any (litKilledBy ρ) then none
  else some (t.filter (fun l => !(litSatBy ρ l)))

/-- Restrict a `k`-DNF `F` under `ρ` by dropping killed terms and shrinking remaining ones. -/
def applyResDNF {n : Nat} (ρ : PartialRes n) (F : ResKDNF n) : ResKDNF n :=
  F.filterMap (applyResTerm ρ)

private theorem litSatBy_iff {n : Nat} (ρ : PartialRes n) (l : Lit n) :
    litSatBy ρ l = true ↔ ρ l.var = some l.sign := by
  dsimp only [litSatBy]
  cases h : ρ l.var with
  | none => simp
  | some b => simp [beq_iff_eq]

private theorem litKilledBy_iff {n : Nat} (ρ : PartialRes n) (l : Lit n) :
    litKilledBy ρ l = true ↔ ρ l.var = some (!l.sign) := by
  dsimp only [litKilledBy]
  cases h : ρ l.var with
  | none => simp
  | some b =>
      cases b <;> cases l.sign <;> simp

private theorem lit_eval_patch_of_free {n : Nat} {ρ : PartialRes n} {l : Lit n}
    (hns : litSatBy ρ l = false) (hnk : litKilledBy ρ l = false) (a : Assignment n) :
    l.eval (patchAssign ρ a) = l.eval a := by
  dsimp only [litSatBy] at hns
  dsimp only [litKilledBy] at hnk
  dsimp only [Lit.eval, patchAssign]
  cases h : ρ l.var with
  | none => rfl
  | some b =>
      rw [h] at hns hnk
      rcases l with ⟨v, (_ | _)⟩ <;> cases b <;> simp at hns hnk

/-- Semantic characterization of `applyResClause`: if `none`, `c` holds on `patchAssign ρ a`;
if `some c'`, `c'.eval a = c.eval (patchAssign ρ a)`. -/
theorem applyResClause_eval {n : Nat} (ρ : PartialRes n) (c : Clause n) (a : Assignment n) :
    match applyResClause ρ c with
    | none => c.eval (patchAssign ρ a) = true
    | some c' => c'.eval a = c.eval (patchAssign ρ a) := by
  dsimp only [applyResClause]
  by_cases hs : c.any (litSatBy ρ) = true
  · rw [ite_eq_left_iff.mpr fun hn => absurd hs hn]
    obtain ⟨l, hl, hls⟩ := List.any_eq_true.mp hs
    have hρ := (litSatBy_iff ρ l).mp hls
    refine (Clause.eval_eq_true_iff c (patchAssign ρ a)).mpr ⟨l, hl, ?_⟩
    dsimp only [Lit.eval, patchAssign]
    rw [hρ]
    rcases l with ⟨v, (_ | _)⟩ <;> rfl
  · have hsf : c.any (litSatBy ρ) = false := Bool.eq_false_iff.mpr hs
    rw [hsf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l, hl, hle⟩
      obtain ⟨hlc, hnk⟩ := List.mem_filter.mp hl
      have hnkf : litKilledBy ρ l = false := by simpa using hnk
      have hnsf : litSatBy ρ l = false := Bool.eq_false_iff.mpr fun ht =>
        hs (List.any_eq_true.mpr ⟨l, hlc, ht⟩)
      exact ⟨l, hlc, (lit_eval_patch_of_free hnsf hnkf a).trans hle⟩
    · rintro ⟨l, hlc, hle⟩
      have hnsf : litSatBy ρ l = false := Bool.eq_false_iff.mpr fun ht =>
        hs (List.any_eq_true.mpr ⟨l, hlc, ht⟩)
      have hnkf : litKilledBy ρ l = false := by
        cases hk : litKilledBy ρ l with
        | false => rfl
        | true =>
            have hρ := (litKilledBy_iff ρ l).mp hk
            dsimp only [Lit.eval, patchAssign] at hle
            rw [hρ] at hle
            rcases l with ⟨v, (_ | _)⟩ <;> simp at hle
      refine ⟨l, List.mem_filter.mpr ⟨hlc, by simp [hnkf]⟩, ?_⟩
      exact (lit_eval_patch_of_free hnsf hnkf a).symm.trans hle

/-- Evaluating `applyResCNF ρ cnf` on `a` equals evaluating `cnf` on `patchAssign ρ a`. -/
theorem applyResCNF_eval {n : Nat} (ρ : PartialRes n) (cnf : CNF n) (a : Assignment n) :
    (applyResCNF ρ cnf).eval a = cnf.eval (patchAssign ρ a) := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [applyResCNF, List.filterMap_cons, CNF.eval, List.all_cons]
      have hc := applyResClause_eval ρ c a
      cases hrc : applyResClause ρ c with
      | none =>
          rw [hrc] at hc
          rw [hc, Bool.true_and]
          exact ih
      | some c' =>
          rw [hrc] at hc
          dsimp only [applyResCNF, CNF.eval] at ih
          rw [List.all_cons, hc, ih]

/-- Semantic characterization of `applyResTerm`: if `none`, `t` is false on `patchAssign ρ a`;
if `some t'`, `t'.eval a = t.eval (patchAssign ρ a)`. -/
theorem applyResTerm_eval {n : Nat} (ρ : PartialRes n) (t : ResKTerm n) (a : Assignment n) :
    match applyResTerm ρ t with
    | none => t.eval (patchAssign ρ a) = false
    | some t' => t'.eval a = t.eval (patchAssign ρ a) := by
  dsimp only [applyResTerm]
  by_cases hk : t.any (litKilledBy ρ) = true
  · rw [ite_eq_left_iff.mpr fun hn => absurd hk hn]
    obtain ⟨l, hl, hlk⟩ := List.any_eq_true.mp hk
    have hρ := (litKilledBy_iff ρ l).mp hlk
    apply Bool.eq_false_iff.mpr
    intro ht
    have hle := (ResKTerm.eval_eq_true_iff t (patchAssign ρ a)).mp ht l hl
    dsimp only [Lit.eval, patchAssign] at hle
    rw [hρ] at hle
    rcases l with ⟨v, (_ | _)⟩ <;> simp at hle
  · have hkf : t.any (litKilledBy ρ) = false := Bool.eq_false_iff.mpr hk
    rw [hkf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    rw [ResKTerm.eval_eq_true_iff, ResKTerm.eval_eq_true_iff]
    constructor
    · intro h l hlt
      by_cases hs : litSatBy ρ l = true
      · have hρ := (litSatBy_iff ρ l).mp hs
        dsimp only [Lit.eval, patchAssign]
        rw [hρ]
        rcases l with ⟨v, (_ | _)⟩ <;> rfl
      · have hnsf : litSatBy ρ l = false := Bool.eq_false_iff.mpr hs
        have hnkf : litKilledBy ρ l = false := Bool.eq_false_iff.mpr fun ht =>
          hk (List.any_eq_true.mpr ⟨l, hlt, ht⟩)
        have hmem : l ∈ t.filter (fun x => !(litSatBy ρ x)) :=
          List.mem_filter.mpr ⟨hlt, by simp [hnsf]⟩
        exact (lit_eval_patch_of_free hnsf hnkf a).trans (h l hmem)
    · intro h l hl
      obtain ⟨hlt, hns⟩ := List.mem_filter.mp hl
      have hnsf : litSatBy ρ l = false := by simpa using hns
      have hnkf : litKilledBy ρ l = false := Bool.eq_false_iff.mpr fun ht =>
        hk (List.any_eq_true.mpr ⟨l, hlt, ht⟩)
      exact (lit_eval_patch_of_free hnsf hnkf a).symm.trans (h l hlt)

/-- Evaluating `applyResDNF ρ F` on `a` equals evaluating `F` on `patchAssign ρ a`. -/
theorem applyResDNF_eval {n : Nat} (ρ : PartialRes n) (F : ResKDNF n) (a : Assignment n) :
    (applyResDNF ρ F).eval a = F.eval (patchAssign ρ a) := by
  induction F with
  | nil => rfl
  | cons t ts ih =>
      dsimp only [applyResDNF, List.filterMap_cons, ResKDNF.eval, List.any_cons]
      have ht := applyResTerm_eval ρ t a
      cases hrt : applyResTerm ρ t with
      | none =>
          rw [hrt] at ht
          rw [ht, Bool.false_or]
          exact ih
      | some t' =>
          rw [hrt] at ht
          dsimp only [applyResDNF, ResKDNF.eval] at ih
          rw [List.any_cons, ht, ih]

/-- Restricting a `k`-DNF under `ρ` preserves the `isKDNF k` bound. -/
theorem isKDNF_applyResDNF {n k : Nat} (ρ : PartialRes n) {F : ResKDNF n}
    (hF : isKDNF k F = true) : isKDNF k (applyResDNF ρ F) = true := by
  refine isKDNF_eq_true_iff.mpr fun t' ht' => ?_
  obtain ⟨t, ht, hmap⟩ := List.mem_filterMap.mp ht'
  dsimp only [applyResTerm] at hmap
  split_ifs at hmap
  injection hmap with heq
  subst heq
  exact Nat.le_trans (List.length_filter_le _ _) (isKDNF_eq_true_iff.mp hF t ht)

/-- Binary decision tree over `n` Boolean variables representing a restricted DNF line. -/
inductive ResKDT (n : Nat) where
  | leaf (val : Bool)
  | branch (v : Fin n) (lo hi : ResKDT n)
  deriving DecidableEq, Repr

/-- Height (maximum root-to-leaf query depth) of a decision tree `ResKDT n`. -/
def ResKDT.height {n : Nat} : ResKDT n → Nat
  | .leaf _ => 0
  | .branch _ lo hi => max lo.height hi.height + 1

/-- Evaluate a decision tree `T : ResKDT n` on total assignment `a`. -/
def ResKDT.eval {n : Nat} : ResKDT n → Assignment n → Bool
  | .leaf b, _ => b
  | .branch v lo hi, a => if a v then hi.eval a else lo.eval a

/-- Prune redundant repeated variable queries along root-to-leaf paths in `T`. -/
def pruneDT {n : Nat} : ResKDT n → PartialRes n → ResKDT n
  | .leaf b, _ => .leaf b
  | .branch v lo hi, path =>
      match path v with
      | some false => pruneDT lo path
      | some true => pruneDT hi path
      | none => .branch v (pruneDT lo (setRes path v false)) (pruneDT hi (setRes path v true))

/-- Pruning a decision tree never increases its height. -/
theorem pruneDT_height_le {n : Nat} :
    ∀ (T : ResKDT n) (path : PartialRes n), (pruneDT T path).height ≤ T.height
  | .leaf _, _ => Nat.le_refl 0
  | .branch v lo hi, path => by
      dsimp only [pruneDT, ResKDT.height]
      cases path v with
      | none =>
          dsimp only [ResKDT.height]
          have hlo := pruneDT_height_le lo (setRes path v false)
          have hhi := pruneDT_height_le hi (setRes path v true)
          omega
      | some b =>
          cases b
          · exact Nat.le_trans (pruneDT_height_le lo path) (by omega)
          · exact Nat.le_trans (pruneDT_height_le hi path) (by omega)

private theorem pruneDT_eval_aux {n : Nat} :
    ∀ (T : ResKDT n) (path : PartialRes n) (a : Assignment n),
      (∀ u b, path u = some b → a u = b) →
      (pruneDT T path).eval a = T.eval a
  | .leaf _, _, _, _ => rfl
  | .branch v lo hi, path, a, hcompat => by
      dsimp only [pruneDT, ResKDT.eval]
      cases hp : path v with
      | none =>
          dsimp only [ResKDT.eval]
          cases hav : a v with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine pruneDT_eval_aux lo (setRes path v false) a fun u b hu => ?_
              dsimp only [setRes] at hu
              split_ifs at hu with huv
              · subst huv; injection hu with hb; subst hb; exact hav
              · exact hcompat u b hu
          | true =>
              simp only [↓reduceIte]
              refine pruneDT_eval_aux hi (setRes path v true) a fun u b hu => ?_
              dsimp only [setRes] at hu
              split_ifs at hu with huv
              · subst huv; injection hu with hb; subst hb; exact hav
              · exact hcompat u b hu
      | some b =>
          have hav := hcompat v b hp
          cases b
          · simp only [hav, Bool.false_eq_true, ↓reduceIte]
            exact pruneDT_eval_aux lo path a hcompat
          · simp only [hav, ↓reduceIte]
            exact pruneDT_eval_aux hi path a hcompat

/-- Pruning `T` from the empty path preserves `eval` identically on all assignments. -/
theorem pruneDT_empty_eval {n : Nat} (T : ResKDT n) (a : Assignment n) :
    (pruneDT T (fun _ => none)).eval a = T.eval a :=
  pruneDT_eval_aux T (fun _ => none) a (fun _ _ h => by cases h)

/-- Collect the clauses blocking each `false`-leaf path of `T` (recording `x_v` on `false`-edges
and `¬x_v` on `true`-edges, so falsifying the clause traverses that exact root-to-leaf path). -/
def zeroBranchClausesAux {n : Nat} : ResKDT n → Clause n → List (Clause n)
  | .leaf false, acc => [acc]
  | .leaf true, _ => []
  | .branch v lo hi, acc =>
      zeroBranchClausesAux lo (acc ++ [⟨v, true⟩]) ++
      zeroBranchClausesAux hi (acc ++ [⟨v, false⟩])

/-- Zero-branch clauses of `T` starting from the root (`acc = []`). -/
def ResKDT.zeroBranchClauses {n : Nat} (T : ResKDT n) : List (Clause n) :=
  zeroBranchClausesAux T []

/-- Decidable check that clause `C` contains no complementary literal pair `(x_v, ¬x_v)`. -/
def isNonTautClause {n : Nat} (C : Clause n) : Bool :=
  C.all (fun l => !(memBool (negLit l) C))

private theorem isNonTautClause_iff {n : Nat} (C : Clause n) :
    isNonTautClause C = true ↔ ∀ l ∈ C, negLit l ∉ C := by
  dsimp only [isNonTautClause]
  rw [List.all_eq_true]
  constructor
  · intro h l hl hneg
    have h1 := h l hl
    have hm : memBool (negLit l) C = true := by
      dsimp only [memBool]; exact List.any_eq_true.mpr ⟨negLit l, hneg, decide_eq_true rfl⟩
    rw [hm] at h1; cases h1
  · intro h l hl
    cases hm : memBool (negLit l) C with
    | false => rfl
    | true =>
        obtain ⟨x, hx, heq⟩ := List.any_eq_true.mp hm
        have heq' := of_decide_eq_true heq
        exact False.elim (h l hl (heq' ▸ hx))

/-- Canonical assignment falsifying any non-tautological clause `C`: sets `u ↦ true` iff `¬x_u ∈ C`. -/
def falsifyingAssign {n : Nat} (C : Clause n) : Assignment n :=
  fun u => memBool ⟨u, false⟩ C

private theorem memBool_iff_mem_local {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  dsimp only [memBool]
  rw [List.any_eq_true]
  exact ⟨fun ⟨y, hy, heq⟩ => (of_decide_eq_true heq) ▸ hy,
    fun hx => ⟨x, hx, decide_eq_true rfl⟩⟩

private theorem falsifyingAssign_eval_false {n : Nat} {C : Clause n}
    (hnt : isNonTautClause C = true) : C.eval (falsifyingAssign C) = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff C _).mp ht
  have hno := (isNonTautClause_iff C).mp hnt l hl
  rcases l with ⟨u, (_ | _)⟩
  · dsimp only [Lit.eval, falsifyingAssign] at hle
    cases hm : memBool ⟨u, false⟩ C with
    | false => exact False.elim (Bool.false_ne_true (hm.symm.trans (memBool_iff_mem_local.mpr hl)))
    | true => rw [hm] at hle; cases hle
  · dsimp only [Lit.eval, falsifyingAssign] at hle
    have hneg : (⟨u, false⟩ : Lit n) ∉ C := hno
    exact hneg (memBool_iff_mem_local.mp (by simpa [beq_iff_eq] using hle))

private theorem falsifyingAssign_var_of_pos {n : Nat} {C : Clause n}
    (hnt : isNonTautClause C = true) {v : Fin n} (hv : (⟨v, true⟩ : Lit n) ∈ C) :
    falsifyingAssign C v = false := by
  dsimp only [falsifyingAssign]
  cases hm : memBool ⟨v, false⟩ C with
  | false => rfl
  | true =>
      exfalso
      exact (isNonTautClause_iff C).mp hnt ⟨v, true⟩ hv (memBool_iff_mem_local.mp hm)

private theorem falsifyingAssign_var_of_neg {n : Nat} {C : Clause n}
    {v : Fin n} (hv : (⟨v, false⟩ : Lit n) ∈ C) :
    falsifyingAssign C v = true :=
  memBool_iff_mem_local.mpr hv

private theorem pruneDT_zeroBranch_props {n : Nat} :
    ∀ (T : ResKDT n) (path : PartialRes n) (acc : Clause n),
      isNonTautClause acc = true →
      (∀ l ∈ acc, path l.var = some (!l.sign)) →
      ∀ C ∈ zeroBranchClausesAux (pruneDT T path) acc,
        (∀ l ∈ acc, l ∈ C) ∧
        C.length ≤ acc.length + (pruneDT T path).height ∧
        isNonTautClause C = true ∧
        (∀ a : Assignment n, Clause.eval C a = false → (pruneDT T path).eval a = false)
  | .leaf false, path, acc, hnt, _, C, hC => by
      dsimp only [pruneDT, zeroBranchClausesAux] at hC
      obtain rfl := List.mem_singleton.mp hC
      exact ⟨fun _ h => h, by simp [pruneDT, ResKDT.height], hnt, fun _ _ => rfl⟩
  | .leaf true, _, _, _, _, _, hC => by
      dsimp only [pruneDT, zeroBranchClausesAux] at hC
      cases hC
  | .branch v lo hi, path, acc, hnt, hpath, C, hC => by
      cases hp : path v with
      | some b =>
          cases b
          · simp only [pruneDT, hp] at hC ⊢
            exact pruneDT_zeroBranch_props lo path acc hnt hpath C hC
          · simp only [pruneDT, hp] at hC ⊢
            exact pruneDT_zeroBranch_props hi path acc hnt hpath C hC
      | none =>
          simp only [pruneDT, hp, zeroBranchClausesAux] at hC ⊢
          have hnin_pos : (⟨v, true⟩ : Lit n) ∉ acc := fun hm => by
            have := hpath ⟨v, true⟩ hm; rw [hp] at this; cases this
          have hnin_neg : (⟨v, false⟩ : Lit n) ∉ acc := fun hm => by
            have := hpath ⟨v, false⟩ hm; rw [hp] at this; cases this
          rcases List.mem_append.mp hC with hlo | hhi
          · have hnt_lo : isNonTautClause (acc ++ [⟨v, true⟩]) = true := by
              refine (isNonTautClause_iff _).mpr fun l hl hneg => ?_
              rcases List.mem_append.mp hl with hl1 | hl2 <;>
                rcases List.mem_append.mp hneg with hn1 | hn2
              · exact (isNonTautClause_iff acc).mp hnt l hl1 hn1
              · have heq := List.mem_singleton.mp hn2
                have hl_eq : l = ⟨v, false⟩ := by
                  rcases l with ⟨u, (_ | _)⟩ <;> simp [negLit] at heq; subst heq; rfl
                exact hnin_neg (hl_eq ▸ hl1)
              · obtain rfl := List.mem_singleton.mp hl2
                exact hnin_neg hn1
              · obtain rfl := List.mem_singleton.mp hl2
                cases List.mem_singleton.mp hn2
            have hp_lo : ∀ l ∈ acc ++ [⟨v, true⟩], (setRes path v false) l.var = some (!l.sign) := by
              intro l hl
              dsimp only [setRes]
              rcases List.mem_append.mp hl with hl1 | hl2
              · have hne : l.var ≠ v := fun heq => by
                  have h := hpath l hl1; rw [heq, hp] at h; cases h
                rw [ite_eq_right_iff.mpr fun h => absurd h hne]
                exact hpath l hl1
              · obtain rfl := List.mem_singleton.mp hl2
                simp
            obtain ⟨hsub, hlen, hntC, hev⟩ :=
              pruneDT_zeroBranch_props lo (setRes path v false) (acc ++ [⟨v, true⟩]) hnt_lo hp_lo C hlo
            refine ⟨fun l hl => hsub l (List.mem_append_left _ hl), ?_, hntC, fun a ha => ?_⟩
            · dsimp only [ResKDT.height]
              rw [List.length_append, List.length_singleton] at hlen
              omega
            · have hv_mem : (⟨v, true⟩ : Lit n) ∈ C :=
                hsub ⟨v, true⟩ (List.mem_append_right _ List.mem_cons_self)
              have hav : a v = false := by
                cases hb : a v with
                | false => rfl
                | true =>
                    have ht : C.eval a = true :=
                      (Clause.eval_eq_true_iff C a).mpr ⟨⟨v, true⟩, hv_mem, by simp [Lit.eval, hb]⟩
                    rw [ht] at ha; cases ha
              dsimp only [ResKDT.eval]
              rw [hav]
              exact hev a ha
          · have hnt_hi : isNonTautClause (acc ++ [⟨v, false⟩]) = true := by
              refine (isNonTautClause_iff _).mpr fun l hl hneg => ?_
              rcases List.mem_append.mp hl with hl1 | hl2 <;>
                rcases List.mem_append.mp hneg with hn1 | hn2
              · exact (isNonTautClause_iff acc).mp hnt l hl1 hn1
              · have heq := List.mem_singleton.mp hn2
                have hl_eq : l = ⟨v, true⟩ := by
                  rcases l with ⟨u, (_ | _)⟩ <;> simp [negLit] at heq; subst heq; rfl
                exact hnin_pos (hl_eq ▸ hl1)
              · obtain rfl := List.mem_singleton.mp hl2
                exact hnin_pos hn1
              · obtain rfl := List.mem_singleton.mp hl2
                cases List.mem_singleton.mp hn2
            have hp_hi : ∀ l ∈ acc ++ [⟨v, false⟩], (setRes path v true) l.var = some (!l.sign) := by
              intro l hl
              dsimp only [setRes]
              rcases List.mem_append.mp hl with hl1 | hl2
              · have hne : l.var ≠ v := fun heq => by
                  have h := hpath l hl1; rw [heq, hp] at h; cases h
                rw [ite_eq_right_iff.mpr fun h => absurd h hne]
                exact hpath l hl1
              · obtain rfl := List.mem_singleton.mp hl2
                simp
            obtain ⟨hsub, hlen, hntC, hev⟩ :=
              pruneDT_zeroBranch_props hi (setRes path v true) (acc ++ [⟨v, false⟩]) hnt_hi hp_hi C hhi
            refine ⟨fun l hl => hsub l (List.mem_append_left _ hl), ?_, hntC, fun a ha => ?_⟩
            · dsimp only [ResKDT.height]
              rw [List.length_append, List.length_singleton] at hlen
              omega
            · have hv_mem : (⟨v, false⟩ : Lit n) ∈ C :=
                hsub ⟨v, false⟩ (List.mem_append_right _ List.mem_cons_self)
              have hav : a v = true := by
                cases hb : a v with
                | true => rfl
                | false =>
                    have ht : C.eval a = true :=
                      (Clause.eval_eq_true_iff C a).mpr ⟨⟨v, false⟩, hv_mem, by simp [Lit.eval, hb]⟩
                    rw [ht] at ha; cases ha
              dsimp only [ResKDT.eval]
              rw [hav]
              exact hev a ha

/-- Valid `DAGRes` step accumulator tracking bounded clause width `≤ w`. -/
private structure WidthDAGTrace {n : Nat} (cnf : CNF n) (w : Nat) where
  steps : List (DAGResStep n)
  valid : dagStepsValid cnf [] steps = true
  width_le : dagStepsWidth steps ≤ w

private theorem dagStepsValid_append_local {n : Nat} (cnf : CNF n) :
    ∀ (prev : List (Clause n)) (s₁ s₂ : List (DAGResStep n)),
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂)
  | _, [], _ => by simp [dagStepsValid]
  | prev, s :: ss, s₂ => by
      simp only [List.cons_append, List.map_cons, dagStepsValid, Bool.and_assoc]
      rw [dagStepsValid_append_local cnf (prev ++ [s.clause]) ss s₂, List.append_assoc]
      rfl

private def WidthDerives {n : Nat} (cnf : CNF n) (w : Nat)
    (tr : WidthDAGTrace cnf w) (C : Clause n) : Prop :=
  ∃ (tr' : WidthDAGTrace cnf w) (idx : Nat),
    (∃ ext, tr'.steps = tr.steps ++ ext) ∧
    GetElem?.getElem? (tr'.steps.map DAGResStep.clause) idx = some C

private def WidthDerivesAll {n : Nat} (cnf : CNF n) (w : Nat)
    (tr : WidthDAGTrace cnf w) (cs : List (Clause n)) : Prop :=
  ∃ (tr' : WidthDAGTrace cnf w),
    (∃ ext, tr'.steps = tr.steps ++ ext) ∧
    ∀ C ∈ cs, ∃ idx : Nat, GetElem?.getElem? (tr'.steps.map DAGResStep.clause) idx = some C

private theorem widthTrace_mono {n : Nat} {cnf : CNF n} {w : Nat}
    {tr tr' : WidthDAGTrace cnf w} (hext : ∃ ext, tr'.steps = tr.steps ++ ext)
    {idx : Nat} {C : Clause n}
    (hget : GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C) :
    GetElem?.getElem? (tr'.steps.map DAGResStep.clause) idx = some C := by
  obtain ⟨ext, heq⟩ := hext
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
  rw [heq, List.map_append, List.getElem?_append_left hlt]
  exact hget

private theorem ext_trans_local {α : Type} {a b c : List α}
    (h1 : ∃ e1, b = a ++ e1) (h2 : ∃ e2, c = b ++ e2) : ∃ e, c = a ++ e := by
  obtain ⟨e1, rfl⟩ := h1
  obtain ⟨e2, rfl⟩ := h2
  exact ⟨e1 ++ e2, List.append_assoc a e1 e2⟩

private theorem widthDerives_push {n : Nat} {cnf : CNF n} {w : Nat}
    (tr : WidthDAGTrace cnf w) (s : DAGResStep n)
    (hv : s.isValid cnf (tr.steps.map DAGResStep.clause) = true)
    (hw : clauseWidth s.clause ≤ w) :
    WidthDerives cnf w tr s.clause := by
  let tr' : WidthDAGTrace cnf w :=
    { steps := tr.steps ++ [s]
      valid := by
        rw [dagStepsValid_append_local, List.nil_append, Bool.and_eq_true]
        exact ⟨tr.valid, by dsimp only [dagStepsValid]; rw [hv]; rfl⟩
      width_le := by
        refine dagStepsWidth_le_of_all fun st hst => ?_
        rcases List.mem_append.mp hst with h1 | h2
        · exact Nat.le_trans (clauseWidth_le_dagStepsWidth h1) tr.width_le
        · obtain rfl := List.mem_singleton.mp h2; exact hw }
  refine ⟨tr', tr.steps.length, ⟨[s], rfl⟩, ?_⟩
  rw [List.map_append, List.map_singleton,
    List.getElem?_append_right (by rw [List.length_map]),
    List.length_map, Nat.sub_self, List.getElem?_cons_zero]

private theorem widthDerives_weaken {n : Nat} {cnf : CNF n} {w : Nat}
    (tr : WidthDAGTrace cnf w) {idx : Nat} {C₀ C : Clause n}
    (hget : GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C₀)
    (hsub : ∀ l ∈ C₀, l ∈ C) (hw : clauseWidth C ≤ w) :
    WidthDerives cnf w tr C := by
  refine widthDerives_push tr (.weaken idx C) ?_ hw
  dsimp only [DAGResStep.isValid]
  rw [hget]
  exact List.all_eq_true.mpr fun l hl => decide_eq_true (hsub l hl)

private theorem widthDerives_resolve {n : Nat} {cnf : CNF n} {w : Nat}
    (tr : WidthDAGTrace cnf w) (v : Fin n) {iL iR : Nat} {C : Clause n}
    (hL : GetElem?.getElem? (tr.steps.map DAGResStep.clause) iL = some (C ++ [⟨v, true⟩]))
    (hR : GetElem?.getElem? (tr.steps.map DAGResStep.clause) iR = some (C ++ [⟨v, false⟩]))
    (hw : clauseWidth C ≤ w) :
    WidthDerives cnf w tr C := by
  refine widthDerives_push tr (.resolve v iL iR C) ?_ hw
  dsimp only [DAGResStep.isValid]
  rw [hL, hR]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨List.mem_append_right _ List.mem_cons_self,
      List.mem_append_right _ List.mem_cons_self⟩, ?_⟩, ?_⟩
  · intro l hl
    rcases List.mem_append.mp hl with h1 | h2
    · exact Or.inr h1
    · exact Or.inl (List.mem_singleton.mp h2)
  · intro l hl
    rcases List.mem_append.mp hl with h1 | h2
    · exact Or.inr h1
    · exact Or.inl (List.mem_singleton.mp h2)

private theorem clauseWidth_le_length {n : Nat} (C : Clause n) : clauseWidth C ≤ C.length :=
  length_dedupLits_le C

private theorem nonTaut_append_pos {n : Nat} {D : Clause n} {v : Fin n}
    (hnt : isNonTautClause D = true) (hnin : (⟨v, false⟩ : Lit n) ∉ D) :
    isNonTautClause (D ++ [⟨v, true⟩]) = true := by
  refine (isNonTautClause_iff _).mpr fun l hl hneg => ?_
  rcases List.mem_append.mp hl with h1 | h2 <;>
    rcases List.mem_append.mp hneg with hn1 | hn2
  · exact (isNonTautClause_iff D).mp hnt l h1 hn1
  · have heq := List.mem_singleton.mp hn2
    have hl_eq : l = ⟨v, false⟩ := by
      rcases l with ⟨u, (_ | _)⟩ <;> simp [negLit] at heq; subst heq; rfl
    exact hnin (hl_eq ▸ h1)
  · obtain rfl := List.mem_singleton.mp h2; exact hnin hn1
  · obtain rfl := List.mem_singleton.mp h2; cases List.mem_singleton.mp hn2

private theorem nonTaut_append_neg {n : Nat} {D : Clause n} {v : Fin n}
    (hnt : isNonTautClause D = true) (hnin : (⟨v, true⟩ : Lit n) ∉ D) :
    isNonTautClause (D ++ [⟨v, false⟩]) = true := by
  refine (isNonTautClause_iff _).mpr fun l hl hneg => ?_
  rcases List.mem_append.mp hl with h1 | h2 <;>
    rcases List.mem_append.mp hneg with hn1 | hn2
  · exact (isNonTautClause_iff D).mp hnt l h1 hn1
  · have heq := List.mem_singleton.mp hn2
    have hl_eq : l = ⟨v, true⟩ := by
      rcases l with ⟨u, (_ | _)⟩ <;> simp [negLit] at heq; subst heq; rfl
    exact hnin (hl_eq ▸ h1)
  · obtain rfl := List.mem_singleton.mp h2; exact hnin hn1
  · obtain rfl := List.mem_singleton.mp h2; cases List.mem_singleton.mp hn2

private theorem clause_eval_false_of_append_false {n : Nat} {D : Clause n} {s : Lit n}
    {a : Assignment n} (ha : Clause.eval (D ++ [s]) a = false) :
    Clause.eval D a = false ∧ s.eval a = false := by
  refine ⟨Bool.eq_false_iff.mpr fun ht => ?_, Bool.eq_false_iff.mpr fun ht => ?_⟩
  · obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff D a).mp ht
    have ht' := (Clause.eval_eq_true_iff (D ++ [s]) a).mpr ⟨l, List.mem_append_left _ hl, hle⟩
    rw [ht'] at ha; cases ha
  · have ht' := (Clause.eval_eq_true_iff (D ++ [s]) a).mpr
      ⟨s, List.mem_append_right _ List.mem_cons_self, ht⟩
    rw [ht'] at ha; cases ha

private theorem widthDerives_along_second_dt {n w : Nat} {cnf : CNF n} {T₂ : ResKDT n} :
    ∀ (S₂ : ResKDT n) (acc₂ D : Clause n) (tr : WidthDAGTrace cnf w),
      (∀ C₂ ∈ T₂.zeroBranchClauses,
        ∃ idx : Nat, GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C₂) →
      (∀ C₂ ∈ zeroBranchClausesAux S₂ acc₂, C₂ ∈ T₂.zeroBranchClauses) →
      (∀ l ∈ acc₂, l ∈ D) →
      isNonTautClause D = true →
      D.length + S₂.height ≤ w →
      (∀ a : Assignment n, Clause.eval D a = false → S₂.eval a = false) →
      WidthDerives cnf w tr D
  | .leaf false, acc₂, D, tr, hT₂, hsubZ, haccD, _, hlen, _ => by
      have hmem : acc₂ ∈ T₂.zeroBranchClauses := hsubZ acc₂ List.mem_cons_self
      obtain ⟨idx, hidx⟩ := hT₂ acc₂ hmem
      exact widthDerives_weaken tr hidx haccD
        (Nat.le_trans (clauseWidth_le_length D) (by dsimp only [ResKDT.height] at hlen; omega))
  | .leaf true, _, D, _, _, _, _, hnt, _, hsem => by
      exfalso
      have hev := hsem (falsifyingAssign D) (falsifyingAssign_eval_false hnt)
      cases hev
  | .branch v lo hi, acc₂, D, tr, hT₂, hsubZ, haccD, hnt, hlen, hsem => by
      dsimp only [ResKDT.height] at hlen
      dsimp only [zeroBranchClausesAux] at hsubZ
      by_cases hpos : (⟨v, true⟩ : Lit n) ∈ D
      · refine widthDerives_along_second_dt lo (acc₂ ++ [⟨v, true⟩]) D tr hT₂
          (fun C₂ hC₂ => hsubZ C₂ (List.mem_append_left _ hC₂))
          (fun l hl => by
            rcases List.mem_append.mp hl with h1 | h2
            · exact haccD l h1
            · obtain rfl := List.mem_singleton.mp h2; exact hpos)
          hnt (by omega) (fun a ha => ?_)
        have hav : a v = false := by
          cases hb : a v with
          | false => rfl
          | true =>
              have ht := (Clause.eval_eq_true_iff D a).mpr ⟨⟨v, true⟩, hpos, by simp [Lit.eval, hb]⟩
              rw [ht] at ha; cases ha
        have hs := hsem a ha
        dsimp only [ResKDT.eval] at hs
        rwa [hav] at hs
      · by_cases hneg : (⟨v, false⟩ : Lit n) ∈ D
        · refine widthDerives_along_second_dt hi (acc₂ ++ [⟨v, false⟩]) D tr hT₂
            (fun C₂ hC₂ => hsubZ C₂ (List.mem_append_right _ hC₂))
            (fun l hl => by
              rcases List.mem_append.mp hl with h1 | h2
              · exact haccD l h1
              · obtain rfl := List.mem_singleton.mp h2; exact hneg)
            hnt (by omega) (fun a ha => ?_)
          have hav : a v = true := by
            cases hb : a v with
            | true => rfl
            | false =>
                have ht := (Clause.eval_eq_true_iff D a).mpr ⟨⟨v, false⟩, hneg, by simp [Lit.eval, hb]⟩
                rw [ht] at ha; cases ha
          have hs := hsem a ha
          dsimp only [ResKDT.eval] at hs
          rwa [hav] at hs
        · obtain ⟨tr₁, iL, e₁, hgL⟩ :=
            widthDerives_along_second_dt lo (acc₂ ++ [⟨v, true⟩]) (D ++ [⟨v, true⟩]) tr hT₂
              (fun C₂ hC₂ => hsubZ C₂ (List.mem_append_left _ hC₂))
              (fun l hl => by
                rcases List.mem_append.mp hl with h1 | h2
                · exact List.mem_append_left _ (haccD l h1)
                · exact List.mem_append_right _ h2)
              (nonTaut_append_pos hnt hneg)
              (by rw [List.length_append, List.length_singleton]; omega)
              (fun a ha => by
                obtain ⟨hD, hlit⟩ := clause_eval_false_of_append_false ha
                have hav : a v = false := by
                  cases hb : a v with
                  | false => rfl
                  | true => simp [Lit.eval, hb] at hlit
                have hs := hsem a hD
                dsimp only [ResKDT.eval] at hs
                rwa [hav] at hs)
          obtain ⟨tr₂, iR, e₂, hgR⟩ :=
            widthDerives_along_second_dt hi (acc₂ ++ [⟨v, false⟩]) (D ++ [⟨v, false⟩]) tr₁
              (fun C₂ hC₂ => by
                obtain ⟨idx, hidx⟩ := hT₂ C₂ hC₂
                exact ⟨idx, widthTrace_mono e₁ hidx⟩)
              (fun C₂ hC₂ => hsubZ C₂ (List.mem_append_right _ hC₂))
              (fun l hl => by
                rcases List.mem_append.mp hl with h1 | h2
                · exact List.mem_append_left _ (haccD l h1)
                · exact List.mem_append_right _ h2)
              (nonTaut_append_neg hnt hpos)
              (by rw [List.length_append, List.length_singleton]; omega)
              (fun a ha => by
                obtain ⟨hD, hlit⟩ := clause_eval_false_of_append_false ha
                have hav : a v = true := by
                  cases hb : a v with
                  | true => rfl
                  | false => simp [Lit.eval, hb] at hlit
                have hs := hsem a hD
                dsimp only [ResKDT.eval] at hs
                rwa [hav] at hs)
          have hgL' := widthTrace_mono e₂ hgL
          obtain ⟨tr₃, idx, e₃, hg₃⟩ := widthDerives_resolve tr₂ v hgL' hgR
            (Nat.le_trans (clauseWidth_le_length D) (by omega))
          exact ⟨tr₃, idx, ext_trans_local e₁ (ext_trans_local e₂ e₃), hg₃⟩

private theorem widthDerives_along_first_dt {n w : Nat} {cnf : CNF n} {T₁ T₂ : ResKDT n} :
    ∀ (S₁ : ResKDT n) (acc₁ D : Clause n) (tr : WidthDAGTrace cnf w),
      (∀ C₁ ∈ T₁.zeroBranchClauses,
        ∃ idx : Nat, GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C₁) →
      (∀ C₂ ∈ T₂.zeroBranchClauses,
        ∃ idx : Nat, GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C₂) →
      (∀ C₁ ∈ zeroBranchClausesAux S₁ acc₁, C₁ ∈ T₁.zeroBranchClauses) →
      (∀ l ∈ acc₁, l ∈ D) →
      isNonTautClause D = true →
      D.length + S₁.height + T₂.height ≤ w →
      (∀ a : Assignment n, Clause.eval D a = false → S₁.eval a = true → T₂.eval a = false) →
      WidthDerives cnf w tr D
  | .leaf false, acc₁, D, tr, hT₁, _, hsubZ, haccD, _, hlen, _ => by
      have hmem : acc₁ ∈ T₁.zeroBranchClauses := hsubZ acc₁ List.mem_cons_self
      obtain ⟨idx, hidx⟩ := hT₁ acc₁ hmem
      exact widthDerives_weaken tr hidx haccD
        (Nat.le_trans (clauseWidth_le_length D) (by dsimp only [ResKDT.height] at hlen; omega))
  | .leaf true, _, D, tr, _, hT₂, _, _, hnt, hlen, hsem => by
      dsimp only [ResKDT.height] at hlen
      exact widthDerives_along_second_dt T₂ [] D tr hT₂ (fun _ h => h) (fun _ h => by cases h)
        hnt (by omega) (fun a ha => hsem a ha rfl)
  | .branch v lo hi, acc₁, D, tr, hT₁, hT₂, hsubZ, haccD, hnt, hlen, hsem => by
      dsimp only [ResKDT.height] at hlen
      dsimp only [zeroBranchClausesAux] at hsubZ
      by_cases hpos : (⟨v, true⟩ : Lit n) ∈ D
      · refine widthDerives_along_first_dt lo (acc₁ ++ [⟨v, true⟩]) D tr hT₁ hT₂
          (fun C₁ hC₁ => hsubZ C₁ (List.mem_append_left _ hC₁))
          (fun l hl => by
            rcases List.mem_append.mp hl with h1 | h2
            · exact haccD l h1
            · obtain rfl := List.mem_singleton.mp h2; exact hpos)
          hnt (by omega) (fun a ha hlo => ?_)
        have hav : a v = false := by
          cases hb : a v with
          | false => rfl
          | true =>
              have ht := (Clause.eval_eq_true_iff D a).mpr ⟨⟨v, true⟩, hpos, by simp [Lit.eval, hb]⟩
              rw [ht] at ha; cases ha
        refine hsem a ha ?_
        dsimp only [ResKDT.eval]; rw [hav]; exact hlo
      · by_cases hneg : (⟨v, false⟩ : Lit n) ∈ D
        · refine widthDerives_along_first_dt hi (acc₁ ++ [⟨v, false⟩]) D tr hT₁ hT₂
            (fun C₁ hC₁ => hsubZ C₁ (List.mem_append_right _ hC₁))
            (fun l hl => by
              rcases List.mem_append.mp hl with h1 | h2
              · exact haccD l h1
              · obtain rfl := List.mem_singleton.mp h2; exact hneg)
            hnt (by omega) (fun a ha hhi => ?_)
          have hav : a v = true := by
            cases hb : a v with
            | true => rfl
            | false =>
                have ht := (Clause.eval_eq_true_iff D a).mpr ⟨⟨v, false⟩, hneg, by simp [Lit.eval, hb]⟩
                rw [ht] at ha; cases ha
          refine hsem a ha ?_
          dsimp only [ResKDT.eval]; rw [hav]; exact hhi
        · obtain ⟨tr₁, iL, e₁, hgL⟩ :=
            widthDerives_along_first_dt lo (acc₁ ++ [⟨v, true⟩]) (D ++ [⟨v, true⟩]) tr hT₁ hT₂
              (fun C₁ hC₁ => hsubZ C₁ (List.mem_append_left _ hC₁))
              (fun l hl => by
                rcases List.mem_append.mp hl with h1 | h2
                · exact List.mem_append_left _ (haccD l h1)
                · exact List.mem_append_right _ h2)
              (nonTaut_append_pos hnt hneg)
              (by rw [List.length_append, List.length_singleton]; omega)
              (fun a ha hlo => by
                obtain ⟨hD, hlit⟩ := clause_eval_false_of_append_false ha
                have hav : a v = false := by
                  cases hb : a v with
                  | false => rfl
                  | true => simp [Lit.eval, hb] at hlit
                refine hsem a hD ?_
                dsimp only [ResKDT.eval]; rw [hav]; exact hlo)
          obtain ⟨tr₂, iR, e₂, hgR⟩ :=
            widthDerives_along_first_dt hi (acc₁ ++ [⟨v, false⟩]) (D ++ [⟨v, false⟩]) tr₁
              (fun C₁ hC₁ => by obtain ⟨idx, hidx⟩ := hT₁ C₁ hC₁; exact ⟨idx, widthTrace_mono e₁ hidx⟩)
              (fun C₂ hC₂ => by obtain ⟨idx, hidx⟩ := hT₂ C₂ hC₂; exact ⟨idx, widthTrace_mono e₁ hidx⟩)
              (fun C₁ hC₁ => hsubZ C₁ (List.mem_append_right _ hC₁))
              (fun l hl => by
                rcases List.mem_append.mp hl with h1 | h2
                · exact List.mem_append_left _ (haccD l h1)
                · exact List.mem_append_right _ h2)
              (nonTaut_append_neg hnt hpos)
              (by rw [List.length_append, List.length_singleton]; omega)
              (fun a ha hhi => by
                obtain ⟨hD, hlit⟩ := clause_eval_false_of_append_false ha
                have hav : a v = true := by
                  cases hb : a v with
                  | true => rfl
                  | false => simp [Lit.eval, hb] at hlit
                refine hsem a hD ?_
                dsimp only [ResKDT.eval]; rw [hav]; exact hhi)
          have hgL' := widthTrace_mono e₂ hgL
          obtain ⟨tr₃, idx, e₃, hg₃⟩ := widthDerives_resolve tr₂ v hgL' hgR
            (Nat.le_trans (clauseWidth_le_length D) (by omega))
          exact ⟨tr₃, idx, ext_trans_local e₁ (ext_trans_local e₂ e₃), hg₃⟩

private theorem widthDerivesAll_from_list {n w : Nat} {cnf : CNF n}
    (cs : List (Clause n)) (tr : WidthDAGTrace cnf w)
    (hstep : ∀ C ∈ cs, ∀ tr0 : WidthDAGTrace cnf w,
      (∃ ext0, tr0.steps = tr.steps ++ ext0) → WidthDerives cnf w tr0 C) :
    WidthDerivesAll cnf w tr cs := by
  induction cs generalizing tr with
  | nil => exact ⟨tr, ⟨[], (List.append_nil _).symm⟩, fun _ h => by cases h⟩
  | cons C cs ih =>
      obtain ⟨tr₁, idx₁, e₁, hg₁⟩ := hstep C List.mem_cons_self tr ⟨[], (List.append_nil _).symm⟩
      obtain ⟨tr₂, e₂, hall⟩ := ih tr₁ fun C' hC' tr0 he0 =>
        hstep C' (List.mem_cons_of_mem C hC') tr0 (ext_trans_local e₁ he0)
      refine ⟨tr₂, ext_trans_local e₁ e₂, fun D hD => ?_⟩
      rcases List.mem_cons.mp hD with rfl | hrest
      · exact ⟨idx₁, widthTrace_mono e₂ hg₁⟩
      · exact hall D hrest

private theorem resKStep_two_premise_sound {n k : Nat} {cnf : CNF n}
    {prev : List (ResKDNF n)} {s : ResKStep n}
    (hv : s.isValid k cnf prev = true) :
    (∃ c ∈ cnf, s = .axiomClause c) ∨
    (∃ (i₁ : Nat) (G₁ F : ResKDNF n), prev[i₁]? = some G₁ ∧ s.dnf = F ∧
      ∀ b : Assignment n, G₁.eval b = true → F.eval b = true) ∨
    (∃ (i₁ i₂ : Nat) (G₁ G₂ F : ResKDNF n),
      prev[i₁]? = some G₁ ∧ prev[i₂]? = some G₂ ∧ s.dnf = F ∧
      ∀ b : Assignment n, G₁.eval b = true → G₂.eval b = true → F.eval b = true) := by
  cases s with
  | axiomClause c =>
      dsimp only [ResKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      exact Or.inl ⟨c, of_decide_eq_true hv.2, rfl⟩
  | weaken idx F =>
      dsimp only [ResKStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          obtain ⟨_, hsub⟩ := (Bool.and_eq_true _ _).mp hv
          refine Or.inr (Or.inl ⟨idx, G, F, hget, rfl, fun b hb => ?_⟩)
          obtain ⟨t, ht, hte⟩ := (ResKDNF.eval_eq_true_iff G b).mp hb
          obtain ⟨s₀, hs₀, hsub_st⟩ := List.any_eq_true.mp (List.all_eq_true.mp hsub t ht)
          exact (ResKDNF.eval_eq_true_iff F b).mpr
            ⟨s₀, hs₀, ResKTerm.eval_of_sub (termSubBool_eq_true_iff.mp hsub_st) hte⟩
  | andIntro i₁ i₂ t₁ t₂ t F =>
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
              obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, htF⟩, htlits⟩, hG₁⟩, hG₂⟩ := hv
              refine Or.inr (Or.inr ⟨i₁, i₂, G₁, G₂, F, h1, h2, rfl, fun b hb₁ hb₂ => ?_⟩)
              obtain ⟨s₁, hs₁, he₁⟩ := (ResKDNF.eval_eq_true_iff G₁ b).mp hb₁
              obtain ⟨s₂, hs₂, he₂⟩ := (ResKDNF.eval_eq_true_iff G₂ b).mp hb₂
              rcases hG₁ s₁ hs₁ with rfl | hs₁F
              · rcases hG₂ s₂ hs₂ with rfl | hs₂F
                · refine (ResKDNF.eval_eq_true_iff F b).mpr ⟨t, htF, ?_⟩
                  refine (ResKTerm.eval_eq_true_iff t b).mpr fun l hl => ?_
                  rcases htlits l hl with hl₁ | hl₂
                  · exact (ResKTerm.eval_eq_true_iff s₁ b).mp he₁ l hl₁
                  · exact (ResKTerm.eval_eq_true_iff s₂ b).mp he₂ l hl₂
                · exact (ResKDNF.eval_eq_true_iff F b).mpr ⟨s₂, hs₂F, he₂⟩
              · exact (ResKDNF.eval_eq_true_iff F b).mpr ⟨s₁, hs₁F, he₁⟩
  | cut i₁ i₂ t F =>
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
              obtain ⟨⟨⟨_, _⟩, hG₁⟩, hG₂⟩ := hv
              refine Or.inr (Or.inr ⟨i₁, i₂, G₁, G₂, F, h1, h2, rfl, fun b hb₁ hb₂ => ?_⟩)
              obtain ⟨s₁, hs₁, he₁⟩ := (ResKDNF.eval_eq_true_iff G₁ b).mp hb₁
              rcases hG₁ s₁ hs₁ with rfl | hs₁F
              · obtain ⟨s₂, hs₂, he₂⟩ := (ResKDNF.eval_eq_true_iff G₂ b).mp hb₂
                rcases hG₂ s₂ hs₂ with ⟨l, hlt, rfl⟩ | hs₂F
                · have hl1 := (ResKTerm.eval_eq_true_iff s₁ b).mp he₁ l hlt
                  have hl2 := (ResKTerm.eval_eq_true_iff [negLit l] b).mp he₂ (negLit l)
                    List.mem_cons_self
                  rw [Lit.eval_negLit, hl1] at hl2; cases hl2
                · exact (ResKDNF.eval_eq_true_iff F b).mpr ⟨s₂, hs₂F, he₂⟩
              · exact (ResKDNF.eval_eq_true_iff F b).mpr ⟨s₁, hs₁F, he₁⟩

private theorem axiom_zeroBranch_superset {n : Nat} {ρ : PartialRes n} {c c' C : Clause n}
    {P : ResKDT n}
    (hrc : applyResClause ρ c = some c')
    (hnt : isNonTautClause C = true)
    (hPC : ∀ a : Assignment n, Clause.eval C a = false → P.eval a = false)
    (hPsem : ∀ a : Assignment n, P.eval a = c.eval (patchAssign ρ a)) :
    ∀ l ∈ c', l ∈ C := by
  intro l hl'
  dsimp only [applyResClause] at hrc
  by_cases hs : c.any (litSatBy ρ) = true
  · rw [ite_eq_left_iff.mpr fun hn => absurd hs hn] at hrc; cases hrc
  · have hsf : c.any (litSatBy ρ) = false := Bool.eq_false_iff.mpr hs
    rw [hsf] at hrc; simp only [Bool.false_eq_true, ↓reduceIte] at hrc
    injection hrc with hceq; subst hceq
    let cF : Clause n := c.filter (fun x => !(litKilledBy ρ x))
    have hc_eval : ∀ a : Assignment n, cF.eval a = c.eval (patchAssign ρ a) := by
      intro a
      have h := applyResClause_eval ρ c a
      dsimp only [applyResClause] at h
      rw [hsf] at h; exact h
    if hnin : l ∈ C then
      exact hnin
    else
    let a₀ := falsifyingAssign C
    by_cases hneg : negLit l ∈ C
    · have hl_true : l.eval a₀ = true := by
        rcases l with ⟨v, (_ | _)⟩
        · dsimp only [negLit] at hneg
          have hav := falsifyingAssign_var_of_pos hnt hneg
          simp [Lit.eval, a₀, hav]
        · dsimp only [negLit] at hneg
          have hav := falsifyingAssign_var_of_neg hneg
          simp [Lit.eval, a₀, hav]
      have hc'_true : cF.eval a₀ = true :=
        (Clause.eval_eq_true_iff cF a₀).mpr ⟨l, hl', hl_true⟩
      have hP_false : P.eval a₀ = false := hPC a₀ (falsifyingAssign_eval_false hnt)
      rw [hPsem a₀, ← hc_eval a₀, hc'_true] at hP_false; cases hP_false
    · let a₁ : Assignment n := fun u => if u = l.var then l.sign else a₀ u
      have hC_false : C.eval a₁ = false := by
        apply Bool.eq_false_iff.mpr; intro ht
        obtain ⟨m, hm, hme⟩ := (Clause.eval_eq_true_iff C a₁).mp ht
        have hmv : m.var ≠ l.var := by
          intro heq
          rcases m with ⟨mv, ms⟩; rcases l with ⟨lv, ls⟩
          dsimp only at heq; subst heq
          cases ms <;> cases ls
          · exact hnin hm
          · exact hneg hm
          · exact hneg hm
          · exact hnin hm
        have hme₀ : m.eval a₀ = true := by
          dsimp only [Lit.eval, a₁] at hme
          rwa [ite_eq_right_iff.mpr fun h => absurd h hmv] at hme
        have hC₀ := (Clause.eval_eq_true_iff C a₀).mpr ⟨m, hm, hme₀⟩
        rw [falsifyingAssign_eval_false hnt] at hC₀; cases hC₀
      have hl_true : l.eval a₁ = true := by
        dsimp only [Lit.eval, a₁]; simp
      have hc'_true : cF.eval a₁ = true :=
        (Clause.eval_eq_true_iff cF a₁).mpr ⟨l, hl', hl_true⟩
      have hP_false : P.eval a₁ = false := hPC a₁ hC_false
      rw [hPsem a₁, ← hc_eval a₁, hc'_true] at hP_false; cases hP_false

/-- **Segerlind–Buss–Impagliazzo (*FOCS 2002* / *SICOMP 2004*, Corollary 5.2) —
Decision-Tree Height to DAG-Resolution Width (`[propext, Quot.sound]`):**
If `π : ResKProof k cnf` is a valid `Res(k)` refutation and under partial restriction `ρ` every
derived line `s.dnf` (`s ∈ π.steps`) is computed by a decision tree of height at most `h`, then
`applyResCNF ρ cnf` admits a general `DAGResProof` of width at most
`max (cnfWidth (applyResCNF ρ cnf)) (3 * h)`. -/
theorem resK_dt_height_to_dagRes_width {k n : Nat} {cnf : CNF n}
    (ρ : PartialRes n) (h : Nat) (π : ResKProof k cnf)
    (hDT : ∀ s ∈ π.steps, ∃ T : ResKDT n,
      T.height ≤ h ∧ ∀ a : Assignment n, T.eval a = (applyResDNF ρ s.dnf).eval a) :
    ∃ δ : DAGResProof (applyResCNF ρ cnf),
      δ.width ≤ max (cnfWidth (applyResCNF ρ cnf)) (3 * h) := by
  let cnf' := applyResCNF ρ cnf
  let W := max (cnfWidth cnf') (3 * h)
  have hW_cnf : cnfWidth cnf' ≤ W := Nat.le_max_left _ _
  have hW_3h : 3 * h ≤ W := Nat.le_max_right _ _
  have hstep_sim : ∀ (ss : List (ResKStep n)),
      (∀ s ∈ ss, s ∈ π.steps) →
      ∀ (prev : List (ResKDNF n)) (tr : WidthDAGTrace cnf' W),
        (∀ F ∈ prev, ∃ P : ResKDT n,
          P.height ≤ h ∧
          (∀ a, P.eval a = (applyResDNF ρ F).eval a) ∧
          (∀ C ∈ P.zeroBranchClauses, C.length ≤ h ∧ isNonTautClause C = true ∧
            (∀ a, Clause.eval C a = false → P.eval a = false) ∧
            ∃ idx : Nat, GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C)) →
        resKStepsValid k cnf prev ss = true →
        ∃ tr' : WidthDAGTrace cnf' W,
          (∃ ext, tr'.steps = tr.steps ++ ext) ∧
          (∀ F ∈ prev ++ ss.map ResKStep.dnf, ∃ P : ResKDT n,
            P.height ≤ h ∧
            (∀ a, P.eval a = (applyResDNF ρ F).eval a) ∧
            (∀ C ∈ P.zeroBranchClauses, C.length ≤ h ∧ isNonTautClause C = true ∧
              (∀ a, Clause.eval C a = false → P.eval a = false) ∧
              ∃ idx : Nat, GetElem?.getElem? (tr'.steps.map DAGResStep.clause) idx = some C)) := by
    intro ss
    induction ss with
    | nil =>
        intro _ prev tr hprev _
        exact ⟨tr, ⟨[], (List.append_nil _).symm⟩, by simpa using hprev⟩
    | cons s ss ih =>
        intro hmem prev tr hprev hv
        obtain ⟨hv1, hv2⟩ := (Bool.and_eq_true _ _).mp hv
        obtain ⟨T₀, hT₀_h, hT₀_ev⟩ := hDT s (hmem s List.mem_cons_self)
        let P := pruneDT T₀ (fun _ => none)
        have hP_h : P.height ≤ h := Nat.le_trans (pruneDT_height_le T₀ _) hT₀_h
        have hP_ev : ∀ a, P.eval a = (applyResDNF ρ s.dnf).eval a :=
          fun a => (pruneDT_empty_eval T₀ a).trans (hT₀_ev a)
        have hP_z : ∀ C ∈ P.zeroBranchClauses,
            C.length ≤ h ∧ isNonTautClause C = true ∧
            (∀ a, Clause.eval C a = false → P.eval a = false) := by
          intro C hC
          obtain ⟨_, hlen, hnt, hev⟩ := pruneDT_zeroBranch_props T₀ (fun _ => none) []
            rfl (fun _ hm => by cases hm) C hC
          exact ⟨Nat.le_trans hlen (by simpa using hP_h), hnt, hev⟩
        have hderP : WidthDerivesAll cnf' W tr P.zeroBranchClauses := by
          rcases resKStep_two_premise_sound hv1 with ⟨c, hc, rfl⟩ |
            ⟨i₁, G₁, F, hg₁, hsF, hsem₁⟩ | ⟨i₁, i₂, G₁, G₂, F, hg₁, hg₂, hsF, hsem₂⟩
          · cases hrc : applyResClause ρ c with
            | none =>
                have hz_nil : P.zeroBranchClauses = [] := by
                  cases hz : P.zeroBranchClauses with
                  | nil => rfl
                  | cons C cs =>
                      exfalso
                      have hCz := hP_z C (hz ▸ List.mem_cons_self)
                      let a₀ := falsifyingAssign C
                      have hPf : P.eval a₀ = false := hCz.2.2 a₀ (falsifyingAssign_eval_false hCz.2.1)
                      have hct : c.eval (patchAssign ρ a₀) = true := by
                        have h := applyResClause_eval ρ c a₀; rwa [hrc] at h
                      have hPt : P.eval a₀ = true := by
                        rw [hP_ev a₀, applyResDNF_eval]
                        dsimp only [ResKStep.dnf]
                        rw [clauseToDNF_eval, hct]
                      rw [hPt] at hPf; cases hPf
                rw [hz_nil]
                exact ⟨tr, ⟨[], (List.append_nil _).symm⟩, fun _ hm => by cases hm⟩
            | some c' =>
                have hc'_mem : c' ∈ cnf' := List.mem_filterMap.mpr ⟨c, hc, hrc⟩
                have hc'_w : clauseWidth c' ≤ W :=
                  Nat.le_trans (clauseWidth_le_cnfWidth hc'_mem) hW_cnf
                obtain ⟨tr₁, idx_ax, e₁, hg_ax⟩ :=
                  widthDerives_push tr (.axiomClause c') (decide_eq_true hc'_mem) hc'_w
                obtain ⟨tr₂, e₂, hall⟩ := widthDerivesAll_from_list P.zeroBranchClauses tr₁
                  fun C hC tr0 he0 => by
                    obtain ⟨hlenC, hntC, hevC⟩ := hP_z C hC
                    have hsub : ∀ l ∈ c', l ∈ C :=
                      axiom_zeroBranch_superset hrc hntC hevC fun a => by
                        rw [hP_ev a, applyResDNF_eval]
                        dsimp only [ResKStep.dnf]
                        exact clauseToDNF_eval c (patchAssign ρ a)
                    exact widthDerives_weaken tr0 (widthTrace_mono he0 hg_ax) hsub
                      (Nat.le_trans (clauseWidth_le_length C) (by omega))
                exact ⟨tr₂, ext_trans_local e₁ e₂, hall⟩
          · obtain ⟨P₁, hP₁_h, hP₁_ev, hP₁_z⟩ := hprev G₁ (List.mem_of_getElem? hg₁)
            refine widthDerivesAll_from_list P.zeroBranchClauses tr fun C hC tr0 he0 => ?_
            obtain ⟨hlenC, hntC, hevC⟩ := hP_z C hC
            refine widthDerives_along_first_dt (T₁ := P₁) (T₂ := .leaf true) P₁ [] C tr0
              (fun C₁ hC₁ => by
                obtain ⟨_, _, _, idx, hidx⟩ := hP₁_z C₁ hC₁
                exact ⟨idx, widthTrace_mono he0 hidx⟩)
              (fun _ hm => by cases hm)
              (fun _ hm => hm)
              (fun _ hm => by cases hm)
              hntC
              (by dsimp only [ResKDT.height]; omega)
              (fun a ha hP₁t => ?_)
            exfalso
            have hGt : G₁.eval (patchAssign ρ a) = true := by
              rw [← applyResDNF_eval, ← hP₁_ev a]; exact hP₁t
            have hFt : s.dnf.eval (patchAssign ρ a) = true := hsF ▸ hsem₁ _ hGt
            have hPt : P.eval a = true := by rw [hP_ev a, applyResDNF_eval]; exact hFt
            have hPf : P.eval a = false := hevC a ha
            rw [hPt] at hPf; cases hPf
          · obtain ⟨P₁, hP₁_h, hP₁_ev, hP₁_z⟩ := hprev G₁ (List.mem_of_getElem? hg₁)
            obtain ⟨P₂, hP₂_h, hP₂_ev, hP₂_z⟩ := hprev G₂ (List.mem_of_getElem? hg₂)
            refine widthDerivesAll_from_list P.zeroBranchClauses tr fun C hC tr0 he0 => ?_
            obtain ⟨hlenC, hntC, hevC⟩ := hP_z C hC
            refine widthDerives_along_first_dt (T₁ := P₁) (T₂ := P₂) P₁ [] C tr0
              (fun C₁ hC₁ => by
                obtain ⟨_, _, _, idx, hidx⟩ := hP₁_z C₁ hC₁
                exact ⟨idx, widthTrace_mono he0 hidx⟩)
              (fun C₂ hC₂ => by
                obtain ⟨_, _, _, idx, hidx⟩ := hP₂_z C₂ hC₂
                exact ⟨idx, widthTrace_mono he0 hidx⟩)
              (fun _ hm => hm)
              (fun _ hm => by cases hm)
              hntC
              (by omega)
              (fun a ha hP₁t => ?_)
            cases hP₂b : P₂.eval a with
            | false => rfl
            | true =>
                exfalso
                have hG₁t : G₁.eval (patchAssign ρ a) = true := by
                  rw [← applyResDNF_eval, ← hP₁_ev a]; exact hP₁t
                have hG₂t : G₂.eval (patchAssign ρ a) = true := by
                  rw [← applyResDNF_eval, ← hP₂_ev a]; exact hP₂b
                have hFt : s.dnf.eval (patchAssign ρ a) = true := hsF ▸ hsem₂ _ hG₁t hG₂t
                have hPt : P.eval a = true := by rw [hP_ev a, applyResDNF_eval]; exact hFt
                have hPf : P.eval a = false := hevC a ha
                rw [hPt] at hPf; cases hPf
        obtain ⟨tr₁, e₁, hallP⟩ := hderP
        have hprev' : ∀ F ∈ prev ++ [s.dnf], ∃ Q : ResKDT n,
            Q.height ≤ h ∧
            (∀ a, Q.eval a = (applyResDNF ρ F).eval a) ∧
            (∀ C ∈ Q.zeroBranchClauses, C.length ≤ h ∧ isNonTautClause C = true ∧
              (∀ a, Clause.eval C a = false → Q.eval a = false) ∧
              ∃ idx : Nat, GetElem?.getElem? (tr₁.steps.map DAGResStep.clause) idx = some C) := by
          intro F hF
          rcases List.mem_append.mp hF with h1 | h2
          · obtain ⟨Q, hQh, hQev, hQz⟩ := hprev F h1
            refine ⟨Q, hQh, hQev, fun C hC => ?_⟩
            obtain ⟨hl, hnt, hev, idx, hidx⟩ := hQz C hC
            exact ⟨hl, hnt, hev, idx, widthTrace_mono e₁ hidx⟩
          · obtain rfl := List.mem_singleton.mp h2
            refine ⟨P, hP_h, hP_ev, fun C hC => ?_⟩
            obtain ⟨hl, hnt, hev⟩ := hP_z C hC
            exact ⟨hl, hnt, hev, hallP C hC⟩
        obtain ⟨tr₂, e₂, hall_ss⟩ := ih (fun x hx => hmem x (List.mem_cons_of_mem s hx))
          (prev ++ [s.dnf]) tr₁ hprev' hv2
        refine ⟨tr₂, ext_trans_local e₁ e₂, ?_⟩
        simpa [List.append_assoc] using hall_ss
  let tr0 : WidthDAGTrace cnf' W := ⟨[], rfl, Nat.zero_le W⟩
  obtain ⟨tr₁, _, hall⟩ := hstep_sim π.steps (fun _ hm => hm) [] tr0
    (fun _ hm => by cases hm) π.valid
  have hnil_mem : ([] : ResKDNF n) ∈ [] ++ π.steps.map ResKStep.dnf := by
    rw [List.nil_append]
    refine List.mem_map.mpr ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, π.last_nil⟩
  obtain ⟨P_nil, hP_nil_h, hP_nil_ev, hP_nil_z⟩ := hall [] hnil_mem
  obtain ⟨tr₂, idx_nil, _, hg_nil⟩ :=
    widthDerives_along_first_dt (T₁ := P_nil) (T₂ := .leaf true) P_nil [] [] tr₁
      (fun C₁ hC₁ => by obtain ⟨_, _, _, idx, hidx⟩ := hP_nil_z C₁ hC₁; exact ⟨idx, hidx⟩)
      (fun _ hm => by cases hm)
      (fun _ hm => hm)
      (fun _ hm => by cases hm)
      rfl
      (by dsimp only [List.length_nil, ResKDT.height]; omega)
      (fun a _ hPt => by
        rw [hP_nil_ev a] at hPt
        cases hPt)
  have hfin_valid : dagStepsValid cnf' [] (tr₂.steps ++ [.weaken idx_nil []]) = true := by
    rw [dagStepsValid_append_local, List.nil_append, Bool.and_eq_true]
    refine ⟨tr₂.valid, ?_⟩
    dsimp only [dagStepsValid, DAGResStep.isValid]
    rw [hg_nil]
    rfl
  have hfin_ne : tr₂.steps ++ [DAGResStep.weaken idx_nil ([] : Clause n)] ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  let δ : DAGResProof cnf' :=
    { steps := tr₂.steps ++ [.weaken idx_nil []]
      valid := hfin_valid
      nonempty := hfin_ne
      last_nil := by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl }
  refine ⟨δ, ?_⟩
  refine dagStepsWidth_le_of_all fun st hst => ?_
  rcases List.mem_append.mp hst with h1 | h2
  · exact Nat.le_trans (clauseWidth_le_dagStepsWidth h1) tr₂.width_le
  · obtain rfl := List.mem_singleton.mp h2
    exact Nat.zero_le W

/-! ## Section 2: `(k + 1)`-Block Restriction Space & `k`-DNF Switching Lemma -/

/-- Count elements of `xs` satisfying Boolean predicate `p`. -/
def countTrue {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countTrue p xs

/-- Sum a `Nat`-valued function across a list. -/
def sumMap {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumMap f xs

private theorem countTrue_append {α : Type} (p : α → Bool) :
    ∀ xs ys : List α, countTrue p (xs ++ ys) = countTrue p xs + countTrue p ys
  | [], _ => by simp [countTrue]
  | x :: xs, ys => by
      simp only [List.cons_append, countTrue, countTrue_append p xs ys, Nat.add_assoc]

private theorem countTrue_map {α β : Type} (p : β → Bool) (g : α → β) :
    ∀ xs : List α, countTrue p (xs.map g) = countTrue (fun x => p (g x)) xs
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, countTrue, countTrue_map p g xs]

private theorem countTrue_flatMap {α β : Type} (p : β → Bool) (g : α → List β) :
    ∀ xs : List α, countTrue p (xs.flatMap g) = sumMap (fun x => countTrue p (g x)) xs
  | [] => rfl
  | x :: xs => by
      simp only [List.flatMap_cons, countTrue_append, sumMap, countTrue_flatMap p g xs]

private theorem countTrue_le_length {α : Type} (p : α → Bool) :
    ∀ xs : List α, countTrue p xs ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := countTrue_le_length p xs
      dsimp only [countTrue, List.length_cons]
      cases p x <;> simp <;> omega

private theorem countTrue_mono {α : Type} {p q : α → Bool}
    (xs : List α) (h : ∀ x ∈ xs, p x = true → q x = true) :
    countTrue p xs ≤ countTrue q xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      dsimp only [countTrue]
      cases hp : p x
      · simp; omega
      · have hq := h x List.mem_cons_self hp
        rw [hq]; simp; omega

private theorem countTrue_eq_zero_of_all_false {α : Type} {p : α → Bool}
    (xs : List α) (h : ∀ x ∈ xs, p x = false) : countTrue p xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [countTrue]
      rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
      rfl

private theorem countTrue_or_le {α : Type} (p q : α → Bool) :
    ∀ xs : List α, countTrue (fun y => p y || q y) xs ≤ countTrue p xs + countTrue q xs
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := countTrue_or_le p q xs
      dsimp only [countTrue]
      by_cases hp : p x = true <;> by_cases hq : q x = true <;> simp [hp, hq] <;> omega

private theorem countTrue_any_le_sumMap {α β : Type} (f : β → α → Bool) (bs : List β) (xs : List α) :
    countTrue (fun x => bs.any (fun b => f b x)) xs ≤ sumMap (fun b => countTrue (f b) xs) bs := by
  induction bs with
  | nil =>
      have hz : countTrue (fun x => ([] : List β).any (fun b => f b x)) xs = 0 :=
        countTrue_eq_zero_of_all_false xs (fun _ _ => rfl)
      rw [hz]
      exact Nat.zero_le _
  | cons b bs ih =>
      dsimp only [sumMap]
      have h1 : countTrue (fun x => (b :: bs).any (fun b' => f b' x)) xs ≤
          countTrue (f b) xs + countTrue (fun x => bs.any (fun b' => f b' x)) xs := by
        simpa [List.any_cons] using countTrue_or_le (f b) (fun x => bs.any (fun b' => f b' x)) xs
      exact Nat.le_trans h1 (Nat.add_le_add_left ih _)

private theorem sumMap_add {α : Type} (f g : α → Nat) :
    ∀ xs : List α, sumMap (fun x => f x + g x) xs = sumMap f xs + sumMap g xs
  | [] => rfl
  | x :: xs => by dsimp only [sumMap]; rw [sumMap_add f g xs]; omega

private theorem mul_sumMap {α : Type} (c : Nat) (f : α → Nat) :
    ∀ xs : List α, c * sumMap f xs = sumMap (fun x => c * f x) xs
  | [] => Nat.mul_zero c
  | x :: xs => by dsimp only [sumMap]; rw [Nat.mul_add, mul_sumMap c f xs]

private theorem sumMap_le_sumMap {α : Type} {f g : α → Nat} (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) : sumMap f xs ≤ sumMap g xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      dsimp only [sumMap]
      exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem sumMap_const {α : Type} (c : Nat) :
    ∀ xs : List α, sumMap (fun _ => c) xs = xs.length * c
  | [] => by simp [sumMap]
  | _ :: xs => by
      dsimp only [sumMap, List.length_cons]
      rw [sumMap_const c xs, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem sumMap_comm {α β : Type} (h : α → β → Nat) (xs : List α) (ys : List β) :
    sumMap (fun x => sumMap (fun y => h x y) ys) xs =
      sumMap (fun y => sumMap (fun x => h x y) xs) ys := by
  induction xs with
  | nil =>
      dsimp only [sumMap]
      symm
      simpa [Nat.zero_mul] using sumMap_const 0 ys
  | cons x xs ih =>
      dsimp only [sumMap]
      rw [ih, ← sumMap_add]

private theorem pow_succ_ge_linear (a : Nat) :
    ∀ n : Nat, a ^ (n + 1) + (n + 1) * a ^ n ≤ (a + 1) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
      have ih := pow_succ_ge_linear a n
      rw [Nat.pow_succ (a + 1) (n + 1)]
      calc a ^ (n + 2) + (n + 2) * a ^ (n + 1)
          = a ^ (n + 1) * a + a ^ (n + 1) + (n + 1) * (a ^ n * a) := by
              have hn2 : n + 2 = (n + 1) + 1 := rfl
              rw [hn2, Nat.pow_succ a (n + 1), Nat.pow_succ a n, Nat.add_mul (n + 1) 1, Nat.one_mul]
              ac_rfl
        _ ≤ (a ^ (n + 1) + (n + 1) * a ^ n) * (a + 1) := by
              rw [Nat.mul_add _ a 1, Nat.mul_one, Nat.add_mul (a ^ (n + 1)) ((n + 1) * a ^ n) a,
                Nat.mul_assoc (n + 1) (a ^ n) a]
              omega
        _ ≤ (a + 1) ^ (n + 1) * (a + 1) := Nat.mul_le_mul_right (a + 1) ih

private theorem two_mul_pred_pow_le {Q : Nat} (hQ : 1 ≤ Q) :
    2 * (Q - 1) ^ Q ≤ Q ^ Q := by
  cases Q with
  | zero => omega
  | succ a =>
      simp only [Nat.add_sub_cancel]
      cases a with
      | zero => simp
      | succ a' =>
          let b := a' + 1
          have hlin : b ^ (b + 1) + (b + 1) * b ^ b ≤ (b + 1) ^ (b + 1) :=
            pow_succ_ge_linear b b
          have hmul : b ^ (b + 1) ≤ (b + 1) * b ^ b := by
            rw [Nat.pow_succ b b, Nat.mul_comm]
            exact Nat.mul_le_mul_right (b ^ b) (Nat.le_succ b)
          calc 2 * b ^ (b + 1)
              = b ^ (b + 1) + b ^ (b + 1) := Nat.two_mul _
            _ ≤ b ^ (b + 1) + (b + 1) * b ^ b := Nat.add_le_add_left hmul _
            _ ≤ (b + 1) ^ (b + 1) := hlin

private theorem two_pow_mul_pred_pow_le {Q : Nat} (hQ : 1 ≤ Q) (s : Nat) :
    2 ^ s * (Q - 1) ^ (Q * s) ≤ Q ^ (Q * s) := by
  have hbase := two_mul_pred_pow_le hQ
  have hpow := Nat.pow_le_pow_left hbase s
  rwa [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow

private theorem mul_lt_helper {a b c d : Nat} (h : a < c) (hb : b < d) :
    a * d + b < c * d := by
  have h1 : a + 1 ≤ c := h
  calc a * d + b < a * d + d := Nat.add_lt_add_left hb _
    _ = (a + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ c * d := Nat.mul_le_mul_right d h1

/-- Variable `(e, j)` in block `e : Fin m` at coordinate `j : Fin (k + 1)` inside `Fin (m * (k + 1))`. -/
def blockVar (m k : Nat) (e : Fin m) (j : Fin (k + 1)) : Fin (m * (k + 1)) :=
  ⟨e.val * (k + 1) + j.val, mul_lt_helper e.isLt j.isLt⟩

/-- Block index `e : Fin m` of a variable `v : Fin (m * (k + 1))`. -/
def varBlock {m k : Nat} (v : Fin (m * (k + 1))) : Fin m :=
  ⟨v.val / (k + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr v.isLt⟩

/-- Within-block coordinate `j : Fin (k + 1)` of a variable `v : Fin (m * (k + 1))`. -/
def varCoord {m k : Nat} (v : Fin (m * (k + 1))) : Fin (k + 1) :=
  ⟨v.val % (k + 1), Nat.mod_lt v.val (Nat.succ_pos k)⟩

@[simp] private theorem varBlock_blockVar (m k : Nat) (e : Fin m) (j : Fin (k + 1)) :
    varBlock (blockVar m k e j) = e := by
  apply Fin.ext
  dsimp only [varBlock, blockVar]
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt j.isLt, Nat.add_zero]

@[simp] private theorem varCoord_blockVar (m k : Nat) (e : Fin m) (j : Fin (k + 1)) :
    varCoord (blockVar m k e j) = j := by
  apply Fin.ext
  dsimp only [varCoord, blockVar]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

@[simp] private theorem blockVar_varBlock_varCoord {m k : Nat} (v : Fin (m * (k + 1))) :
    blockVar m k (varBlock v) (varCoord v) = v := by
  apply Fin.ext
  dsimp only [blockVar, varBlock, varCoord]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod v.val (k + 1)

/-- Enumerate all `2 ^ d` Boolean vectors of length `d`. -/
def allBoolVecs : Nat → List (List Bool)
  | 0 => [[]]
  | d + 1 => (allBoolVecs d).map (false :: ·) ++ (allBoolVecs d).map (true :: ·)

private theorem allBoolVecs_length : ∀ d : Nat, (allBoolVecs d).length = 2 ^ d
  | 0 => rfl
  | d + 1 => by
      simp only [allBoolVecs, List.length_append, List.length_map, allBoolVecs_length d, Nat.pow_succ]
      omega

private theorem length_of_mem_allBoolVecs :
    ∀ {d : Nat} {bs : List Bool}, bs ∈ allBoolVecs d → bs.length = d
  | 0, bs, h => by obtain rfl := List.mem_singleton.mp h; rfl
  | d + 1, bs, h => by
      rcases List.mem_append.mp h with h0 | h1
      · obtain ⟨bs', hbs', rfl⟩ := List.mem_map.mp h0
        simp [length_of_mem_allBoolVecs hbs']
      · obtain ⟨bs', hbs', rfl⟩ := List.mem_map.mp h1
        simp [length_of_mem_allBoolVecs hbs']

private theorem nodup_allBoolVecs : ∀ d : Nat, (allBoolVecs d).Nodup
  | 0 => List.nodup_singleton []
  | d + 1 => by
      dsimp only [allBoolVecs]
      refine List.nodup_append.mpr ⟨List.Nodup.map (fun _ _ h => List.cons.inj h |>.2) (nodup_allBoolVecs d),
        List.Nodup.map (fun _ _ h => List.cons.inj h |>.2) (nodup_allBoolVecs d), ?_⟩
      intro x hx y hy heq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      cases heq

private theorem mem_allBoolVecs_of_length :
    ∀ {d : Nat} {bs : List Bool}, bs.length = d → bs ∈ allBoolVecs d
  | 0, [], _ => List.mem_cons_self
  | d + 1, b :: bs, h => by
      have hbs : bs ∈ allBoolVecs d := mem_allBoolVecs_of_length (by simpa using h)
      dsimp only [allBoolVecs]
      cases b
      · exact List.mem_append_left _ (List.mem_map_of_mem hbs)
      · exact List.mem_append_right _ (List.mem_map_of_mem hbs)

/-- A single-block `(k + 1)`-restriction outcome `(star, bits)`: leaves coordinate `star` free
(`none`) and assigns every other coordinate `j ≠ star` to `some (bits.getD j.val false)`. -/
abbrev SingleBlockOutcome (k : Nat) := Fin (k + 1) × List Bool

/-- Cardinality `(k + 1) * 2 ^ (k + 1)` of `allSingleBlockOutcomes k`. -/
def blockOutcomeCard (k : Nat) : Nat :=
  (k + 1) * 2 ^ (k + 1)

/-- Exhaustive duplicate-free list of all `(k + 1) * 2 ^ (k + 1)` outcomes on a single block. -/
def allSingleBlockOutcomes (k : Nat) : List (SingleBlockOutcome k) :=
  (List.finRange (k + 1)).flatMap fun star =>
    (allBoolVecs (k + 1)).map fun bits => (star, bits)

private theorem allSingleBlockOutcomes_length (k : Nat) :
    (allSingleBlockOutcomes k).length = blockOutcomeCard k := by
  dsimp only [allSingleBlockOutcomes, blockOutcomeCard]
  have haux : ∀ xs : List (Fin (k + 1)),
      (xs.flatMap fun star => (allBoolVecs (k + 1)).map fun bits => (star, bits)).length =
        xs.length * 2 ^ (k + 1) := by
    intro xs
    induction xs with
    | nil => simp
    | cons _ xs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, allBoolVecs_length, ih,
          List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [haux, List.length_finRange]

private theorem blockOutcomeCard_pos (k : Nat) : 1 ≤ blockOutcomeCard k := by
  dsimp only [blockOutcomeCard]
  have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
  exact Nat.le_trans this (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))

private theorem nodup_allSingleBlockOutcomes (k : Nat) : (allSingleBlockOutcomes k).Nodup := by
  dsimp only [allSingleBlockOutcomes]
  have hgen : ∀ xs : List (Fin (k + 1)), xs.Nodup →
      (xs.flatMap fun star => (allBoolVecs (k + 1)).map fun bits => (star, bits)).Nodup := by
    intro xs
    induction xs with
    | nil => intro _; exact List.nodup_nil
    | cons s xs ih =>
        intro hnd
        obtain ⟨hnin, hxs⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨List.Nodup.map (fun _ _ h => Prod.mk.inj h |>.2)
          (nodup_allBoolVecs (k + 1)), ih hxs, ?_⟩
        intro p hp q hq heq
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
        obtain ⟨s', hs', hqm⟩ := List.mem_flatMap.mp hq
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hqm
        exact hnin ((Prod.mk.inj heq).1 ▸ hs')
  exact hgen _ (List.nodup_finRange (k + 1))

private theorem mem_allSingleBlockOutcomes {k : Nat} (star : Fin (k + 1)) {bits : List Bool}
    (hlen : bits.length = k + 1) : (star, bits) ∈ allSingleBlockOutcomes k := by
  dsimp only [allSingleBlockOutcomes]
  exact List.mem_flatMap.mpr ⟨star, List.mem_finRange star,
    List.mem_map_of_mem (mem_allBoolVecs_of_length hlen)⟩

/-- Evaluate a `SingleBlockOutcome k` on coordinate `j : Fin (k + 1)`. -/
def evalSingleOutcome {k : Nat} (o : SingleBlockOutcome k) (j : Fin (k + 1)) : Option Bool :=
  if j = o.1 then none else some (o.2.getD j.val false)

/-- Induced partial restriction of an `m`-block outcome list `ω`. -/
def outcomeToRes (m k : Nat) (ω : List (SingleBlockOutcome k)) : PartialRes (m * (k + 1)) :=
  fun v =>
    match ω[(varBlock v).val]? with
    | some o => evalSingleOutcome o (varCoord v)
    | none => none

/-- Induced partial restriction of a partial block assignment `fixed : Nat → Option (SingleBlockOutcome k)`. -/
def fixedToRes (m k : Nat) (fixed : Nat → Option (SingleBlockOutcome k)) :
    PartialRes (m * (k + 1)) :=
  fun v =>
    match fixed (varBlock v).val with
    | some o => evalSingleOutcome o (varCoord v)
    | none => none

/-- Update a partial block assignment `fixed` at block index `e` to `some o`. -/
def setFixed {k : Nat} (fixed : Nat → Option (SingleBlockOutcome k)) (e : Nat)
    (o : SingleBlockOutcome k) : Nat → Option (SingleBlockOutcome k) :=
  fun i => if i = e then some o else fixed i

/-- Enumerate all `m`-block outcome lists extending `fixed` on the suffix `m - rem .. m - 1`. -/
def restrictedOutcomesFrom (m k : Nat) (fixed : Nat → Option (SingleBlockOutcome k)) :
    Nat → List (List (SingleBlockOutcome k))
  | 0 => [[]]
  | rem + 1 =>
      let i := m - (rem + 1)
      let rest := restrictedOutcomesFrom m k fixed rem
      match fixed i with
      | some o => rest.map (fun ω => o :: ω)
      | none => (allSingleBlockOutcomes k).flatMap (fun o => rest.map (fun ω => o :: ω))

/-- Full `(k + 1)`-block restriction product space `Ω_{m, k}` of size `(blockOutcomeCard k) ^ m`. -/
def allBlockOutcomes (m k : Nat) : List (List (SingleBlockOutcome k)) :=
  restrictedOutcomesFrom m k (fun _ => none) m

private def countFreeFrom {α : Type} (m : Nat) (fixed : Nat → Option α) : Nat → Nat
  | 0 => 0
  | rem + 1 =>
      (match fixed (m - (rem + 1)) with | some _ => 0 | none => 1) + countFreeFrom m fixed rem

private theorem restrictedOutcomesFrom_length (m k : Nat)
    (fixed : Nat → Option (SingleBlockOutcome k)) :
    ∀ rem : Nat,
      (restrictedOutcomesFrom m k fixed rem).length =
        (blockOutcomeCard k) ^ (countFreeFrom m fixed rem)
  | 0 => rfl
  | rem + 1 => by
      dsimp only [restrictedOutcomesFrom, countFreeFrom]
      cases fixed (m - (rem + 1)) with
      | some o =>
          rw [List.length_map, restrictedOutcomesFrom_length m k fixed rem, Nat.zero_add]
      | none =>
          have haux : ∀ (os : List (SingleBlockOutcome k)) (r : List (List (SingleBlockOutcome k))),
              (os.flatMap fun o => r.map (o :: ·)).length = os.length * r.length := by
            intro os r
            induction os with
            | nil => simp
            | cons _ os ih =>
                rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
                  Nat.add_mul, Nat.one_mul, Nat.add_comm]
          rw [haux, allSingleBlockOutcomes_length, restrictedOutcomesFrom_length m k fixed rem,
            Nat.add_comm 1 _, Nat.pow_succ, Nat.mul_comm]

/-- Cardinality of `allBlockOutcomes m k` equals `(blockOutcomeCard k) ^ m`. -/
theorem allBlockOutcomes_length (m k : Nat) :
    (allBlockOutcomes m k).length = (blockOutcomeCard k) ^ m := by
  dsimp only [allBlockOutcomes]
  rw [restrictedOutcomesFrom_length]
  have hc : ∀ rem,
      countFreeFrom m (fun _ : Nat => (none : Option (SingleBlockOutcome k))) rem = rem := by
    intro rem
    induction rem with
    | zero => rfl
    | succ rem ih =>
        dsimp only [countFreeFrom]
        rw [ih]
        omega
  rw [hc m]

private theorem restrictedOutcomesFrom_pos (m k : Nat)
    (fixed : Nat → Option (SingleBlockOutcome k)) (rem : Nat) :
    1 ≤ (restrictedOutcomesFrom m k fixed rem).length := by
  rw [restrictedOutcomesFrom_length]
  exact Nat.one_le_pow _ _ (blockOutcomeCard_pos k)

private theorem restrictedOutcomesFrom_congr (m k : Nat)
    {f₁ f₂ : Nat → Option (SingleBlockOutcome k)} :
    ∀ (rem : Nat), (∀ i, m - rem ≤ i → i < m → f₁ i = f₂ i) →
      rem ≤ m →
      restrictedOutcomesFrom m k f₁ rem = restrictedOutcomesFrom m k f₂ rem
  | 0, _, _ => rfl
  | rem + 1, h, hle => by
      dsimp only [restrictedOutcomesFrom]
      have hi : f₁ (m - (rem + 1)) = f₂ (m - (rem + 1)) := h _ (Nat.le_refl _) (by omega)
      have hrest := restrictedOutcomesFrom_congr m k rem (fun i hi1 hi2 => h i (by omega) hi2) (by omega)
      rw [hi, hrest]

private theorem restrictedOutcomesFrom_elem_spec (m k : Nat)
    (fixed : Nat → Option (SingleBlockOutcome k)) :
    ∀ (rem : Nat), rem ≤ m → ∀ {ω : List (SingleBlockOutcome k)},
      ω ∈ restrictedOutcomesFrom m k fixed rem →
      ω.length = rem ∧
      ∀ j < rem, match fixed (m - rem + j) with
        | some o => ω[j]? = some o
        | none => ∃ o ∈ allSingleBlockOutcomes k, ω[j]? = some o
  | 0, _, ω, hω => by
      obtain rfl := List.mem_singleton.mp hω
      exact ⟨rfl, fun _ hj => by omega⟩
  | rem + 1, hle, ω, hω => by
      dsimp only [restrictedOutcomesFrom] at hω
      cases hf : fixed (m - (rem + 1)) with
      | some o =>
          rw [hf] at hω
          obtain ⟨ω', hω', rfl⟩ := List.mem_map.mp hω
          obtain ⟨hlen, hidx⟩ := restrictedOutcomesFrom_elem_spec m k fixed rem (by omega) hω'
          refine ⟨by simp [hlen], fun j hj => ?_⟩
          cases j with
          | zero => simp only [Nat.add_zero, hf]; rfl
          | succ j' =>
              have hsh : m - (rem + 1) + (j' + 1) = m - rem + j' := by omega
              rw [hsh, List.getElem?_cons_succ]
              exact hidx j' (by omega)
      | none =>
          rw [hf] at hω
          obtain ⟨o, ho, hmap⟩ := List.mem_flatMap.mp hω
          obtain ⟨ω', hω', rfl⟩ := List.mem_map.mp hmap
          obtain ⟨hlen, hidx⟩ := restrictedOutcomesFrom_elem_spec m k fixed rem (by omega) hω'
          refine ⟨by simp [hlen], fun j hj => ?_⟩
          cases j with
          | zero =>
              simp only [Nat.add_zero, hf]
              exact ⟨o, ho, rfl⟩
          | succ j' =>
              have hsh : m - (rem + 1) + (j' + 1) = m - rem + j' := by omega
              rw [hsh, List.getElem?_cons_succ]
              exact hidx j' (by omega)

/-- Exact Fubini conditioning on block `e₀ < m` when `fixed e₀ = none`. -/
private theorem fubini_restrictedOutcomesFrom (m k : Nat)
    (fixed : Nat → Option (SingleBlockOutcome k)) {e₀ : Nat}
    (hfree : fixed e₀ = none) :
    ∀ (rem : Nat), rem ≤ m → m - rem ≤ e₀ → e₀ < m →
      ∀ (P : List (SingleBlockOutcome k) → Bool),
      countTrue P (restrictedOutcomesFrom m k fixed rem) =
        sumMap (fun o => countTrue P (restrictedOutcomesFrom m k (setFixed fixed e₀ o) rem))
          (allSingleBlockOutcomes k)
  | 0, _, he₀, he_lt, _ => by omega
  | rem + 1, hle, he₀, he_lt, P => by
      by_cases hie : m - (rem + 1) = e₀
      · dsimp only [restrictedOutcomesFrom]
        have hf_i : fixed (m - (rem + 1)) = none := by rw [hie, hfree]
        rw [hf_i, countTrue_flatMap]
        refine congrArg₂ sumMap (funext fun o => ?_) rfl
        have hsf_i : setFixed fixed e₀ o (m - (rem + 1)) = some o := by
          dsimp only [setFixed]; exact ite_eq_left_iff.mpr fun hn => absurd hie hn
        rw [hsf_i]
        have hrest_eq : restrictedOutcomesFrom m k (setFixed fixed e₀ o) rem =
            restrictedOutcomesFrom m k fixed rem := by
          refine restrictedOutcomesFrom_congr m k rem (fun j hj1 _ => ?_) (by omega)
          dsimp only [setFixed]
          have hne : j ≠ e₀ := by omega
          exact ite_eq_right_iff.mpr fun h => absurd h hne
        rw [hrest_eq]
      · have he₀' : m - rem ≤ e₀ := by omega
        dsimp only [restrictedOutcomesFrom]
        cases hf_i : fixed (m - (rem + 1)) with
        | some o' =>
            have hsf : ∀ o, setFixed fixed e₀ o (m - (rem + 1)) = some o' := fun o => by
              dsimp only [setFixed]
              rw [ite_eq_right_iff.mpr fun h => absurd h hie]
              exact hf_i
            simp only [hsf, countTrue_map]
            exact fubini_restrictedOutcomesFrom m k fixed hfree rem (by omega) he₀' he_lt
              (fun ω => P (o' :: ω))
        | none =>
            have hsf : ∀ o, setFixed fixed e₀ o (m - (rem + 1)) = none := fun o => by
              dsimp only [setFixed]
              rw [ite_eq_right_iff.mpr fun h => absurd h hie]
              exact hf_i
            simp only [hsf, countTrue_flatMap, countTrue_map]
            have hinner : ∀ o',
                countTrue (fun ω => P (o' :: ω)) (restrictedOutcomesFrom m k fixed rem) =
                  sumMap (fun o => countTrue (fun ω => P (o' :: ω))
                    (restrictedOutcomesFrom m k (setFixed fixed e₀ o) rem))
                    (allSingleBlockOutcomes k) :=
              fun o' => fubini_restrictedOutcomesFrom m k fixed hfree rem (by omega) he₀' he_lt
                (fun ω => P (o' :: ω))
            simp only [hinner]
            exact sumMap_comm _ _ _

private theorem fubini_full (m k : Nat) (fixed : Nat → Option (SingleBlockOutcome k))
    {e₀ : Nat} (he₀ : e₀ < m) (hfree : fixed e₀ = none)
    (P : List (SingleBlockOutcome k) → Bool) :
    countTrue P (restrictedOutcomesFrom m k fixed m) =
      sumMap (fun o => countTrue P (restrictedOutcomesFrom m k (setFixed fixed e₀ o) m))
        (allSingleBlockOutcomes k) :=
  fubini_restrictedOutcomesFrom m k fixed hfree m (Nat.le_refl m) (by omega) he₀ P

private theorem countFreeFrom_setFixed_of_none {k : Nat} (m : Nat)
    (fixed : Nat → Option (SingleBlockOutcome k)) {e₀ : Nat} (o : SingleBlockOutcome k)
    (hfree : fixed e₀ = none) :
    ∀ (rem : Nat), rem ≤ m → m - rem ≤ e₀ → e₀ < m →
      countFreeFrom m (setFixed fixed e₀ o) rem + 1 = countFreeFrom m fixed rem
  | 0, _, he₀, he_lt => by omega
  | rem + 1, hle, he₀, he_lt => by
      dsimp only [countFreeFrom]
      by_cases hie : m - (rem + 1) = e₀
      · have hsf : setFixed fixed e₀ o (m - (rem + 1)) = some o := by
          dsimp only [setFixed]; exact ite_eq_left_iff.mpr fun hn => absurd hie hn
        have hf : fixed (m - (rem + 1)) = none := hie ▸ hfree
        have hrem : countFreeFrom m (setFixed fixed e₀ o) rem = countFreeFrom m fixed rem := by
          have hgen : ∀ (r : Nat), r ≤ m → e₀ < m - r →
              countFreeFrom m (setFixed fixed e₀ o) r = countFreeFrom m fixed r := by
            intro r
            induction r with
            | zero => intro _ _; rfl
            | succ r ihg =>
                intro hr hlt
                dsimp only [countFreeFrom, setFixed]
                have hne : m - (r + 1) ≠ e₀ := by omega
                rw [ite_eq_right_iff.mpr fun h => absurd h hne, ihg (by omega) (by omega)]
          exact hgen rem (by omega) (by omega)
        rw [hsf, hf, hrem]
        dsimp only
        omega
      · have hsf : setFixed fixed e₀ o (m - (rem + 1)) = fixed (m - (rem + 1)) := by
          dsimp only [setFixed]; exact ite_eq_right_iff.mpr fun h => absurd h hie
        rw [hsf]
        have ih := countFreeFrom_setFixed_of_none m fixed o hfree rem (by omega) (by omega) he_lt
        omega

private theorem length_full_eq_mul_setFixed (m k : Nat)
    (fixed : Nat → Option (SingleBlockOutcome k)) {e₀ : Nat} (o : SingleBlockOutcome k)
    (he₀ : e₀ < m) (hfree : fixed e₀ = none) :
    (restrictedOutcomesFrom m k fixed m).length =
      blockOutcomeCard k * (restrictedOutcomesFrom m k (setFixed fixed e₀ o) m).length := by
  rw [restrictedOutcomesFrom_length, restrictedOutcomesFrom_length]
  have hc := countFreeFrom_setFixed_of_none m fixed o hfree m (Nat.le_refl m) (by omega) he₀
  rw [← hc, Nat.pow_succ, Nat.mul_comm]

private theorem sumMap_skip_one_le {α : Type} [DecidableEq α]
    {xs : List α} (hnd : xs.Nodup) {x₀ : α} (hx₀ : x₀ ∈ xs)
    (f : α → Nat) (L : Nat) (hle : ∀ x ∈ xs, x ≠ x₀ → f x ≤ L) :
    sumMap f xs ≤ f x₀ + (xs.length - 1) * L := by
  induction xs with
  | nil => cases hx₀
  | cons y ys ih =>
      obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [sumMap, List.length_cons]
      rcases List.mem_cons.mp hx₀ with rfl | hmem
      · rw [Nat.add_sub_cancel]
        have hrest : sumMap f ys ≤ ys.length * L := by
          calc sumMap f ys ≤ sumMap (fun _ => L) ys :=
                sumMap_le_sumMap ys fun z hz => hle z (List.mem_cons_of_mem x₀ hz)
                  (fun heq => hy_nin (heq ▸ hz))
            _ = ys.length * L := sumMap_const L ys
        exact Nat.add_le_add_left hrest (f x₀)
      · have hyne : y ≠ x₀ := fun heq => hy_nin (heq ▸ hmem)
        have hyL : f y ≤ L := hle y List.mem_cons_self hyne
        have hih := ih hys_nd hmem (fun z hz hne => hle z (List.mem_cons_of_mem y hz) hne)
        have hpos : 1 ≤ ys.length := List.length_pos_of_mem hmem
        have hmul : L + (ys.length - 1) * L = ys.length * L := by
          have : 1 + (ys.length - 1) = ys.length := by omega
          calc L + (ys.length - 1) * L = (1 + (ys.length - 1)) * L := by rw [Nat.add_mul, Nat.one_mul]
            _ = ys.length * L := by rw [this]
        rw [Nat.add_sub_cancel]
        omega

/-- Multi-block 1-witness failure bound: if `bs` is a non-empty nodup list of free blocks and
fixing `e ↦ goodO e` for every `e ∈ bs` forces `bad ω = false`, then
`(blockOutcomeCard k) ^ bs.length * countTrue bad S ≤ ((blockOutcomeCard k) ^ bs.length - 1) * S.length`. -/
private theorem witness_blocks_fail_bound (m k : Nat)
    (bs : List Nat) (hnd : bs.Nodup) (hne : bs ≠ [])
    (fixed : Nat → Option (SingleBlockOutcome k))
    (hbs : ∀ e ∈ bs, e < m ∧ fixed e = none)
    (goodO : Nat → SingleBlockOutcome k)
    (hgood_mem : ∀ e ∈ bs, goodO e ∈ allSingleBlockOutcomes k)
    (bad : List (SingleBlockOutcome k) → Bool)
    (hkill : ∀ ω ∈ restrictedOutcomesFrom m k fixed m,
      (∀ e ∈ bs, ω[e]? = some (goodO e)) → bad ω = false) :
    (blockOutcomeCard k) ^ bs.length * countTrue bad (restrictedOutcomesFrom m k fixed m) ≤
      ((blockOutcomeCard k) ^ bs.length - 1) * (restrictedOutcomesFrom m k fixed m).length := by
  induction bs generalizing fixed with
  | nil => exact False.elim (hne rfl)
  | cons e bs' ih =>
      obtain ⟨he_nin, hbs'_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨he_lt, he_free⟩ := hbs e List.mem_cons_self
      let B := blockOutcomeCard k
      have hB1 : 1 ≤ B := blockOutcomeCard_pos k
      let S := restrictedOutcomesFrom m k fixed m
      let S_good := restrictedOutcomesFrom m k (setFixed fixed e (goodO e)) m
      let L₀ := S_good.length
      have hS_len : S.length = B * L₀ := length_full_eq_mul_setFixed m k fixed (goodO e) he_lt he_free
      have hL_eq : ∀ o : SingleBlockOutcome k,
          (restrictedOutcomesFrom m k (setFixed fixed e o) m).length = L₀ := fun o => by
        have h1 := length_full_eq_mul_setFixed m k fixed o he_lt he_free
        have h2 := hS_len
        exact Nat.eq_of_mul_eq_mul_left hB1 (h1.symm.trans h2)
      have hfub := fubini_full m k fixed he_lt he_free bad
      have hskip := sumMap_skip_one_le (nodup_allSingleBlockOutcomes k)
        (hgood_mem e List.mem_cons_self)
        (fun o => countTrue bad (restrictedOutcomesFrom m k (setFixed fixed e o) m))
        L₀
        (fun o _ _ => by rw [← hL_eq o]; exact countTrue_le_length bad _)
      rw [allSingleBlockOutcomes_length] at hskip
      have hmem_sub : ∀ ω ∈ S_good, ω ∈ S ∧ ω[e]? = some (goodO e) := by
        intro ω hω
        have hsp := restrictedOutcomesFrom_elem_spec m k (setFixed fixed e (goodO e)) m
          (Nat.le_refl m) hω
        have hget : ω[e]? = some (goodO e) := by
          have hj := hsp.2 e he_lt
          rw [Nat.sub_self, Nat.zero_add] at hj
          dsimp only [setFixed] at hj
          rwa [ite_eq_left_iff.mpr fun hn => absurd rfl hn] at hj
        have hmemS : ∀ (rem : Nat), rem ≤ m → ∀ {w : List (SingleBlockOutcome k)},
            (goodO e ∈ allSingleBlockOutcomes k) →
            w ∈ restrictedOutcomesFrom m k (setFixed fixed e (goodO e)) rem →
            w ∈ restrictedOutcomesFrom m k fixed rem := by
          intro rem
          induction rem with
          | zero => intro _ _ _ hw; exact hw
          | succ r ihr =>
              intro hle w hgm hw
              dsimp only [restrictedOutcomesFrom] at hw ⊢
              by_cases hie : m - (r + 1) = e
              · have hsf : setFixed fixed e (goodO e) (m - (r + 1)) = some (goodO e) := by
                  dsimp only [setFixed]; exact ite_eq_left_iff.mpr fun hn => absurd hie hn
                have hf : fixed (m - (r + 1)) = none := hie ▸ he_free
                rw [hsf] at hw; rw [hf]
                obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
                exact List.mem_flatMap.mpr ⟨goodO e, hgm,
                  List.mem_map_of_mem (ihr (by omega) hgm hw')⟩
              · have hsf : setFixed fixed e (goodO e) (m - (r + 1)) = fixed (m - (r + 1)) := by
                  dsimp only [setFixed]; exact ite_eq_right_iff.mpr fun h => absurd h hie
                rw [hsf] at hw
                cases hf : fixed (m - (r + 1)) with
                | some o' =>
                    rw [hf] at hw
                    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
                    exact List.mem_map_of_mem (ihr (by omega) hgm hw')
                | none =>
                    rw [hf] at hw
                    obtain ⟨o', ho', hmap⟩ := List.mem_flatMap.mp hw
                    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hmap
                    exact List.mem_flatMap.mpr ⟨o', ho',
                      List.mem_map_of_mem (ihr (by omega) hgm hw')⟩
        exact ⟨hmemS m (Nat.le_refl m) (hgood_mem e List.mem_cons_self) hω, hget⟩
      cases bs' with
      | nil =>
          have hzero : countTrue bad S_good = 0 :=
            countTrue_eq_zero_of_all_false S_good fun ω hω => by
              obtain ⟨hωS, hωe⟩ := hmem_sub ω hω
              exact hkill ω hωS fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hωe
          simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.pow_one]
          rw [hzero, Nat.zero_add] at hskip
          calc B * countTrue bad S
              = B * sumMap (fun o => countTrue bad (restrictedOutcomesFrom m k (setFixed fixed e o) m))
                  (allSingleBlockOutcomes k) := by rw [hfub]
            _ ≤ B * ((B - 1) * L₀) := Nat.mul_le_mul_left B hskip
            _ = (B - 1) * (B * L₀) := Nat.mul_left_comm _ _ _
            _ = (B - 1) * S.length := by rw [← hS_len]
      | cons e₂ bs₂ =>
          let bs' := e₂ :: bs₂
          have hbs'_ne : bs' ≠ [] := List.cons_ne_nil _ _
          have hbs'_free : ∀ x ∈ bs', x < m ∧ setFixed fixed e (goodO e) x = none := by
            intro x hx
            obtain ⟨hx_lt, hx_f⟩ := hbs x (List.mem_cons_of_mem e hx)
            have hne_xe : x ≠ e := fun heq => he_nin (heq ▸ hx)
            refine ⟨hx_lt, ?_⟩
            dsimp only [setFixed]
            rw [ite_eq_right_iff.mpr fun h => absurd h hne_xe]
            exact hx_f
          have hih := ih hbs'_nd hbs'_ne (setFixed fixed e (goodO e)) hbs'_free
            (fun x hx => hgood_mem x (List.mem_cons_of_mem e hx))
            (fun ω hω hall => by
              obtain ⟨hωS, hωe⟩ := hmem_sub ω hω
              refine hkill ω hωS fun x hx => ?_
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hωe
              · exact hall x hx')
          let P' := B ^ bs'.length
          have hP'1 : 1 ≤ P' := Nat.one_le_pow _ _ hB1
          change (P' * B) * countTrue bad S ≤ (P' * B - 1) * S.length
          have hsum_le : P' * countTrue bad S ≤ ((P' - 1) + P' * (B - 1)) * L₀ := by
            calc P' * countTrue bad S
                = P' * sumMap (fun o => countTrue bad (restrictedOutcomesFrom m k (setFixed fixed e o) m))
                    (allSingleBlockOutcomes k) := by rw [hfub]
              _ ≤ P' * (countTrue bad S_good + (B - 1) * L₀) := Nat.mul_le_mul_left P' hskip
              _ = P' * countTrue bad S_good + P' * ((B - 1) * L₀) := Nat.mul_add _ _ _
              _ ≤ (P' - 1) * L₀ + P' * ((B - 1) * L₀) := Nat.add_le_add_right hih _
              _ = ((P' - 1) + P' * (B - 1)) * L₀ := by
                    rw [← Nat.mul_assoc P' (B - 1) L₀, ← Nat.add_mul]
          have halg : (P' - 1) + P' * (B - 1) = P' * B - 1 := by
            have h1 : P' * (B - 1) + P' = P' * B := by
              calc P' * (B - 1) + P' = P' * ((B - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
                _ = P' * B := by rw [Nat.sub_add_cancel hB1]
            omega
          rw [halg] at hsum_le
          calc (P' * B) * countTrue bad S
              = B * (P' * countTrue bad S) := by ac_rfl
            _ ≤ B * ((P' * B - 1) * L₀) := Nat.mul_le_mul_left B hsum_le
            _ = (P' * B - 1) * (B * L₀) := Nat.mul_left_comm _ _ _
            _ = (P' * B - 1) * S.length := by rw [← hS_len]

/-- Convert a Boolean vector `bs` into a total assignment on `Fin N` (`false` out of range). -/
def vecToAssign {N : Nat} (bs : List Bool) : Assignment N :=
  fun v => bs.getD v.val false

private theorem assign_mem_allBoolVecs {N : Nat} (a : Assignment N) :
    ∃ bs ∈ allBoolVecs N, ∀ v : Fin N, vecToAssign bs v = a v := by
  let bs := (List.finRange N).map a
  have hlen : bs.length = N := by simp [bs]
  refine ⟨bs, mem_allBoolVecs_of_length hlen, fun v => ?_⟩
  dsimp only [vecToAssign, bs]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_finRange]; exact v.isLt), Option.map_some,
    Option.getD_some, List.getElem_finRange]
  simp

/-- Computable exact constant check: `G` evaluates to `b` under all `2 ^ N` assignments. -/
def isConstDNF {N : Nat} (G : ResKDNF N) (b : Bool) : Bool :=
  (allBoolVecs N).all (fun bs => G.eval (vecToAssign bs) == b)

private theorem isConstDNF_iff {N : Nat} (G : ResKDNF N) (b : Bool) :
    isConstDNF G b = true ↔ ∀ a : Assignment N, G.eval a = b := by
  dsimp only [isConstDNF]
  rw [List.all_eq_true]
  constructor
  · intro h a
    obtain ⟨bs, hbs, ha⟩ := assign_mem_allBoolVecs a
    have hfun : vecToAssign bs = a := funext ha
    rw [← hfun]
    exact beq_iff_eq.mp (h bs hbs)
  · intro h bs _
    exact beq_iff_eq.mpr (h (vecToAssign bs))

/-- Computable exact check that DNF `G` over `N` variables admits a decision tree of height `≤ H`. -/
def hasDTBool {N : Nat} : Nat → ResKDNF N → Bool
  | 0, G => isConstDNF G true || isConstDNF G false
  | H + 1, G =>
      isConstDNF G true || isConstDNF G false ||
      (List.finRange N).any (fun v =>
        hasDTBool H (applyResDNF (setRes (fun _ => none) v false) G) &&
        hasDTBool H (applyResDNF (setRes (fun _ => none) v true) G))

/-- Soundness of `hasDTBool`: when `hasDTBool H G = true`, there exists `T : ResKDT N` of height
`≤ H` computing `G`. -/
theorem exists_dt_of_hasDTBool {N : Nat} :
    ∀ (H : Nat) {G : ResKDNF N}, hasDTBool H G = true →
      ∃ T : ResKDT N, T.height ≤ H ∧ ∀ a : Assignment N, T.eval a = G.eval a
  | 0, G, h => by
      dsimp only [hasDTBool] at h
      rcases (Bool.or_eq_true _ _).mp h with ht | hf
      · exact ⟨.leaf true, Nat.le_refl 0, fun a => ((isConstDNF_iff G true).mp ht a).symm⟩
      · exact ⟨.leaf false, Nat.le_refl 0, fun a => ((isConstDNF_iff G false).mp hf a).symm⟩
  | H + 1, G, h => by
      dsimp only [hasDTBool] at h
      rcases (Bool.or_eq_true _ _).mp h with hconst | hbr
      · rcases (Bool.or_eq_true _ _).mp hconst with ht | hf
        · exact ⟨.leaf true, Nat.zero_le _, fun a => ((isConstDNF_iff G true).mp ht a).symm⟩
        · exact ⟨.leaf false, Nat.zero_le _, fun a => ((isConstDNF_iff G false).mp hf a).symm⟩
      · obtain ⟨v, _, hv⟩ := List.any_eq_true.mp hbr
        obtain ⟨hlo, hhi⟩ := (Bool.and_eq_true _ _).mp hv
        obtain ⟨T₀, hT₀h, hT₀e⟩ := exists_dt_of_hasDTBool H hlo
        obtain ⟨T₁, hT₁h, hT₁e⟩ := exists_dt_of_hasDTBool H hhi
        refine ⟨.branch v T₀ T₁, ?_, fun a => ?_⟩
        · dsimp only [ResKDT.height]; omega
        · dsimp only [ResKDT.eval]
          cases hav : a v with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hT₀e a, applyResDNF_eval]
              congr 1; funext u
              dsimp only [patchAssign, setRes]
              split_ifs with huv
              · subst huv; exact hav.symm
              · rfl
          | true =>
              simp only [↓reduceIte]
              rw [hT₁e a, applyResDNF_eval]
              congr 1; funext u
              dsimp only [patchAssign, setRes]
              split_ifs with huv
              · subst huv; exact hav.symm
              · rfl

private theorem hasDTBool_mono {N : Nat} :
    ∀ {H₁ H₂ : Nat}, H₁ ≤ H₂ → ∀ (G : ResKDNF N),
      hasDTBool H₁ G = true → hasDTBool H₂ G = true := by
  intro H₁ H₂ hle
  induction H₁ generalizing H₂ with
  | zero =>
      intro G h
      cases H₂ with
      | zero => exact h
      | succ H₂' =>
          dsimp only [hasDTBool] at h ⊢
          rw [h, Bool.true_or]
  | succ H₁' ih =>
      intro G h
      cases H₂ with
      | zero => omega
      | succ H₂' =>
          dsimp only [hasDTBool] at h ⊢
          rcases (Bool.or_eq_true _ _).mp h with hc | hbr
          · rw [hc, Bool.true_or]
          · refine (Bool.or_eq_true _ _).mpr (Or.inr ?_)
            obtain ⟨v, hv_mem, hv⟩ := List.any_eq_true.mp hbr
            obtain ⟨h0, h1⟩ := (Bool.and_eq_true _ _).mp hv
            exact List.any_eq_true.mpr ⟨v, hv_mem, (Bool.and_eq_true _ _).mpr
              ⟨ih (by omega) _ h0, ih (by omega) _ h1⟩⟩

private theorem hasDTBool_congr_eval {N : Nat} :
    ∀ (H : Nat) {G₁ G₂ : ResKDNF N},
      (∀ a : Assignment N, G₁.eval a = G₂.eval a) →
      hasDTBool H G₁ = hasDTBool H G₂
  | 0, G₁, G₂, heq => by
      have hc : ∀ b, isConstDNF G₁ b = isConstDNF G₂ b := fun b => by
        apply Bool.eq_iff_iff.mpr
        rw [isConstDNF_iff, isConstDNF_iff]
        exact ⟨fun h a => (heq a).symm.trans (h a), fun h a => (heq a).trans (h a)⟩
      dsimp only [hasDTBool]
      rw [hc true, hc false]
  | H + 1, G₁, G₂, heq => by
      have hc : ∀ b, isConstDNF G₁ b = isConstDNF G₂ b := fun b => by
        apply Bool.eq_iff_iff.mpr
        rw [isConstDNF_iff, isConstDNF_iff]
        exact ⟨fun h a => (heq a).symm.trans (h a), fun h a => (heq a).trans (h a)⟩
      dsimp only [hasDTBool]
      rw [hc true, hc false]
      congr 1; congr 1; funext v
      have hsub : ∀ b, hasDTBool H (applyResDNF (setRes (fun _ => none) v b) G₁) =
          hasDTBool H (applyResDNF (setRes (fun _ => none) v b) G₂) := fun b =>
        hasDTBool_congr_eval H fun a => by
          rw [applyResDNF_eval, applyResDNF_eval, heq]
      rw [hsub false, hsub true]

private theorem hasDTBool_of_nil_mem {N : Nat} (H : Nat) {G : ResKDNF N} (hm : ([] : ResKTerm N) ∈ G) :
    hasDTBool H G = true := by
  refine hasDTBool_mono (Nat.zero_le H) G ?_
  dsimp only [hasDTBool]
  refine (Bool.or_eq_true _ _).mpr (Or.inl ((isConstDNF_iff G true).mpr fun a => ?_))
  exact (ResKDNF.eval_eq_true_iff G a).mpr ⟨[], hm, rfl⟩

private theorem hasDTBool_nil {N : Nat} (H : Nat) : hasDTBool H ([] : ResKDNF N) = true := by
  refine hasDTBool_mono (Nat.zero_le H) [] ?_
  dsimp only [hasDTBool]
  exact (Bool.or_eq_true _ _).mpr (Or.inr ((isConstDNF_iff [] false).mpr fun _ => rfl))

/-- Partial restriction setting `vs[i] ↦ bs[i]` (earlier occurrences take precedence). -/
def assignVarList {N : Nat} : List (Fin N) → List Bool → PartialRes N
  | [], _ => fun _ => none
  | v :: vs, [] => setRes (assignVarList vs []) v false
  | v :: vs, b :: bs => setRes (assignVarList vs bs) v b

private theorem hasDTBool_of_branch_vars {N : Nat} :
    ∀ (vs : List (Fin N)) (H : Nat) (G : ResKDNF N),
      (∀ bs ∈ allBoolVecs vs.length, hasDTBool H (applyResDNF (assignVarList vs bs) G) = true) →
      hasDTBool (vs.length + H) G = true
  | [], H, G, hall => by
      have h0 := hall [] List.mem_cons_self
      have hev : ∀ a, (applyResDNF (assignVarList [] []) G).eval a = G.eval a := by
        intro a; rw [applyResDNF_eval]; rfl
      simpa [hasDTBool_congr_eval H hev] using h0
  | v :: vs, H, G, hall => by
      rw [List.length_cons, Nat.add_right_comm]
      dsimp only [hasDTBool]
      refine (Bool.or_eq_true _ _).mpr (Or.inr (List.any_eq_true.mpr ⟨v, List.mem_finRange v, ?_⟩))
      refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩
      · refine hasDTBool_of_branch_vars vs H _ fun bs hbs => ?_
        have hmem : (false :: bs) ∈ allBoolVecs (v :: vs).length :=
          List.mem_append_left _ (List.mem_map_of_mem hbs)
        have h := hall (false :: bs) hmem
        refine (hasDTBool_congr_eval H ?_).symm.trans h
        intro a
        rw [applyResDNF_eval, applyResDNF_eval, applyResDNF_eval]
        congr 1; funext u
        dsimp only [patchAssign, assignVarList, setRes]
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte]; rfl
        · simp only [huv, ↓reduceIte]
          cases assignVarList vs bs u <;> rfl
      · refine hasDTBool_of_branch_vars vs H _ fun bs hbs => ?_
        have hmem : (true :: bs) ∈ allBoolVecs (v :: vs).length :=
          List.mem_append_right _ (List.mem_map_of_mem hbs)
        have h := hall (true :: bs) hmem
        refine (hasDTBool_congr_eval H ?_).symm.trans h
        intro a
        rw [applyResDNF_eval, applyResDNF_eval, applyResDNF_eval]
        congr 1; funext u
        dsimp only [patchAssign, assignVarList, setRes]
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte]; rfl
        · simp only [huv, ↓reduceIte]
          cases assignVarList vs bs u <;> rfl

/-- Clean a DNF by dropping inconsistent terms (`x_v` and `¬x_v` in one term) and deduplicating
literals within each surviving term. -/
def cleanDNF {N : Nat} (F : ResKDNF N) : ResKDNF N :=
  (F.filter isNonTautClause).map dedupLits

private theorem cleanDNF_eval {N : Nat} (F : ResKDNF N) (a : Assignment N) :
    (cleanDNF F).eval a = F.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [ResKDNF.eval_eq_true_iff, ResKDNF.eval_eq_true_iff]
  constructor
  · rintro ⟨t', ht', hev'⟩
    obtain ⟨t, htf, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨htF, _⟩ := List.mem_filter.mp htf
    refine ⟨t, htF, (ResKTerm.eval_eq_true_iff t a).mpr fun l hl => ?_⟩
    exact (ResKTerm.eval_eq_true_iff (dedupLits t) a).mp hev' l (mem_dedupLits.mpr hl)
  · rintro ⟨t, htF, hev⟩
    have hnt : isNonTautClause t = true := by
      refine (isNonTautClause_iff t).mpr fun l hl hneg => ?_
      have h1 := (ResKTerm.eval_eq_true_iff t a).mp hev l hl
      have h2 := (ResKTerm.eval_eq_true_iff t a).mp hev (negLit l) hneg
      rw [Lit.eval_negLit, h1] at h2; cases h2
    refine ⟨dedupLits t, List.mem_map_of_mem (List.mem_filter.mpr ⟨htF, hnt⟩), ?_⟩
    exact (ResKTerm.eval_eq_true_iff _ a).mpr fun l hl =>
      (ResKTerm.eval_eq_true_iff t a).mp hev l (mem_dedupLits.mp hl)

private theorem isKDNF_cleanDNF {N r : Nat} {F : ResKDNF N} (h : isKDNF r F = true) :
    isKDNF r (cleanDNF F) = true := by
  refine isKDNF_eq_true_iff.mpr fun t' ht' => ?_
  obtain ⟨t, htf, rfl⟩ := List.mem_map.mp ht'
  obtain ⟨htF, _⟩ := List.mem_filter.mp htf
  exact Nat.le_trans (length_dedupLits_le t) (isKDNF_eq_true_iff.mp h t htF)

/-- Deduplicated list of block indices touched by term `t`. -/
def termBlocks {m k : Nat} (t : ResKTerm (m * (k + 1))) : List Nat :=
  dedupLits (t.map fun l => (varBlock l.var).val)

private theorem termBlocks_nodup {m k : Nat} (t : ResKTerm (m * (k + 1))) :
    (termBlocks t).Nodup :=
  nodup_dedupLits _

private theorem termBlocks_length_le {m k : Nat} (t : ResKTerm (m * (k + 1))) :
    (termBlocks t).length ≤ t.length := by
  calc (termBlocks t).length ≤ (t.map fun l => (varBlock l.var).val).length := length_dedupLits_le _
    _ = t.length := List.length_map _

private theorem mem_termBlocks_iff {m k : Nat} (t : ResKTerm (m * (k + 1))) (e : Nat) :
    e ∈ termBlocks t ↔ ∃ l ∈ t, (varBlock l.var).val = e := by
  dsimp only [termBlocks]
  rw [mem_dedupLits, List.mem_map]

/-- Greedy maximal block-disjoint subfamily of `F`, tracking already-used blocks `used`. -/
def greedyDisjointAux {m k : Nat} : List Nat → ResKDNF (m * (k + 1)) → ResKDNF (m * (k + 1))
  | _, [] => []
  | used, t :: ts =>
      let tb := termBlocks t
      if tb.any (fun e => memBool e used) then
        greedyDisjointAux used ts
      else
        t :: greedyDisjointAux (dedupLits (used ++ tb)) ts

/-- Union of deduplicated block indices across a list of terms `D`. -/
def blocksOfTerms {m k : Nat} (D : ResKDNF (m * (k + 1))) : List Nat :=
  dedupLits (D.flatMap termBlocks)

private theorem blocksOfTerms_nodup {m k : Nat} (D : ResKDNF (m * (k + 1))) :
    (blocksOfTerms D).Nodup :=
  nodup_dedupLits _

private theorem mem_blocksOfTerms_iff {m k : Nat} (D : ResKDNF (m * (k + 1))) (e : Nat) :
    e ∈ blocksOfTerms D ↔ ∃ t ∈ D, e ∈ termBlocks t := by
  dsimp only [blocksOfTerms]
  rw [mem_dedupLits, List.mem_flatMap]

private theorem blocksOfTerms_length_le {m k r : Nat} (D : ResKDNF (m * (k + 1)))
    (hD : ∀ t ∈ D, t.length ≤ r) :
    (blocksOfTerms D).length ≤ r * D.length := by
  have hflat : ∀ ts : ResKDNF (m * (k + 1)), (∀ t ∈ ts, t.length ≤ r) →
      (ts.flatMap termBlocks).length ≤ r * ts.length := by
    intro ts
    induction ts with
    | nil => intro _; exact Nat.zero_le _
    | cons t ts ih =>
        intro hts
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
        have h1 := Nat.le_trans (termBlocks_length_le t) (hts t List.mem_cons_self)
        have h2 := ih fun x hx => hts x (List.mem_cons_of_mem t hx)
        omega
  exact Nat.le_trans (length_dedupLits_le _) (hflat D hD)

/-- Pairwise block-disjointness of a list of terms `D`. -/
def PairwiseBlockDisjoint {m k : Nat} : ResKDNF (m * (k + 1)) → Prop
  | [] => True
  | t :: ts => (∀ e ∈ termBlocks t, e ∉ blocksOfTerms ts) ∧ PairwiseBlockDisjoint ts

private theorem greedyDisjointAux_spec {m k : Nat}
    (F : ResKDNF (m * (k + 1))) (used : List Nat) :
    (∀ t ∈ greedyDisjointAux used F, t ∈ F ∧ ∀ e ∈ termBlocks t, e ∉ used) ∧
    PairwiseBlockDisjoint (greedyDisjointAux used F) ∧
    (∀ t ∈ F, t ≠ [] → ∃ e ∈ termBlocks t, e ∈ used ∨ e ∈ blocksOfTerms (greedyDisjointAux used F)) := by
  induction F generalizing used with
  | nil => exact ⟨(fun _ h => by cases h), trivial, (fun _ h _ => by cases h)⟩
  | cons t ts ih =>
      dsimp only [greedyDisjointAux]
      by_cases hov : (termBlocks t).any (fun e => memBool e used) = true
      · rw [ite_eq_left_iff.mpr fun hn => absurd hov hn]
        obtain ⟨hsub, hpwd, hcov⟩ := ih used
        refine ⟨fun s hs => ⟨List.mem_cons_of_mem t (hsub s hs).1, (hsub s hs).2⟩, hpwd, ?_⟩
        intro s hs hs_ne
        rcases List.mem_cons.mp hs with rfl | hsts
        · obtain ⟨e, he, hm⟩ := List.any_eq_true.mp hov
          exact ⟨e, he, Or.inl (memBool_iff_mem_local.mp hm)⟩
        · exact hcov s hsts hs_ne
      · have hov_f : (termBlocks t).any (fun e => memBool e used) = false := Bool.eq_false_iff.mpr hov
        rw [hov_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        let used' := dedupLits (used ++ termBlocks t)
        obtain ⟨hsub, hpwd, hcov⟩ := ih used'
        refine ⟨?_, ⟨?_, hpwd⟩, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hsts
          · refine ⟨List.mem_cons_self, fun e he hmem => ?_⟩
            exact hov (List.any_eq_true.mpr ⟨e, he, memBool_iff_mem_local.mpr hmem⟩)
          · obtain ⟨hs1, hs2⟩ := hsub s hsts
            refine ⟨List.mem_cons_of_mem t hs1, fun e he hmem => ?_⟩
            exact hs2 e he (mem_dedupLits.mpr (List.mem_append_left _ hmem))
        · intro e he hmemB
          obtain ⟨s, hs, hes⟩ := (mem_blocksOfTerms_iff _ e).mp hmemB
          exact (hsub s hs).2 e hes (mem_dedupLits.mpr (List.mem_append_right _ he))
        · intro s hs hs_ne
          rcases List.mem_cons.mp hs with rfl | hsts
          · cases s with
            | nil => exact False.elim (hs_ne rfl)
            | cons l ls =>
                have he : (varBlock l.var).val ∈ termBlocks (l :: ls) :=
                  (mem_termBlocks_iff _ _).mpr ⟨l, List.mem_cons_self, rfl⟩
                exact ⟨(varBlock l.var).val, he, Or.inr
                  ((mem_blocksOfTerms_iff _ _).mpr ⟨l :: ls, List.mem_cons_self, he⟩)⟩
          · obtain ⟨e, he, hcase⟩ := hcov s hsts hs_ne
            rcases hcase with hu' | hB'
            · rcases List.mem_append.mp (mem_dedupLits.mp hu') with hu | htb
              · exact ⟨e, he, Or.inl hu⟩
              · exact ⟨e, he, Or.inr ((mem_blocksOfTerms_iff _ _).mpr ⟨t, List.mem_cons_self, htb⟩)⟩
            · obtain ⟨s', hs', hes'⟩ := (mem_blocksOfTerms_iff _ _).mp hB'
              exact ⟨e, he, Or.inr
                ((mem_blocksOfTerms_iff _ _).mpr ⟨s', List.mem_cons_of_mem t hs', hes'⟩)⟩

private theorem exists_unmentioned_coord {k : Nat} (cs : List (Fin (k + 1))) (hlen : cs.length ≤ k) :
    ∃ star : Fin (k + 1), star ∉ cs := by
  cases hfl : (List.finRange (k + 1)).filter (fun j => !(memBool j cs)) with
  | cons star _ =>
      have hm : star ∈ (List.finRange (k + 1)).filter (fun j => !(memBool j cs)) := by
        rw [hfl]; exact List.mem_cons_self
      have hnf : memBool star cs = false := by simpa using (List.mem_filter.mp hm).2
      refine ⟨star, fun hin => ?_⟩
      have ht := memBool_iff_mem_local.mpr hin
      rw [hnf] at ht; cases ht
  | nil =>
      exfalso
      have hsub : ∀ x ∈ List.finRange (k + 1), x ∈ cs := fun x hx => by
        have hnf := List.filter_eq_nil_iff.mp hfl x hx
        cases hm : memBool x cs with
        | true => exact memBool_iff_mem_local.mp hm
        | false => exfalso; exact hnf (by simp [hm])
      have hle := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset
        (List.finRange (k + 1)) cs (List.nodup_finRange (k + 1)) hsub
      rw [List.length_finRange] at hle
      omega

/-- Pick an unmentioned coordinate `star : Fin (k + 1)` in block `e` for a term `t` of length `≤ k`. -/
def pickUnmentionedCoord {m k : Nat} (t : ResKTerm (m * (k + 1))) (e : Nat) : Fin (k + 1) :=
  let coords := (t.filter (fun l => decide ((varBlock l.var).val = e))).map (fun l => varCoord l.var)
  match (List.finRange (k + 1)).filter (fun j => !(memBool j coords)) with
  | j :: _ => j
  | [] => ⟨0, Nat.succ_pos k⟩

private theorem pickUnmentionedCoord_not_mem {m k : Nat} {t : ResKTerm (m * (k + 1))}
    (htlen : t.length ≤ k) (e : Nat) :
    ∀ l ∈ t, (varBlock l.var).val = e → varCoord l.var ≠ pickUnmentionedCoord t e := by
  let coords := (t.filter (fun l => decide ((varBlock l.var).val = e))).map (fun l => varCoord l.var)
  have hclen : coords.length ≤ k := by
    dsimp only [coords]
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) htlen
  obtain ⟨s₀, hs₀⟩ := exists_unmentioned_coord coords hclen
  have hs₀_mem : s₀ ∈ (List.finRange (k + 1)).filter (fun j => !(memBool j coords)) := by
    refine List.mem_filter.mpr ⟨List.mem_finRange s₀, ?_⟩
    cases hm : memBool s₀ coords with
    | false => rfl
    | true => exact False.elim (hs₀ (memBool_iff_mem_local.mp hm))
  intro l hl hbe heq
  dsimp only [pickUnmentionedCoord] at heq
  cases hfl : (List.finRange (k + 1)).filter (fun j => !(memBool j coords)) with
  | nil => rw [hfl] at hs₀_mem; cases hs₀_mem
  | cons j js =>
      rw [hfl] at heq
      have hj_filt : j ∈ (List.finRange (k + 1)).filter (fun j' => !(memBool j' coords)) := by
        rw [hfl]; exact List.mem_cons_self
      have hj_nin : memBool j coords = false := by
        simpa using (List.mem_filter.mp hj_filt).2
      have hl_in : varCoord l.var ∈ coords := by
        dsimp only [coords]
        exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hl, decide_eq_true hbe⟩)
      rw [heq] at hl_in
      have ht := memBool_iff_mem_local.mpr hl_in
      rw [hj_nin] at ht; cases ht

/-- Good single-block outcome on block `e` satisfying all literals of consistent term `t` (`|t| ≤ k`). -/
def goodOutcomeForTerm (m k : Nat) (t : ResKTerm (m * (k + 1))) (e : Nat) : SingleBlockOutcome k :=
  let star := pickUnmentionedCoord t e
  let bits := (List.finRange (k + 1)).map fun j =>
    if he : e < m then memBool ⟨blockVar m k ⟨e, he⟩ j, true⟩ t else false
  (star, bits)

private theorem goodOutcomeForTerm_mem (m k : Nat) (t : ResKTerm (m * (k + 1))) (e : Nat) :
    goodOutcomeForTerm m k t e ∈ allSingleBlockOutcomes k := by
  dsimp only [goodOutcomeForTerm]
  exact mem_allSingleBlockOutcomes _ (by simp)

private theorem goodOutcomeForTerm_satisfies {m k : Nat} {t : ResKTerm (m * (k + 1))}
    (hnt : isNonTautClause t = true) (htlen : t.length ≤ k)
    {ω : List (SingleBlockOutcome k)}
    (hall : ∀ e ∈ termBlocks t, ω[e]? = some (goodOutcomeForTerm m k t e)) :
    applyResTerm (outcomeToRes m k ω) t = some [] := by
  have hsat_all : ∀ l ∈ t, litSatBy (outcomeToRes m k ω) l = true := by
    intro l hl
    let e := (varBlock l.var).val
    have he_lt : e < m := (varBlock l.var).isLt
    have he_mem : e ∈ termBlocks t := (mem_termBlocks_iff t e).mpr ⟨l, hl, rfl⟩
    have hωe := hall e he_mem
    have hne_coord := pickUnmentionedCoord_not_mem htlen e l hl rfl
    apply (litSatBy_iff _ _).mpr
    dsimp only [outcomeToRes]
    rw [hωe]
    dsimp only [evalSingleOutcome, goodOutcomeForTerm]
    rw [ite_eq_right_iff.mpr fun h => absurd h hne_coord]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_finRange]; exact (varCoord l.var).isLt),
      Option.map_some, Option.getD_some, List.getElem_finRange]
    simp only [he_lt, ↓reduceDIte]
    have hbv : blockVar m k ⟨e, he_lt⟩ (Fin.cast (List.length_finRange) ⟨(varCoord l.var).val,
        by rw [List.length_finRange]; exact (varCoord l.var).isLt⟩) = l.var := by
      apply Fin.ext
      dsimp only [blockVar, varBlock, varCoord, Fin.val_cast, e]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod l.var.val (k + 1)
    rw [hbv]
    rcases l with ⟨v, (_ | _)⟩
    · cases hm : memBool ⟨v, true⟩ t with
      | false => rfl
      | true =>
          exfalso
          exact (isNonTautClause_iff t).mp hnt ⟨v, false⟩ hl (memBool_iff_mem_local.mp hm)
    · exact memBool_iff_mem_local.mpr hl
  have hnkill : t.any (litKilledBy (outcomeToRes m k ω)) = false := by
    apply Bool.eq_false_iff.mpr; intro hk
    obtain ⟨l, hl, hlk⟩ := List.any_eq_true.mp hk
    have h1 := (litSatBy_iff _ _).mp (hsat_all l hl)
    have h2 := (litKilledBy_iff _ _).mp hlk
    rw [h1] at h2
    cases l.sign <;> simp at h2
  dsimp only [applyResTerm]
  rw [hnkill]; simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply List.filter_eq_nil_iff.mpr
  intro l hl
  simp [hsat_all l hl]

/-- Single consistent term failure bound inflated to `Q = (blockOutcomeCard k) ^ k`. -/
private theorem single_term_fail_bound_Q (m k : Nat)
    (fixed : Nat → Option (SingleBlockOutcome k))
    {t : ResKTerm (m * (k + 1))} (hne : t ≠ []) (hnt : isNonTautClause t = true)
    (htlen : t.length ≤ k)
    (hfree : ∀ e ∈ termBlocks t, fixed e = none)
    (bad : List (SingleBlockOutcome k) → Bool)
    (hkill : ∀ ω ∈ restrictedOutcomesFrom m k fixed m,
      applyResTerm (outcomeToRes m k ω) t = some [] → bad ω = false) :
    let Q := (blockOutcomeCard k) ^ k
    Q * countTrue bad (restrictedOutcomesFrom m k fixed m) ≤
      (Q - 1) * (restrictedOutcomesFrom m k fixed m).length := by
  intro Q
  let bs := termBlocks t
  have hbs_ne : bs ≠ [] := by
    cases t with
    | nil => exact False.elim (hne rfl)
    | cons l ls =>
        intro hemp
        have hm : (varBlock l.var).val ∈ bs := (mem_termBlocks_iff _ _).mpr ⟨l, List.mem_cons_self, rfl⟩
        rw [hemp] at hm; cases hm
  have hbs_lt_free : ∀ e ∈ bs, e < m ∧ fixed e = none := fun e he => by
    obtain ⟨l, _, rfl⟩ := (mem_termBlocks_iff t e).mp he
    exact ⟨(varBlock l.var).isLt, hfree _ he⟩
  have h1 := witness_blocks_fail_bound m k bs (termBlocks_nodup t) hbs_ne fixed hbs_lt_free
    (goodOutcomeForTerm m k t) (fun e _ => goodOutcomeForTerm_mem m k t e) bad
    (fun ω hω hall => hkill ω hω (goodOutcomeForTerm_satisfies hnt htlen hall))
  let P := (blockOutcomeCard k) ^ bs.length
  have hB1 : 1 ≤ blockOutcomeCard k := blockOutcomeCard_pos k
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ hB1
  have hbs_le_k : bs.length ≤ k := Nat.le_trans (termBlocks_length_le t) htlen
  have hPQ : P ≤ Q := Nat.pow_le_pow_right hB1 hbs_le_k
  let S := restrictedOutcomesFrom m k fixed m
  have hmul : P * (Q * countTrue bad S) ≤ P * ((Q - 1) * S.length) := by
    calc P * (Q * countTrue bad S)
        = Q * (P * countTrue bad S) := Nat.mul_left_comm _ _ _
      _ ≤ Q * ((P - 1) * S.length) := Nat.mul_le_mul_left Q h1
      _ = (Q * (P - 1)) * S.length := (Nat.mul_assoc _ _ _).symm
      _ ≤ (P * (Q - 1)) * S.length := by
          refine Nat.mul_le_mul_right S.length ?_
          have hA : Q * (P - 1) + Q = Q * P := by
            calc Q * (P - 1) + Q = Q * ((P - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ = Q * P := by rw [Nat.sub_add_cancel hP1]
          have hB : P * (Q - 1) + P = P * Q := by
            calc P * (Q - 1) + P = P * ((Q - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ = P * Q := by rw [Nat.sub_add_cancel (Nat.le_trans hP1 hPQ)]
          have hcomm : Q * P = P * Q := Nat.mul_comm Q P
          omega
      _ = P * ((Q - 1) * S.length) := Nat.mul_assoc _ _ _
  exact Nat.le_of_mul_le_mul_left hmul hP1

/-- Iterated Fubini conditioning across an arbitrary nodup list `bs` of free blocks. -/
private theorem iterated_fubini_sum_bound (m k : Nat)
    (bs : List Nat) (hnd : bs.Nodup)
    (fixed : Nat → Option (SingleBlockOutcome k))
    (hbs : ∀ e ∈ bs, e < m ∧ fixed e = none)
    (P : List (SingleBlockOutcome k) → Bool)
    (A C : Nat)
    (hfib : ∀ fixed' : Nat → Option (SingleBlockOutcome k),
      (∀ e, e ∉ bs → fixed' e = fixed e) →
      (∀ e ∈ bs, ∃ o ∈ allSingleBlockOutcomes k, fixed' e = some o) →
      A * countTrue P (restrictedOutcomesFrom m k fixed' m) ≤
        C * (restrictedOutcomesFrom m k fixed' m).length) :
    A * countTrue P (restrictedOutcomesFrom m k fixed m) ≤
      C * (restrictedOutcomesFrom m k fixed m).length := by
  induction bs generalizing fixed with
  | nil =>
      exact hfib fixed (fun _ _ => rfl) (fun _ h => by cases h)
  | cons e bs' ih =>
      obtain ⟨he_nin, hbs'_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨he_lt, he_free⟩ := hbs e List.mem_cons_self
      rw [fubini_full m k fixed he_lt he_free P, mul_sumMap]
      have hall_o : ∀ o ∈ allSingleBlockOutcomes k,
          A * countTrue P (restrictedOutcomesFrom m k (setFixed fixed e o) m) ≤
            C * (restrictedOutcomesFrom m k (setFixed fixed e o) m).length := by
        intro o ho
        refine ih hbs'_nd (setFixed fixed e o)
          (fun x hx => by
            obtain ⟨hx_lt, hx_f⟩ := hbs x (List.mem_cons_of_mem e hx)
            have hne : x ≠ e := fun heq => he_nin (heq ▸ hx)
            refine ⟨hx_lt, ?_⟩
            dsimp only [setFixed]; rw [ite_eq_right_iff.mpr fun h => absurd h hne]; exact hx_f)
          (fun fixed' hout hin => hfib fixed'
            (fun x hx => by
              have hx1 : x ∉ bs' := fun hm => hx (List.mem_cons_of_mem e hm)
              have hx2 : x ≠ e := fun heq => hx (heq ▸ List.mem_cons_self)
              rw [hout x hx1]
              dsimp only [setFixed]; exact ite_eq_right_iff.mpr fun h => absurd h hx2)
            (fun x hx => by
              rcases List.mem_cons.mp hx with heq | hx'
              · subst x
                rw [hout e he_nin]
                dsimp only [setFixed]; simp only [↓reduceIte]; exact ⟨o, ho, rfl⟩
              · exact hin x hx'))
      let o₀ : SingleBlockOutcome k := (⟨0, Nat.succ_pos k⟩, List.replicate (k + 1) false)
      let L₀ := (restrictedOutcomesFrom m k (setFixed fixed e o₀) m).length
      have hS_len : (restrictedOutcomesFrom m k fixed m).length = blockOutcomeCard k * L₀ :=
        length_full_eq_mul_setFixed m k fixed o₀ he_lt he_free
      have hL_eq : ∀ o, (restrictedOutcomesFrom m k (setFixed fixed e o) m).length = L₀ := fun o => by
        have h1 := length_full_eq_mul_setFixed m k fixed o he_lt he_free
        exact Nat.eq_of_mul_eq_mul_left (blockOutcomeCard_pos k) (h1.symm.trans hS_len)
      calc sumMap (fun o => A * countTrue P (restrictedOutcomesFrom m k (setFixed fixed e o) m))
            (allSingleBlockOutcomes k)
          ≤ sumMap (fun _ => C * L₀) (allSingleBlockOutcomes k) :=
              sumMap_le_sumMap _ fun o ho => by rw [← hL_eq o]; exact hall_o o ho
        _ = (allSingleBlockOutcomes k).length * (C * L₀) := sumMap_const _ _
        _ = C * ((allSingleBlockOutcomes k).length * L₀) := Nat.mul_left_comm _ _ _
        _ = C * (restrictedOutcomesFrom m k fixed m).length := by
              rw [allSingleBlockOutcomes_length, hS_len]

private theorem countTrue_eq_length_of_all_true {α : Type} {p : α → Bool}
    (xs : List α) (h : ∀ x ∈ xs, p x = true) : countTrue p xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [countTrue, List.length_cons]
      rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
      simp; omega

private theorem mem_restrictedOutcomesFrom_of_setFixed (m k : Nat)
    (fixed : Nat → Option (SingleBlockOutcome k)) {e : Nat} {o : SingleBlockOutcome k}
    (hfree : fixed e = none) (ho : o ∈ allSingleBlockOutcomes k) :
    ∀ (rem : Nat), rem ≤ m →
      ∀ {w : List (SingleBlockOutcome k)},
        w ∈ restrictedOutcomesFrom m k (setFixed fixed e o) rem →
        w ∈ restrictedOutcomesFrom m k fixed rem
  | 0, _, _, hw => hw
  | r + 1, _, w, hw => by
      dsimp only [restrictedOutcomesFrom] at hw ⊢
      by_cases hie : m - (r + 1) = e
      · have hsf : setFixed fixed e o (m - (r + 1)) = some o := by
          dsimp only [setFixed]; exact ite_eq_left_iff.mpr fun hn => absurd hie hn
        have hf : fixed (m - (r + 1)) = none := hie ▸ hfree
        rw [hsf] at hw; rw [hf]
        obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
        exact List.mem_flatMap.mpr ⟨o, ho,
          List.mem_map_of_mem (mem_restrictedOutcomesFrom_of_setFixed m k fixed hfree ho r (by omega) hw')⟩
      · have hsf : setFixed fixed e o (m - (r + 1)) = fixed (m - (r + 1)) := by
          dsimp only [setFixed]; exact ite_eq_right_iff.mpr fun h => absurd h hie
        rw [hsf] at hw
        cases hf : fixed (m - (r + 1)) with
        | some o' =>
            rw [hf] at hw
            obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
            exact List.mem_map_of_mem
              (mem_restrictedOutcomesFrom_of_setFixed m k fixed hfree ho r (by omega) hw')
        | none =>
            rw [hf] at hw
            obtain ⟨o', ho', hmap⟩ := List.mem_flatMap.mp hw
            obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hmap
            exact List.mem_flatMap.mpr ⟨o', ho', List.mem_map_of_mem
              (mem_restrictedOutcomesFrom_of_setFixed m k fixed hfree ho r (by omega) hw')⟩

private theorem mem_restrictedOutcomesFrom_of_refine (m k : Nat)
    {fixed fixed' : Nat → Option (SingleBlockOutcome k)}
    (href : ∀ i < m, fixed' i = fixed i ∨
      (fixed i = none ∧ ∃ o ∈ allSingleBlockOutcomes k, fixed' i = some o)) :
    ∀ (rem : Nat), rem ≤ m →
      ∀ {w : List (SingleBlockOutcome k)},
        w ∈ restrictedOutcomesFrom m k fixed' rem →
        w ∈ restrictedOutcomesFrom m k fixed rem
  | 0, _, _, hw => hw
  | r + 1, _, w, hw => by
      dsimp only [restrictedOutcomesFrom] at hw ⊢
      have hi_lt : m - (r + 1) < m := by omega
      rcases href (m - (r + 1)) hi_lt with heq | ⟨hf_none, o, ho, hf'_some⟩
      · rw [heq] at hw
        cases hf : fixed (m - (r + 1)) with
        | some o' =>
            rw [hf] at hw
            obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
            exact List.mem_map_of_mem
              (mem_restrictedOutcomesFrom_of_refine m k href r (by omega) hw')
        | none =>
            rw [hf] at hw
            obtain ⟨o', ho', hmap⟩ := List.mem_flatMap.mp hw
            obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hmap
            exact List.mem_flatMap.mpr ⟨o', ho', List.mem_map_of_mem
              (mem_restrictedOutcomesFrom_of_refine m k href r (by omega) hw')⟩
      · rw [hf'_some] at hw
        rw [hf_none]
        obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
        exact List.mem_flatMap.mpr ⟨o, ho, List.mem_map_of_mem
          (mem_restrictedOutcomesFrom_of_refine m k href r (by omega) hw')⟩

private theorem fubini_product_bound (m k : Nat)
    (bs : List Nat) (hnd : bs.Nodup)
    (fixed : Nat → Option (SingleBlockOutcome k))
    (hbs : ∀ e ∈ bs, e < m ∧ fixed e = none)
    (bad failT : List (SingleBlockOutcome k) → Bool)
    (hconst : ∀ fixed' : Nat → Option (SingleBlockOutcome k),
      (∀ e, e ∉ bs → fixed' e = fixed e) →
      (∀ e ∈ bs, ∃ o ∈ allSingleBlockOutcomes k, fixed' e = some o) →
      (∀ ω ∈ restrictedOutcomesFrom m k fixed' m, failT ω = false) ∨
      (∀ ω ∈ restrictedOutcomesFrom m k fixed' m, failT ω = true))
    (A C : Nat)
    (hfib : ∀ fixed' : Nat → Option (SingleBlockOutcome k),
      (∀ e, e ∉ bs → fixed' e = fixed e) →
      (∀ e ∈ bs, ∃ o ∈ allSingleBlockOutcomes k, fixed' e = some o) →
      A * countTrue bad (restrictedOutcomesFrom m k fixed' m) ≤
        C * (restrictedOutcomesFrom m k fixed' m).length) :
    A * countTrue (fun ω => bad ω && failT ω) (restrictedOutcomesFrom m k fixed m) ≤
      C * countTrue failT (restrictedOutcomesFrom m k fixed m) := by
  induction bs generalizing fixed with
  | nil =>
      let S := restrictedOutcomesFrom m k fixed m
      rcases hconst fixed (fun _ _ => rfl) (fun _ h => by cases h) with hall_f | hall_t
      · have h0 : countTrue (fun ω => bad ω && failT ω) S = 0 :=
          countTrue_eq_zero_of_all_false S fun ω hω => by rw [hall_f ω hω, Bool.and_false]
        rw [h0, Nat.mul_zero]
        exact Nat.zero_le _
      · have heq1 : countTrue (fun ω => bad ω && failT ω) S = countTrue bad S := by
          have hle1 := countTrue_mono S (p := fun ω => bad ω && failT ω) (q := bad)
            (fun _ _ h => ((Bool.and_eq_true _ _).mp h).1)
          have hle2 := countTrue_mono S (p := bad) (q := fun ω => bad ω && failT ω)
            (fun ω hω h => by rw [h, hall_t ω hω]; rfl)
          omega
        have heq2 : countTrue failT S = S.length := countTrue_eq_length_of_all_true S hall_t
        rw [heq1, heq2]
        exact hfib fixed (fun _ _ => rfl) (fun _ h => by cases h)
  | cons e bs' ih =>
      obtain ⟨he_nin, hbs'_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨he_lt, he_free⟩ := hbs e List.mem_cons_self
      rw [fubini_full m k fixed he_lt he_free (fun ω => bad ω && failT ω),
        fubini_full m k fixed he_lt he_free failT, mul_sumMap, mul_sumMap]
      refine sumMap_le_sumMap _ fun o ho => ?_
      refine ih hbs'_nd (setFixed fixed e o)
        (fun x hx => by
          obtain ⟨hx_lt, hx_f⟩ := hbs x (List.mem_cons_of_mem e hx)
          have hne : x ≠ e := fun heq => he_nin (heq ▸ hx)
          refine ⟨hx_lt, ?_⟩
          dsimp only [setFixed]; rw [ite_eq_right_iff.mpr fun h => absurd h hne]; exact hx_f)
        (fun fixed' hout hin => hconst fixed'
          (fun x hx => by
            have hx1 : x ∉ bs' := fun hm => hx (List.mem_cons_of_mem e hm)
            have hx2 : x ≠ e := fun heq => hx (heq ▸ List.mem_cons_self)
            rw [hout x hx1]
            dsimp only [setFixed]; exact ite_eq_right_iff.mpr fun h => absurd h hx2)
          (fun x hx => by
            rcases List.mem_cons.mp hx with heq | hx'
            · subst x; rw [hout e he_nin]; dsimp only [setFixed]; simp only [↓reduceIte]; exact ⟨o, ho, rfl⟩
            · exact hin x hx'))
        (fun fixed' hout hin => hfib fixed'
          (fun x hx => by
            have hx1 : x ∉ bs' := fun hm => hx (List.mem_cons_of_mem e hm)
            have hx2 : x ≠ e := fun heq => hx (heq ▸ List.mem_cons_self)
            rw [hout x hx1]
            dsimp only [setFixed]; exact ite_eq_right_iff.mpr fun h => absurd h hx2)
          (fun x hx => by
            rcases List.mem_cons.mp hx with heq | hx'
            · subst x; rw [hout e he_nin]; dsimp only [setFixed]; simp only [↓reduceIte]; exact ⟨o, ho, rfl⟩
            · exact hin x hx'))

private theorem list_any_congr_mem {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = q x) → xs.any p = xs.any q
  | [], _ => rfl
  | x :: xs, h => by
      rw [List.any_cons, List.any_cons, h x List.mem_cons_self,
        list_any_congr_mem p q xs fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem list_filter_congr_mem {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = q x) → xs.filter p = xs.filter q
  | [], _ => rfl
  | x :: xs, h => by
      rw [List.filter_cons, List.filter_cons, h x List.mem_cons_self,
        list_filter_congr_mem p q xs fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem applyResTerm_congr_on_term {N : Nat} {ρ₁ ρ₂ : PartialRes N} {t : ResKTerm N}
    (h : ∀ l ∈ t, ρ₁ l.var = ρ₂ l.var) :
    applyResTerm ρ₁ t = applyResTerm ρ₂ t := by
  have hk : t.any (litKilledBy ρ₁) = t.any (litKilledBy ρ₂) :=
    list_any_congr_mem _ _ t fun l hl => by dsimp only [litKilledBy]; rw [h l hl]
  have hs : t.filter (fun l => !(litSatBy ρ₁ l)) = t.filter (fun l => !(litSatBy ρ₂ l)) :=
    list_filter_congr_mem _ _ t fun l hl => by dsimp only [litSatBy]; rw [h l hl]
  dsimp only [applyResTerm]
  rw [hk, hs]

private theorem applyResTerm_eq_fixed_of_blocks (m k : Nat)
    {t : ResKTerm (m * (k + 1))}
    {fixed' : Nat → Option (SingleBlockOutcome k)}
    (hin : ∀ e ∈ termBlocks t, ∃ o ∈ allSingleBlockOutcomes k, fixed' e = some o)
    {ω : List (SingleBlockOutcome k)}
    (hω : ω ∈ restrictedOutcomesFrom m k fixed' m) :
    applyResTerm (outcomeToRes m k ω) t = applyResTerm (fixedToRes m k fixed') t := by
  refine applyResTerm_congr_on_term fun l hl => ?_
  let e := (varBlock l.var).val
  have he_mem : e ∈ termBlocks t := (mem_termBlocks_iff t e).mpr ⟨l, hl, rfl⟩
  obtain ⟨o, _, hfo⟩ := hin e he_mem
  have hsp := (restrictedOutcomesFrom_elem_spec m k fixed' m (Nat.le_refl m) hω).2
    e (varBlock l.var).isLt
  rw [Nat.sub_self, Nat.zero_add, hfo] at hsp
  dsimp only [outcomeToRes, fixedToRes]
  rw [hsp, hfo]

/-- Peeling `D.length` pairwise block-disjoint consistent non-empty terms of width `≤ k`. -/
private theorem disjoint_terms_all_fail_bound (m k : Nat)
    (D : ResKDNF (m * (k + 1)))
    (hpwd : PairwiseBlockDisjoint D)
    (hD_ne : ∀ t ∈ D, t ≠ [])
    (hD_nt : ∀ t ∈ D, isNonTautClause t = true)
    (hD_len : ∀ t ∈ D, t.length ≤ k)
    (fixed : Nat → Option (SingleBlockOutcome k))
    (hfree : ∀ t ∈ D, ∀ e ∈ termBlocks t, fixed e = none)
    (bad : List (SingleBlockOutcome k) → Bool)
    (hkill : ∀ ω ∈ restrictedOutcomesFrom m k fixed m,
      ∀ t ∈ D, applyResTerm (outcomeToRes m k ω) t = some [] → bad ω = false) :
    let Q := (blockOutcomeCard k) ^ k
    Q ^ D.length * countTrue bad (restrictedOutcomesFrom m k fixed m) ≤
      (Q - 1) ^ D.length * (restrictedOutcomesFrom m k fixed m).length := by
  intro Q
  induction D generalizing fixed with
  | nil =>
      simp only [List.length_nil, Nat.pow_zero, Nat.one_mul]
      exact countTrue_le_length bad _
  | cons t ts ih =>
      obtain ⟨hdisj, hpwd_ts⟩ := hpwd
      let S := restrictedOutcomesFrom m k fixed m
      let failT : List (SingleBlockOutcome k) → Bool :=
        fun ω => !(decide (applyResTerm (outcomeToRes m k ω) t = some []))
      have hbad_le : countTrue bad S ≤ countTrue (fun ω => bad ω && failT ω) S :=
        countTrue_mono S fun ω hω hb => by
          rw [hb, Bool.true_and]
          dsimp only [failT]
          by_cases hs : applyResTerm (outcomeToRes m k ω) t = some []
          · have hbf := hkill ω hω t List.mem_cons_self hs
            rw [hb] at hbf; cases hbf
          · simp [hs]
      have hbs : ∀ e ∈ termBlocks t, e < m ∧ fixed e = none := fun e he => by
        obtain ⟨l, _, rfl⟩ := (mem_termBlocks_iff t e).mp he
        exact ⟨(varBlock l.var).isLt, hfree t List.mem_cons_self _ he⟩
      have hprod := fubini_product_bound m k (termBlocks t) (termBlocks_nodup t) fixed hbs
        bad failT
        (fun fixed' _ hin => by
          cases hb : !(decide (applyResTerm (fixedToRes m k fixed') t = some [])) with
          | false =>
              exact Or.inl fun ω hω => by
                dsimp only [failT]
                rw [applyResTerm_eq_fixed_of_blocks m k hin hω]
                exact hb
          | true =>
              exact Or.inr fun ω hω => by
                dsimp only [failT]
                rw [applyResTerm_eq_fixed_of_blocks m k hin hω]
                exact hb)
        (Q ^ ts.length) ((Q - 1) ^ ts.length)
        (fun fixed' hout hin => by
          have href : ∀ i < m, fixed' i = fixed i ∨
              (fixed i = none ∧ ∃ o ∈ allSingleBlockOutcomes k, fixed' i = some o) := by
            intro i _
            by_cases hi : i ∈ termBlocks t
            · exact Or.inr ⟨(hbs i hi).2, hin i hi⟩
            · exact Or.inl (hout i hi)
          exact ih hpwd_ts
            (fun t' ht' => hD_ne t' (List.mem_cons_of_mem t ht'))
            (fun t' ht' => hD_nt t' (List.mem_cons_of_mem t ht'))
            (fun t' ht' => hD_len t' (List.mem_cons_of_mem t ht'))
            fixed'
            (fun t' ht' e he => by
              have he_in_ts : e ∈ blocksOfTerms ts :=
                (mem_blocksOfTerms_iff ts e).mpr ⟨t', ht', he⟩
              have he_nin_t : e ∉ termBlocks t := fun hmt => hdisj e hmt he_in_ts
              rw [hout e he_nin_t]
              exact hfree t' (List.mem_cons_of_mem t ht') e he)
            (fun ω hω t' ht' hsat =>
              hkill ω (mem_restrictedOutcomesFrom_of_refine m k href m (Nat.le_refl m) hω)
                t' (List.mem_cons_of_mem t ht') hsat))
      have hsingle := single_term_fail_bound_Q m k fixed
        (hD_ne t List.mem_cons_self)
        (hD_nt t List.mem_cons_self)
        (hD_len t List.mem_cons_self)
        (fun e he => hfree t List.mem_cons_self e he)
        failT
        (fun ω _ hsat => by dsimp only [failT]; simp [hsat])
      dsimp only [List.length_cons]
      rw [Nat.pow_succ Q ts.length, Nat.pow_succ (Q - 1) ts.length]
      calc (Q ^ ts.length * Q) * countTrue bad S
          ≤ (Q ^ ts.length * Q) * countTrue (fun ω => bad ω && failT ω) S :=
            Nat.mul_le_mul_left _ hbad_le
        _ = Q * (Q ^ ts.length * countTrue (fun ω => bad ω && failT ω) S) := by ac_rfl
        _ ≤ Q * ((Q - 1) ^ ts.length * countTrue failT S) := Nat.mul_le_mul_left Q hprod
        _ = (Q - 1) ^ ts.length * (Q * countTrue failT S) := by ac_rfl
        _ ≤ (Q - 1) ^ ts.length * ((Q - 1) * S.length) := Nat.mul_le_mul_left _ hsingle
        _ = ((Q - 1) ^ ts.length * (Q - 1)) * S.length := (Nat.mul_assoc _ _ _).symm

private theorem isNonTautClause_dedupLits {N : Nat} (t : ResKTerm N) :
    isNonTautClause (dedupLits t) = isNonTautClause t := by
  apply Bool.eq_iff_iff.mpr
  rw [isNonTautClause_iff, isNonTautClause_iff]
  exact ⟨fun h l hl hneg => h l (mem_dedupLits.mpr hl) (mem_dedupLits.mpr hneg),
    fun h l hl hneg => h l (mem_dedupLits.mp hl) (mem_dedupLits.mp hneg)⟩

private theorem cleanDNF_nonTaut {N : Nat} {F : ResKDNF N} {t' : ResKTerm N}
    (ht' : t' ∈ cleanDNF F) : isNonTautClause t' = true := by
  obtain ⟨t, htf, rfl⟩ := List.mem_map.mp ht'
  rw [isNonTautClause_dedupLits]
  exact (List.mem_filter.mp htf).2

private theorem cleanDNF_vars_sub {N : Nat} {F : ResKDNF N} {t' : ResKTerm N}
    (ht' : t' ∈ cleanDNF F) {l : Lit N} (hl : l ∈ t') : ∃ t ∈ F, l ∈ t := by
  obtain ⟨t, htf, rfl⟩ := List.mem_map.mp ht'
  exact ⟨t, (List.mem_filter.mp htf).1, mem_dedupLits.mp hl⟩

private theorem pairwiseBlockDisjoint_take {m k : Nat} :
    ∀ (D : ResKDNF (m * (k + 1))) (q : Nat),
      PairwiseBlockDisjoint D → PairwiseBlockDisjoint (D.take q)
  | _, 0, _ => trivial
  | [], _ + 1, _ => trivial
  | t :: ts, q + 1, ⟨hdisj, hpwd⟩ =>
      ⟨fun e he hmem => by
        obtain ⟨s, hs, hes⟩ := (mem_blocksOfTerms_iff _ e).mp hmem
        exact hdisj e he ((mem_blocksOfTerms_iff _ e).mpr ⟨s, List.mem_of_mem_take hs, hes⟩),
       pairwiseBlockDisjoint_take ts q hpwd⟩

private theorem filter_length_lt_of_false {α : Type} (p : α → Bool)
    {xs : List α} {x₀ : α} (hmem : x₀ ∈ xs) (hp₀ : p x₀ = false) :
    (xs.filter p).length + 1 ≤ xs.length := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
      rcases List.mem_cons.mp hmem with rfl | hxs
      · rw [List.filter_cons, hp₀]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.add_le_add_right (List.length_filter_le p xs) 1
      · have ih' : (xs.filter p).length + 1 ≤ xs.length := ih hxs
        rw [List.filter_cons, List.length_cons]
        cases hp : p x with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact Nat.le_succ_of_le ih'
        | true =>
            simp only [↓reduceIte, List.length_cons]
            exact Nat.succ_le_succ ih'

private theorem assignVarList_eq_none_of_not_mem {N : Nat} :
    ∀ (vs : List (Fin N)) (bs : List Bool) {u : Fin N},
      u ∉ vs → assignVarList vs bs u = none
  | [], _, _, _ => rfl
  | v :: vs, [], u, hnin => by
      have hne : u ≠ v := fun heq => hnin (heq ▸ List.mem_cons_self)
      dsimp only [assignVarList, setRes]
      rw [ite_eq_right_iff.mpr fun h => absurd h hne]
      exact assignVarList_eq_none_of_not_mem vs [] fun hm => hnin (List.mem_cons_of_mem v hm)
  | v :: vs, b :: bs, u, hnin => by
      have hne : u ≠ v := fun heq => hnin (heq ▸ List.mem_cons_self)
      dsimp only [assignVarList, setRes]
      rw [ite_eq_right_iff.mpr fun h => absurd h hne]
      exact assignVarList_eq_none_of_not_mem vs bs fun hm => hnin (List.mem_cons_of_mem v hm)

private theorem assignVarList_isSome_of_mem {N : Nat} :
    ∀ (vs : List (Fin N)) (bs : List Bool) {u : Fin N},
      u ∈ vs → ∃ b : Bool, assignVarList vs bs u = some b
  | [], _, _, hm => by cases hm
  | v :: vs, [], u, hm => by
      dsimp only [assignVarList, setRes]
      by_cases huv : u = v
      · exact ⟨false, ite_eq_left_iff.mpr fun hn => absurd huv hn⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h huv]
        rcases List.mem_cons.mp hm with rfl | hvs
        · exact False.elim (huv rfl)
        · exact assignVarList_isSome_of_mem vs [] hvs
  | v :: vs, b :: bs, u, hm => by
      dsimp only [assignVarList, setRes]
      by_cases huv : u = v
      · exact ⟨b, ite_eq_left_iff.mpr fun hn => absurd huv hn⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h huv]
        rcases List.mem_cons.mp hm with rfl | hvs
        · exact False.elim (huv rfl)
        · exact assignVarList_isSome_of_mem vs bs hvs

/-- Collect the designated star variables `(e, starCoord e)` across blocks `B`. -/
def mkStarVars (m k : Nat) (starCoord : Nat → Fin (k + 1)) :
    List Nat → List (Fin (m * (k + 1)))
  | [] => []
  | e :: es =>
      if he : e < m then blockVar m k ⟨e, he⟩ (starCoord e) :: mkStarVars m k starCoord es
      else mkStarVars m k starCoord es

private theorem mkStarVars_length (m k : Nat) (starCoord : Nat → Fin (k + 1)) :
    ∀ (B : List Nat), (∀ e ∈ B, e < m) → (mkStarVars m k starCoord B).length = B.length
  | [], _ => rfl
  | e :: es, hlt => by
      dsimp only [mkStarVars, List.length_cons]
      have he := hlt e List.mem_cons_self
      simp only [he, ↓reduceDIte, List.length_cons]
      rw [mkStarVars_length m k starCoord es fun x hx => hlt x (List.mem_cons_of_mem e hx)]

private theorem mem_mkStarVars_iff (m k : Nat) (starCoord : Nat → Fin (k + 1)) :
    ∀ (B : List Nat), (∀ e ∈ B, e < m) →
      ∀ (v : Fin (m * (k + 1))),
        v ∈ mkStarVars m k starCoord B ↔
          (varBlock v).val ∈ B ∧ varCoord v = starCoord (varBlock v).val
  | [], _, _ => by simp [mkStarVars]
  | e :: es, hlt, v => by
      have he := hlt e List.mem_cons_self
      have ih := mem_mkStarVars_iff m k starCoord es
        (fun x hx => hlt x (List.mem_cons_of_mem e hx)) v
      dsimp only [mkStarVars]
      simp only [he, ↓reduceDIte]
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hmem, hcoord⟩)
        · rw [varBlock_blockVar, varCoord_blockVar]
          exact ⟨List.mem_cons_self, rfl⟩
        · exact ⟨List.mem_cons_of_mem e hmem, hcoord⟩
      · rintro ⟨hmem, hcoord⟩
        rcases List.mem_cons.mp hmem with heq | hes
        · left
          have hbe : varBlock v = ⟨e, he⟩ := Fin.ext heq
          calc v = blockVar m k (varBlock v) (varCoord v) := (blockVar_varBlock_varCoord v).symm
            _ = blockVar m k ⟨e, he⟩ (starCoord e) := by rw [hcoord, heq, hbe]
        · exact Or.inr ⟨hes, hcoord⟩

/-- Explicit height multiplier `C_sw(r, k)` in the `(k + 1)`-block `k`-DNF switching lemma. -/
def resKSwitchConst (r k : Nat) : Nat :=
  match r with
  | 0 => 0
  | r' + 1 =>
      let Q := (blockOutcomeCard k) ^ k
      (r' + 1) * Q + resKSwitchConst r' k * ((r' + 1) * Q + 1)

/-- Failure predicate for `resK_switching_lemma`: outcome `ω` fails to collapse `F` to height `≤ H`. -/
def notHasDT {m k : Nat} (H : Nat) (F : ResKDNF (m * (k + 1)))
    (ω : List (SingleBlockOutcome k)) : Bool :=
  !(hasDTBool H (applyResDNF (outcomeToRes m k ω) F))

private theorem notHasDT_congr_eval {m k : Nat} (H : Nat)
    {F₁ F₂ : ResKDNF (m * (k + 1))} (heq : ∀ a, F₁.eval a = F₂.eval a)
    (ω : List (SingleBlockOutcome k)) :
    notHasDT H F₁ ω = notHasDT H F₂ ω := by
  dsimp only [notHasDT]
  congr 1
  exact hasDTBool_congr_eval H fun a => by
    rw [applyResDNF_eval, applyResDNF_eval, heq]

/-- Inductive core of the `(k + 1)`-block `k`-DNF switching lemma across conditioned fibers. -/
private theorem switching_ind (m k : Nat) :
    ∀ (r : Nat), r ≤ k →
      ∀ (s : Nat) (fixed : Nat → Option (SingleBlockOutcome k))
        (F : ResKDNF (m * (k + 1))),
        isKDNF r F = true →
        (∀ t ∈ F, ∀ l ∈ t, fixed (varBlock l.var).val = none) →
        2 ^ s * countTrue (notHasDT (resKSwitchConst r k * s) F)
            (restrictedOutcomesFrom m k fixed m) ≤
          (restrictedOutcomesFrom m k fixed m).length
  | 0, _, s, fixed, F, hF, _ => by
      let S := restrictedOutcomesFrom m k fixed m
      have h0 : countTrue (notHasDT (resKSwitchConst 0 k * s) F) S = 0 := by
        refine countTrue_eq_zero_of_all_false S fun ω _ => ?_
        dsimp only [notHasDT]
        cases F with
        | nil =>
            dsimp only [applyResDNF, List.filterMap_nil]
            rw [hasDTBool_nil]; rfl
        | cons t ts =>
            have ht0 : t.length ≤ 0 := isKDNF_eq_true_iff.mp hF t List.mem_cons_self
            have htnil : t = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ht0)
            subst htnil
            have hmem : ([] : ResKTerm (m * (k + 1))) ∈ applyResDNF (outcomeToRes m k ω) ([] :: ts) :=
              List.mem_filterMap.mpr ⟨[], List.mem_cons_self, rfl⟩
            rw [hasDTBool_of_nil_mem _ hmem]; rfl
      rw [h0, Nat.mul_zero]
      exact Nat.zero_le _
  | r' + 1, hrk, s, fixed, F, hF, hfree_F => by
      let S := restrictedOutcomesFrom m k fixed m
      let H := resKSwitchConst (r' + 1) k * s
      cases s with
      | zero =>
          simp only [Nat.pow_zero, Nat.one_mul]
          exact countTrue_le_length _ S
      | succ s₀ =>
          let s := s₀ + 1
          let F' := cleanDNF F
          have hcnt_eq : countTrue (notHasDT H F) S = countTrue (notHasDT H F') S := by
            have heq : ∀ ω, notHasDT H F ω = notHasDT H F' ω :=
              fun ω => notHasDT_congr_eval H (fun a => (cleanDNF_eval F a).symm) ω
            exact congrArg (fun p => countTrue p S) (funext heq)
          rw [hcnt_eq]
          have hF'_kdnf : isKDNF (r' + 1) F' = true := isKDNF_cleanDNF hF
          have hfree_F' : ∀ t' ∈ F', ∀ l ∈ t', fixed (varBlock l.var).val = none := by
            intro t' ht' l hl
            obtain ⟨t, htF, hlt⟩ := cleanDNF_vars_sub ht' hl
            exact hfree_F t htF l hlt
          by_cases hnil_mem : ([] : ResKTerm (m * (k + 1))) ∈ F'
          · have h0 : countTrue (notHasDT H F') S = 0 :=
              countTrue_eq_zero_of_all_false S fun ω _ => by
                dsimp only [notHasDT]
                have hm : ([] : ResKTerm (m * (k + 1))) ∈ applyResDNF (outcomeToRes m k ω) F' :=
                  List.mem_filterMap.mpr ⟨[], hnil_mem, rfl⟩
                rw [hasDTBool_of_nil_mem H hm]; rfl
            rw [h0, Nat.mul_zero]; exact Nat.zero_le _
          · let D := greedyDisjointAux [] F'
            obtain ⟨hD_sub, hD_pwd, hD_cov⟩ := greedyDisjointAux_spec F' []
            let Q := (blockOutcomeCard k) ^ k
            have hQ1 : 1 ≤ Q := Nat.one_le_pow k _ (blockOutcomeCard_pos k)
            by_cases hD_big : Q * s ≤ D.length
            · let D₀ := D.take (Q * s)
              have hD₀_len : D₀.length = Q * s := List.length_take_of_le hD_big
              have hD₀_mem : ∀ t ∈ D₀, t ∈ F' :=
                fun t ht => (hD_sub t (List.mem_of_mem_take ht)).1
              have hdisj_fail := disjoint_terms_all_fail_bound m k D₀
                (pairwiseBlockDisjoint_take D (Q * s) hD_pwd)
                (fun t ht heq => hnil_mem (heq ▸ hD₀_mem t ht))
                (fun t ht => cleanDNF_nonTaut (hD₀_mem t ht))
                (fun t ht => Nat.le_trans (isKDNF_eq_true_iff.mp hF'_kdnf t (hD₀_mem t ht)) hrk)
                fixed
                (fun t ht e he => by
                  obtain ⟨l, hl, rfl⟩ := (mem_termBlocks_iff t e).mp he
                  exact hfree_F' t (hD₀_mem t ht) l hl)
                (notHasDT H F')
                (fun ω _ t ht hsat => by
                  dsimp only [notHasDT]
                  have hm : ([] : ResKTerm (m * (k + 1))) ∈ applyResDNF (outcomeToRes m k ω) F' :=
                    List.mem_filterMap.mpr ⟨t, hD₀_mem t ht, hsat⟩
                  rw [hasDTBool_of_nil_mem H hm]; rfl)
              dsimp only at hdisj_fail
              rw [hD₀_len] at hdisj_fail
              have hQpow1 : 1 ≤ Q ^ (Q * s) := Nat.one_le_pow _ _ hQ1
              have hmul : Q ^ (Q * s) * (2 ^ s * countTrue (notHasDT H F') S) ≤
                  Q ^ (Q * s) * S.length := by
                calc Q ^ (Q * s) * (2 ^ s * countTrue (notHasDT H F') S)
                    = 2 ^ s * (Q ^ (Q * s) * countTrue (notHasDT H F') S) :=
                      Nat.mul_left_comm _ _ _
                  _ ≤ 2 ^ s * ((Q - 1) ^ (Q * s) * S.length) :=
                      Nat.mul_le_mul_left (2 ^ s) hdisj_fail
                  _ = (2 ^ s * (Q - 1) ^ (Q * s)) * S.length := (Nat.mul_assoc _ _ _).symm
                  _ ≤ Q ^ (Q * s) * S.length :=
                      Nat.mul_le_mul_right S.length (two_pow_mul_pred_pow_le hQ1 s)
              exact Nat.le_of_mul_le_mul_left hmul hQpow1
            · have hD_lt : D.length < Q * s := Nat.lt_of_not_ge hD_big
              let B := blocksOfTerms D
              have hB_nd : B.Nodup := blocksOfTerms_nodup D
              have hB_lt_free : ∀ e ∈ B, e < m ∧ fixed e = none := by
                intro e he
                obtain ⟨t, htD, het⟩ := (mem_blocksOfTerms_iff D e).mp he
                obtain ⟨l, hlt, rfl⟩ := (mem_termBlocks_iff t e).mp het
                exact ⟨(varBlock l.var).isLt, hfree_F' t (hD_sub t htD).1 l hlt⟩
              have hB_len_le : B.length ≤ ((r' + 1) * Q) * s := by
                have h1 : B.length ≤ (r' + 1) * D.length :=
                  blocksOfTerms_length_le D fun t ht =>
                    isKDNF_eq_true_iff.mp hF'_kdnf t (hD_sub t ht).1
                have h2 : D.length ≤ Q * s := Nat.le_of_lt hD_lt
                calc B.length ≤ (r' + 1) * (Q * s) := Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)
                  _ = ((r' + 1) * Q) * s := (Nat.mul_assoc _ _ _).symm
              refine iterated_fubini_sum_bound m k B hB_nd fixed hB_lt_free (notHasDT H F')
                (2 ^ s) 1 (fun fixed' hout hin => ?_) |> fun h => by simpa [Nat.one_mul] using h
              rw [Nat.one_mul]
              let S' := restrictedOutcomesFrom m k fixed' m
              let starCoord : Nat → Fin (k + 1) := fun e =>
                match fixed' e with
                | some o => o.1
                | none => ⟨0, Nat.succ_pos k⟩
              let starVars := mkStarVars m k starCoord B
              have hB_lt : ∀ e ∈ B, e < m := fun e he => (hB_lt_free e he).1
              have hsv_len : starVars.length = B.length := mkStarVars_length m k starCoord B hB_lt
              let b := B.length
              let H' := resKSwitchConst r' k * (s + b)
              have hH_le : b + H' ≤ H := by
                dsimp only [H', H, resKSwitchConst]
                calc b + resKSwitchConst r' k * (s + b)
                    ≤ ((r' + 1) * Q) * s + resKSwitchConst r' k * (s + ((r' + 1) * Q) * s) :=
                      Nat.add_le_add hB_len_le
                        (Nat.mul_le_mul_left _ (Nat.add_le_add_left hB_len_le s))
                  _ = ((r' + 1) * Q + resKSwitchConst r' k * ((r' + 1) * Q + 1)) * s := by
                      have hs_factor : s + ((r' + 1) * Q) * s = ((r' + 1) * Q + 1) * s := by
                        symm
                        calc ((r' + 1) * Q + 1) * s
                            = ((r' + 1) * Q) * s + 1 * s := Nat.add_mul _ _ _
                          _ = s + ((r' + 1) * Q) * s := by rw [Nat.one_mul, Nat.add_comm]
                      rw [hs_factor, ← Nat.mul_assoc (resKSwitchConst r' k), ← Nat.add_mul]
              let ρ_of : List Bool → PartialRes (m * (k + 1)) := fun bs v =>
                match assignVarList starVars bs v with
                | some bit => some bit
                | none =>
                    if memBool (varBlock v).val B then fixedToRes m k fixed' v else none
              let G_of : List Bool → ResKDNF (m * (k + 1)) := fun bs =>
                applyResDNF (ρ_of bs) F'
              have hρ_on_B : ∀ (bs : List Bool) (v : Fin (m * (k + 1))),
                  (varBlock v).val ∈ B → ∃ bit : Bool, ρ_of bs v = some bit := by
                intro bs v hvB
                dsimp only [ρ_of]
                by_cases hvs : v ∈ starVars
                · obtain ⟨bit, hbit⟩ := assignVarList_isSome_of_mem starVars bs hvs
                  rw [hbit]; exact ⟨bit, rfl⟩
                · rw [assignVarList_eq_none_of_not_mem starVars bs hvs,
                    ite_eq_left_iff.mpr fun hn => absurd (memBool_iff_mem_local.mpr hvB) hn]
                  obtain ⟨o, _, hfo⟩ := hin (varBlock v).val hvB
                  have hne_c : varCoord v ≠ o.1 := by
                    intro heq_c
                    apply hvs
                    refine (mem_mkStarVars_iff m k starCoord B hB_lt v).mpr ⟨hvB, ?_⟩
                    dsimp only [starCoord]; rw [hfo]; exact heq_c
                  dsimp only [fixedToRes]
                  rw [hfo]
                  dsimp only [evalSingleOutcome]
                  rw [ite_eq_right_iff.mpr fun h => absurd h hne_c]
                  exact ⟨_, rfl⟩
              have hρ_off_B : ∀ (bs : List Bool) (v : Fin (m * (k + 1))),
                  (varBlock v).val ∉ B → ρ_of bs v = none := by
                intro bs v hvB
                have hvs : v ∉ starVars := fun hm =>
                  hvB ((mem_mkStarVars_iff m k starCoord B hB_lt v).mp hm).1
                have hmB : memBool (varBlock v).val B = false :=
                  Bool.eq_false_iff.mpr fun ht => hvB (memBool_iff_mem_local.mp ht)
                dsimp only [ρ_of]
                rw [assignVarList_eq_none_of_not_mem starVars bs hvs, hmB]
                rfl
              have hG_kdnf : ∀ bs : List Bool, isKDNF r' (G_of bs) = true := by
                intro bs
                refine isKDNF_eq_true_iff.mpr fun t' ht' => ?_
                obtain ⟨t, htF', hmap⟩ := List.mem_filterMap.mp ht'
                have ht_ne : t ≠ [] := fun heq => hnil_mem (heq ▸ htF')
                have ht_len : t.length ≤ r' + 1 := isKDNF_eq_true_iff.mp hF'_kdnf t htF'
                obtain ⟨e₀, he₀_tb, he₀_case⟩ := hD_cov t htF' ht_ne
                have he₀_B : e₀ ∈ B := by
                  rcases he₀_case with hnil | hB
                  · cases hnil
                  · exact hB
                obtain ⟨l₀, hl₀_t, hl₀_blk⟩ := (mem_termBlocks_iff t e₀).mp he₀_tb
                obtain ⟨bit₀, hbit₀⟩ := hρ_on_B bs l₀.var (hl₀_blk ▸ he₀_B)
                dsimp only [applyResTerm] at hmap
                by_cases hk : t.any (litKilledBy (ρ_of bs)) = true
                · rw [ite_eq_left_iff.mpr fun hn => absurd hk hn] at hmap; cases hmap
                · have hkf : t.any (litKilledBy (ρ_of bs)) = false := Bool.eq_false_iff.mpr hk
                  rw [hkf] at hmap; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hmap
                  subst hmap
                  have hnk₀ : litKilledBy (ρ_of bs) l₀ = false := Bool.eq_false_iff.mpr fun ht =>
                    hk (List.any_eq_true.mpr ⟨l₀, hl₀_t, ht⟩)
                  have hs₀ : litSatBy (ρ_of bs) l₀ = true := by
                    dsimp only [litKilledBy] at hnk₀
                    dsimp only [litSatBy]
                    rw [hbit₀] at hnk₀ ⊢
                    rcases l₀ with ⟨v₀, (_ | _)⟩ <;> cases bit₀ <;> simp at hnk₀ ⊢
                  have hflt := filter_length_lt_of_false (fun l => !(litSatBy (ρ_of bs) l))
                    hl₀_t (by simp [hs₀])
                  omega
              have hG_free : ∀ (bs : List Bool), ∀ t' ∈ G_of bs, ∀ l ∈ t',
                  fixed' (varBlock l.var).val = none := by
                intro bs t' ht' l hl
                obtain ⟨t, htF', hmap⟩ := List.mem_filterMap.mp ht'
                dsimp only [applyResTerm] at hmap
                by_cases hk : t.any (litKilledBy (ρ_of bs)) = true
                · rw [ite_eq_left_iff.mpr fun hn => absurd hk hn] at hmap; cases hmap
                · have hkf : t.any (litKilledBy (ρ_of bs)) = false := Bool.eq_false_iff.mpr hk
                  rw [hkf] at hmap; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hmap
                  subst hmap
                  obtain ⟨hlt, hns⟩ := List.mem_filter.mp hl
                  have hns_f : litSatBy (ρ_of bs) l = false := by simpa using hns
                  have hnk_f : litKilledBy (ρ_of bs) l = false := Bool.eq_false_iff.mpr fun ht =>
                    hk (List.any_eq_true.mpr ⟨l, hlt, ht⟩)
                  have hnin_B : (varBlock l.var).val ∉ B := by
                    intro hinB
                    obtain ⟨bit, hbit⟩ := hρ_on_B bs l.var hinB
                    dsimp only [litSatBy] at hns_f
                    dsimp only [litKilledBy] at hnk_f
                    rw [hbit] at hns_f hnk_f
                    rcases l with ⟨v, (_ | _)⟩ <;> cases bit <;> simp at hns_f hnk_f
                  rw [hout (varBlock l.var).val hnin_B]
                  exact hfree_F' t htF' l hlt
              have hbad_any : ∀ ω ∈ S',
                  notHasDT H F' ω = true →
                  (allBoolVecs b).any (fun bs => notHasDT H' (G_of bs) ω) = true := by
                intro ω hω hbad
                if hnone : (allBoolVecs b).any (fun bs => notHasDT H' (G_of bs) ω) = true then
                  exact hnone
                else
                have hall_ok : ∀ bs ∈ allBoolVecs starVars.length,
                    hasDTBool H' (applyResDNF (assignVarList starVars bs)
                      (applyResDNF (outcomeToRes m k ω) F')) = true := by
                  intro bs hbs
                  rw [hsv_len] at hbs
                  have hnf : notHasDT H' (G_of bs) ω = false := Bool.eq_false_iff.mpr fun ht =>
                    hnone (List.any_eq_true.mpr ⟨bs, hbs, ht⟩)
                  have hdt_G : hasDTBool H' (applyResDNF (outcomeToRes m k ω) (G_of bs)) = true := by
                    dsimp only [notHasDT] at hnf
                    cases hh : hasDTBool H' (applyResDNF (outcomeToRes m k ω) (G_of bs)) with
                    | true => rfl
                    | false => rw [hh] at hnf; cases hnf
                  refine (hasDTBool_congr_eval H' ?_).trans hdt_G
                  intro a
                  rw [applyResDNF_eval, applyResDNF_eval, applyResDNF_eval, applyResDNF_eval]
                  congr 1; funext v
                  by_cases hvB : (varBlock v).val ∈ B
                  · obtain ⟨o, _, hfo⟩ := hin (varBlock v).val hvB
                    have hsp := (restrictedOutcomesFrom_elem_spec m k fixed' m (Nat.le_refl m) hω).2
                      (varBlock v).val (varBlock v).isLt
                    rw [Nat.sub_self, Nat.zero_add, hfo] at hsp
                    by_cases hvs : v ∈ starVars
                    · obtain ⟨bit, hbit⟩ := assignVarList_isSome_of_mem starVars bs hvs
                      have hcoord : varCoord v = o.1 := by
                        have hc := ((mem_mkStarVars_iff m k starCoord B hB_lt v).mp hvs).2
                        dsimp only [starCoord] at hc; rw [hfo] at hc; exact hc
                      dsimp only [patchAssign, outcomeToRes, ρ_of]
                      rw [hsp, hbit]
                      dsimp only [evalSingleOutcome]
                      rw [ite_eq_left_iff.mpr fun hn => absurd hcoord hn]
                      rfl
                    · have hne_c : varCoord v ≠ o.1 := by
                        intro heq_c; apply hvs
                        refine (mem_mkStarVars_iff m k starCoord B hB_lt v).mpr ⟨hvB, ?_⟩
                        dsimp only [starCoord]; rw [hfo]; exact heq_c
                      dsimp only [patchAssign, outcomeToRes, fixedToRes, ρ_of]
                      rw [hsp, hfo, assignVarList_eq_none_of_not_mem starVars bs hvs]
                      dsimp only [evalSingleOutcome]
                      rw [ite_eq_left_iff.mpr fun hn => absurd (memBool_iff_mem_local.mpr hvB) hn,
                        ite_eq_right_iff.mpr fun h => absurd h hne_c]
                      rfl
                  · have hvs : v ∉ starVars := fun hm =>
                      hvB ((mem_mkStarVars_iff m k starCoord B hB_lt v).mp hm).1
                    dsimp only [patchAssign]
                    rw [assignVarList_eq_none_of_not_mem starVars bs hvs, hρ_off_B bs v hvB]
                    cases outcomeToRes m k ω v <;> rfl
                have hdt_bH := hasDTBool_of_branch_vars starVars H'
                  (applyResDNF (outcomeToRes m k ω) F') hall_ok
                rw [hsv_len] at hdt_bH
                have hdt_H := hasDTBool_mono hH_le _ hdt_bH
                dsimp only [notHasDT] at hbad
                rw [hdt_H] at hbad; cases hbad
              have hcnt_le : countTrue (notHasDT H F') S' ≤
                  sumMap (fun bs => countTrue (notHasDT H' (G_of bs)) S') (allBoolVecs b) :=
                Nat.le_trans (countTrue_mono S' hbad_any)
                  (countTrue_any_le_sumMap (fun bs ω => notHasDT H' (G_of bs) ω) (allBoolVecs b) S')
              have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
              have hmul_2b : 2 ^ b * (2 ^ s * countTrue (notHasDT H F') S') ≤
                  2 ^ b * S'.length := by
                have hpow_add : 2 ^ b * (2 ^ s * countTrue (notHasDT H F') S') =
                    2 ^ (s + b) * countTrue (notHasDT H F') S' := by
                  rw [Nat.pow_add 2 s b, Nat.mul_comm (2 ^ s) (2 ^ b), Nat.mul_assoc]
                rw [hpow_add]
                calc 2 ^ (s + b) * countTrue (notHasDT H F') S'
                    ≤ 2 ^ (s + b) * sumMap (fun bs => countTrue (notHasDT H' (G_of bs)) S')
                        (allBoolVecs b) := Nat.mul_le_mul_left _ hcnt_le
                  _ = sumMap (fun bs => 2 ^ (s + b) * countTrue (notHasDT H' (G_of bs)) S')
                        (allBoolVecs b) := mul_sumMap _ _ _
                  _ ≤ sumMap (fun _ => S'.length) (allBoolVecs b) :=
                        sumMap_le_sumMap _ fun bs _ =>
                          switching_ind m k r' (by omega) (s + b) fixed' (G_of bs)
                            (hG_kdnf bs) (hG_free bs)
                  _ = (allBoolVecs b).length * S'.length := sumMap_const _ _
                  _ = 2 ^ b * S'.length := by rw [allBoolVecs_length]
              exact Nat.le_of_mul_le_mul_left hmul_2b h2b_pos

/-- **Segerlind–Buss–Impagliazzo `(k + 1)`-Block `k`-DNF Switching Lemma**:
for every `r ≤ k`, every `r`-DNF `F` over `m * (k + 1)` variables, and every parameter `s : Nat`,
at most a `2 ^ (-s)` fraction of `(k + 1)`-block outcomes fail to collapse `F` to a decision tree
of height at most `resKSwitchConst r k * s`. -/
theorem resK_switching_lemma (m k r s : Nat) (hrk : r ≤ k)
    (F : ResKDNF (m * (k + 1))) (hF : isKDNF r F = true) :
    2 ^ s * countTrue (notHasDT (resKSwitchConst r k * s) F) (allBlockOutcomes m k) ≤
      (allBlockOutcomes m k).length :=
  switching_ind m k r hrk s (fun _ => none) F hF (fun _ _ _ _ => rfl)

/-- Constructive union-bound switching theorem for a family `Fs` of `k`-DNFs:
if `Fs.length < 2 ^ s`, then there exists an outcome `ω ∈ allBlockOutcomes m k` under which
every `F ∈ Fs` has `hasDTBool (resKSwitchConst k k * s) (applyResDNF (outcomeToRes m k ω) F) = true`. -/
theorem resK_switching_family_exists_good_outcome (m k s : Nat)
    (Fs : List (ResKDNF (m * (k + 1))))
    (hFs : ∀ F ∈ Fs, isKDNF k F = true)
    (hlt : Fs.length < 2 ^ s) :
    ∃ ω ∈ allBlockOutcomes m k,
      ∀ F ∈ Fs,
        hasDTBool (resKSwitchConst k k * s) (applyResDNF (outcomeToRes m k ω) F) = true := by
  let H := resKSwitchConst k k * s
  let Ω := allBlockOutcomes m k
  let goodΩ := Ω.filter (fun ω => !(Fs.any (fun F => notHasDT H F ω)))
  cases hg : goodΩ with
  | cons ω ωs =>
      have hmem : ω ∈ goodΩ := by rw [hg]; exact List.mem_cons_self
      obtain ⟨hωΩ, hωok⟩ := List.mem_filter.mp hmem
      refine ⟨ω, hωΩ, fun F hF => ?_⟩
      cases hdt : hasDTBool H (applyResDNF (outcomeToRes m k ω) F) with
      | true => rfl
      | false =>
          have hany : Fs.any (fun G => notHasDT H G ω) = true :=
            List.any_eq_true.mpr ⟨F, hF, by dsimp only [notHasDT]; rw [hdt]; rfl⟩
          rw [hany] at hωok; cases hωok
  | nil =>
      exfalso
      have hall_bad : ∀ ω ∈ Ω, Fs.any (fun F => notHasDT H F ω) = true := by
        intro ω hω
        have hnf := List.filter_eq_nil_iff.mp hg ω hω
        cases hany : Fs.any (fun F => notHasDT H F ω) with
        | true => rfl
        | false => exfalso; exact hnf (by simp [hany])
      have hΩ_pos : 1 ≤ Ω.length := restrictedOutcomesFrom_pos m k (fun _ => none) m
      have h1 : Ω.length = countTrue (fun ω => Fs.any (fun F => notHasDT H F ω)) Ω :=
        (countTrue_eq_length_of_all_true Ω hall_bad).symm
      have h2 : countTrue (fun ω => Fs.any (fun F => notHasDT H F ω)) Ω ≤
          sumMap (fun F => countTrue (notHasDT H F) Ω) Fs :=
        countTrue_any_le_sumMap (fun F ω => notHasDT H F ω) Fs Ω
      have hineq : 2 ^ s * Ω.length ≤ Fs.length * Ω.length := by
        calc 2 ^ s * Ω.length
            ≤ 2 ^ s * sumMap (fun F => countTrue (notHasDT H F) Ω) Fs :=
              Nat.mul_le_mul_left (2 ^ s) (h1 ▸ h2)
          _ = sumMap (fun F => 2 ^ s * countTrue (notHasDT H F) Ω) Fs :=
              mul_sumMap _ _ _
          _ ≤ sumMap (fun _ => Ω.length) Fs :=
              sumMap_le_sumMap Fs fun F hF =>
                resK_switching_lemma m k k s (Nat.le_refl k) F (hFs F hF)
          _ = Fs.length * Ω.length := sumMap_const _ _
      have hstrict : Fs.length * Ω.length < 2 ^ s * Ω.length :=
        Nat.mul_lt_mul_of_pos_right hlt hΩ_pos
      omega

end PNP.ResKSwitchingCore
