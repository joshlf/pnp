/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BKPSDenseRandomKCNFExpansionCore
import PNP.BKPSSuperlinearResolutionLB
import PNP.RegularResAndROBP
import PNP.SubResolutionHierarchyCore

/-!
# BKPS `DLL` (`DPLL`) Branching-Tree Model, Super-Linear `TreeRes`/`DPLL` Lower Bounds, & Theorem 3 Upper Bounds

Formalizes the full Davis–Logemann–Loveland (`DLL` / `DPLL`) branching-tree proof model of
Beame–Karp–Pitassi–Saks (2002) together with BOTH super-linear `TreeRes`/`DLL` lower bounds up to
`m = n ^ (k / 2 - ε)` and BKPS Theorem 3's constructive `2 ^ O(n / Δ ^ (1 / (k - 2)))` upper bound:

1. **BKPS `DLL` Model (Unit Propagation + Pure-Literal + Branching) & Exact Equivalences (`Section 1`):**
   - Defines `BKPSDLLTree n` and `BKPSDLLRefutation cnf` with all four classical `DLL` rules:
     contradiction leaf (`falsified`), 1-child unit propagation (`unitProp`), 1-child pure-literal
     elimination (`pureLit`), and binary variable branching (`branch`).
   - Proves zero-overhead pure-literal erasure (`dpllTree_erase_pure_var`), compiling every
     `BKPSDLLRefutation` to a `DPLLRefutation` with `leaves ≤ d.tree.leaves + d.tree.unitSteps`
     and `size ≤ 2 * d.tree.size` (`bkpsDLL_to_dpll`), and establishing exact linear equivalence
     among `BKPSDLLRefutation`, `DPLLRefutation`, and `TreeResProof`, plus linear embedding into
     `RegularResProof` (`bkpsDLL_treeRes_dpll_regularRes_equiv`).
   - Formalizes myopic unit-propagation-first heuristics (`BKPSDLLTree.isMyopicValid`), showing
     every myopic `DLL` refutation inherits all `TreeRes` / `BKPSDLL` lower bounds.

2. **Super-Linear `TreeRes` / `DPLL` / `BKPSDLL` Lower Bounds up to `m = n ^ (k / 2 - ε)` (`Section 2`):**
   - Proves `bkps_superlinear_dll_parametric_lb`: parametric `2 ^ Ω(n / (T * Δ ^ (d / b)))` lower
     bounds for `TreeRes`, `DPLL`, and `BKPSDLL` across all `2 * b < d * (k - 2)`.
   - Proves `bkps_superlinear_dll_poly_lb` and `bkps_3cnf_dll_3halves_lb_and_window_contrast`:
     for EVERY `k ≥ 3` and EVERY rational density exponent `2 * p < q * (k - 2)`
     (`Δ ^ q ≤ n ^ p`, i.e., `m = Δ · n ≤ n ^ (k / 2 - ε)`, and **`m ≤ n ^ (3 / 2 - ε)` for `k = 3`**),
     `TreeRes`, `DPLL`, and `BKPSDLL` require super-polynomial size `≥ 2 ^ (y / (8 * q))`
     (`y = natRootFloor (3 * b) n = Θ(n ^ (1 / (3 * b)))`) with failure probability `≤ O(1 / y)`.
   - Explicitly contrasts this with BSW's `DAGRes` `m = n ^ ((k + 2) / 4)` size–width threshold:
     in the super-linear window `n ^ ((k + 2) / 4) ≤ m ≤ n ^ (k / 2 - ε)` (e.g., `m = n ^ (4 / 3)`
     for `k = 3`), `TreeRes` / `DPLL` / `BKPSDLL` remain unconditionally super-polynomial while
     BSW's `w ^ 2 / n` `DAGRes` lower-bound exponent collapses (`r ^ 2 ≤ n`).

3. **BKPS Theorem 3 — Constructive `2 ^ O(n / Δ ^ (1 / (k - 2)))` `DPLL` / `TreeRes` Upper Bound (`Section 3`):**
   - Formalizes `B`-variable prefix `2`-clause projection (`prefixBProj2CNF`) and exact finite
     counting (`card_kClause_prefixB_falsifying`: exactly `B ^ (k - 2) * n ^ 2` falsifying clauses
     out of `(2 * n) ^ k`), proving `2 ^ (- (L * n))` bad-event concentration whenever
     `4 * 2 ^ k * n ^ (k - 1) * L ≤ m * B ^ (k - 2)` (`badPrefixBKCNFs_card_le`).
   - Proves `bkps_dense_dpll_subexp_ub` and `bkps_dense_kcnf_dpll_ub_of_density`: for EVERY
     `k ≥ 3` and dense random `k`-CNF `F : KCNF n k (Δ * n)` (`33 ^ (k - 2) ≤ Δ`), outside a bad
     fraction `≤ 2 ^ (- n)`, `F` admits a constructive `DPLL`, `BKPSDLL`, and `TreeRes` refutation
     of size `≤ (8 * n + 4) * 2 ^ (32 * n / natRootFloor (k - 2) Δ + 1) = 2 ^ O(n / Δ ^ (1 / (k - 2)))`.
   - Specializes directly to random `3`-SAT in `bkps_theorem3_3cnf_dpll_ub`: for `Δ ≥ 33` and
     `n ≥ 33`, `DPLL` / `BKPSDLL` / `TreeRes` refutes random `3`-SAT in size
     `≤ (8 * n + 4) * 2 ^ (32 * n / Δ + 1) = 2 ^ O(n / Δ)` with probability `≥ 1 - 2 ^ (- n)`!

## References

- Paul Beame, Richard Karp, Toniann Pitassi, and Michael Saks (2002), *"The Efficiency of
  Resolution and Davis–Putnam Procedures"*, *SIAM Journal on Computing* **31(4)**:1048–1075
  (`doi:10.1137/S0097539700369156`; preliminary version *STOC* 1998).
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short Proofs Are Narrow — Resolution Made Simple"*,
  *J. ACM* **48(2)**:149–169 (`doi:10.1145/375827.375835`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BKPSDPLLOrderedAverageCase

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BSWWidthSizeAndExpanderRes
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.ChvatalSzemerediRandomResLB
open PNP.RegularResAndROBP (RegularResProof treeRes_to_regularRes)
open PNP.BKPSDenseRandomKCNFExpansionCore
open PNP.BKPSSuperlinearResolutionLB

/-! ## Section 1: BKPS `DLL` (`DPLL`) Branching-Tree Model & Exact Equivalences -/

/-- Check whether partial assignment `ρ` already satisfies at least one literal of clause `c`. -/
def clauseSatisfiedBy {n : Nat} (ρ : PartialAssign n) (c : Clause n) : Bool :=
  c.any fun l => decide (ρ l.var = some l.sign)

/-- Characterization of `clauseSatisfiedBy ρ c = true`. -/
theorem clauseSatisfiedBy_iff {n : Nat} (ρ : PartialAssign n) (c : Clause n) :
    clauseSatisfiedBy ρ c = true ↔ ∃ l ∈ c, ρ l.var = some l.sign := by
  simp [clauseSatisfiedBy, List.any_eq_true]

/-- Check whether `c` is a unit clause with unique unassigned literal `l` under partial
assignment `ρ` (every other literal of `c` is falsified by `ρ`). -/
def clauseIsUnitAt {n : Nat} (ρ : PartialAssign n) (c : Clause n) (l : Lit n) : Bool :=
  decide (l ∈ c) && (ρ l.var).isNone &&
    c.all fun lt => decide (lt = l) || decide (ρ lt.var = some (!lt.sign))

/-- Check whether literal `l` is pure in `cnf` under partial assignment `ρ`: `l.var` is
unassigned, and `litNeg l` appears in no clause of `cnf` not already satisfied by `ρ`. -/
def litIsPureIn {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) (l : Lit n) : Bool :=
  (ρ l.var).isNone &&
    cnf.all fun c => clauseSatisfiedBy ρ c || !decide (litNeg l ∈ c)

/-- BKPS Davis–Logemann–Loveland (`DLL` / `DPLL`) refutation tree supporting contradiction leaves,
unit propagation (`unitProp`), pure-literal elimination (`pureLit`), and binary branching
(`branch`). -/
inductive BKPSDLLTree (n : Nat) where
  | falsified (c : Clause n)
  | unitProp (c : Clause n) (l : Lit n) (sub : BKPSDLLTree n)
  | pureLit (l : Lit n) (sub : BKPSDLLTree n)
  | branch (v : Fin n) (onFalse onTrue : BKPSDLLTree n)
  deriving DecidableEq, Repr

/-- Total number of nodes (leaves, unit-propagation steps, pure-literal steps, and branches) in a
`BKPSDLLTree`. -/
def BKPSDLLTree.size {n : Nat} : BKPSDLLTree n → Nat
  | .falsified _ => 1
  | .unitProp _ _ sub => 1 + sub.size
  | .pureLit _ sub => 1 + sub.size
  | .branch _ l r => 1 + l.size + r.size

/-- Number of contradiction leaves in a `BKPSDLLTree`. -/
def BKPSDLLTree.leaves {n : Nat} : BKPSDLLTree n → Nat
  | .falsified _ => 1
  | .unitProp _ _ sub => sub.leaves
  | .pureLit _ sub => sub.leaves
  | .branch _ l r => l.leaves + r.leaves

/-- Number of unit-propagation steps in a `BKPSDLLTree`. -/
def BKPSDLLTree.unitSteps {n : Nat} : BKPSDLLTree n → Nat
  | .falsified _ => 0
  | .unitProp _ _ sub => 1 + sub.unitSteps
  | .pureLit _ sub => sub.unitSteps
  | .branch _ l r => l.unitSteps + r.unitSteps

/-- Number of binary variable-branching nodes in a `BKPSDLLTree`. -/
def BKPSDLLTree.branchNodes {n : Nat} : BKPSDLLTree n → Nat
  | .falsified _ => 0
  | .unitProp _ _ sub => sub.branchNodes
  | .pureLit _ sub => sub.branchNodes
  | .branch _ l r => 1 + l.branchNodes + r.branchNodes

/-- `leaves + unitSteps ≤ size` for every `BKPSDLLTree`. -/
theorem BKPSDLLTree.leaves_add_unitSteps_le_size {n : Nat} (t : BKPSDLLTree n) :
    t.leaves + t.unitSteps ≤ t.size := by
  induction t with
  | falsified _ => simp [BKPSDLLTree.leaves, BKPSDLLTree.unitSteps, BKPSDLLTree.size]
  | unitProp _ _ _ ih =>
      simp only [BKPSDLLTree.leaves, BKPSDLLTree.unitSteps, BKPSDLLTree.size]
      omega
  | pureLit _ _ ih =>
      simp only [BKPSDLLTree.leaves, BKPSDLLTree.unitSteps, BKPSDLLTree.size]
      omega
  | branch _ _ _ ihL ihR =>
      simp only [BKPSDLLTree.leaves, BKPSDLLTree.unitSteps, BKPSDLLTree.size]
      omega

/-- Validity checker for a `BKPSDLLTree` refuting `cnf` under partial assignment `ρ`. -/
def BKPSDLLTree.isValid {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) : BKPSDLLTree n → Bool
  | .falsified c => decide (c ∈ cnf) && Clause.falsifiedBy ρ c
  | .unitProp c l sub =>
      decide (c ∈ cnf) && clauseIsUnitAt ρ c l && sub.isValid cnf (assignSet ρ l.var l.sign)
  | .pureLit l sub =>
      litIsPureIn cnf ρ l && sub.isValid cnf (assignSet ρ l.var l.sign)
  | .branch v l r =>
      (ρ v).isNone && l.isValid cnf (assignSet ρ v false) && r.isValid cnf (assignSet ρ v true)

/-- Bundled valid BKPS `DLL` refutation of `cnf` from `emptyAssign n`. -/
structure BKPSDLLRefutation {n : Nat} (cnf : CNF n) where
  tree : BKPSDLLTree n
  valid : tree.isValid cnf (emptyAssign n) = true

/-- Check whether `cnf` has no unit clause under partial assignment `ρ` (the myopic
unit-propagation-first guard before allowing a binary branch). -/
def noUnitClauseAt {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) : Bool :=
  cnf.all fun c => c.all fun l => !clauseIsUnitAt ρ c l

/-- Myopic (`unit-propagation-first`) `BKPSDLLTree` validity: identical to `BKPSDLLTree.isValid`,
except binary branching is permitted only when no unit clause is available under `ρ`. -/
def BKPSDLLTree.isMyopicValid {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) :
    BKPSDLLTree n → Bool
  | .falsified c => decide (c ∈ cnf) && Clause.falsifiedBy ρ c
  | .unitProp c l sub =>
      decide (c ∈ cnf) && clauseIsUnitAt ρ c l && sub.isValid cnf (assignSet ρ l.var l.sign) &&
        sub.isMyopicValid cnf (assignSet ρ l.var l.sign)
  | .pureLit l sub =>
      litIsPureIn cnf ρ l && sub.isMyopicValid cnf (assignSet ρ l.var l.sign)
  | .branch v l r =>
      noUnitClauseAt cnf ρ && (ρ v).isNone &&
        l.isMyopicValid cnf (assignSet ρ v false) && r.isMyopicValid cnf (assignSet ρ v true)

/-- Every myopically valid `BKPSDLLTree` is a valid `BKPSDLLTree`. -/
theorem BKPSDLLTree.isValid_of_isMyopicValid {n : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    {t : BKPSDLLTree n} (h : t.isMyopicValid cnf ρ = true) : t.isValid cnf ρ = true := by
  induction t generalizing ρ with
  | falsified c => exact h
  | unitProp c l sub ih =>
      simp only [BKPSDLLTree.isMyopicValid, BKPSDLLTree.isValid, Bool.and_eq_true] at h ⊢
      exact ⟨h.1.1, ih h.2⟩
  | pureLit l sub ih =>
      simp only [BKPSDLLTree.isMyopicValid, BKPSDLLTree.isValid, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | branch v l r ihL ihR =>
      simp only [BKPSDLLTree.isMyopicValid, BKPSDLLTree.isValid, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1.2, ihL h.1.2⟩, ihR h.2⟩

/-- Embed any plain `DPLLTree n` into `BKPSDLLTree n` without changing `size` or `leaves`. -/
def dpllTreeToBKPSDLL {n : Nat} : DPLLTree n → BKPSDLLTree n
  | .falsified c => .falsified c
  | .branch v l r => .branch v (dpllTreeToBKPSDLL l) (dpllTreeToBKPSDLL r)

/-- `dpllTreeToBKPSDLL` preserves validity, `size`, and `leaves` identically. -/
theorem dpllTreeToBKPSDLL_spec {n : Nat} {cnf : CNF n} (t : DPLLTree n) (ρ : PartialAssign n)
    (hv : t.isValid cnf ρ = true) :
    (dpllTreeToBKPSDLL t).isValid cnf ρ = true ∧
    (dpllTreeToBKPSDLL t).size = t.size ∧
    (dpllTreeToBKPSDLL t).leaves = t.leaves := by
  induction t generalizing ρ with
  | falsified c =>
      exact ⟨hv, rfl, rfl⟩
  | branch v l r ihL ihR =>
      simp only [DPLLTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨hvl, hsl, hll⟩ := ihL (assignSet ρ v false) hv.1.2
      obtain ⟨hvr, hsr, hlr⟩ := ihR (assignSet ρ v true) hv.2
      refine ⟨?_, ?_, ?_⟩
      · simp only [dpllTreeToBKPSDLL, BKPSDLLTree.isValid, Bool.and_eq_true]
        exact ⟨⟨hv.1.1, hvl⟩, hvr⟩
      · simp only [dpllTreeToBKPSDLL, BKPSDLLTree.size, DPLLTree.size, hsl, hsr]
      · simp only [dpllTreeToBKPSDLL, BKPSDLLTree.leaves, DPLLTree.leaves, hll, hlr]

/-- Convert a `DPLLRefutation cnf` into a `BKPSDLLRefutation cnf` with identical `size` and
`leaves`. -/
def dpllRefutationToBKPSDLL {n : Nat} {cnf : CNF n} (d : DPLLRefutation cnf) :
    BKPSDLLRefutation cnf where
  tree := dpllTreeToBKPSDLL d.tree
  valid := (dpllTreeToBKPSDLL_spec d.tree (emptyAssign n) d.valid).1

private theorem litIsPureIn_mono {n : Nat} {cnf : CNF n} {ρ ρ' : PartialAssign n} {l : Lit n}
    (hpure : litIsPureIn cnf ρ l = true) (hnone : ρ' l.var = none)
    (hext : ∀ v b, ρ v = some b → ρ' v = some b) :
    litIsPureIn cnf ρ' l = true := by
  simp only [litIsPureIn, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hpure ⊢
  refine ⟨hnone, fun c hc => ?_⟩
  rcases hpure.2 c hc with hsat | hnin
  · left
    obtain ⟨lt, hlt, hρlt⟩ := (clauseSatisfiedBy_iff ρ c).mp hsat
    exact (clauseSatisfiedBy_iff ρ' c).mpr ⟨lt, hlt, hext lt.var lt.sign hρlt⟩
  · exact Or.inr hnin

/-- **Zero-Overhead Pure-Literal Erasure (`dpllTree_erase_pure_var`):**
if `t : DPLLTree n` is valid for `cnf` under `assignSet ρ l.var l.sign` and `l` is pure in `cnf`
under `ρ`, then `t` is ALREADY valid directly under `ρ` with ZERO extra nodes or leaves. -/
theorem dpllTree_erase_pure_var {n : Nat} {cnf : CNF n} {l : Lit n} :
    ∀ (t : DPLLTree n) (ρ : PartialAssign n),
      litIsPureIn cnf ρ l = true →
      t.isValid cnf (assignSet ρ l.var l.sign) = true →
      t.isValid cnf ρ = true
  | .falsified c, ρ, hpure, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      obtain ⟨hcmem, hcfals⟩ := hv
      refine ⟨hcmem, (Clause.falsifiedBy_iff ρ c).mpr fun lt hlt => ?_⟩
      have hset := (Clause.falsifiedBy_iff (assignSet ρ l.var l.sign) c).mp hcfals lt hlt
      by_cases hvar : lt.var = l.var
      · exfalso
        rw [hvar, assignSet_self] at hset
        have hsign : l.sign = !lt.sign := Option.some.inj hset
        have hlt_eq : lt = litNeg l := by
          cases lt with
          | mk v s =>
              dsimp only at hvar hsign
              subst hvar
              dsimp only [litNeg]
              congr 1
              cases s <;> cases hs : l.sign <;> simp [hs] at hsign ⊢
        simp only [litIsPureIn, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not] at hpure
        rcases hpure.2 c hcmem with hsat | hnin
        · obtain ⟨l', hl', hρl'⟩ := (clauseSatisfiedBy_iff ρ c).mp hsat
          have hfl' := (Clause.falsifiedBy_iff (assignSet ρ l.var l.sign) c).mp hcfals l' hl'
          have hne : l'.var ≠ l.var := by
            intro heq
            have hnone := Option.isNone_iff_eq_none.mp hpure.1
            rw [heq, hnone] at hρl'
            cases hρl'
          rw [assignSet_ne ρ hne, hρl'] at hfl'
          have hcon := Option.some.inj hfl'
          cases hs : l'.sign <;> simp [hs] at hcon
        · exact hnin (hlt_eq ▸ hlt)
      · rwa [assignSet_ne ρ hvar] at hset
  | .branch v left right, ρ, hpure, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv ⊢
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      have hne : v ≠ l.var := by
        intro heq
        subst heq
        rw [assignSet_self] at hnone
        cases hnone
      have hρv : ρ v = none := by rwa [assignSet_ne ρ hne] at hnone
      have hcomm : ∀ b : Bool,
          assignSet (assignSet ρ l.var l.sign) v b = assignSet (assignSet ρ v b) l.var l.sign := by
        intro b
        funext w
        by_cases hwv : w = v
        · subst hwv; rw [assignSet_self, assignSet_ne _ hne, assignSet_self]
        · by_cases hwl : w = l.var
          · subst hwl; rw [assignSet_ne _ hwv, assignSet_self, assignSet_self]
          · rw [assignSet_ne _ hwv, assignSet_ne _ hwl, assignSet_ne _ hwl, assignSet_ne _ hwv]
      have hpure_ext : ∀ b : Bool, litIsPureIn cnf (assignSet ρ v b) l = true := by
        intro b
        have hl_none : ρ l.var = none := by
          simp only [litIsPureIn, Bool.and_eq_true, Option.isNone_iff_eq_none] at hpure
          exact hpure.1
        refine litIsPureIn_mono hpure ?_ fun w bw hρw => ?_
        · rw [assignSet_ne ρ hne.symm]; exact hl_none
        · have hne_w : w ≠ v := fun heq => by rw [heq, hρv] at hρw; cases hρw
          rw [assignSet_ne ρ hne_w]; exact hρw
      rw [hcomm false] at hlv
      rw [hcomm true] at hrv
      exact ⟨⟨hρv, dpllTree_erase_pure_var left (assignSet ρ v false) (hpure_ext false) hlv⟩,
        dpllTree_erase_pure_var right (assignSet ρ v true) (hpure_ext true) hrv⟩

/-- Compile any `BKPSDLLTree n` (with unit propagation and pure-literal elimination) into a plain
`DPLLTree n`. -/
def bkpsDLLToDPLL {n : Nat} : BKPSDLLTree n → DPLLTree n
  | .falsified c => .falsified c
  | .unitProp c l sub =>
      if l.sign = true then .branch l.var (.falsified c) (bkpsDLLToDPLL sub)
      else .branch l.var (bkpsDLLToDPLL sub) (.falsified c)
  | .pureLit _ sub => bkpsDLLToDPLL sub
  | .branch v l r => .branch v (bkpsDLLToDPLL l) (bkpsDLLToDPLL r)

/-- Exact size and leaf bounds for `bkpsDLLToDPLL`:
`leaves ≤ t.leaves + t.unitSteps` and `size ≤ 2 * t.size`. -/
theorem bkpsDLLToDPLL_size_leaves_le {n : Nat} (t : BKPSDLLTree n) :
    (bkpsDLLToDPLL t).leaves ≤ t.leaves + t.unitSteps ∧
    (bkpsDLLToDPLL t).size ≤ 2 * t.size := by
  induction t with
  | falsified _ =>
      simp [bkpsDLLToDPLL, DPLLTree.leaves, DPLLTree.size, BKPSDLLTree.leaves,
        BKPSDLLTree.unitSteps, BKPSDLLTree.size]
  | unitProp c l sub ih =>
      dsimp only [bkpsDLLToDPLL]
      cases hs : l.sign
      · simp only [Bool.false_eq_true, ↓reduceIte, DPLLTree.leaves, DPLLTree.size,
          BKPSDLLTree.leaves, BKPSDLLTree.unitSteps, BKPSDLLTree.size]
        exact ⟨by omega, by omega⟩
      · simp only [↓reduceIte, DPLLTree.leaves, DPLLTree.size,
          BKPSDLLTree.leaves, BKPSDLLTree.unitSteps, BKPSDLLTree.size]
        exact ⟨by omega, by omega⟩
  | pureLit _ sub ih =>
      simp only [bkpsDLLToDPLL, BKPSDLLTree.leaves, BKPSDLLTree.unitSteps, BKPSDLLTree.size]
      exact ⟨by omega, by omega⟩
  | branch _ _ _ ihL ihR =>
      simp only [bkpsDLLToDPLL, DPLLTree.leaves, DPLLTree.size, BKPSDLLTree.leaves,
        BKPSDLLTree.unitSteps, BKPSDLLTree.size]
      exact ⟨by omega, by omega⟩

/-- Validity preservation of `bkpsDLLToDPLL`. -/
theorem bkpsDLLToDPLL_valid {n : Nat} {cnf : CNF n} :
    ∀ (t : BKPSDLLTree n) (ρ : PartialAssign n),
      t.isValid cnf ρ = true → (bkpsDLLToDPLL t).isValid cnf ρ = true
  | .falsified c, ρ, hv => hv
  | .unitProp c l sub, ρ, hv => by
      simp only [BKPSDLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨hcmem, hunit⟩, hsub⟩ := hv
      simp only [clauseIsUnitAt, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
        List.all_eq_true, Bool.or_eq_true] at hunit
      obtain ⟨⟨_, hnone⟩, hall⟩ := hunit
      have hfals : Clause.falsifiedBy (assignSet ρ l.var (!l.sign)) c = true := by
        refine (Clause.falsifiedBy_iff _ c).mpr fun lt hlt => ?_
        rcases hall lt hlt with rfl | hρlt
        · rw [assignSet_self]
        · have hne : lt.var ≠ l.var := fun heq => by rw [heq, hnone] at hρlt; cases hρlt
          rw [assignSet_ne ρ hne]; exact hρlt
      have hsub' := bkpsDLLToDPLL_valid sub (assignSet ρ l.var l.sign) hsub
      dsimp only [bkpsDLLToDPLL]
      cases hs : l.sign
      · simp only [Bool.false_eq_true, ↓reduceIte, DPLLTree.isValid, Bool.and_eq_true,
          Option.isNone_iff_eq_none, decide_eq_true_eq]
        rw [hs] at hsub' hfals
        exact ⟨⟨hnone, hsub'⟩, hcmem, hfals⟩
      · simp only [↓reduceIte, DPLLTree.isValid, Bool.and_eq_true,
          Option.isNone_iff_eq_none, decide_eq_true_eq]
        rw [hs] at hsub' hfals
        exact ⟨⟨hnone, hcmem, hfals⟩, hsub'⟩
  | .pureLit l sub, ρ, hv => by
      simp only [BKPSDLLTree.isValid, Bool.and_eq_true] at hv
      have hsub' := bkpsDLLToDPLL_valid sub (assignSet ρ l.var l.sign) hv.2
      exact dpllTree_erase_pure_var (bkpsDLLToDPLL sub) ρ hv.1 hsub'
  | .branch v l r, ρ, hv => by
      simp only [BKPSDLLTree.isValid, Bool.and_eq_true] at hv
      simp only [bkpsDLLToDPLL, DPLLTree.isValid, Bool.and_eq_true]
      exact ⟨⟨hv.1.1, bkpsDLLToDPLL_valid l _ hv.1.2⟩, bkpsDLLToDPLL_valid r _ hv.2⟩

/-- Convert any `BKPSDLLRefutation cnf` to a `DPLLRefutation cnf`. -/
def BKPSDLLRefutation.toDPLL {n : Nat} {cnf : CNF n} (d : BKPSDLLRefutation cnf) :
    DPLLRefutation cnf where
  tree := bkpsDLLToDPLL d.tree
  valid := bkpsDLLToDPLL_valid d.tree (emptyAssign n) d.valid

/-- Soundness of `BKPSDLLRefutation`: every valid BKPS `DLL` refutation certifies `cnf.Unsatisfiable`. -/
theorem bkpsDLL_sound {n : Nat} {cnf : CNF n} (d : BKPSDLLRefutation cnf) :
    cnf.Unsatisfiable :=
  dpll_sound d.toDPLL.valid

/-- **Exact Linear Equivalence & Regular-Resolution Embedding
(`bkpsDLL_treeRes_dpll_regularRes_equiv`):**
1. Every `BKPSDLLRefutation cnf` induces a `DPLLRefutation cnf` and `TreeResProof cnf` with
   `leaves ≤ d.tree.leaves + d.tree.unitSteps ≤ d.tree.size` and a `RegularResProof cnf` of size
   `≤ 2 * d.tree.size`;
2. Conversely, every `DPLLRefutation cnf` induces a `BKPSDLLRefutation cnf` of identical `size`
   and `leaves`, and every `TreeResProof cnf` induces a `BKPSDLLRefutation cnf` with
   `leaves ≤ t.tree.leaves` and `size ≤ 2 * t.tree.leaves`. -/
theorem bkpsDLL_treeRes_dpll_regularRes_equiv {n : Nat} (cnf : CNF n) :
    (∀ d : BKPSDLLRefutation cnf,
      (∃ dp : DPLLRefutation cnf,
        dp.tree.leaves ≤ d.tree.leaves + d.tree.unitSteps ∧
        dp.tree.leaves ≤ d.tree.size ∧
        dp.tree.size ≤ 2 * d.tree.size) ∧
      (∃ t : TreeResProof cnf,
        t.tree.leaves ≤ d.tree.leaves + d.tree.unitSteps ∧
        t.tree.leaves ≤ d.tree.size) ∧
      (∃ r : RegularResProof cnf, r.size ≤ 2 * d.tree.size)) ∧
    (∀ dp : DPLLRefutation cnf,
      ∃ d : BKPSDLLRefutation cnf,
        d.tree.size = dp.tree.size ∧ d.tree.leaves = dp.tree.leaves) ∧
    (∀ t : TreeResProof cnf,
      ∃ d : BKPSDLLRefutation cnf,
        d.tree.leaves ≤ t.tree.leaves ∧ d.tree.size ≤ 2 * t.tree.leaves) := by
  refine ⟨fun d => ?_, fun dp => ?_, fun t => ?_⟩
  · have hbd := bkpsDLLToDPLL_size_leaves_le d.tree
    have hlu := d.tree.leaves_add_unitSteps_le_size
    let dp := d.toDPLL
    let tr := dp.toTreeRes
    have htr_lv : tr.tree.leaves ≤ dp.tree.leaves := dpllToTreeRes_leaves_le dp.tree (emptyAssign n)
    obtain ⟨reg, hreg_lv, _⟩ := treeRes_to_regularRes tr
    refine ⟨⟨dp, hbd.1, le_trans hbd.1 hlu, hbd.2⟩,
      ⟨tr, le_trans htr_lv hbd.1, le_trans htr_lv (le_trans hbd.1 hlu)⟩,
      ⟨reg, le_trans hreg_lv (Nat.mul_le_mul_left 2 (le_trans htr_lv (le_trans hbd.1 hlu)))⟩⟩
  · have hspec := dpllTreeToBKPSDLL_spec dp.tree (emptyAssign n) dp.valid
    exact ⟨dpllRefutationToBKPSDLL dp, hspec.2.1, hspec.2.2⟩
  · let dp := t.toDPLL
    have hdp_lv : dp.tree.leaves ≤ t.tree.leaves := treeResToDPLL_leaves_le t.tree (emptyAssign n)
    have hdp_sz : dp.tree.size ≤ 2 * dp.tree.leaves := by
      have haux : ∀ tr : DPLLTree n, tr.size + 1 ≤ 2 * tr.leaves := by
        intro tr
        induction tr with
        | falsified _ => simp [DPLLTree.size, DPLLTree.leaves]
        | branch _ _ _ ihL ihR => simp only [DPLLTree.size, DPLLTree.leaves]; omega
      have := haux dp.tree
      omega
    have hspec := dpllTreeToBKPSDLL_spec dp.tree (emptyAssign n) dp.valid
    refine ⟨dpllRefutationToBKPSDLL dp, ?_, ?_⟩
    · change (dpllTreeToBKPSDLL dp.tree).leaves ≤ t.tree.leaves
      rw [hspec.2.2]; exact hdp_lv
    · change (dpllTreeToBKPSDLL dp.tree).size ≤ 2 * t.tree.leaves
      rw [hspec.2.1]
      exact le_trans hdp_sz (Nat.mul_le_mul_left 2 hdp_lv)

/-! ## Section 2: Sharp `TreeRes` / `DPLL` / `BKPSDLL` Super-Linear Lower Bounds up to `m = n ^ (k / 2 - ε)` -/

/-- **Parametric Super-Linear `TreeRes` / `DPLL` / `BKPSDLL` Lower Bound
(`bkps_superlinear_dll_parametric_lb`):**
for any `k ≥ 3`, growing density `Δ ≥ 1`, `n * 2 ^ k ≤ m ≤ Δ * n`, rational slack
`2 * b < d * (k - 2)` (`d / b = 2 / (k - 2) + δ`), `2 ≤ T ≤ 2 ^ (n / 4)`, and sub-linear radius
`r ≥ 2` satisfying `k * r ≤ n` and `T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b`, outside a
bad fraction at most `(3 * d + 1) / T`, every `F ∈ goodSuperlinearKCNFs n k m r b d` forces
size `≥ 2 ^ (bkpsWidthFloor k r b d - k) = 2 ^ Ω(n / (T * Δ ^ (d / b)))` for ALL `TreeRes`,
`DPLL`, and `BKPSDLL` refutations (including unit propagation, pure-literal elimination, and
myopic heuristics). -/
theorem bkps_superlinear_dll_parametric_lb {n k m r b d T Δ : Nat}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ)
    (hm_lo : n * 2 ^ k ≤ m) (hm_hi : m ≤ Δ * n)
    (hb1 : 1 ≤ b) (hd1 : 1 ≤ d) (hb : 2 * b < d * (k - 2))
    (hT : 2 ≤ T) (hT_sat : T ≤ 2 ^ (n / 4))
    (hkr : k * r ≤ n) (hr2 : 2 ≤ r)
    (hr_cond : T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b) :
    (Finset.univ \ goodSuperlinearKCNFs n k m r b d).card * T ≤
      (3 * d + 1) * Fintype.card (KCNF n k m) ∧
    ∀ F ∈ goodSuperlinearKCNFs n k m r b d,
      let w := bkpsWidthFloor k r b d
      F.toCNF.Unsatisfiable ∧
      (∀ t : TreeResProof F.toCNF, 2 ^ (w - k) ≤ t.tree.leaves ∧ 2 ^ (w - k) ≤ t.tree.size) ∧
      (∀ dp : DPLLRefutation F.toCNF, 2 ^ (w - k) ≤ dp.tree.leaves ∧ 2 ^ (w - k) ≤ dp.tree.size) ∧
      (∀ dl : BKPSDLLRefutation F.toCNF,
        2 ^ (w - k) ≤ dl.tree.leaves + dl.tree.unitSteps ∧ 2 ^ (w - k) ≤ dl.tree.size) := by
  obtain ⟨hcomp, hgood⟩ := bkps_superlinear_parametric_res_and_cdcl_lb hk hn hΔ hm_lo hm_hi
    hb1 hd1 hb hT hT_sat hkr hr2 hr_cond
  refine ⟨hcomp, fun F hF => ?_⟩
  obtain ⟨hunsat, _, htree, _⟩ := hgood F hF
  refine ⟨hunsat, fun t => ⟨(htree t).2.1, (htree t).2.2⟩, fun dp => ?_, fun dl => ?_⟩
  · have hlv := le_trans (htree dp.toTreeRes).2.1 (dpllToTreeRes_leaves_le dp.tree (emptyAssign n))
    exact ⟨hlv, le_trans hlv dp.tree.leaves_le_size⟩
  · obtain ⟨_, ⟨tr, htr_lu, htr_sz⟩, _⟩ := (bkpsDLL_treeRes_dpll_regularRes_equiv F.toCNF).1 dl
    exact ⟨le_trans (htree tr).2.1 htr_lu, le_trans (htree tr).2.1 htr_sz⟩

/-- Explicit integer root threshold `bkpsDLLRootThreshold k q` for the `m ≤ n ^ (k / 2 - ε)`
`TreeRes` / `DPLL` / `BKPSDLL` super-linear lower-bound regime. -/
def bkpsDLLRootThreshold (k q : Nat) : Nat :=
  max (expConcBase k ^ bkpsWidthParamD q) (max (8 * q * (k + 1)) 2)

/-- **Super-Linear `TreeRes` / `DPLL` / `BKPSDLL` Lower Bound ALL the Way Up to `m = n ^ (k / 2 - ε)`
(`bkps_superlinear_dll_poly_lb`):**
for EVERY `k ≥ 3` and EVERY rational density exponent `2 * p < q * (k - 2)`
(`Δ ^ q ≤ n ^ p`, i.e., `m = Δ · n ≤ n ^ (k / 2 - ε)` — covering **`m ≤ n ^ (3 / 2 - ε)` for `k = 3`**
and strictly exceeding BSW's `n ^ ((k + 2) / 4)` `DAGRes` threshold for every `k ≥ 3`!):
setting `b := bkpsWidthParamB k p q`, `d := bkpsWidthParamD q = 4 * q`,
`g := bkpsWidthGap k p q ≥ 1`, `y := natRootFloor (3 * b) n = Θ(n ^ (1 / (3 * b)))`, and
`R := y ^ (3 * g - 2)`:
for all `n` with `bkpsDLLRootThreshold k q ≤ y` and all `m` with `n * 2 ^ k ≤ m ≤ Δ * n`,
outside a bad fraction at most `(12 * q + 1) / y = O(n ^ (- 1 / (3 * b)))`, every
`F ∈ goodSuperlinearKCNFs n k m R b d` is unsatisfiable and forces **super-polynomial size
`≥ 2 ^ (y / (8 * q))` (`2 ^ Ω(n ^ (1 / (3 * b)))`)** for `TreeRes`, `DPLL`, and `BKPSDLL`! -/
theorem bkps_superlinear_dll_poly_lb {n k m Δ p q : Nat}
    (hk : 3 ≤ k) (hq : 1 ≤ q) (hΔ1 : 1 ≤ Δ)
    (hpq : 2 * p < q * (k - 2)) (hΔ_poly : Δ ^ q ≤ n ^ p)
    (hm_lo : n * 2 ^ k ≤ m) (hm_hi : m ≤ Δ * n)
    (hy_lo : bkpsDLLRootThreshold k q ≤ natRootFloor (3 * bkpsWidthParamB k p q) n) :
    let b := bkpsWidthParamB k p q
    let d := bkpsWidthParamD q
    let g := bkpsWidthGap k p q
    let y := natRootFloor (3 * b) n
    let R := y ^ (3 * g - 2)
    (Finset.univ \ goodSuperlinearKCNFs n k m R b d).card * y ≤
      (3 * d + 1) * Fintype.card (KCNF n k m) ∧
    ∀ F ∈ goodSuperlinearKCNFs n k m R b d,
      F.toCNF.Unsatisfiable ∧
      (∀ t : TreeResProof F.toCNF, 2 ^ (y / (8 * q)) ≤ t.tree.leaves ∧ 2 ^ (y / (8 * q)) ≤ t.tree.size) ∧
      (∀ dp : DPLLRefutation F.toCNF, 2 ^ (y / (8 * q)) ≤ dp.tree.leaves ∧ 2 ^ (y / (8 * q)) ≤ dp.tree.size) ∧
      (∀ dl : BKPSDLLRefutation F.toCNF, 2 ^ (y / (8 * q)) ≤ dl.tree.size) := by
  intro b d g y R
  obtain ⟨hb1, hd1, hg1, h2b, hdiff, _⟩ := bkpsWidthParams_spec hk hq hpq
  have hy_C : expConcBase k ^ d ≤ y := le_trans (le_max_left _ _) hy_lo
  have hy_8qk : 8 * q * (k + 1) ≤ y :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy_lo
  have hy_k : k ≤ y := by
    have : 1 ≤ 8 * q := by omega
    have h1 : k ≤ k + 1 := Nat.le_succ k
    have h2 : k + 1 ≤ (8 * q) * (k + 1) := Nat.le_mul_of_pos_left (k + 1) this
    omega
  have hy2 : 2 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy_lo
  have hy_valid : max (expConcBase k ^ d) (max k 2) ≤ y :=
    max_le hy_C (max_le hy_k hy2)
  obtain ⟨hy2', hy_sat, hR2, hkR, hr_cond⟩ :=
    bkps_poly_width_radius_valid hk hq hpq hΔ_poly hy_valid
  have hn1 : 1 ≤ n := by
    have hR1 : 0 < R := Nat.lt_of_lt_of_le (by decide : 0 < 2) hR2
    exact le_trans (Nat.mul_pos (by omega : 0 < k) hR1) hkR
  obtain ⟨hcomp, hgood⟩ := bkps_superlinear_dll_parametric_lb hk hn1 hΔ1 hm_lo hm_hi
    hb1 hd1 h2b hy2' hy_sat hkR hR2 hr_cond
  have hy_le_R : y ≤ R := by
    dsimp only [R]
    exact Nat.le_self_pow (by omega) y
  have hw_sub : y / (8 * q) ≤ bkpsWidthFloor k R b d - k := by
    have hw_ge : R / (4 * q) ≤ bkpsWidthFloor k R b d := by
      dsimp only [bkpsWidthFloor]
      rw [hdiff]
      have h1 : R ≤ 2 * (R / 2 + 1) := by omega
      have h2 : R ≤ 2 * g * (R / 2 + 1) := by
        calc R ≤ 2 * (R / 2 + 1) := h1
          _ = 2 * 1 * (R / 2 + 1) := by ring
          _ ≤ 2 * g * (R / 2 + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hg1)
      dsimp only [d, bkpsWidthParamD]
      exact Nat.div_le_div_right h2
    have h2 : 2 * (y / (8 * q)) ≤ y / (4 * q) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc 2 * (y / (8 * q)) * (4 * q) = (8 * q) * (y / (8 * q)) := by ring
        _ ≤ y := Nat.mul_div_le y (8 * q)
    have hky : k + 1 ≤ y / (8 * q) := (Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [Nat.mul_comm]; exact hy_8qk)
    have hyR : y / (4 * q) ≤ R / (4 * q) := Nat.div_le_div_right hy_le_R
    omega
  refine ⟨hcomp, fun F hF => ?_⟩
  obtain ⟨hunsat, htr, hdp, hdl⟩ := hgood F hF
  have hpow : 2 ^ (y / (8 * q)) ≤ 2 ^ (bkpsWidthFloor k R b d - k) :=
    Nat.pow_le_pow_right (by omega) hw_sub
  exact ⟨hunsat,
    fun t => ⟨le_trans hpow (htr t).1, le_trans hpow (htr t).2⟩,
    fun dp => ⟨le_trans hpow (hdp dp).1, le_trans hpow (hdp dp).2⟩,
    fun dl => le_trans hpow (hdl dl).2⟩

/-- **Sharp `TreeRes` / `DPLL` vs. BSW `DAGRes` Density-Window Contrast
(`bkps_3cnf_dll_3halves_lb_and_window_contrast`):**
for `k = 3` and ANY rational exponent `2 * p < q` (`Δ ^ q ≤ n ^ p`, i.e., `m ≤ n ^ (3 / 2 - ε)`):
1. `TreeRes`, `DPLL`, and `BKPSDLL` unconditionally require super-polynomial `2 ^ (y / (8 * q))`
   size with probability `≥ 1 - (12 * q + 1) / y`;
2. Specifically in the strict separation window `q ≤ 4 * p` and `2 * p < q` (i.e.,
   `n ^ (5 / 4) ≤ m ≤ n ^ (3 / 2 - ε)`, e.g. `p = 1, q = 3`, `m = n ^ (4 / 3)`), whenever
   `n ≤ Δ ^ 4` (`Δ ≥ n ^ (1 / 4)`), BSW's `DAGRes` size–width lower-bound radius satisfies
   `r ^ 2 ≤ n` (so BSW's `w ^ 2 / n` `DAGRes` lower bound collapses to `O(1)`), whereas
   `TreeRes` / `DPLL` / `BKPSDLL` remain strictly super-polynomial `2 ^ Ω(n ^ (1 / (3 * (2 * p + q))))`! -/
theorem bkps_3cnf_dll_3halves_lb_and_window_contrast {n Δ p q : Nat}
    (hq : 1 ≤ q) (hΔ8 : 8 ≤ Δ)
    (hpq : 2 * p < q) (hΔ_poly : Δ ^ q ≤ n ^ p)
    (hy_lo : bkpsDLLRootThreshold 3 q ≤ natRootFloor (3 * bkpsWidthParamB 3 p q) n) :
    let b := bkpsWidthParamB 3 p q
    let d := bkpsWidthParamD q
    let g := bkpsWidthGap 3 p q
    let y := natRootFloor (3 * b) n
    let R := y ^ (3 * g - 2)
    (Finset.univ \ goodSuperlinearKCNFs n 3 (Δ * n) R b d).card * y ≤
      (3 * d + 1) * Fintype.card (KCNF n 3 (Δ * n)) ∧
    (∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
      F.toCNF.Unsatisfiable ∧
      (∀ t : TreeResProof F.toCNF, 2 ^ (y / (8 * q)) ≤ t.tree.leaves ∧ 2 ^ (y / (8 * q)) ≤ t.tree.size) ∧
      (∀ dp : DPLLRefutation F.toCNF, 2 ^ (y / (8 * q)) ≤ dp.tree.leaves ∧ 2 ^ (y / (8 * q)) ≤ dp.tree.size) ∧
      (∀ dl : BKPSDLLRefutation F.toCNF, 2 ^ (y / (8 * q)) ≤ dl.tree.size)) ∧
    (∀ r : Nat, 1 ≤ r → Δ ^ 2 * r ≤ n → n ≤ Δ ^ 4 → r ^ 2 ≤ n) := by
  have hm_lo : n * 2 ^ 3 ≤ Δ * n := by
    calc n * 2 ^ 3 = 8 * n := by ring
      _ ≤ Δ * n := Nat.mul_le_mul_right n hΔ8
  obtain ⟨hcomp, hgood⟩ := bkps_superlinear_dll_poly_lb (n := n) (k := 3) (m := Δ * n) (Δ := Δ)
    (p := p) (q := q) (by omega) hq (by omega) (by simpa using hpq) hΔ_poly hm_lo (le_refl _) hy_lo
  refine ⟨hcomp, hgood, fun r hr h1 h2 => ?_⟩
  have hth := (bsw_density_exponent_thresholds (n := n) (k := 3) (Δ := Δ) (r := r) (by omega)
    (by omega) hr).2
  simpa using hth (by simpa using h1) (by simpa using h2)

/-! ## Section 3: BKPS Theorem 3 — Constructive `2 ^ O(n / Δ ^ (1 / (k - 2)))` `DPLL` Upper Bound -/

/-- Indicator that a `k`-clause `c : KClause n k` (`3 ≤ k`) has its first `k - 2` literals all
falling in the prefix variable block `{0, ..., B - 1}` and falsified by `σ : Fin B → Bool`. -/
def isPrefixBProjectedClause {n k : Nat} (hk : 3 ≤ k) (B : Nat)
    (σ : Fin B → Bool) (c : KClause n k) : Bool :=
  (List.finRange (k - 2)).all fun i =>
    let l := c ⟨i.val, by omega⟩
    if h : l.var.val < B then decide (l.sign = !(σ ⟨l.var.val, h⟩)) else false

/-- The `σ`-projected `2`-CNF extracted from `F : KCNF n k m` by keeping every clause whose first
`k - 2` slots are falsified by `σ : Fin B → Bool` and projecting onto its last `2` literals. -/
def prefixBProj2CNF {n k m : Nat} (hk : 3 ≤ k) (B : Nat)
    (F : KCNF n k m) (σ : Fin B → Bool) : List (TwoClause n) :=
  ((List.finRange m).filter (fun j => isPrefixBProjectedClause hk B σ (F j))).map fun j =>
    (F j ⟨k - 2, by omega⟩, F j ⟨k - 1, by omega⟩)

/-- Bad event for `B`-variable prefix `2`-clause projection: some `σ : Fin B → Bool` leaves
`prefixBProj2CNF hk B F σ` satisfiable. -/
noncomputable def badPrefixBKCNFs (n k m : Nat) (hk : 3 ≤ k) (B : Nat) : Finset (KCNF n k m) := by
  classical
  exact (Finset.univ : Finset (KCNF n k m)).filter fun F =>
    ∃ σ : Fin B → Bool, ∃ α : Assignment n,
      (twoCNFToCNF (prefixBProj2CNF hk B F σ)).eval α = true

private theorem card_kClause_prefixB_falsifying {n k B : Nat} (hk : 3 ≤ k) (hBn : B ≤ n)
    (σ : Fin B → Bool) (α : Assignment n) :
    ((Finset.univ : Finset (KClause n k)).filter fun c =>
      isPrefixBProjectedClause hk B σ c = true ∧
      (c ⟨k - 2, by omega⟩).eval α = false ∧
      (c ⟨k - 1, by omega⟩).eval α = false).card = B ^ (k - 2) * n ^ 2 := by
  classical
  let f : (Fin (k - 2) → Fin B) × Fin n × Fin n → KClause n k := fun ⟨g, u, v⟩ idx =>
    if h : idx.val < k - 2 then
      let w : Fin B := g ⟨idx.val, h⟩
      ⟨⟨w.val, by omega⟩, !(σ w)⟩
    else if idx.val = k - 2 then ⟨u, !(α u)⟩
    else ⟨v, !(α v)⟩
  let S : Finset (KClause n k) := (Finset.univ : Finset (KClause n k)).filter fun c =>
    isPrefixBProjectedClause hk B σ c = true ∧
    (c ⟨k - 2, by omega⟩).eval α = false ∧
    (c ⟨k - 1, by omega⟩).eval α = false
  have hbij : Finset.image f Finset.univ = S := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, S, Finset.mem_filter, Prod.exists]
    constructor
    · rintro ⟨g, u, v, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [isPrefixBProjectedClause, List.all_eq_true, List.mem_finRange, true_implies]
        intro i
        dsimp only [f]
        simp only [i.isLt, ↓reduceDIte, (g i).isLt, decide_eq_true_eq]
      · dsimp only [f, Lit.eval]
        have h1 : ¬ (k - 2 < k - 2) := lt_irrefl _
        simp only [h1, ↓reduceDIte, ↓reduceIte]
        cases α u <;> rfl
      · dsimp only [f, Lit.eval]
        have h1 : ¬ (k - 1 < k - 2) := by omega
        have h2 : ¬ (k - 1 = k - 2) := by omega
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        cases α v <;> rfl
    · rintro ⟨hproj, h1, h2⟩
      have hltB : ∀ i : Fin (k - 2), (c ⟨i.val, by omega⟩).var.val < B ∧
          (c ⟨i.val, by omega⟩).sign = !(σ ⟨(c ⟨i.val, by omega⟩).var.val, by
            simp only [isPrefixBProjectedClause, List.all_eq_true, List.mem_finRange,
              true_implies] at hproj
            have hi := hproj i
            split_ifs at hi with hlt
            exact hlt⟩) := by
        intro i
        simp only [isPrefixBProjectedClause, List.all_eq_true, List.mem_finRange,
          true_implies] at hproj
        have hi := hproj i
        split_ifs at hi with hlt
        exact ⟨hlt, decide_eq_true_eq.mp hi⟩
      let g : Fin (k - 2) → Fin B := fun i => ⟨(c ⟨i.val, by omega⟩).var.val, (hltB i).1⟩
      refine ⟨g, (c ⟨k - 2, by omega⟩).var, (c ⟨k - 1, by omega⟩).var, ?_⟩
      funext idx
      dsimp only [f]
      split_ifs with hlt heq
      · have hfin : (⟨idx.val, by omega⟩ : Fin k) = idx := Fin.ext rfl
        have hsign := (hltB ⟨idx.val, hlt⟩).2
        cases hc : c idx with
        | mk w s =>
            dsimp only [g]
            simp only [hfin, hc] at hsign ⊢
            exact congrArg (Lit.mk w) hsign.symm
      · have hidx : idx = ⟨k - 2, by omega⟩ := Fin.ext heq
        rw [hidx]
        cases hc : c ⟨k - 2, by omega⟩ with
        | mk u s =>
            rw [hc] at h1
            dsimp only [Lit.eval] at h1
            have hs : s = !(α u) := by cases ha : α u <;> cases s <;> simp [ha] at h1 ⊢
            simp [hs]
      · have hidx : idx = ⟨k - 1, by omega⟩ := Fin.ext (show idx.val = k - 1 by omega)
        rw [hidx]
        cases hc : c ⟨k - 1, by omega⟩ with
        | mk v s =>
            rw [hc] at h2
            dsimp only [Lit.eval] at h2
            have hs : s = !(α v) := by cases ha : α v <;> cases s <;> simp [ha] at h2 ⊢
            simp [hs]
  have hinj : Function.Injective f := by
    intro ⟨g₁, u₁, v₁⟩ ⟨g₂, u₂, v₂⟩ heq
    have hg : g₁ = g₂ := by
      funext i
      have hi := congrFun heq ⟨i.val, by omega⟩
      dsimp only [f] at hi
      simp only [i.isLt, ↓reduceDIte, Lit.mk.injEq] at hi
      exact Fin.ext (congrArg (Fin.val : Fin n → Nat) hi.1)
    have hu := congrFun heq ⟨k - 2, by omega⟩
    have hv := congrFun heq ⟨k - 1, by omega⟩
    dsimp only [f] at hu hv
    have hlt1 : ¬ (k - 2 < k - 2) := lt_irrefl _
    have hlt2 : ¬ (k - 1 < k - 2) := by omega
    have hne2 : ¬ (k - 1 = k - 2) := by omega
    simp only [hlt1, ↓reduceDIte, ↓reduceIte, Lit.mk.injEq] at hu
    simp only [hlt2, hne2, ↓reduceDIte, ↓reduceIte, Lit.mk.injEq] at hv
    exact Prod.ext hg (Prod.ext hu.1 hv.1)
  change S.card = B ^ (k - 2) * n ^ 2
  rw [← hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Nat.pow_two]

private theorem card_kCNF_prefixB_sat {n k m B : Nat} (hk : 3 ≤ k) (hBn : B ≤ n)
    (σ : Fin B → Bool) (α : Assignment n) :
    ((Finset.univ : Finset (KCNF n k m)).filter fun F =>
      (twoCNFToCNF (prefixBProj2CNF hk B F σ)).eval α = true).card =
      ((2 * n) ^ k - B ^ (k - 2) * n ^ 2) ^ m := by
  classical
  let badClause : KClause n k → Prop := fun c =>
    isPrefixBProjectedClause hk B σ c = true ∧
    (c ⟨k - 2, by omega⟩).eval α = false ∧
    (c ⟨k - 1, by omega⟩).eval α = false
  let Bset : Finset (KClause n k) := Finset.univ.filter badClause
  let G : Finset (KClause n k) := Finset.univ.filter (fun c => ¬ badClause c)
  have hG_card : G.card = (2 * n) ^ k - B ^ (k - 2) * n ^ 2 := by
    have hdisj : Disjoint Bset G := by
      rw [Finset.disjoint_left]
      intro c hcB hcG
      exact (Finset.mem_filter.mp hcG).2 (Finset.mem_filter.mp hcB).2
    have hunion : Bset ∪ G = Finset.univ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, Bset, G, Finset.mem_filter, true_and]
      exact em (badClause c)
    have hcompl : Bset.card + G.card = Fintype.card (KClause n k) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hB_card : Bset.card = B ^ (k - 2) * n ^ 2 :=
      card_kClause_prefixB_falsifying hk hBn σ α
    rw [hB_card, card_kClause n k] at hcompl
    omega
  have hset_eq : (Finset.univ.filter fun F : KCNF n k m =>
      (twoCNFToCNF (prefixBProj2CNF hk B F σ)).eval α = true) =
      Fintype.piFinset (fun _ : Fin m => G) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, G, badClause]
    rw [CNF.eval_eq_true_iff]
    constructor
    · intro h j hbad
      have hc_in : [F j ⟨k - 2, by omega⟩, F j ⟨k - 1, by omega⟩] ∈
          twoCNFToCNF (prefixBProj2CNF hk B F σ) := by
        dsimp only [twoCNFToCNF, prefixBProj2CNF]
        refine List.mem_map.mpr ⟨(F j ⟨k - 2, by omega⟩, F j ⟨k - 1, by omega⟩), ?_, rfl⟩
        exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, hbad.1⟩, rfl⟩
      have hev := h _ hc_in
      simp only [Clause.eval, List.any_cons, List.any_nil, hbad.2.1, hbad.2.2, Bool.or_false] at hev
      cases hev
    · intro hall c hc
      dsimp only [twoCNFToCNF, prefixBProj2CNF] at hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hproj := (List.mem_filter.mp hj).2
      have hnj := hall j
      dsimp only [twoClauseToClause, Clause.eval]
      cases h1 : (F j ⟨k - 2, by omega⟩).eval α <;> cases h2 : (F j ⟨k - 1, by omega⟩).eval α
      · exact False.elim (hnj ⟨hproj, h1, h2⟩)
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  rw [hset_eq, Fintype.card_piFinset_const, hG_card]

private theorem eight_lt_exp_four : (8 : ℝ) < Real.exp 4 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
    linarith
  have h4 : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ h1 (by norm_num) (by decide)
  have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hexp4] at h4
  norm_num at h4
  linarith

/-- **BKPS Theorem 3 Bad-Event Exponential Concentration (`badPrefixBKCNFs_card_le`):**
for `3 ≤ k`, `1 ≤ B ≤ n`, `1 ≤ L`, and `4 * 2 ^ k * n ^ (k - 1) * L ≤ m * B ^ (k - 2)`:
`2 ^ (L * n) * (badPrefixBKCNFs n k m hk B).card ≤ Fintype.card (KCNF n k m)`. -/
theorem badPrefixBKCNFs_card_le {n k m B L : Nat} (hk : 3 ≤ k) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    (hL : 1 ≤ L) (hm : 4 * 2 ^ k * n ^ (k - 1) * L ≤ m * B ^ (k - 2)) :
    2 ^ (L * n) * (badPrefixBKCNFs n k m hk B).card ≤ Fintype.card (KCNF n k m) := by
  classical
  have hn1 : 1 ≤ n := le_trans hB1 hBn
  have hcov : badPrefixBKCNFs n k m hk B ⊆
      (Finset.univ : Finset (Fin B → Bool)).biUnion fun σ =>
        (Finset.univ : Finset (Assignment n)).biUnion fun α =>
          (Finset.univ : Finset (KCNF n k m)).filter fun F =>
            (twoCNFToCNF (prefixBProj2CNF hk B F σ)).eval α = true := by
    intro F hF
    simp only [badPrefixBKCNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    obtain ⟨σ, α, hsat⟩ := hF
    exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsat⟩⟩⟩
  have hcard_le : (badPrefixBKCNFs n k m hk B).card ≤
      2 ^ B * 2 ^ n * ((2 * n) ^ k - B ^ (k - 2) * n ^ 2) ^ m := by
    calc (badPrefixBKCNFs n k m hk B).card
        ≤ ∑ σ : Fin B → Bool,
            ∑ α : Assignment n,
              ((Finset.univ : Finset (KCNF n k m)).filter fun F =>
                (twoCNFToCNF (prefixBProj2CNF hk B F σ)).eval α = true).card := by
          refine le_trans (Finset.card_le_card hcov) (le_trans Finset.card_biUnion_le ?_)
          exact Finset.sum_le_sum fun σ _ => Finset.card_biUnion_le
      _ = ∑ _σ : Fin B → Bool, ∑ _α : Assignment n, ((2 * n) ^ k - B ^ (k - 2) * n ^ 2) ^ m := by
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ =>
            card_kCNF_prefixB_sat hk hBn σ α
      _ = 2 ^ B * 2 ^ n * ((2 * n) ^ k - B ^ (k - 2) * n ^ 2) ^ m := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
          ring
  set M : Nat := (2 * n) ^ k
  set K : Nat := B ^ (k - 2) * n ^ 2
  have hK_le_M : K ≤ M := by
    dsimp only [K, M]
    rw [Nat.mul_pow]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hBk : B ^ (k - 2) * n ^ 2 ≤ n ^ k := by
      have hsplit : k = (k - 2) + 2 := by omega
      calc B ^ (k - 2) * n ^ 2 ≤ n ^ (k - 2) * n ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBn (k - 2))
        _ = n ^ ((k - 2) + 2) := (Nat.pow_add n (k - 2) 2).symm
        _ = n ^ k := by rw [← hsplit]
    calc B ^ (k - 2) * n ^ 2 = 1 * (B ^ (k - 2) * n ^ 2) := (Nat.one_mul _).symm
      _ ≤ 2 ^ k * n ^ k := Nat.mul_le_mul h1 hBk
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := Nat.pow_pos (by omega : 0 < 2 * n)
    exact_mod_cast this
  have hmain_nat : 2 ^ (L * n) * (2 ^ B * 2 ^ n * (M - K) ^ m) ≤ M ^ m := by
    have hR : ((2 ^ (L * n) * (2 ^ B * 2 ^ n * (M - K) ^ m) : Nat) : ℝ) ≤
        ((M ^ m : Nat) : ℝ) := by
      have hbase : ((M - K : Nat) : ℝ) / (M : ℝ) ≤ Real.exp (- ((K : ℝ) / (M : ℝ))) := by
        have h1 : ((M - K : Nat) : ℝ) / (M : ℝ) = 1 - (K : ℝ) / (M : ℝ) := by
          rw [Nat.cast_sub hK_le_M]
          field_simp [hM_pos.ne']
        rw [h1]
        have he := Real.add_one_le_exp (- ((K : ℝ) / (M : ℝ)))
        linarith
      have hnn : (0 : ℝ) ≤ ((M - K : Nat) : ℝ) / (M : ℝ) := by positivity
      have hpow_le : (((M - K : Nat) : ℝ) / (M : ℝ)) ^ m ≤
          Real.exp (- ((m : ℝ) * (K : ℝ) / (M : ℝ))) := by
        calc (((M - K : Nat) : ℝ) / (M : ℝ)) ^ m
            ≤ (Real.exp (- ((K : ℝ) / (M : ℝ)))) ^ m := pow_le_pow_left₀ hnn hbase m
          _ = Real.exp ((m : ℝ) * (- ((K : ℝ) / (M : ℝ)))) := (Real.exp_nat_mul _ m).symm
          _ = Real.exp (- ((m : ℝ) * (K : ℝ) / (M : ℝ))) := by congr 1; ring
      have h4Ln : (4 * (L * n) : ℝ) ≤ (m : ℝ) * (K : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hM_pos]
        have hnat : 4 * (L * n) * M ≤ m * K := by
          have hM_eq : M = 2 ^ k * n ^ (k - 1) * n := by
            dsimp only [M]
            rw [Nat.mul_pow]
            have hnk : n ^ k = n ^ (k - 1) * n := by
              have hk1 : k = (k - 1) + 1 := by omega
              nth_rw 1 [hk1]
              rw [Nat.pow_succ]
            rw [hnk]; ring
          calc 4 * (L * n) * M = (4 * 2 ^ k * n ^ (k - 1) * L) * n ^ 2 := by rw [hM_eq]; ring
            _ ≤ (m * B ^ (k - 2)) * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hm
            _ = m * K := by dsimp only [K]; ring
        have hnatR : ((4 * (L * n) * M : Nat) : ℝ) ≤ ((m * K : Nat) : ℝ) := by exact_mod_cast hnat
        push_cast at hnatR ⊢
        linarith
      have hexp_le : Real.exp (- ((m : ℝ) * (K : ℝ) / (M : ℝ))) ≤
          Real.exp (- (4 * (L * n) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      have h2_le_exp : ((2 ^ (L * n) * (2 ^ B * 2 ^ n) : Nat) : ℝ) ≤
          Real.exp (4 * (L * n) : ℝ) := by
        have hexp_sum : L * n + B + n ≤ 3 * (L * n) := by
          have : n ≤ L * n := Nat.le_mul_of_pos_left n hL
          omega
        have hnat : 2 ^ (L * n) * (2 ^ B * 2 ^ n) ≤ 8 ^ (L * n) := by
          calc 2 ^ (L * n) * (2 ^ B * 2 ^ n)
              = 2 ^ (L * n + B + n) := by rw [Nat.pow_add, Nat.pow_add]; ring
            _ ≤ 2 ^ (3 * (L * n)) := Nat.pow_le_pow_right (by omega) hexp_sum
            _ = (2 ^ 3) ^ (L * n) := Nat.pow_mul 2 3 (L * n)
            _ = 8 ^ (L * n) := by norm_num
        have h8 : ((2 ^ (L * n) * (2 ^ B * 2 ^ n) : Nat) : ℝ) ≤ (8 : ℝ) ^ (L * n) := by
          exact_mod_cast hnat
        calc ((2 ^ (L * n) * (2 ^ B * 2 ^ n) : Nat) : ℝ)
            ≤ (8 : ℝ) ^ (L * n) := h8
          _ ≤ (Real.exp 4) ^ (L * n) :=
              pow_le_pow_left₀ (by norm_num) eight_lt_exp_four.le (L * n)
          _ = Real.exp (((L * n : Nat) : ℝ) * 4) := (Real.exp_nat_mul 4 (L * n)).symm
          _ = Real.exp (4 * (L * n) : ℝ) := by push_cast; congr 1; ring
      have hdiv_le : ((2 ^ (L * n) * (2 ^ B * 2 ^ n) : Nat) : ℝ) *
          (((M - K : Nat) : ℝ) / (M : ℝ)) ^ m ≤ 1 := by
        calc ((2 ^ (L * n) * (2 ^ B * 2 ^ n) : Nat) : ℝ) *
              (((M - K : Nat) : ℝ) / (M : ℝ)) ^ m
            ≤ Real.exp (4 * (L * n) : ℝ) * Real.exp (- (4 * (L * n) : ℝ)) :=
              mul_le_mul h2_le_exp (le_trans hpow_le hexp_le) (by positivity) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ m := pow_pos hM_pos m
      rw [div_pow] at hdiv_le
      have hmul := (mul_le_mul_iff_left₀ hMpow_pos).mpr hdiv_le
      have hsimp : ((2 ^ (L * n) * (2 ^ B * 2 ^ n) : Nat) : ℝ) *
          (((M - K : Nat) : ℝ) ^ m / (M : ℝ) ^ m) * (M : ℝ) ^ m =
          ((2 ^ (L * n) * (2 ^ B * 2 ^ n) : Nat) : ℝ) * ((M - K : Nat) : ℝ) ^ m := by
        field_simp [hMpow_pos.ne']
      rw [hsimp, one_mul] at hmul
      push_cast at hmul ⊢
      linarith
    exact_mod_cast hR
  rw [card_kCNF]
  exact le_trans (Nat.mul_le_mul_left _ hcard_le) hmain_nat

/-- **Master BKPS Theorem 3 Sub-Exponential `DPLL` / `BKPSDLL` / `TreeRes` Upper Bound
(`bkps_dense_dpll_subexp_ub`):**
for EVERY `3 ≤ k`, branching budget `1 ≤ B ≤ n`, `1 ≤ L`, and clause count `m` satisfying
`4 * 2 ^ k * n ^ (k - 1) * L ≤ m * B ^ (k - 2)`:
1. The bad fraction is at most `2 ^ (- (L * n))`;
2. Every `F ∉ badPrefixBKCNFs n k m hk B` is unsatisfiable and admits constructive:
   - `DPLLRefutation F.toCNF` of size `≤ 2 ^ B * (8 * n + 4)` and leaves `≤ 2 ^ B * (4 * n + 2)`,
   - `BKPSDLLRefutation F.toCNF` of size `≤ 2 ^ B * (8 * n + 4)`,
   - `TreeResProof F.toCNF` with `≤ 2 ^ B * (4 * n + 2)` leaves and size `≤ 2 ^ (B + 1) * (4 * n + 2)`. -/
theorem bkps_dense_dpll_subexp_ub {n k m B L : Nat} (hk : 3 ≤ k) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    (hL : 1 ≤ L) (hm : 4 * 2 ^ k * n ^ (k - 1) * L ≤ m * B ^ (k - 2)) :
    2 ^ (L * n) * (badPrefixBKCNFs n k m hk B).card ≤ Fintype.card (KCNF n k m) ∧
    ∀ F : KCNF n k m, F ∉ badPrefixBKCNFs n k m hk B →
      F.toCNF.Unsatisfiable ∧
      (∃ dp : DPLLRefutation F.toCNF,
        dp.tree.size ≤ 2 ^ B * (8 * n + 4) ∧ dp.tree.leaves ≤ 2 ^ B * (4 * n + 2)) ∧
      (∃ dl : BKPSDLLRefutation F.toCNF,
        dl.tree.size ≤ 2 ^ B * (8 * n + 4) ∧ dl.tree.leaves ≤ 2 ^ B * (4 * n + 2)) ∧
      (∃ t : TreeResProof F.toCNF,
        t.tree.leaves ≤ 2 ^ B * (4 * n + 2) ∧ t.tree.size ≤ 2 ^ (B + 1) * (4 * n + 2)) := by
  classical
  refine ⟨badPrefixBKCNFs_card_le hk hB1 hBn hL hm, fun F hgood => ?_⟩
  have hall_unsat : ∀ σ : Fin B → Bool, (twoCNFToCNF (prefixBProj2CNF hk B F σ)).Unsatisfiable := by
    intro σ α
    by_contra htf
    apply hgood
    simp only [badPrefixBKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨σ, α, Bool.eq_true_of_not_eq_false htf⟩
  have hsub : ∀ σ : Fin B → Bool,
      ∃ t : DPLLTree n,
        t.isValid F.toCNF (prefixAssign n B σ) = true ∧
        t.size ≤ 8 * n + 3 ∧ t.leaves ≤ 4 * n + 2 := by
    intro σ
    obtain ⟨d2, hs2, hl2⟩ := twoCNF_unsat_dpll_linear_ub (prefixBProj2CNF hk B F σ) (hall_unsat σ)
    let liftC : Clause n → Clause n := fun c =>
      if h : ∃ j : Fin m, isPrefixBProjectedClause hk B σ (F j) = true ∧
          [F j ⟨k - 2, by omega⟩, F j ⟨k - 1, by omega⟩] = c then
        (F (Classical.choose h)).toClause
      else c
    have hlift_spec : ∀ c ∈ twoCNFToCNF (prefixBProj2CNF hk B F σ),
        liftC c ∈ F.toCNF ∧
        ∀ l ∈ liftC c, l ∈ c ∨ prefixAssign n B σ l.var = some (!l.sign) := by
      intro c hc
      dsimp only [twoCNFToCNF, prefixBProj2CNF] at hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hproj := (List.mem_filter.mp hj).2
      have hex : ∃ j' : Fin m, isPrefixBProjectedClause hk B σ (F j') = true ∧
          [F j' ⟨k - 2, by omega⟩, F j' ⟨k - 1, by omega⟩] =
            twoClauseToClause (F j ⟨k - 2, by omega⟩, F j ⟨k - 1, by omega⟩) :=
        ⟨j, hproj, rfl⟩
      dsimp only [liftC]
      split_ifs with hex'
      · generalize hjdef : Classical.choose hex' = j₀
        have hchoose : isPrefixBProjectedClause hk B σ (F j₀) = true ∧
            [F j₀ ⟨k - 2, by omega⟩, F j₀ ⟨k - 1, by omega⟩] =
              twoClauseToClause (F j ⟨k - 2, by omega⟩, F j ⟨k - 1, by omega⟩) :=
          hjdef ▸ Classical.choose_spec hex'
        refine ⟨List.mem_map.mpr ⟨j₀, List.mem_finRange j₀, rfl⟩, fun l hl => ?_⟩
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hl
        have hidx_lt : idx.val < k := idx.isLt
        by_cases hlt : idx.val < k - 2
        · right
          have hproj₀ := hchoose.1
          simp only [isPrefixBProjectedClause, List.all_eq_true, List.mem_finRange,
            true_implies] at hproj₀
          have hi := hproj₀ ⟨idx.val, hlt⟩
          have hfin : (⟨idx.val, by omega⟩ : Fin k) = idx := Fin.ext rfl
          dsimp only at hi
          rw [hfin] at hi
          split_ifs at hi with hvB
          · have hsign : (F j₀ idx).sign = !(σ ⟨(F j₀ idx).var.val, hvB⟩) :=
              decide_eq_true_eq.mp hi
            dsimp only [prefixAssign]
            simp only [hvB, ↓reduceDIte, hsign, Bool.not_not]
        · left
          rw [← hchoose.2]
          by_cases h1 : idx.val = k - 2
          · have hfin : idx = ⟨k - 2, by omega⟩ := Fin.ext h1
            rw [hfin]
            exact List.mem_cons_self
          · have hfin : idx = ⟨k - 1, by omega⟩ := Fin.ext (show idx.val = k - 1 by omega)
            rw [hfin]
            exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact False.elim (hex' hex)
    obtain ⟨hv, hs, hl⟩ := liftDPLLTree_valid (prefixAssign n B σ) liftC hlift_spec d2
    exact ⟨liftDPLLTree (prefixAssign n B σ) liftC d2.tree, hv, le_trans hs hs2, le_trans hl hl2⟩
  let leafTree : (Fin B → Bool) → DPLLTree n := fun σ => Classical.choose (hsub σ)
  obtain ⟨dp, hdp_sz, hdp_lv⟩ := buildPrefixDPLLTree_refutation F.toCNF B hBn leafTree
    (8 * n + 3) (4 * n + 2)
    (fun σ => (Classical.choose_spec (hsub σ)).1)
    (fun σ => (Classical.choose_spec (hsub σ)).2.1)
    (fun σ => (Classical.choose_spec (hsub σ)).2.2)
  have hunsat : F.toCNF.Unsatisfiable := dpll_sound dp.valid
  have hdl_spec := dpllTreeToBKPSDLL_spec dp.tree (emptyAssign n) dp.valid
  let dl : BKPSDLLRefutation F.toCNF := dpllRefutationToBKPSDLL dp
  have hdl_sz : dl.tree.size ≤ 2 ^ B * (8 * n + 4) := by
    change (dpllTreeToBKPSDLL dp.tree).size ≤ _
    rw [hdl_spec.2.1]; exact hdp_sz
  have hdl_lv : dl.tree.leaves ≤ 2 ^ B * (4 * n + 2) := by
    change (dpllTreeToBKPSDLL dp.tree).leaves ≤ _
    rw [hdl_spec.2.2]; exact hdp_lv
  let tr : TreeResProof F.toCNF := dp.toTreeRes
  have htr_lv : tr.tree.leaves ≤ 2 ^ B * (4 * n + 2) :=
    le_trans (dpllToTreeRes_leaves_le dp.tree (emptyAssign n)) hdp_lv
  have htr_sz_2lv : ∀ t0 : TreeResTree n, t0.size + 1 ≤ 2 * t0.leaves := by
    intro t0
    induction t0 with
    | leaf _ => simp [TreeResTree.size, TreeResTree.leaves]
    | resolve _ _ l r ihL ihR => simp only [TreeResTree.size, TreeResTree.leaves]; omega
  have htr_sz : tr.tree.size ≤ 2 ^ (B + 1) * (4 * n + 2) := by
    have hle := htr_sz_2lv tr.tree
    calc tr.tree.size ≤ 2 * tr.tree.leaves := by omega
      _ ≤ 2 * (2 ^ B * (4 * n + 2)) := Nat.mul_le_mul_left 2 htr_lv
      _ = 2 ^ (B + 1) * (4 * n + 2) := by rw [Nat.pow_succ]; ring
  exact ⟨hunsat, ⟨dp, hdp_sz, hdp_lv⟩, ⟨dl, hdl_sz, hdl_lv⟩, ⟨tr, htr_lv, htr_sz⟩⟩

/-- Explicit BKPS Theorem 3 branching budget `32 * n / natRootFloor (k - 2) Δ + 1`, scaling as
`Θ(n / Δ ^ (1 / (k - 2)))` (and `32 * n / Δ + 1` at `k = 3`). -/
def bkpsTheorem3Budget (n k Δ : Nat) : Nat :=
  32 * n / natRootFloor (k - 2) Δ + 1

/-- **BKPS Theorem 3 for General `k ≥ 3` (`bkps_dense_kcnf_dpll_ub_of_density`):**
for EVERY `k ≥ 3`, density `Δ` satisfying `33 ^ (k - 2) ≤ Δ`, and `n ≥ 33`, setting
`B := bkpsTheorem3Budget n k Δ = 32 * n / ⌊Δ ^ (1 / (k - 2))⌋ + 1 ≤ n`:
outside a bad fraction `≤ 2 ^ (- n)`, EVERY random `k`-CNF `F : KCNF n k (Δ * n)` is
unsatisfiable and admits constructive `DPLL`, `BKPSDLL`, and `TreeRes` refutations of size
`≤ 2 ^ B * (8 * n + 4) = 2 ^ O(n / Δ ^ (1 / (k - 2)))`! -/
theorem bkps_dense_kcnf_dpll_ub_of_density {n k Δ : Nat} (hk : 3 ≤ k) (hn : 33 ≤ n)
    (hΔ : 33 ^ (k - 2) ≤ Δ) :
    let B := bkpsTheorem3Budget n k Δ
    B ≤ n ∧
    2 ^ n * (badPrefixBKCNFs n k (Δ * n) hk B).card ≤ Fintype.card (KCNF n k (Δ * n)) ∧
    ∀ F : KCNF n k (Δ * n), F ∉ badPrefixBKCNFs n k (Δ * n) hk B →
      F.toCNF.Unsatisfiable ∧
      (∃ dp : DPLLRefutation F.toCNF, dp.tree.size ≤ 2 ^ B * (8 * n + 4)) ∧
      (∃ dl : BKPSDLLRefutation F.toCNF, dl.tree.size ≤ 2 ^ B * (8 * n + 4)) ∧
      (∃ t : TreeResProof F.toCNF, t.tree.size ≤ 2 ^ (B + 1) * (4 * n + 2)) := by
  intro B
  set u : Nat := natRootFloor (k - 2) Δ
  have hB_eq : B = 32 * n / u + 1 := rfl
  have hu33 : 33 ≤ u := le_natRootFloor_of_pow_le (by omega) hΔ
  have hu_pow : u ^ (k - 2) ≤ Δ := natRootFloor_pow_le (by omega)
  have hB1 : 1 ≤ B := by rw [hB_eq]; exact Nat.succ_pos _
  have hBn : B ≤ n := by
    have hdiv : 32 * n / u ≤ n - 1 := by
      have h1 : 32 * n / u ≤ 32 * n / 33 := Nat.div_le_div_left hu33 (by omega)
      omega
    rw [hB_eq]
    omega
  have h32n_le : 32 * n ≤ u * B := by
    have hdm := Nat.div_add_mod (32 * n) u
    have hmod := Nat.mod_lt (32 * n) (by omega : 0 < u)
    rw [hB_eq, Nat.mul_add, Nat.mul_one]
    omega
  have hm_cond : 4 * 2 ^ k * n ^ (k - 1) * 1 ≤ (Δ * n) * B ^ (k - 2) := by
    have h2_le_32 : 4 * 2 ^ k ≤ 32 ^ (k - 2) := by
      have hk_exp : k + 2 ≤ 5 * (k - 2) := by omega
      calc 4 * 2 ^ k = 2 ^ (k + 2) := by rw [Nat.pow_add]; ring
        _ ≤ 2 ^ (5 * (k - 2)) := Nat.pow_le_pow_right (by omega) hk_exp
        _ = (2 ^ 5) ^ (k - 2) := Nat.pow_mul 2 5 (k - 2)
        _ = 32 ^ (k - 2) := by norm_num
    have hpow : 4 * 2 ^ k * n ^ (k - 2) ≤ Δ * B ^ (k - 2) := by
      calc 4 * 2 ^ k * n ^ (k - 2) ≤ 32 ^ (k - 2) * n ^ (k - 2) := Nat.mul_le_mul_right _ h2_le_32
        _ = (32 * n) ^ (k - 2) := (Nat.mul_pow 32 n (k - 2)).symm
        _ ≤ (u * B) ^ (k - 2) := Nat.pow_le_pow_left h32n_le (k - 2)
        _ = u ^ (k - 2) * B ^ (k - 2) := Nat.mul_pow u B (k - 2)
        _ ≤ Δ * B ^ (k - 2) := Nat.mul_le_mul_right _ hu_pow
    have hnk : n ^ (k - 1) = n ^ (k - 2) * n := by
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      rw [hk1, Nat.pow_succ]
    calc 4 * 2 ^ k * n ^ (k - 1) * 1 = (4 * 2 ^ k * n ^ (k - 2)) * n := by rw [hnk]; ring
      _ ≤ (Δ * B ^ (k - 2)) * n := Nat.mul_le_mul_right n hpow
      _ = (Δ * n) * B ^ (k - 2) := by ring
  obtain ⟨hbad, hgood⟩ := bkps_dense_dpll_subexp_ub hk hB1 hBn (le_refl 1) hm_cond
  refine ⟨hBn, by simpa using hbad, fun F hF => ?_⟩
  obtain ⟨hunsat, ⟨dp, hdps, _⟩, ⟨dl, hdls, _⟩, ⟨tr, _, htrs⟩⟩ := hgood F hF
  exact ⟨hunsat, ⟨dp, hdps⟩, ⟨dl, hdls⟩, ⟨tr, htrs⟩⟩

/-- **BKPS Theorem 3 for Random `3`-SAT (`bkps_theorem3_3cnf_dpll_ub`):**
for EVERY `n ≥ 33` and EVERY density `Δ ≥ 33` (including growing super-linear `Δ`), setting
`B := 32 * n / Δ + 1 ≤ n`:
outside a bad fraction `≤ 2 ^ (- n)`, EVERY random `3`-CNF `F : KCNF n 3 (Δ * n)` is
unsatisfiable and admits constructive `DPLL`, `BKPSDLL`, and `TreeRes` refutations of size
`≤ (8 * n + 4) * 2 ^ (32 * n / Δ + 1) = 2 ^ O(n / Δ)`! -/
theorem bkps_theorem3_3cnf_dpll_ub {n Δ : Nat} (hn : 33 ≤ n) (hΔ : 33 ≤ Δ) :
    let B := 32 * n / Δ + 1
    B ≤ n ∧
    2 ^ n * (badPrefixBKCNFs n 3 (Δ * n) (by omega) B).card ≤ Fintype.card (KCNF n 3 (Δ * n)) ∧
    ∀ F : KCNF n 3 (Δ * n), F ∉ badPrefixBKCNFs n 3 (Δ * n) (by omega) B →
      F.toCNF.Unsatisfiable ∧
      (∃ dp : DPLLRefutation F.toCNF, dp.tree.size ≤ 2 ^ B * (8 * n + 4)) ∧
      (∃ dl : BKPSDLLRefutation F.toCNF, dl.tree.size ≤ 2 ^ B * (8 * n + 4)) ∧
      (∃ t : TreeResProof F.toCNF, t.tree.size ≤ 2 ^ (B + 1) * (4 * n + 2)) := by
  have hroot1 : natRootFloor 1 Δ = Δ := by
    have hle : natRootFloor 1 Δ ≤ Δ := by
      simpa using natRootFloor_pow_le (e := 1) (n := Δ) (by omega)
    have hge : Δ ≤ natRootFloor 1 Δ := le_natRootFloor_of_pow_le (by omega) (by simp)
    omega
  have hmain := bkps_dense_kcnf_dpll_ub_of_density (n := n) (k := 3) (Δ := Δ) (by omega) hn
    (by simpa using hΔ)
  simpa [bkpsTheorem3Budget, hroot1] using hmain

end PNP.BKPSDPLLOrderedAverageCase
