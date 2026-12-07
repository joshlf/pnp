/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AutarkyAndLeanKernelCore

/-!
# Literal Occurrences, Splitting, Deficiency under Restriction, & Tree-Resolution Upper Bounds

Builds on `PNP.AutarkyAndLeanKernelCore` to study how clause-variable deficiency behaves when a
minimally unsatisfiable (`MU`) formula is split on a variable, and derives explicit
tree-resolution (`DPLL`) upper bounds, following the framework of

- Oliver Kullmann (2003), *Discrete Applied Mathematics* 130(2):209–249,
  `doi:10.1016/S0166-218X(02)00406-7`;
- Ron Aharoni and Nathan Linial (1986), *Journal of Combinatorial Theory, Series A*
  43(2):196–204, `doi:10.1016/0097-3165(86)90060-9`;
- Stefan Szeider (2004), *Journal of Computer and System Sciences* 69(4):656–674,
  `doi:10.1016/j.jcss.2004.04.009`.

## Contents

1. **Literal Occurrences & Singular Variables (`Section 1`):** `posOcc`, `negOcc`, `IsSingular`,
   and `isMU_occ_both_signs` (every variable of an `MU` formula occurs with both signs).
2. **Restriction, `DPLL` Relifting, & Splitting (`Section 2`):** `restrictVar F x b`, the
   computable preimage map `liftRed`, the pruning relift `relift`, and `dpll_split`: refutations
   of `F[x := 0]` and `F[x := 1]` combine into a refutation of `F` whose leaf count is the sum.
3. **Exponential-in-Variables Upper Bounds (`Section 3`):** `unsat_dpll_leaves_le_pow`,
   `TreeResTree.size` versus leaves (`treeRes_size_add_one`), `unsat_treeRes_size_le`, and the
   deficiency form `mu_treeRes_size_le_deficiency`
   (`size + 1 ≤ 2 ^ (|F| - δ(F) + 1)` for `MU` formulas).
4. **Deficiency under Splitting (`Section 4`):** `mu_core_restrict_deficiency_le`: every `MU`
   sub-formula of `F[x := b]` has deficiency at most `δ(F)`, with strictly fewer variables
   (`mu_core_restrict_vars_lt`).
5. **No Strict Drop for Non-Singular Variables (`Section 5`):** a fully computed counterexample
   (`nonsingular_split_no_strict_deficiency_drop`): an `MU` formula with `δ = 1` and a variable
   occurring twice with each sign whose `x := 0` restriction is itself `MU` with `δ = 1`.
   Hence the strict inequality `δ(F₀) ≤ δ(F) - 1` does **not** hold for every non-singular
   splitting variable, and the bounded-deficiency branching argument requires a more careful
   choice of variable than "any non-singular variable".
6. **Davis–Putnam Elimination (`Section 6`):** `dpEliminate F x`, preservation of
   unsatisfiability (`dpEliminate_unsat`), variable elimination for tautology-free formulas
   (`cnfVars_dpEliminate_subset`), exact clause counts (`dpEliminate_length`,
   `dpEliminate_length_singular`), and the tree-resolution lift
   (`dpEliminate_treeRes_lift`: size grows by a factor of at most `3`).

**Scope note.** The `2 ^ O(k) · poly(n)` tree-resolution bound for minimally unsatisfiable
formulas of deficiency `k` is not established here; the counterexample of `Section 5` shows
that its natural one-line branching proof is invalid.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DeficiencyMUAndTreeResUB

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.AutarkyAndLeanKernelCore

/-! ## Section 1: Literal Occurrences & Singular Variables -/

/-- Number of clauses of `F` containing the positive literal `x`. -/
def posOcc {n : Nat} (F : CNF n) (x : Fin n) : Nat :=
  F.countP fun c => decide ((⟨x, true⟩ : Lit n) ∈ c)

/-- Number of clauses of `F` containing the negative literal `¬x`. -/
def negOcc {n : Nat} (F : CNF n) (x : Fin n) : Nat :=
  F.countP fun c => decide ((⟨x, false⟩ : Lit n) ∈ c)

/-- A variable is singular in `F` when one of its two literals occurs in exactly one clause. -/
def IsSingular {n : Nat} (F : CNF n) (x : Fin n) : Prop :=
  posOcc F x = 1 ∨ negOcc F x = 1

/-- `posOcc F x` is positive iff some clause of `F` contains `x`. -/
theorem posOcc_pos_iff {n : Nat} (F : CNF n) (x : Fin n) :
    0 < posOcc F x ↔ ∃ c ∈ F, (⟨x, true⟩ : Lit n) ∈ c := by
  simp [posOcc]

/-- `negOcc F x` is positive iff some clause of `F` contains `¬x`. -/
theorem negOcc_pos_iff {n : Nat} (F : CNF n) (x : Fin n) :
    0 < negOcc F x ↔ ∃ c ∈ F, (⟨x, false⟩ : Lit n) ∈ c := by
  simp [negOcc]

/-- **Both Signs Occur in `MU` Formulas:** every variable of a minimally unsatisfiable formula
occurs at least once positively and at least once negatively (otherwise the opposite literal
would be pure, yielding a nontrivial autarky of a lean formula). -/
theorem isMU_occ_both_signs {n : Nat} {F : CNF n} (hmu : IsMU F) {x : Fin n}
    (hx : x ∈ cnfVars F) : 1 ≤ posOcc F x ∧ 1 ≤ negOcc F x := by
  have hlean := isMU_implies_isLean hmu
  obtain ⟨c, hc, hxc⟩ := mem_cnfVars.mp hx
  obtain ⟨l, hl, hlv⟩ := mem_clauseVars.mp hxc
  have key : ∀ b : Bool, (∀ d ∈ F, (⟨x, b⟩ : Lit n) ∉ d) → False := by
    intro b hnone
    have hpure : IsPureLiteral F ⟨x, !b⟩ := by
      intro d hd
      have hneg : negLit (⟨x, !b⟩ : Lit n) = ⟨x, b⟩ := by simp [negLit]
      rw [hneg]
      exact hnone d hd
    have haut := pureLiteral_isAutarky hpure
    have hnt := (isLean_iff_no_touched_clause F).mp hlean _ haut c hc
    have hall := (clauseTouches_eq_false_iff _ c).mp hnt l hl
    rw [hlv] at hall
    simp [unitPAssign, assignSet_self] at hall
  refine ⟨?_, ?_⟩
  · by_contra h
    apply key true
    intro d hd hmem
    have := (posOcc_pos_iff F x).mpr ⟨d, hd, hmem⟩
    omega
  · by_contra h
    apply key false
    intro d hd hmem
    have := (negOcc_pos_iff F x).mpr ⟨d, hd, hmem⟩
    omega

/-! ## Section 2: Restriction, `DPLL` Relifting, & Splitting -/

/-- Restriction `F[x := b]` of a CNF formula by a single variable assignment. -/
def restrictVar {n : Nat} (F : CNF n) (x : Fin n) (b : Bool) : CNF n :=
  reduceCNF (assignSet (emptyAssign n) x b) F

/-- Computable preimage map: for a reduced clause `c'` of `reduceCNF φ F`, return a clause of
`F` whose reduction under `φ` is `c'`. -/
def liftRed {n : Nat} (φ : PAssign n) (F : CNF n) (c' : Clause n) : Clause n :=
  (F.find? fun c => decide (reduceClause φ c = some c')).getD c'

private theorem lit_status {n : Nat} (φ : PAssign n) (lt : Lit n) (b : Bool)
    (h : φ lt.var = some b) : φ lt.var = some lt.sign ∨ lt.falsifiedBy φ = true := by
  rcases lt with ⟨v, s⟩
  simp only [Lit.falsifiedBy] at *
  cases s <;> cases b <;> simp [h]

/-- Specification of `liftRed`: the preimage lies in `F`, reduces to `c'`, and every literal
of the preimage either survives in `c'` or is falsified by `φ`. -/
theorem liftRed_spec {n : Nat} (φ : PAssign n) (F : CNF n) {c' : Clause n}
    (hc' : c' ∈ reduceCNF φ F) :
    liftRed φ F c' ∈ F ∧ reduceClause φ (liftRed φ F c') = some c' ∧
      ∀ lt ∈ liftRed φ F c', lt ∈ c' ∨ φ lt.var = some (!lt.sign) := by
  obtain ⟨c₀, hc₀, hred₀⟩ := List.mem_filterMap.mp hc'
  cases hf : F.find? (fun c => decide (reduceClause φ c = some c')) with
  | none =>
      exfalso
      exact List.find?_eq_none.mp hf c₀ hc₀ (by simp [hred₀])
  | some c =>
      have hcF : c ∈ F := List.mem_of_find?_eq_some hf
      have hfs := List.find?_some hf
      have hred : reduceClause φ c = some c' := of_decide_eq_true hfs
      have hlift : liftRed φ F c' = c := by
        unfold liftRed
        rw [hf]
        rfl
      rw [hlift]
      refine ⟨hcF, hred, fun lt hlt => ?_⟩
      unfold reduceClause at hred
      cases hs : clauseSatisfiedBy φ c with
      | true => simp [hs] at hred
      | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hred
          cases hfb : lt.falsifiedBy φ with
          | false =>
              left
              rw [← hred]
              exact List.mem_filter.mpr ⟨hlt, by simp [hfb]⟩
          | true =>
              right
              simpa [Lit.falsifiedBy] using hfb

/-- Every literal of a reduced clause is unassigned by `φ` and occurs in some clause of `F`. -/
theorem lit_of_mem_reduceCNF {n : Nat} {φ : PAssign n} {F : CNF n} {c' : Clause n}
    (hc' : c' ∈ reduceCNF φ F) :
    ∀ lt ∈ c', φ lt.var = none ∧ ∃ c ∈ F, lt ∈ c := by
  intro lt hlt
  obtain ⟨c₀, hc₀, hred⟩ := List.mem_filterMap.mp hc'
  unfold reduceClause at hred
  cases hs : clauseSatisfiedBy φ c₀ with
  | true => simp [hs] at hred
  | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hred
      rw [← hred] at hlt
      obtain ⟨hltc, hnf⟩ := List.mem_filter.mp hlt
      refine ⟨?_, c₀, hc₀, hltc⟩
      cases hφ : φ lt.var with
      | none => rfl
      | some b =>
          exfalso
          rcases lit_status φ lt b hφ with hsat | hfal
          · have := (clauseSatisfiedBy_iff φ c₀).mpr ⟨lt, hltc, hsat⟩
            rw [this] at hs
            cases hs
          · rw [hfal] at hnf
            cases hnf

/-- Variables of `F[x := b]` are variables of `F` other than `x`. -/
theorem cnfVars_restrictVar_subset {n : Nat} (F : CNF n) (x : Fin n) (b : Bool) :
    cnfVars (restrictVar F x b) ⊆ (cnfVars F).erase x := by
  intro v hv
  obtain ⟨c', hc', hvc'⟩ := mem_cnfVars.mp hv
  obtain ⟨lt, hlt, rfl⟩ := mem_clauseVars.mp hvc'
  obtain ⟨hnone, c, hcF, hltc⟩ := lit_of_mem_reduceCNF hc' lt hlt
  refine Finset.mem_erase.mpr ⟨fun hx => ?_, mem_cnfVars.mpr ⟨c, hcF, mem_clauseVars.mpr
    ⟨lt, hltc, rfl⟩⟩⟩
  rw [hx, assignSet_self] at hnone
  cases hnone

/-- Restrictions of unsatisfiable formulas are unsatisfiable. -/
theorem restrictVar_unsat {n : Nat} {F : CNF n} (h : CNF.Unsatisfiable F) (x : Fin n)
    (b : Bool) : CNF.Unsatisfiable (restrictVar F x b) := by
  rw [unsatisfiable_iff_not_satisfiable] at h ⊢
  exact fun hs => h (satisfiable_of_reduceCNF_satisfiable hs)

/-- Validity of a `DPLLTree` is monotone under enlarging the clause set. -/
theorem dpll_isValid_mono {n : Nat} {G F : CNF n} (hsub : ∀ c ∈ G, c ∈ F) :
    ∀ (d : DPLLTree n) (ρ : PartialAssign n), d.isValid G ρ = true → d.isValid F ρ = true
  | .falsified c, ρ, h => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨hsub c h.1, h.2⟩
  | .branch v l r, ρ, h => by
      simp only [DPLLTree.isValid, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, dpll_isValid_mono hsub l _ h.1.2⟩, dpll_isValid_mono hsub r _ h.2⟩

/-- A `DPLL` refutation of a sub-formula `G ⊆ F` is a refutation of `F` with the same tree. -/
def dpllRefutationOfSubset {n : Nat} {G F : CNF n} (hsub : ∀ c ∈ G, c ∈ F)
    (d : DPLLRefutation G) : DPLLRefutation F :=
  ⟨d.tree, dpll_isValid_mono hsub d.tree _ d.valid⟩

/-- Pointwise extension order on partial assignments: `PSub σ ρ` iff `ρ` extends `σ`. -/
def PSub {n : Nat} (σ ρ : PartialAssign n) : Prop :=
  ∀ v b, σ v = some b → ρ v = some b

private theorem psub_assignSet {n : Nat} {σ ρ : PartialAssign n} (h : PSub σ ρ) (v : Fin n)
    (b : Bool) : PSub (assignSet σ v b) (assignSet ρ v b) := by
  intro u c hu
  by_cases huv : u = v
  · subst huv
    rw [assignSet_self] at hu ⊢
    exact hu
  · rw [assignSet_ne σ huv] at hu
    rw [assignSet_ne ρ huv]
    exact h u c hu

private theorem psub_assignSet_left {n : Nat} {σ ρ : PartialAssign n} (h : PSub σ ρ) {v : Fin n}
    {b : Bool} (hρ : ρ v = some b) : PSub (assignSet σ v b) ρ := by
  intro u c hu
  by_cases huv : u = v
  · subst huv
    rw [assignSet_self] at hu
    rw [hρ]
    exact hu
  · rw [assignSet_ne σ huv] at hu
    exact h u c hu

private theorem psub_assignSet_right {n : Nat} {σ ρ : PartialAssign n} (h : PSub σ ρ) {v : Fin n}
    (hρ : ρ v = none) (b : Bool) : PSub σ (assignSet ρ v b) := by
  intro u c hu
  by_cases huv : u = v
  · subst huv
    rw [h u c hu] at hρ
    cases hρ
  · rw [assignSet_ne ρ huv]
    exact h u c hu

/-- Relift a `DPLLTree` under a stronger partial assignment `ρ`: branches on variables already
assigned by `ρ` are pruned, and every leaf clause is mapped through `lift`. -/
def relift {n : Nat} (lift : Clause n → Clause n) : PartialAssign n → DPLLTree n → DPLLTree n
  | _, .falsified c => .falsified (lift c)
  | ρ, .branch v l r =>
      match ρ v with
      | some false => relift lift ρ l
      | some true => relift lift ρ r
      | none => .branch v (relift lift (assignSet ρ v false) l) (relift lift (assignSet ρ v true) r)

/-- **Relifting Lemma:** a `DPLLTree` valid for `G` under `σ` relifts to a tree valid for `F`
under any `ρ` extending both `σ` and a base assignment `ρ₀`, provided every lifted leaf clause
lies in `F` and differs from its source only by literals falsified by `ρ₀`. Leaves never grow. -/
theorem relift_spec {n : Nat} {G F : CNF n} (lift : Clause n → Clause n) (ρ₀ : PartialAssign n)
    (hlift : ∀ c ∈ G, lift c ∈ F ∧ ∀ lt ∈ lift c, lt ∈ c ∨ ρ₀ lt.var = some (!lt.sign)) :
    ∀ (d : DPLLTree n) (σ ρ : PartialAssign n), d.isValid G σ = true → PSub σ ρ → PSub ρ₀ ρ →
      (relift lift ρ d).isValid F ρ = true ∧ (relift lift ρ d).leaves ≤ d.leaves := by
  intro d
  induction d with
  | falsified c =>
      intro σ ρ hv hσ hρ₀
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hcG, hfal⟩ := hv
      obtain ⟨hF, hsub⟩ := hlift c hcG
      refine ⟨?_, Nat.le_refl _⟩
      simp only [relift, DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hF, (Clause.falsifiedBy_iff ρ _).mpr fun lt hlt => ?_⟩
      rcases hsub lt hlt with hc | h0
      · exact hσ _ _ ((Clause.falsifiedBy_iff σ c).mp hfal lt hc)
      · exact hρ₀ _ _ h0
  | branch v l r ihL ihR =>
      intro σ ρ hv hσ hρ₀
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨_, hvl⟩, hvr⟩ := hv
      cases hρv : ρ v with
      | some b =>
          cases b with
          | false =>
              simp only [relift, hρv, DPLLTree.leaves]
              obtain ⟨h1, h2⟩ := ihL (assignSet σ v false) ρ hvl (psub_assignSet_left hσ hρv) hρ₀
              exact ⟨h1, Nat.le_trans h2 (Nat.le_add_right _ _)⟩
          | true =>
              simp only [relift, hρv, DPLLTree.leaves]
              obtain ⟨h1, h2⟩ := ihR (assignSet σ v true) ρ hvr (psub_assignSet_left hσ hρv) hρ₀
              exact ⟨h1, Nat.le_trans h2 (Nat.le_add_left _ _)⟩
      | none =>
          simp only [relift, hρv, DPLLTree.leaves, DPLLTree.isValid, Bool.and_eq_true,
            Option.isNone_iff_eq_none]
          obtain ⟨h1, h2⟩ := ihL _ _ hvl (psub_assignSet hσ v false)
            (psub_assignSet_right hρ₀ hρv false)
          obtain ⟨h3, h4⟩ := ihR _ _ hvr (psub_assignSet hσ v true)
            (psub_assignSet_right hρ₀ hρv true)
          exact ⟨⟨⟨trivial, h1⟩, h3⟩, Nat.add_le_add h2 h4⟩

/-- **Splitting Lemma:** refutations of the two restrictions `F[x := 0]` and `F[x := 1]`
combine into a `DPLL` refutation of `F` whose leaf count is at most the sum. -/
theorem dpll_split {n : Nat} {F : CNF n} (x : Fin n)
    (d₀ : DPLLRefutation (restrictVar F x false)) (d₁ : DPLLRefutation (restrictVar F x true)) :
    ∃ d : DPLLRefutation F, d.tree.leaves ≤ d₀.tree.leaves + d₁.tree.leaves := by
  have hlift : ∀ b : Bool, ∀ c ∈ restrictVar F x b,
      liftRed (assignSet (emptyAssign n) x b) F c ∈ F ∧
      ∀ lt ∈ liftRed (assignSet (emptyAssign n) x b) F c, lt ∈ c ∨
        assignSet (emptyAssign n) x b lt.var = some (!lt.sign) := fun b c hc =>
    ⟨(liftRed_spec _ F hc).1, (liftRed_spec _ F hc).2.2⟩
  have hemp : ∀ b : Bool, PSub (emptyAssign n) (assignSet (emptyAssign n) x b) :=
    fun _ _ _ h => by cases h
  have hrefl : ∀ ρ : PartialAssign n, PSub ρ ρ := fun _ _ _ h => h
  obtain ⟨hv0, hl0⟩ := relift_spec (liftRed (assignSet (emptyAssign n) x false) F) _
    (hlift false) d₀.tree (emptyAssign n) _ d₀.valid (hemp false) (hrefl _)
  obtain ⟨hv1, hl1⟩ := relift_spec (liftRed (assignSet (emptyAssign n) x true) F) _
    (hlift true) d₁.tree (emptyAssign n) _ d₁.valid (hemp true) (hrefl _)
  refine ⟨⟨.branch x
    (relift (liftRed (assignSet (emptyAssign n) x false) F) (assignSet (emptyAssign n) x false)
      d₀.tree)
    (relift (liftRed (assignSet (emptyAssign n) x true) F) (assignSet (emptyAssign n) x true)
      d₁.tree), ?_⟩, ?_⟩
  · simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
    exact ⟨⟨rfl, hv0⟩, hv1⟩
  · exact Nat.add_le_add hl0 hl1

/-! ## Section 3: Exponential-in-Variables Upper Bounds -/

/-- An unsatisfiable formula without variables contains the empty clause. -/
theorem nil_mem_of_unsat_of_cnfVars_empty {n : Nat} {F : CNF n} (h : CNF.Unsatisfiable F)
    (hv : cnfVars F = ∅) : ([] : Clause n) ∈ F := by
  cases F with
  | nil =>
      have h0 := h (fun _ => false)
      cases h0
  | cons c cs =>
      have hc : c = [] := by
        cases c with
        | nil => rfl
        | cons l ls =>
            exfalso
            have hmem : l.var ∈ cnfVars ((l :: ls) :: cs) :=
              mem_cnfVars.mpr ⟨_, List.mem_cons_self, mem_clauseVars.mpr ⟨l, List.mem_cons_self, rfl⟩⟩
            rw [hv] at hmem
            exact Finset.notMem_empty _ hmem
      rw [hc]
      exact List.mem_cons_self

private theorem unsat_dpll_aux {n : Nat} :
    ∀ (k : Nat) (F : CNF n), (cnfVars F).card ≤ k → CNF.Unsatisfiable F →
      ∃ d : DPLLRefutation F, d.tree.leaves ≤ 2 ^ (cnfVars F).card := by
  intro k
  induction k with
  | zero =>
      intro F hk hunsat
      have hv : cnfVars F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      have hnil := nil_mem_of_unsat_of_cnfVars_empty hunsat hv
      refine ⟨⟨.falsified [], ?_⟩, ?_⟩
      · simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hnil, rfl⟩
      · exact Nat.one_le_two_pow
  | succ k ih =>
      intro F hk hunsat
      by_cases hne : (cnfVars F).Nonempty
      · obtain ⟨x, hx⟩ := hne
        have hcard : ∀ b : Bool, (cnfVars (restrictVar F x b)).card + 1 ≤ (cnfVars F).card := by
          intro b
          have hsub := Finset.card_le_card (cnfVars_restrictVar_subset F x b)
          have herase := Finset.card_erase_of_mem hx
          have hpos := Finset.card_pos.mpr ⟨x, hx⟩
          omega
        obtain ⟨d₀, hd₀⟩ := ih (restrictVar F x false) (by have := hcard false; omega)
          (restrictVar_unsat hunsat x false)
        obtain ⟨d₁, hd₁⟩ := ih (restrictVar F x true) (by have := hcard true; omega)
          (restrictVar_unsat hunsat x true)
        obtain ⟨d, hd⟩ := dpll_split x d₀ d₁
        refine ⟨d, Nat.le_trans hd ?_⟩
        have h0 : 2 ^ (cnfVars (restrictVar F x false)).card ≤ 2 ^ ((cnfVars F).card - 1) :=
          Nat.pow_le_pow_right (by omega) (by have := hcard false; omega)
        have h1 : 2 ^ (cnfVars (restrictVar F x true)).card ≤ 2 ^ ((cnfVars F).card - 1) :=
          Nat.pow_le_pow_right (by omega) (by have := hcard true; omega)
        have hsplit : 2 ^ (cnfVars F).card = 2 ^ ((cnfVars F).card - 1) +
            2 ^ ((cnfVars F).card - 1) := by
          have hpos : 1 ≤ (cnfVars F).card := Finset.card_pos.mpr ⟨x, hx⟩
          have : (cnfVars F).card = (cnfVars F).card - 1 + 1 := by omega
          rw [this, Nat.pow_succ, Nat.add_sub_cancel]
          omega
        omega
      · have hv : cnfVars F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        exact ih F (by rw [hv]; simp) hunsat

/-- **Exponential-in-Variables `DPLL` Upper Bound:** every unsatisfiable CNF formula has a
`DPLL` refutation with at most `2 ^ |Var(F)|` leaves. -/
theorem unsat_dpll_leaves_le_pow {n : Nat} {F : CNF n} (hunsat : CNF.Unsatisfiable F) :
    ∃ d : DPLLRefutation F, d.tree.leaves ≤ 2 ^ (cnfVars F).card :=
  unsat_dpll_aux _ F (Nat.le_refl _) hunsat

/-- A binary `TreeResTree` with `L` leaves has exactly `2 * L - 1` nodes. -/
theorem treeRes_size_add_one {n : Nat} (t : TreeResTree n) : t.size + 1 = 2 * t.leaves := by
  induction t with
  | leaf _ => rfl
  | resolve _ _ l r ihL ihR =>
      simp only [TreeResTree.size, TreeResTree.leaves]
      omega

/-- **Exponential-in-Variables Tree-Resolution Upper Bound:** every unsatisfiable CNF formula
has a tree-resolution refutation with `size + 1 ≤ 2 ^ (|Var(F)| + 1)`. -/
theorem unsat_treeRes_size_le {n : Nat} {F : CNF n} (hunsat : CNF.Unsatisfiable F) :
    ∃ p : TreeResProof F, p.tree.size + 1 ≤ 2 ^ ((cnfVars F).card + 1) := by
  obtain ⟨d, hd⟩ := unsat_dpll_leaves_le_pow hunsat
  obtain ⟨p, hp⟩ := (treeRes_dpll_equivalence F).2 d
  refine ⟨p, ?_⟩
  rw [treeRes_size_add_one, Nat.pow_succ]
  omega

/-- For every CNF formula, `|Var(F)| = |F| - δ(F)` (as natural numbers, with `δ(F) ≥ 0`
whenever this identity is used below). -/
theorem cnfVars_card_eq_of_deficiency {n : Nat} (F : CNF n) :
    ((cnfVars F).card : Int) = (F.toFinset.card : Int) - deficiency F := by
  simp only [deficiency, finsetDeficiency, cnfVars]
  omega

/-- **Deficiency Form of the Tree-Resolution Upper Bound for `MU` Formulas:** every minimally
unsatisfiable formula `F` with clause-set size `m = |F|` and deficiency `δ(F) = k` has a
tree-resolution refutation with `size + 1 ≤ 2 ^ (m - k + 1)`. -/
theorem mu_treeRes_size_le_deficiency {n : Nat} {F : CNF n} (hmu : IsMU F) :
    ∃ p : TreeResProof F,
      p.tree.size + 1 ≤ 2 ^ (F.toFinset.card - (deficiency F).toNat + 1) := by
  obtain ⟨p, hp⟩ := unsat_treeRes_size_le hmu.2.1
  have hpos := tarsi_aharoni_linial_mu_deficiency_pos hmu
  have hv := cnfVars_card_eq_of_deficiency F
  have heq : (cnfVars F).card = F.toFinset.card - (deficiency F).toNat := by omega
  exact ⟨p, heq ▸ hp⟩

/-! ## Section 4: Deficiency under Splitting -/

/-- Every sub-clause-set of a minimally unsatisfiable formula has deficiency at most `δ(F)`. -/
theorem finsetDeficiency_le_of_isMU {n : Nat} {F : CNF n} (hmu : IsMU F)
    {P : Finset (Clause n)} (hP : P ⊆ F.toFinset) : finsetDeficiency P ≤ deficiency F := by
  by_cases heq : P = F.toFinset
  · subst heq
    exact le_refl _
  · exact le_of_lt (strict_deficiency_subcnf_of_isMU hmu P
      (Finset.ssubset_iff_subset_ne.mpr ⟨hP, heq⟩))

/-- **Deficiency Does Not Increase under Splitting:** if `F` is minimally unsatisfiable and `G`
is a minimally unsatisfiable sub-formula of `F[x := b]`, then `δ(G) ≤ δ(F)`. -/
theorem mu_core_restrict_deficiency_le {n : Nat} {F G : CNF n} (hmu : IsMU F) (x : Fin n)
    (b : Bool) (hsub : ∀ c ∈ G, c ∈ restrictVar F x b) : deficiency G ≤ deficiency F := by
  classical
  let φ := assignSet (emptyAssign n) x b
  let P : Finset (Clause n) := G.toFinset.image (liftRed φ F)
  have hinj : Set.InjOn (liftRed φ F) (G.toFinset : Set (Clause n)) := by
    intro c₁ h₁ c₂ h₂ heq
    have h₁' := (liftRed_spec φ F (hsub c₁ (List.mem_toFinset.mp h₁))).2.1
    have h₂' := (liftRed_spec φ F (hsub c₂ (List.mem_toFinset.mp h₂))).2.1
    rw [heq] at h₁'
    rw [h₁'] at h₂'
    exact Option.some.inj h₂'
  have hcardP : P.card = G.toFinset.card := Finset.card_image_of_injOn hinj
  have hPF : P ⊆ F.toFinset := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
    exact List.mem_toFinset.mpr (liftRed_spec φ F (hsub c' (List.mem_toFinset.mp hc'))).1
  have hvars : P.biUnion clauseVars ⊆ insert x (G.toFinset.biUnion clauseVars) := by
    intro v hv
    obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨lt, hlt, rfl⟩ := mem_clauseVars.mp hvc
    rcases (liftRed_spec φ F (hsub c' (List.mem_toFinset.mp hc'))).2.2 lt hlt with hin | hφ
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c', hc', mem_clauseVars.mpr
        ⟨lt, hin, rfl⟩⟩)
    · by_cases hx : lt.var = x
      · rw [hx]; exact Finset.mem_insert_self _ _
      · exfalso
        have : φ lt.var = none := by
          show assignSet (emptyAssign n) x b lt.var = none
          rw [assignSet_ne _ hx]
          rfl
        rw [this] at hφ
        cases hφ
  have hvcard := Nat.le_trans (Finset.card_le_card hvars) (Finset.card_insert_le _ _)
  by_cases hxF : x ∈ cnfVars F
  · have hboth := isMU_occ_both_signs hmu hxF
    obtain ⟨d, hdF, hdx⟩ : ∃ d ∈ F, (⟨x, b⟩ : Lit n) ∈ d := by
      cases b
      · exact (negOcc_pos_iff F x).mp (by omega)
      · exact (posOcc_pos_iff F x).mp (by omega)
    have hdsat : clauseSatisfiedBy φ d = true :=
      (clauseSatisfiedBy_iff φ d).mpr ⟨⟨x, b⟩, hdx, by
        show assignSet (emptyAssign n) x b x = some b
        exact assignSet_self _ _ _⟩
    have hdP : d ∉ P := by
      intro hd
      obtain ⟨c', hc', hceq⟩ := Finset.mem_image.mp hd
      have hred := (liftRed_spec φ F (hsub c' (List.mem_toFinset.mp hc'))).2.1
      rw [hceq] at hred
      unfold reduceClause at hred
      rw [hdsat] at hred
      cases hred
    have hss : P ⊂ F.toFinset := Finset.ssubset_iff_subset_ne.mpr ⟨hPF, fun h => hdP
      (h ▸ List.mem_toFinset.mpr hdF)⟩
    have hlt := strict_deficiency_subcnf_of_isMU hmu P hss
    simp only [deficiency, finsetDeficiency] at hlt ⊢
    omega
  · have hvars' : P.biUnion clauseVars ⊆ G.toFinset.biUnion clauseVars := by
      intro v hv
      have hv' := hvars hv
      rcases Finset.mem_insert.mp hv' with rfl | h
      · exfalso
        apply hxF
        obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hv
        exact mem_cnfVars.mpr ⟨c, List.mem_toFinset.mp (hPF hc), hvc⟩
      · exact h
    have hle := finsetDeficiency_le_of_isMU hmu hPF
    have hvc := Finset.card_le_card hvars'
    simp only [deficiency, finsetDeficiency] at hle ⊢
    omega

/-- Every minimally unsatisfiable sub-formula of `F[x := b]` has strictly fewer variables than
`F` whenever `x ∈ Var(F)`. -/
theorem mu_core_restrict_vars_lt {n : Nat} {F G : CNF n} (x : Fin n) (b : Bool)
    (hx : x ∈ cnfVars F) (hsub : ∀ c ∈ G, c ∈ restrictVar F x b) :
    (cnfVars G).card < (cnfVars F).card := by
  have h1 := Finset.card_le_card (cnfVars_mono hsub)
  have h2 := Finset.card_le_card (cnfVars_restrictVar_subset F x b)
  have h3 := Finset.card_erase_of_mem hx
  have h4 := Finset.card_pos.mpr ⟨x, hx⟩
  omega

/-- The minimally unsatisfiable core of `F[x := b]` extracted by `extractMUCore` satisfies both
`δ(F_b) ≤ δ(F)` and `|Var(F_b)| < |Var(F)|` whenever `x ∈ Var(F)`. -/
theorem mu_split_core_spec {n : Nat} {F : CNF n} (hmu : IsMU F) {x : Fin n}
    (hx : x ∈ cnfVars F) (b : Bool) :
    IsMU (extractMUCore (restrictVar F x b)) ∧
      deficiency (extractMUCore (restrictVar F x b)) ≤ deficiency F ∧
      (cnfVars (extractMUCore (restrictVar F x b))).card < (cnfVars F).card := by
  obtain ⟨hmu', hsub⟩ := extractMUCore_spec (restrictVar_unsat hmu.2.1 x b)
  exact ⟨hmu', mu_core_restrict_deficiency_le hmu x b hsub,
    mu_core_restrict_vars_lt x b hx hsub⟩

/-! ## Section 5: No Strict Deficiency Drop for Non-Singular Variables -/

/-- Computable Boolean checker for `IsMU`. -/
def isMUBool {n : Nat} (F : CNF n) : Bool :=
  decide F.Nodup && isUnsatBool F && F.all fun c => !isUnsatBool (F.erase c)

/-- If `isUnsatBool G = false`, then `G` is satisfiable. -/
theorem satisfiable_of_isUnsatBool_false {n : Nat} {G : CNF n} (h : isUnsatBool G = false) :
    Satisfiable G := by
  by_contra hns
  have hu := (unsatisfiable_iff_not_satisfiable G).mpr hns
  rw [(isUnsatBool_eq_true_iff G).mpr hu] at h
  cases h

/-- Soundness of `isMUBool`. -/
theorem isMU_of_isMUBool {n : Nat} {F : CNF n} (h : isMUBool F = true) : IsMU F := by
  simp only [isMUBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨hnd, hu⟩, hall⟩ := h
  exact ⟨hnd, (isUnsatBool_eq_true_iff F).mp hu, fun c hc =>
    satisfiable_of_isUnsatBool_false (hall c hc)⟩

/-- The counterexample formula over variables `x = 0`, `y = 1`, `z = 2`:
`(x ∨ y) ∧ (x ∨ ¬y) ∧ (¬x ∨ z) ∧ (¬x ∨ ¬z)`. -/
def splitCounterexampleCNF : CNF 3 :=
  [[⟨0, true⟩, ⟨1, true⟩], [⟨0, true⟩, ⟨1, false⟩],
   [⟨0, false⟩, ⟨2, true⟩], [⟨0, false⟩, ⟨2, false⟩]]

/-- The restriction `x := 0` of `splitCounterexampleCNF`, namely `y ∧ ¬y`. -/
def splitCounterexampleCore : CNF 3 :=
  [[⟨1, true⟩], [⟨1, false⟩]]

/-- `splitCounterexampleCNF` is minimally unsatisfiable. -/
theorem splitCounterexampleCNF_isMU : IsMU splitCounterexampleCNF :=
  isMU_of_isMUBool (by decide)

/-- `splitCounterexampleCore` is minimally unsatisfiable. -/
theorem splitCounterexampleCore_isMU : IsMU splitCounterexampleCore :=
  isMU_of_isMUBool (by decide)

/-- Restricting `splitCounterexampleCNF` by `x := 0` yields exactly `splitCounterexampleCore`. -/
theorem splitCounterexample_restrict :
    restrictVar splitCounterexampleCNF 0 false = splitCounterexampleCore := by
  decide

/-- **No Strict Deficiency Drop for Non-Singular Variables:** there is a minimally
unsatisfiable formula `F` of deficiency `1` and a variable `x` with two positive and two
negative occurrences whose restriction `F[x := 0]` is itself minimally unsatisfiable of
deficiency `1`. Consequently `δ(F[x := 0]) ≤ δ(F) - 1` fails for some non-singular `x`. -/
theorem nonsingular_split_no_strict_deficiency_drop :
    ∃ (F G : CNF 3) (x : Fin 3),
      IsMU F ∧ posOcc F x = 2 ∧ negOcc F x = 2 ∧ ¬ IsSingular F x ∧
      G = restrictVar F x false ∧ IsMU G ∧ deficiency F = 1 ∧ deficiency G = 1 := by
  refine ⟨splitCounterexampleCNF, splitCounterexampleCore, 0, splitCounterexampleCNF_isMU,
    by decide, by decide, ?_, splitCounterexample_restrict.symm, splitCounterexampleCore_isMU,
    by decide, by decide⟩
  intro h
  rcases h with h | h <;> revert h <;> decide

/-! ## Section 6: Davis–Putnam Elimination -/

/-- Classical resolvent of a positive clause `P ∋ x` and a negative clause `N ∋ ¬x`. -/
def resolventOn {n : Nat} (x : Fin n) (P N : Clause n) : Clause n :=
  P.filter (fun lt => decide (lt ≠ ⟨x, true⟩)) ++ N.filter (fun lt => decide (lt ≠ ⟨x, false⟩))

/-- Clauses of `F` containing the positive literal `x`. -/
def posClauses {n : Nat} (F : CNF n) (x : Fin n) : CNF n :=
  F.filter fun c => decide ((⟨x, true⟩ : Lit n) ∈ c)

/-- Clauses of `F` containing the negative literal `¬x`. -/
def negClauses {n : Nat} (F : CNF n) (x : Fin n) : CNF n :=
  F.filter fun c => decide ((⟨x, false⟩ : Lit n) ∈ c)

/-- Clauses of `F` containing neither `x` nor `¬x`. -/
def restClauses {n : Nat} (F : CNF n) (x : Fin n) : CNF n :=
  F.filter fun c => !decide ((⟨x, true⟩ : Lit n) ∈ c) && !decide ((⟨x, false⟩ : Lit n) ∈ c)

/-- All pairwise resolvents on `x`. -/
def resolventsOn {n : Nat} (F : CNF n) (x : Fin n) : CNF n :=
  (posClauses F x).flatMap fun P => (negClauses F x).map fun N => resolventOn x P N

/-- **Davis–Putnam variable elimination** `DP_x(F)`: keep the clauses without `x` and add all
resolvents on `x`. -/
def dpEliminate {n : Nat} (F : CNF n) (x : Fin n) : CNF n :=
  restClauses F x ++ resolventsOn F x

private theorem mem_resolventsOn {n : Nat} {F : CNF n} {x : Fin n} {c : Clause n} :
    c ∈ resolventsOn F x ↔
      ∃ P ∈ F, (⟨x, true⟩ : Lit n) ∈ P ∧ ∃ N ∈ F, (⟨x, false⟩ : Lit n) ∈ N ∧
        c = resolventOn x P N := by
  simp only [resolventsOn, posClauses, negClauses, List.mem_flatMap, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨P, ⟨hP, hPx⟩, N, ⟨hN, hNx⟩, rfl⟩
    exact ⟨P, hP, hPx, N, hN, hNx, rfl⟩
  · rintro ⟨P, hP, hPx, N, hN, hNx, rfl⟩
    exact ⟨P, ⟨hP, hPx⟩, N, ⟨hN, hNx⟩, rfl⟩

private theorem eval_update_of_no_var {n : Nat} {c : Clause n} {x : Fin n} (a : Assignment n)
    (bv : Bool) (hno : ∀ lt ∈ c, lt.var ≠ x) :
    c.eval (fun v => if v = x then bv else a v) = c.eval a := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [Clause.eval_cons]
      have hl : l.var ≠ x := hno l List.mem_cons_self
      rw [ih (fun lt hlt => hno lt (List.mem_cons_of_mem l hlt))]
      simp [Lit.eval, hl]

/-- **Davis–Putnam Elimination Preserves Unsatisfiability:** if `F` is unsatisfiable, then so
is `DP_x(F)`. -/
theorem dpEliminate_unsat {n : Nat} {F : CNF n} (x : Fin n) (h : CNF.Unsatisfiable F) :
    CNF.Unsatisfiable (dpEliminate F x) := by
  rw [unsatisfiable_iff_not_satisfiable] at h ⊢
  rintro ⟨a, ha⟩
  apply h
  have hall := (CNF.eval_eq_true_iff _ a).mp ha
  let A : Clause n → Clause n := fun P => P.filter (fun lt => decide (lt ≠ ⟨x, true⟩))
  let B : Clause n → Clause n := fun N => N.filter (fun lt => decide (lt ≠ ⟨x, false⟩))
  have hrest : ∀ c ∈ F, (⟨x, true⟩ : Lit n) ∉ c → (⟨x, false⟩ : Lit n) ∉ c → c.eval a = true :=
    fun c hc h1 h2 => hall c (List.mem_append_left _ (List.mem_filter.mpr ⟨hc, by simp [h1, h2]⟩))
  have hrest_noVar : ∀ c : Clause n, (⟨x, true⟩ : Lit n) ∉ c → (⟨x, false⟩ : Lit n) ∉ c →
      ∀ lt ∈ c, lt.var ≠ x := by
    intro c h1 h2 lt hlt hv
    rcases lt with ⟨v, s⟩
    dsimp only at hv
    subst hv
    cases s
    · exact h2 hlt
    · exact h1 hlt
  by_cases hcase : ∃ P ∈ F, (⟨x, true⟩ : Lit n) ∈ P ∧ (A P).eval a = false
  · obtain ⟨P₀, hP₀, hP₀x, hA₀⟩ := hcase
    let a' : Assignment n := fun v => if v = x then true else a v
    refine ⟨a', (CNF.eval_eq_true_iff F a').mpr fun c hc => ?_⟩
    by_cases h1 : (⟨x, true⟩ : Lit n) ∈ c
    · exact (Clause.eval_eq_true_iff c a').mpr ⟨⟨x, true⟩, h1, by simp [a', Lit.eval]⟩
    · by_cases h2 : (⟨x, false⟩ : Lit n) ∈ c
      · have hres : (resolventOn x P₀ c).eval a = true :=
          hall _ (List.mem_append_right _ (mem_resolventsOn.mpr ⟨P₀, hP₀, hP₀x, c, hc, h2, rfl⟩))
        obtain ⟨lt, hlt, hlta⟩ := (Clause.eval_eq_true_iff _ a).mp hres
        rcases List.mem_append.mp hlt with hA | hB
        · have : (A P₀).eval a = true := (Clause.eval_eq_true_iff _ a).mpr ⟨lt, hA, hlta⟩
          rw [hA₀] at this
          cases this
        · obtain ⟨hltc, hne⟩ := List.mem_filter.mp hB
          have hne' : lt ≠ ⟨x, false⟩ := of_decide_eq_true hne
          refine (Clause.eval_eq_true_iff c a').mpr ⟨lt, hltc, ?_⟩
          by_cases hv : lt.var = x
          · exfalso
            exact h1 (by
              rcases lt with ⟨v, s⟩
              dsimp only at hv
              subst hv
              cases s
              · exact False.elim (hne' rfl)
              · exact hltc)
          · simpa [a', Lit.eval, hv] using hlta
      · rw [eval_update_of_no_var a true (hrest_noVar c h1 h2)]
        exact hrest c hc h1 h2
  · have hallA : ∀ P ∈ F, (⟨x, true⟩ : Lit n) ∈ P → (A P).eval a = true := by
      intro P hP hPx
      by_contra hne
      exact hcase ⟨P, hP, hPx, by simpa using hne⟩
    let a' : Assignment n := fun v => if v = x then false else a v
    refine ⟨a', (CNF.eval_eq_true_iff F a').mpr fun c hc => ?_⟩
    by_cases h2 : (⟨x, false⟩ : Lit n) ∈ c
    · exact (Clause.eval_eq_true_iff c a').mpr ⟨⟨x, false⟩, h2, by simp [a', Lit.eval]⟩
    · by_cases h1 : (⟨x, true⟩ : Lit n) ∈ c
      · obtain ⟨lt, hlt, hlta⟩ := (Clause.eval_eq_true_iff _ a).mp (hallA c hc h1)
        obtain ⟨hltc, hne⟩ := List.mem_filter.mp hlt
        have hne' : lt ≠ ⟨x, true⟩ := of_decide_eq_true hne
        refine (Clause.eval_eq_true_iff c a').mpr ⟨lt, hltc, ?_⟩
        by_cases hv : lt.var = x
        · exfalso
          exact h2 (by
            rcases lt with ⟨v, s⟩
            dsimp only at hv
            subst hv
            cases s
            · exact hltc
            · exact False.elim (hne' rfl))
        · simpa [a', Lit.eval, hv] using hlta
      · rw [eval_update_of_no_var a false (hrest_noVar c h1 h2)]
        exact hrest c hc h1 h2

/-- For tautology-free formulas (no clause containing both `x` and `¬x`), `DP_x(F)` does not
mention `x`. -/
theorem cnfVars_dpEliminate_subset {n : Nat} {F : CNF n} (x : Fin n)
    (hnt : ∀ c ∈ F, ¬ ((⟨x, true⟩ : Lit n) ∈ c ∧ (⟨x, false⟩ : Lit n) ∈ c)) :
    cnfVars (dpEliminate F x) ⊆ (cnfVars F).erase x := by
  intro v hv
  obtain ⟨c, hc, hvc⟩ := mem_cnfVars.mp hv
  obtain ⟨lt, hlt, rfl⟩ := mem_clauseVars.mp hvc
  rcases List.mem_append.mp hc with hR | hS
  · obtain ⟨hcF, hcnd⟩ := List.mem_filter.mp hR
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcnd
    refine Finset.mem_erase.mpr ⟨fun hx => ?_, mem_cnfVars.mpr ⟨c, hcF, mem_clauseVars.mpr
      ⟨lt, hlt, rfl⟩⟩⟩
    rcases lt with ⟨u, s⟩
    dsimp only at hx
    subst hx
    cases s
    · exact hcnd.2 hlt
    · exact hcnd.1 hlt
  · obtain ⟨P, hP, hPx, N, hN, hNx, rfl⟩ := mem_resolventsOn.mp hS
    rcases List.mem_append.mp hlt with hA | hB
    · obtain ⟨hltP, hne⟩ := List.mem_filter.mp hA
      have hne' : lt ≠ ⟨x, true⟩ := of_decide_eq_true hne
      refine Finset.mem_erase.mpr ⟨fun hx => ?_, mem_cnfVars.mpr ⟨P, hP, mem_clauseVars.mpr
        ⟨lt, hltP, rfl⟩⟩⟩
      rcases lt with ⟨u, s⟩
      dsimp only at hx
      subst hx
      cases s
      · exact hnt P hP ⟨hPx, hltP⟩
      · exact hne' rfl
    · obtain ⟨hltN, hne⟩ := List.mem_filter.mp hB
      have hne' : lt ≠ ⟨x, false⟩ := of_decide_eq_true hne
      refine Finset.mem_erase.mpr ⟨fun hx => ?_, mem_cnfVars.mpr ⟨N, hN, mem_clauseVars.mpr
        ⟨lt, hltN, rfl⟩⟩⟩
      rcases lt with ⟨u, s⟩
      dsimp only at hx
      subst hx
      cases s
      · exact hne' rfl
      · exact hnt N hN ⟨hltN, hNx⟩

private theorem length_flatMap_map_const {α β γ : Type} (l₁ : List α) (l₂ : List β)
    (f : α → β → γ) : (l₁.flatMap fun a => l₂.map (f a)).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Exact clause count of `DP_x(F)`: `|rest| + |pos| · |neg|`. -/
theorem dpEliminate_length {n : Nat} (F : CNF n) (x : Fin n) :
    (dpEliminate F x).length =
      (restClauses F x).length + (posClauses F x).length * (negClauses F x).length := by
  have h := length_flatMap_map_const (posClauses F x) (negClauses F x) (resolventOn x)
  simp only [dpEliminate, List.length_append, Nat.add_left_cancel_iff]
  exact h

/-- For tautology-free formulas, `|F| = |rest| + |pos| + |neg|`. -/
theorem length_eq_rest_pos_neg {n : Nat} (F : CNF n) (x : Fin n)
    (hnt : ∀ c ∈ F, ¬ ((⟨x, true⟩ : Lit n) ∈ c ∧ (⟨x, false⟩ : Lit n) ∈ c)) :
    F.length = (restClauses F x).length + (posClauses F x).length + (negClauses F x).length := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      have ih' := ih (fun d hd => hnt d (List.mem_cons_of_mem c hd))
      have hc := hnt c List.mem_cons_self
      simp only [restClauses, posClauses, negClauses, List.filter_cons, List.length_cons] at ih' ⊢
      by_cases h1 : (⟨x, true⟩ : Lit n) ∈ c
      · have h2 : (⟨x, false⟩ : Lit n) ∉ c := fun h2 => hc ⟨h1, h2⟩
        simp only [h1, h2, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · by_cases h2 : (⟨x, false⟩ : Lit n) ∈ c
        · simp only [h1, h2, decide_true, decide_false, Bool.not_true, Bool.not_false,
            Bool.and_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · simp only [h1, h2, decide_true, decide_false, Bool.not_true, Bool.not_false,
            Bool.and_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega

/-- **Singular `DP` Elimination Removes a Clause:** for tautology-free `F` and a variable whose
positive literal occurs in exactly one clause, `|DP_x(F)| + 1 = |F|`. -/
theorem dpEliminate_length_singular {n : Nat} (F : CNF n) (x : Fin n)
    (hnt : ∀ c ∈ F, ¬ ((⟨x, true⟩ : Lit n) ∈ c ∧ (⟨x, false⟩ : Lit n) ∈ c))
    (hsing : posOcc F x = 1) : (dpEliminate F x).length + 1 = F.length := by
  have hpos : (posClauses F x).length = 1 := by
    rw [← hsing]
    simp only [posClauses, posOcc, List.countP_eq_length_filter]
  rw [dpEliminate_length, length_eq_rest_pos_neg F x hnt, hpos]
  omega

/-- Lift a single leaf of a tree-resolution derivation over `DP_x(F)` back to `F`: resolvent
leaves become one resolution step on `x` between the original positive and negative clauses. -/
def dpLiftLeaf {n : Nat} (F : CNF n) (x : Fin n) (c : Clause n) : TreeResTree n :=
  if decide (c ∈ restClauses F x) then .leaf c
  else
    match ((posClauses F x).flatMap fun P => (negClauses F x).filterMap fun N =>
        if resolventOn x P N = c then some (P, N) else none).head? with
    | some (P, N) => .resolve x c (.leaf P) (.leaf N)
    | none => .leaf c

/-- Replace every leaf of a tree-resolution derivation over `DP_x(F)` using `dpLiftLeaf`. -/
def dpLiftTree {n : Nat} (F : CNF n) (x : Fin n) : TreeResTree n → TreeResTree n
  | .leaf c => dpLiftLeaf F x c
  | .resolve v c l r => .resolve v c (dpLiftTree F x l) (dpLiftTree F x r)

private theorem dpLiftLeaf_spec {n : Nat} (F : CNF n) (x : Fin n) {c : Clause n}
    (hc : c ∈ dpEliminate F x) :
    (dpLiftLeaf F x c).isValid F = true ∧ (dpLiftLeaf F x c).rootClause = c ∧
      (dpLiftLeaf F x c).size ≤ 3 := by
  unfold dpLiftLeaf
  by_cases hr : c ∈ restClauses F x
  · simp only [hr, decide_true, ↓reduceIte, TreeResTree.isValid, TreeResTree.rootClause,
      TreeResTree.size]
    exact ⟨decide_eq_true (List.mem_filter.mp hr).1, trivial, by decide⟩
  · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hS : c ∈ resolventsOn F x := by
      rcases List.mem_append.mp hc with h | h
      · exact False.elim (hr h)
      · exact h
    obtain ⟨P, hP, hPx, N, hN, hNx, hcPN⟩ := mem_resolventsOn.mp hS
    have hmemL : (P, N) ∈ ((posClauses F x).flatMap fun P => (negClauses F x).filterMap fun N =>
        if resolventOn x P N = c then some (P, N) else none) := by
      refine List.mem_flatMap.mpr ⟨P, List.mem_filter.mpr ⟨hP, decide_eq_true hPx⟩, ?_⟩
      refine List.mem_filterMap.mpr ⟨N, List.mem_filter.mpr ⟨hN, decide_eq_true hNx⟩, ?_⟩
      simp [hcPN]
    cases hhd : ((posClauses F x).flatMap fun P => (negClauses F x).filterMap fun N =>
        if resolventOn x P N = c then some (P, N) else none).head? with
    | none =>
        exfalso
        rw [List.head?_eq_none_iff] at hhd
        rw [hhd] at hmemL
        cases hmemL
    | some pq =>
        obtain ⟨P', N'⟩ := pq
        have hmem' := List.mem_of_mem_head? hhd
        obtain ⟨P₁, hP₁, hrest⟩ := List.mem_flatMap.mp hmem'
        obtain ⟨N₁, hN₁, hsome⟩ := List.mem_filterMap.mp hrest
        by_cases heq : resolventOn x P₁ N₁ = c
        · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
          obtain ⟨rfl, rfl⟩ := hsome
          obtain ⟨hP₁F, hP₁x⟩ := List.mem_filter.mp hP₁
          obtain ⟨hN₁F, hN₁x⟩ := List.mem_filter.mp hN₁
          refine ⟨?_, rfl, by simp [TreeResTree.size]⟩
          simp only [TreeResTree.isValid, TreeResTree.rootClause, Bool.and_eq_true,
            decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨⟨⟨hP₁F, hN₁F⟩, hP₁x⟩, hN₁x⟩, ?_⟩, ?_⟩
          · intro lt hlt
            by_cases h : lt = ⟨x, true⟩
            · exact Or.inl h
            · right
              rw [← heq]
              exact List.mem_append_left _ (List.mem_filter.mpr ⟨hlt, decide_eq_true h⟩)
          · intro lt hlt
            by_cases h : lt = ⟨x, false⟩
            · exact Or.inl h
            · right
              rw [← heq]
              exact List.mem_append_right _ (List.mem_filter.mpr ⟨hlt, decide_eq_true h⟩)
        · simp [heq] at hsome

private theorem dpLiftTree_spec {n : Nat} (F : CNF n) (x : Fin n) (t : TreeResTree n)
    (ht : t.isValid (dpEliminate F x) = true) :
    (dpLiftTree F x t).isValid F = true ∧ (dpLiftTree F x t).rootClause = t.rootClause ∧
      (dpLiftTree F x t).size ≤ 3 * t.size := by
  induction t with
  | leaf c =>
      obtain ⟨h1, h2, h3⟩ := dpLiftLeaf_spec F x (of_decide_eq_true ht)
      exact ⟨h1, h2, by simp only [dpLiftTree, TreeResTree.size]; omega⟩
  | resolve v c l r ihL ihR =>
      simp only [TreeResTree.isValid, Bool.and_eq_true] at ht
      obtain ⟨⟨⟨⟨⟨hvL, hvR⟩, hT⟩, hF⟩, hsL⟩, hsR⟩ := ht
      obtain ⟨hl1, hl2, hl3⟩ := ihL hvL
      obtain ⟨hr1, hr2, hr3⟩ := ihR hvR
      refine ⟨?_, rfl, ?_⟩
      · simp only [dpLiftTree, TreeResTree.isValid, Bool.and_eq_true, hl2, hr2]
        exact ⟨⟨⟨⟨⟨hl1, hr1⟩, hT⟩, hF⟩, hsL⟩, hsR⟩
      · simp only [dpLiftTree, TreeResTree.size]
        omega

/-- **Tree-Resolution Lift through `DP` Elimination:** every tree-resolution refutation of
`DP_x(F)` of size `s` yields a tree-resolution refutation of `F` of size at most `3 * s`. -/
theorem dpEliminate_treeRes_lift {n : Nat} {F : CNF n} (x : Fin n)
    (p : TreeResProof (dpEliminate F x)) :
    ∃ p' : TreeResProof F, p'.tree.size ≤ 3 * p.tree.size := by
  obtain ⟨h1, h2, h3⟩ := dpLiftTree_spec F x p.tree p.valid
  exact ⟨⟨dpLiftTree F x p.tree, h1, h2.trans p.root_nil⟩, h3⟩

end PNP.DeficiencyMUAndTreeResUB
