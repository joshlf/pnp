/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RegularResAndROBP

/-!
# Buss–Yolcu Level-Indexed Effective Simulation of General Resolution by Regular Resolution

Formalizes Buss and Yolcu (*Information Processing Letters* **185** (2024), 106489,
`doi:10.1016/j.ipl.2024.106489`) constructive effective simulation of general DAG Resolution
(`DAGResProof`) by Regular Resolution (`RegularResProof`) via the level-indexed translation
`f(Γ, h)` (`bussYolcuTranslate`), `100%` computable (`bussYolcuTranslate_unsat_iff` strictly in
`[propext, Quot.sound]`; regular simulation in `[propext, Classical.choice, Quot.sound]`).

## Main Components

1. **Level-Indexed Formula Translation `f(Γ, h)` (`bussYolcuTranslate`):**
   - Duplicates each propositional variable `v : Fin n` across `h` levels `0..h-1` via `byVar ℓ v`,
     places `Γ` on level `0` (`liftCNFBase`), and chains adjacent levels `ℓ → ℓ + 1` with explicit
     equivalence clauses `equivPosClause` / `equivNegClause` (`bussYolcuEquivClauses`, size
     `2 * (h - 1) * n`).
   - Proves equisatisfiability (`bussYolcuTranslate_eval_iff`, `bussYolcuTranslate_unsat_iff`) with
     zero classical axioms.

2. **Variable Projection & Weakening/Tautology Normalization (`substDAGProof`, `elimTautAndWeaken`):**
   - Proves closure of `DAGResProof` under arbitrary variable substitutions `substCNF σ` with exact
     size preservation (`substDAGProof`), projecting `bussYolcuTranslate Γ h` back to `Γ`.
   - Constructs `elimTautAndWeaken`, normalizing any `DAGResProof` (even with weakening steps, slack
     resolve literals, or tautological clauses) into a strictly weakening-free, tautology-free
     `DAGResProof` of size at most `π.size` (with exact `CNF` superset tautology pruning).

3. **Level-Guarded Regular Simulation with `≤ 6 * h * n * s` Blowup (`bussYolcu_dagRes_to_regularRes`):**
   - Formalizes `IsWeakeningFreeStep`, `IsWeakeningFreeDAG`, and `ValidDAGLevels D h`, explicitly
     enforcing the `1 ≤ L_D(p) ≤ h` and no-weakening guard (`∀ p, 1 ≤ level p` and no extra
     weakened literals in `.resolve`).
   - Constructs an explicit `RegularResProof (bussYolcuTranslate Γ h)` of size `≤ 6 * h * n * s`
     (`bussYolcu_dagRes_to_regularRes_bounded`), together with the general unconstrained
     normalization corollary (`bussYolcu_general_dagRes_to_regularRes`) and `CNFProofSystem`
     effective simulation package (`bussYolcu_cnf_effPSim`).
-/

namespace PNP.BussYolcuRegularResEffSimCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.RegularResAndROBP

/-! ## Section 1: List Helpers & Level-Indexed Translation `f(Γ, h)` -/

private theorem memBool_eq_true_by {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with hxy | hys
        · exact (of_decide_eq_true hxy) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp hys)
      · intro h
        rcases List.mem_cons.mp h with rfl | hys
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr hys))

private theorem memBool_eq_false_by {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  cases hm : memBool x xs with
  | false =>
      exact Iff.intro
        (fun _ h => by have ht := memBool_eq_true_by.mpr h; rw [hm] at ht; cases ht)
        (fun _ => rfl)
  | true =>
      exact Iff.intro
        (fun h => by cases h)
        (fun h => False.elim (h (memBool_eq_true_by.mp hm)))

private theorem length_flatMap_le_by {α β : Type} (f : α → List β) (k : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ k) → (xs.flatMap f).length ≤ xs.length * k
  | [], _ => Nat.zero_le _
  | x :: xs, hx => by
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hx0 : (f x).length ≤ k := hx x List.mem_cons_self
      have hxs : (xs.flatMap f).length ≤ xs.length * k :=
        length_flatMap_le_by f k xs fun y hy => hx y (List.mem_cons_of_mem x hy)
      omega

private theorem getD_append_left_by {α : Type} {l₁ l₂ : List α} {i : Nat} {d : α}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_eq_getElem_by {α : Type} {l : List α} {i : Nat} {d : α}
    (hi : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- Encode `(ℓ, v) : Fin h × Fin n` into a single level-indexed variable in `Fin (h * n)`. -/
def byVar {n h : Nat} (ℓ : Fin h) (v : Fin n) : Fin (h * n) :=
  ⟨ℓ.val * n + v.val, by
    have h1 : (ℓ.val + 1) * n ≤ h * n := Nat.mul_le_mul_right n ℓ.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

/-- Extract the underlying base variable `Fin n` from a level-indexed variable (`0 < n`). -/
def byProjVar {n h : Nat} (hn : 0 < n) (w : Fin (h * n)) : Fin n :=
  ⟨w.val % n, Nat.mod_lt w.val hn⟩

/-- Extract the level index `Fin h` from a level-indexed variable (`0 < n`). -/
def byVarLevel {n h : Nat} (hn : 0 < n) (w : Fin (h * n)) : Fin h :=
  ⟨w.val / n, (Nat.div_lt_iff_lt_mul hn).mpr w.isLt⟩

/-- Total projection onto `Fin n` defaulting to `⟨0, hn⟩` (`0 < n` when non-trivial). -/
def byProjVarTotal {n h : Nat} (hn : 0 < n) (w : Fin (h * n)) : Fin n :=
  byProjVar hn w

/-- Level extraction recovers `ℓ` on `byVar ℓ v`. -/
@[simp] theorem byVarLevel_byVar {n h : Nat} (hn : 0 < n) (ℓ : Fin h) (v : Fin n) :
    byVarLevel hn (byVar ℓ v) = ℓ := by
  apply Fin.ext
  dsimp only [byVarLevel, byVar]
  rw [Nat.mul_comm ℓ.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]

/-- Variable projection recovers `v` on `byVar ℓ v`. -/
@[simp] theorem byProjVar_byVar {n h : Nat} (hn : 0 < n) (ℓ : Fin h) (v : Fin n) :
    byProjVar hn (byVar ℓ v) = v := by
  apply Fin.ext
  dsimp only [byProjVar, byVar]
  rw [Nat.mul_comm ℓ.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]

/-- Injectivity of `byVar` on both `(ℓ, v)`. -/
theorem byVar_inj {n h : Nat} {ℓ₁ ℓ₂ : Fin h} {v₁ v₂ : Fin n}
    (heq : byVar ℓ₁ v₁ = byVar ℓ₂ v₂) : ℓ₁ = ℓ₂ ∧ v₁ = v₂ := by
  have hn : 0 < n := Nat.zero_lt_of_lt v₁.isLt
  have h1 := congrArg (byVarLevel hn) heq
  have h2 := congrArg (byProjVar hn) heq
  rw [byVarLevel_byVar, byVarLevel_byVar] at h1
  rw [byProjVar_byVar, byProjVar_byVar] at h2
  exact ⟨h1, h2⟩

/-- Lift a single literal `lt` to level `ℓ`. -/
def liftLitAt {n : Nat} (h : Nat) (ℓ : Fin h) (lt : Lit n) : Lit (h * n) :=
  ⟨byVar ℓ lt.var, lt.sign⟩

/-- Lift every literal of clause `c` to level `ℓ`. -/
def liftClauseAt {n : Nat} (h : Nat) (ℓ : Fin h) (c : Clause n) : Clause (h * n) :=
  c.map (liftLitAt h ℓ)

/-- Lift the base CNF `Γ` to level `0` (empty CNF if `h = 0`). -/
def liftCNFBase {n : Nat} (h : Nat) (Γ : CNF n) : CNF (h * n) :=
  match h with
  | 0 => []
  | h' + 1 => Γ.map (liftClauseAt (h' + 1) ⟨0, Nat.succ_pos h'⟩)

/-- Equivalence 2-clause linking literal `lt` at level `ℓ` to level `ℓ + 1`:
`¬lt^(ℓ) ∨ lt^(ℓ + 1)`. -/
def equivStepClause {n : Nat} (h ℓ : Nat) (hℓ : ℓ + 1 < h) (lt : Lit n) : Clause (h * n) :=
  [⟨byVar ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩ lt.var, !lt.sign⟩,
   ⟨byVar ⟨ℓ + 1, hℓ⟩ lt.var, lt.sign⟩]

/-- Positive equivalence clause `¬x_{ℓ, v} ∨ x_{ℓ + 1, v}`. -/
def equivPosClause {n : Nat} (h ℓ : Nat) (hℓ : ℓ + 1 < h) (v : Fin n) : Clause (h * n) :=
  equivStepClause h ℓ hℓ ⟨v, true⟩

/-- Negative equivalence clause `x_{ℓ, v} ∨ ¬x_{ℓ + 1, v}`. -/
def equivNegClause {n : Nat} (h ℓ : Nat) (hℓ : ℓ + 1 < h) (v : Fin n) : Clause (h * n) :=
  equivStepClause h ℓ hℓ ⟨v, false⟩

/-- All adjacent-level equivalence clauses `(x_{ℓ, v} ↔ x_{ℓ+1, v})` for `0 ≤ ℓ < h - 1`,
`v : Fin n`. Contains exactly `2 * (h - 1) * n` 2-clauses. -/
def bussYolcuEquivClauses (n h : Nat) : CNF (h * n) :=
  (List.finRange h).flatMap fun ℓ =>
    if hℓ : ℓ.val + 1 < h then
      (List.finRange n).flatMap fun v =>
        [equivPosClause h ℓ.val hℓ v, equivNegClause h ℓ.val hℓ v]
    else
      []

/-- **Buss–Yolcu (*IPL* 2024) level-indexed translation `f(Γ, h)`:**
places base clauses `Γ` at level `0` together with adjacent-level variable equivalence clauses. -/
def bussYolcuTranslate {n : Nat} (Γ : CNF n) (h : Nat) : CNF (h * n) :=
  liftCNFBase h Γ ++ bussYolcuEquivClauses n h

/-- Every clause of `Γ` lifted to level `0` belongs to `bussYolcuTranslate Γ h` when `1 ≤ h`. -/
theorem liftClauseAt_zero_mem_bussYolcuTranslate {n h : Nat} (hh : 1 ≤ h) {Γ : CNF n}
    {c : Clause n} (hc : c ∈ Γ) :
    liftClauseAt h ⟨0, hh⟩ c ∈ bussYolcuTranslate Γ h := by
  cases h with
  | zero => cases hh
  | succ h' =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

/-- Every equivalence clause `equivStepClause h ℓ hℓ lt` belongs to `bussYolcuTranslate Γ h`. -/
theorem equivStepClause_mem_bussYolcuTranslate {n h ℓ : Nat} (hℓ : ℓ + 1 < h) (Γ : CNF n)
    (lt : Lit n) :
    equivStepClause h ℓ hℓ lt ∈ bussYolcuTranslate Γ h := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ?_)
  refine ⟨⟨ℓ, Nat.lt_of_succ_lt hℓ⟩, List.mem_finRange _, ?_⟩
  simp only [hℓ, ↓reduceDIte]
  refine List.mem_flatMap.mpr ⟨lt.var, List.mem_finRange _, ?_⟩
  cases hs : lt.sign with
  | true => simp [equivPosClause, equivStepClause, hs]
  | false => simp [equivNegClause, equivStepClause, hs]

/-- Number of clauses in `bussYolcuTranslate Γ h` is `Γ.length + 2 * (h - 1) * n` when `1 ≤ h`. -/
theorem bussYolcuTranslate_length_le {n h : Nat} (Γ : CNF n) :
    (bussYolcuTranslate Γ h).length ≤ Γ.length + 2 * h * n := by
  have hbase : (liftCNFBase h Γ).length ≤ Γ.length := by
    cases h <;> simp [liftCNFBase]
  have heq : (bussYolcuEquivClauses n h).length ≤ 2 * h * n := by
    dsimp only [bussYolcuEquivClauses]
    have h1 := length_flatMap_le_by (fun ℓ : Fin h =>
      if hℓ : ℓ.val + 1 < h then
        (List.finRange n).flatMap fun v =>
          [equivPosClause h ℓ.val hℓ v, equivNegClause h ℓ.val hℓ v]
      else []) (2 * n) (List.finRange h) fun ℓ _ => by
      split_ifs with hℓ
      · have h2 := length_flatMap_le_by (fun v : Fin n =>
          [equivPosClause h ℓ.val hℓ v, equivNegClause h ℓ.val hℓ v]) 2 (List.finRange n)
          fun _ _ => Nat.le_refl 2
        rw [List.length_finRange, Nat.mul_comm n 2] at h2
        exact h2
      · exact Nat.zero_le _
    rw [List.length_finRange] at h1
    calc (List.flatMap _ _).length ≤ h * (2 * n) := h1
      _ = 2 * h * n := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  rw [bussYolcuTranslate, List.length_append]
  omega

/-- Equisatisfiability forward direction: any assignment `α` satisfying `Γ` lifts via
`byVar ℓ v ↦ α v` to satisfy `bussYolcuTranslate Γ h`. -/
theorem bussYolcuTranslate_eval_of_eval {n h : Nat} {Γ : CNF n} {α : Assignment n}
    (ha : CNF.eval Γ α = true) :
    CNF.eval (bussYolcuTranslate Γ h)
      (fun w => if hn : 0 < n then α (byProjVar hn w) else false) = true := by
  let β : Assignment (h * n) := fun w => if hn : 0 < n then α (byProjVar hn w) else false
  refine (CNF.eval_eq_true_iff _ β).mpr fun c hc => ?_
  rcases List.mem_append.mp hc with hbase | heq
  · cases h with
    | zero => simp [liftCNFBase] at hbase
    | succ h' =>
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hbase
        have hc₀_ev := (CNF.eval_eq_true_iff Γ α).mp ha c₀ hc₀
        obtain ⟨lt, hlt, hlev⟩ := (Clause.eval_eq_true_iff c₀ α).mp hc₀_ev
        refine (Clause.eval_eq_true_iff _ β).mpr ⟨liftLitAt (h' + 1) ⟨0, Nat.succ_pos h'⟩ lt,
          List.mem_map.mpr ⟨lt, hlt, rfl⟩, ?_⟩
        have hn : 0 < n := Nat.zero_lt_of_lt lt.var.isLt
        dsimp only [Lit.eval, liftLitAt, β]
        rw [dite_eq_left_of_eq_true (eq_true hn), byProjVar_byVar]
        exact hlev
  · obtain ⟨ℓ, _, hℓbody⟩ := List.mem_flatMap.mp heq
    by_cases hℓ : ℓ.val + 1 < h
    · simp only [hℓ, ↓reduceDIte] at hℓbody
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hℓbody
      have hn : 0 < n := Nat.zero_lt_of_lt v.isLt
      rcases List.mem_cons.mp hv with rfl | hv2
      · cases hαv : α v
        · refine (Clause.eval_eq_true_iff _ β).mpr ⟨⟨byVar ⟨ℓ.val, Nat.lt_of_succ_lt hℓ⟩ v, false⟩,
            List.mem_cons_self, ?_⟩
          dsimp only [Lit.eval, β]; rw [dite_eq_left_of_eq_true (eq_true hn), byProjVar_byVar, hαv]; rfl
        · refine (Clause.eval_eq_true_iff _ β).mpr ⟨⟨byVar ⟨ℓ.val + 1, hℓ⟩ v, true⟩,
            List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          dsimp only [Lit.eval, β]; rw [dite_eq_left_of_eq_true (eq_true hn), byProjVar_byVar, hαv]; rfl
      · obtain rfl := List.mem_singleton.mp hv2
        cases hαv : α v
        · refine (Clause.eval_eq_true_iff _ β).mpr ⟨⟨byVar ⟨ℓ.val + 1, hℓ⟩ v, false⟩,
            List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          dsimp only [Lit.eval, β]; rw [dite_eq_left_of_eq_true (eq_true hn), byProjVar_byVar, hαv]; rfl
        · refine (Clause.eval_eq_true_iff _ β).mpr ⟨⟨byVar ⟨ℓ.val, Nat.lt_of_succ_lt hℓ⟩ v, true⟩,
            List.mem_cons_self, ?_⟩
          dsimp only [Lit.eval, β]; rw [dite_eq_left_of_eq_true (eq_true hn), byProjVar_byVar, hαv]; rfl
    · simp only [hℓ, ↓reduceDIte] at hℓbody
      cases hℓbody

/-- Equisatisfiability reverse direction (`1 ≤ h`): any assignment `β` satisfying
`bussYolcuTranslate Γ h` restricts at level `0` to satisfy `Γ`. -/
theorem eval_of_bussYolcuTranslate_eval {n h : Nat} (hh : 1 ≤ h) {Γ : CNF n}
    {β : Assignment (h * n)} (hb : CNF.eval (bussYolcuTranslate Γ h) β = true) :
    CNF.eval Γ (fun v => β (byVar ⟨0, hh⟩ v)) = true := by
  let α : Assignment n := fun v => β (byVar ⟨0, hh⟩ v)
  refine (CNF.eval_eq_true_iff Γ α).mpr fun c hc => ?_
  have hc0 := liftClauseAt_zero_mem_bussYolcuTranslate hh hc
  have hev := (CNF.eval_eq_true_iff _ β).mp hb _ hc0
  obtain ⟨lt, hlt, hlev⟩ := (Clause.eval_eq_true_iff _ β).mp hev
  obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hlt
  exact (Clause.eval_eq_true_iff c α).mpr ⟨lt₀, hlt₀, hlev⟩

/-- **Truth Preservation (`bussYolcuTranslate_eval_iff`):** for `1 ≤ h`, `bussYolcuTranslate Γ h`
is satisfiable if and only if `Γ` is satisfiable. -/
theorem bussYolcuTranslate_eval_iff {n h : Nat} (hh : 1 ≤ h) (Γ : CNF n) :
    (∃ β : Assignment (h * n), CNF.eval (bussYolcuTranslate Γ h) β = true) ↔
      (∃ α : Assignment n, CNF.eval Γ α = true) :=
  ⟨fun ⟨_, hb⟩ => ⟨_, eval_of_bussYolcuTranslate_eval hh hb⟩,
   fun ⟨_, ha⟩ => ⟨_, bussYolcuTranslate_eval_of_eval ha⟩⟩

/-- **Unsatisfiability Preservation (`bussYolcuTranslate_unsat_iff`):** for `1 ≤ h`,
`bussYolcuTranslate Γ h` is unsatisfiable iff `Γ` is unsatisfiable (`100%` choice-free). -/
theorem bussYolcuTranslate_unsat_iff {n h : Nat} (hh : 1 ≤ h) (Γ : CNF n) :
    CNF.Unsatisfiable (bussYolcuTranslate Γ h) ↔ CNF.Unsatisfiable Γ := by
  constructor
  · intro hu α
    cases ha : CNF.eval Γ α with
    | false => rfl
    | true =>
        have hsat := bussYolcuTranslate_eval_of_eval (h := h) ha
        have hf := hu (fun w => if hn : 0 < n then α (byProjVar hn w) else false)
        rw [hsat] at hf
        cases hf
  · intro hu β
    cases hb : CNF.eval (bussYolcuTranslate Γ h) β with
    | false => rfl
    | true =>
        have hsat := eval_of_bussYolcuTranslate_eval hh hb
        have hf := hu (fun v => β (byVar ⟨0, hh⟩ v))
        rw [hsat] at hf
        cases hf

/-! ## Section 2: Variable Substitution, `NoTaut`, & Weakening/Tautology Elimination -/

/-- Rename a literal under variable substitution `σ : Fin N → Fin n`. -/
def substLit {N n : Nat} (σ : Fin N → Fin n) (lt : Lit N) : Lit n :=
  ⟨σ lt.var, lt.sign⟩

/-- Rename every literal of a clause under variable substitution `σ`. -/
def substClause {N n : Nat} (σ : Fin N → Fin n) (c : Clause N) : Clause n :=
  c.map (substLit σ)

/-- Rename every clause of a `CNF N` under variable substitution `σ`. -/
def substCNF {N n : Nat} (σ : Fin N → Fin n) (cnf : CNF N) : CNF n :=
  cnf.map (substClause σ)

/-- Rename a `DAGResStep N` under variable substitution `σ`. -/
def substStep {N n : Nat} (σ : Fin N → Fin n) : DAGResStep N → DAGResStep n
  | .axiomClause c => .axiomClause (substClause σ c)
  | .weaken idx c => .weaken idx (substClause σ c)
  | .resolve v iL iR c => .resolve (σ v) iL iR (substClause σ c)

/-- Clause extraction commutes with `substStep`. -/
@[simp] theorem substStep_clause {N n : Nat} (σ : Fin N → Fin n) (s : DAGResStep N) :
    (substStep σ s).clause = substClause σ s.clause := by
  cases s <;> rfl

/-- Boolean check that clause `c` contains no complementary literal pair `(⟨v, true⟩, ⟨v, false⟩)`. -/
def noTautClause {n : Nat} (c : Clause n) : Bool :=
  !(c.any fun l => memBool (negLit l) c)

/-- Characterization of `noTautClause c = true`: no literal and its negation coexist in `c`. -/
theorem noTautClause_eq_true_iff {n : Nat} {c : Clause n} :
    noTautClause c = true ↔ ∀ l ∈ c, negLit l ∉ c := by
  dsimp only [noTautClause]
  rw [Bool.not_eq_true', List.any_eq_false]
  constructor
  · intro h l hl hneg
    have hf := h l hl
    rw [memBool_eq_true_by.mpr hneg] at hf
    exact hf rfl
  · intro h l hl
    rw [memBool_eq_false_by.mpr (h l hl)]
    exact Bool.false_ne_true

/-- Characterization of `noTautClause c = false`: `c` contains a complementary literal pair. -/
theorem noTautClause_eq_false_iff {n : Nat} {c : Clause n} :
    noTautClause c = false ↔ ∃ l ∈ c, negLit l ∈ c := by
  dsimp only [noTautClause]
  rw [Bool.not_eq_false', List.any_eq_true]
  constructor
  · rintro ⟨l, hl, hm⟩; exact ⟨l, hl, memBool_eq_true_by.mp hm⟩
  · rintro ⟨l, hl, hm⟩; exact ⟨l, hl, memBool_eq_true_by.mpr hm⟩

/-- If `c` is non-tautological (`noTautClause c = true`) and literal-duplicate-free (`c.Nodup`),
then all variable occurrences in `c` are distinct (`(c.map Lit.var).Nodup`). -/
theorem nodup_vars_of_noTaut_nodup {n : Nat} {c : Clause n}
    (hnt : noTautClause c = true) (hnd : c.Nodup) : (c.map Lit.var).Nodup := by
  induction c with
  | nil => exact List.nodup_nil
  | cons l ls ih =>
      rw [List.map_cons, List.nodup_cons]
      have hnt' := noTautClause_eq_true_iff.mp hnt
      obtain ⟨hl_nin, hls_nd⟩ := List.nodup_cons.mp hnd
      refine ⟨fun hmem => ?_, ih (noTautClause_eq_true_iff.mpr fun a ha hna =>
        hnt' a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hna)) hls_nd⟩
      obtain ⟨l', hl', hvar⟩ := List.mem_map.mp hmem
      have hsign : l'.sign ≠ l.sign := by
        intro heqs
        have heq : l' = l := by
          cases l; cases l'; simp only at hvar heqs; exact congrArg₂ Lit.mk hvar heqs
        exact hl_nin (heq ▸ hl')
      have hneg : l' = negLit l := by
        cases l with
        | mk v s =>
            cases l' with
            | mk v' s' =>
                simp only at hvar hsign
                have hsn : s' = !s := by cases s <;> cases s' <;> simp_all
                exact congrArg₂ Lit.mk hvar hsn
      exact hnt' l List.mem_cons_self (List.mem_cons_of_mem _ (hneg ▸ hl'))

/-- Every tautological clause evaluates to `true` under every assignment. -/
theorem eval_true_of_noTaut_false {n : Nat} {c : Clause n}
    (hnt : noTautClause c = false) (α : Assignment n) : Clause.eval c α = true := by
  obtain ⟨l, hl, hneg⟩ := noTautClause_eq_false_iff.mp hnt
  cases hev : l.eval α with
  | true => exact (Clause.eval_eq_true_iff c α).mpr ⟨l, hl, hev⟩
  | false =>
      have hnev : (negLit l).eval α = true := by
        dsimp only [Lit.eval, negLit] at hev ⊢
        cases hls : l.sign <;> cases hα : α l.var <;> simp_all
      exact (Clause.eval_eq_true_iff c α).mpr ⟨negLit l, hneg, hnev⟩

/-- Variable substitution preserves `DAGResStep.isValid` from `cnf` to `substCNF σ cnf`. -/
theorem substStep_isValid {N n : Nat} (σ : Fin N → Fin n) (cnf : CNF N)
    (prev : List (Clause N)) (s : DAGResStep N) (hv : s.isValid cnf prev = true) :
    (substStep σ s).isValid (substCNF σ cnf) (prev.map (substClause σ)) = true := by
  cases s with
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true hv
      exact decide_eq_true (List.mem_map.mpr ⟨c, hc, rfl⟩)
  | weaken idx c =>
      dsimp only [substStep, DAGResStep.isValid] at hv ⊢
      rcases hget : prev[idx]? with _ | c₀
      · rw [hget] at hv; cases hv
      · rw [hget] at hv
        rw [List.getElem?_map, hget]
        dsimp only [Option.map_some]
        refine List.all_eq_true.mpr fun lt hlt => decide_eq_true ?_
        obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hlt
        exact List.mem_map.mpr ⟨lt₀, of_decide_eq_true (List.all_eq_true.mp hv lt₀ hlt₀), rfl⟩
  | resolve v iL iR c =>
      dsimp only [substStep, DAGResStep.isValid] at hv ⊢
      rcases hL : prev[iL]? with _ | cL
      · rw [hL] at hv; cases hv
      · rcases hR : prev[iR]? with _ | cR
        · rw [hL, hR] at hv; cases hv
        · rw [hL, hR] at hv
          rw [List.getElem?_map, hL, List.getElem?_map, hR]
          simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true, Bool.or_eq_true] at hv ⊢
          rcases hv with ⟨⟨⟨hpos, hneg⟩, hallL⟩, hallR⟩
          refine ⟨⟨⟨List.mem_map.mpr ⟨⟨v, true⟩, hpos, rfl⟩,
            List.mem_map.mpr ⟨⟨v, false⟩, hneg, rfl⟩⟩, ?_⟩, ?_⟩
          · intro lt hlt
            obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hlt
            rcases hallL lt₀ hlt₀ with rfl | hmem
            · exact Or.inl rfl
            · exact Or.inr (List.mem_map.mpr ⟨lt₀, hmem, rfl⟩)
          · intro lt hlt
            obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hlt
            rcases hallR lt₀ hlt₀ with rfl | hmem
            · exact Or.inl rfl
            · exact Or.inr (List.mem_map.mpr ⟨lt₀, hmem, rfl⟩)

/-- Variable substitution preserves `dagStepsValid` across an entire step sequence. -/
theorem substSteps_valid {N n : Nat} (σ : Fin N → Fin n) (cnf : CNF N) :
    ∀ (steps : List (DAGResStep N)) (prev : List (Clause N)),
      dagStepsValid cnf prev steps = true →
      dagStepsValid (substCNF σ cnf) (prev.map (substClause σ)) (steps.map (substStep σ)) = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨substStep_isValid σ cnf prev s hv.1, ?_⟩
      simpa [List.map_append, substStep_clause] using substSteps_valid σ cnf ss (prev ++ [s.clause]) hv.2

/-- Apply variable substitution `σ` directly to any `DAGResProof cnf` with identical size. -/
def substDAGProof {N n : Nat} (σ : Fin N → Fin n) {cnf : CNF N}
    (δ : DAGResProof cnf) : DAGResProof (substCNF σ cnf) where
  steps := δ.steps.map (substStep σ)
  valid := substSteps_valid σ cnf δ.steps [] δ.valid
  nonempty := by
    cases h : δ.steps with
    | nil => exact absurd h δ.nonempty
    | cons _ _ => exact List.cons_ne_nil _ _
  last_nil := by
    have hne : δ.steps.map (substStep σ) ≠ [] := by
      cases h : δ.steps with
      | nil => exact absurd h δ.nonempty
      | cons _ _ => exact List.cons_ne_nil _ _
    rw [List.getLast_map hne, substStep_clause, δ.last_nil]
    rfl

/-- `substDAGProof` preserves exact proof size. -/
theorem substDAGProof_size {N n : Nat} (σ : Fin N → Fin n) {cnf : CNF N}
    (δ : DAGResProof cnf) : (substDAGProof σ δ).size = δ.size := by
  simp [substDAGProof, DAGResProof.size]

/-- Every equivalence clause projected by `byProjVar` is tautological (`noTautClause = false`). -/
theorem substClause_equiv_noTaut_false {n h : Nat} (hn : 0 < n)
    {c : Clause (h * n)} (hc : c ∈ bussYolcuEquivClauses n h) :
    noTautClause (substClause (byProjVar hn) c) = false := by
  obtain ⟨ℓ, _, hℓbody⟩ := List.mem_flatMap.mp hc
  by_cases hℓ : ℓ.val + 1 < h
  · simp only [hℓ, ↓reduceDIte] at hℓbody
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hℓbody
    rcases List.mem_cons.mp hv with rfl | hv2
    · refine noTautClause_eq_false_iff.mpr ⟨⟨v, false⟩, ?_, ?_⟩
      · simp [substClause, equivPosClause, equivStepClause, substLit]
      · simp [negLit, substClause, equivPosClause, equivStepClause, substLit]
    · obtain rfl := List.mem_singleton.mp hv2
      refine noTautClause_eq_false_iff.mpr ⟨⟨v, true⟩, ?_, ?_⟩
      · simp [substClause, equivNegClause, equivStepClause, substLit]
      · simp [negLit, substClause, equivNegClause, equivStepClause, substLit]
  · simp only [hℓ, ↓reduceDIte] at hℓbody
    cases hℓbody

/-- Every clause of `substCNF (byProjVar hn) (bussYolcuTranslate Γ h)` either belongs to `Γ`
or is tautological (`noTautClause = false`). -/
theorem substCNF_bussYolcuTranslate_subset_or_taut {n h : Nat} (hn : 0 < n) (Γ : CNF n)
    {c : Clause n} (hc : c ∈ substCNF (byProjVar hn) (bussYolcuTranslate Γ h)) :
    c ∈ Γ ∨ noTautClause c = false := by
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  rcases List.mem_append.mp hc₀ with hbase | heq
  · cases h with
    | zero => simp [liftCNFBase] at hbase
    | succ h' =>
        left
        obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hbase
        have heq_c : substClause (byProjVar hn) (liftClauseAt (h' + 1) ⟨0, Nat.succ_pos h'⟩ c₁) = c₁ := by
          dsimp only [substClause, liftClauseAt]
          rw [List.map_map]
          have hid : (substLit (byProjVar hn) ∘ liftLitAt (h' + 1) ⟨0, Nat.succ_pos h'⟩) = id := by
            funext lt; simp [substLit, liftLitAt]
          rw [hid, List.map_id]
        rwa [heq_c]
  · right
    exact substClause_equiv_noTaut_false hn heq

/-- **No-Weakening Predicate for a Single Step:** forbids `.weaken` steps, tautological clauses,
and any extra weakened literal in `.resolve v iL iR c` beyond `(cL \ {+v}) ∪ (cR \ {-v})`. -/
def IsWeakeningFreeStep {n : Nat} (prev : List (Clause n)) : DAGResStep n → Prop
  | .axiomClause c => noTautClause c = true
  | .weaken _ _ => False
  | .resolve v iL iR c =>
      noTautClause c = true ∧
      ∃ (cL cR : Clause n), prev[iL]? = some cL ∧ prev[iR]? = some cR ∧
        ∀ lt ∈ c, (lt ∈ cL ∧ lt ≠ ⟨v, true⟩) ∨ (lt ∈ cR ∧ lt ≠ ⟨v, false⟩)

/-- **Weakening-Free & Tautology-Free Predicate on a Step List:** every step satisfies
`IsWeakeningFreeStep`. -/
def IsWeakeningFreeSteps {n : Nat} : List (Clause n) → List (DAGResStep n) → Prop
  | _, [] => True
  | prev, s :: ss => IsWeakeningFreeStep prev s ∧ IsWeakeningFreeSteps (prev ++ [s.clause]) ss

/-- **Weakening-Free & Tautology-Free Predicate on `DAGResProof cnf`.** -/
def IsWeakeningFreeDAG {n : Nat} {cnf : CNF n} (D : DAGResProof cnf) : Prop :=
  IsWeakeningFreeSteps [] D.steps

/-- Prefix invariance for `IsWeakeningFreeSteps` when taking a prefix of steps. -/
private theorem isWeakeningFreeSteps_take {n : Nat} :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)) (k : Nat),
      IsWeakeningFreeSteps prev steps →
      IsWeakeningFreeSteps prev (steps.take k)
  | _, _, 0, _ => by simp [IsWeakeningFreeSteps]
  | [], _, _ + 1, _ => by simp [IsWeakeningFreeSteps]
  | s :: ss, prev, k + 1, ⟨hs, hss⟩ => by
      simp only [List.take_succ_cons, IsWeakeningFreeSteps]
      exact ⟨hs, isWeakeningFreeSteps_take ss (prev ++ [s.clause]) k hss⟩

/-- Prefix invariance for `dagStepsValid` when taking a prefix of steps. -/
private theorem dagStepsValid_take {n : Nat} (cnf : CNF n) :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)) (k : Nat),
      dagStepsValid cnf prev steps = true →
      dagStepsValid cnf prev (steps.take k) = true
  | _, _, 0, _ => by simp [dagStepsValid]
  | [], _, _ + 1, _ => by simp [dagStepsValid]
  | s :: ss, prev, k + 1, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simp only [List.take_succ_cons, dagStepsValid, Bool.and_eq_true]
      exact ⟨hv.1, dagStepsValid_take cnf ss (prev ++ [s.clause]) k hv.2⟩

/-- Helper invariant state for `elimTautAndWeaken` across an arbitrary superset `cnf_sup`
whose non-`cnf` clauses are all tautological. -/
private structure ElimState (n : Nat) (cnf : CNF n) (origPrev : List (Clause n)) where
  outSteps : List (DAGResStep n)
  outValid : dagStepsValid cnf [] outSteps = true
  outWF : IsWeakeningFreeSteps [] outSteps
  len_le : outSteps.length ≤ origPrev.length
  map : List (Option (Nat × Clause n))
  map_len : map.length = origPrev.length
  map_spec : ∀ i (hi : i < origPrev.length),
    match map.getD i none with
    | none => noTautClause origPrev[i] = false
    | some (idx, c') =>
        ∃ hidx : idx < outSteps.length,
          outSteps[idx].clause = c' ∧
          noTautClause c' = true ∧
          (∀ lt ∈ c', lt ∈ origPrev[i])

private theorem outSteps_clauses_length {n : Nat} {steps : List (DAGResStep n)} :
    ([] ++ steps.map DAGResStep.clause).length = steps.length := by
  simp

private theorem dagStepsValid_append_singleton {n : Nat} (cnf : CNF n) :
    ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)) (s : DAGResStep n),
      dagStepsValid cnf prev ss = true →
      s.isValid cnf (prev ++ ss.map DAGResStep.clause) = true →
      dagStepsValid cnf prev (ss ++ [s]) = true
  | [], prev, s, _, hs => by simpa [dagStepsValid] using hs
  | a :: ss, prev, s, hv, hs => by
      simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨hv.1, ?_⟩
      simpa [List.map_cons, List.append_assoc] using
        dagStepsValid_append_singleton cnf ss (prev ++ [a.clause]) s hv.2
          (by simpa [List.map_cons, List.append_assoc] using hs)

private theorem isWeakeningFreeSteps_append_singleton {n : Nat} :
    ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)) (s : DAGResStep n),
      IsWeakeningFreeSteps prev ss →
      IsWeakeningFreeStep (prev ++ ss.map DAGResStep.clause) s →
      IsWeakeningFreeSteps prev (ss ++ [s])
  | [], prev, s, _, hs => ⟨by simpa using hs, trivial⟩
  | a :: ss, prev, s, ⟨ha, hss⟩, hs => by
      refine ⟨ha, ?_⟩
      exact isWeakeningFreeSteps_append_singleton ss (prev ++ [a.clause]) s hss
        (by simpa [List.map_cons, List.append_assoc] using hs)

private theorem noTautClause_subset_false {n : Nat} {c₁ c₂ : Clause n}
    (hsub : ∀ lt ∈ c₁, lt ∈ c₂) (hnt : noTautClause c₁ = false) :
    noTautClause c₂ = false := by
  obtain ⟨l, hl, hneg⟩ := noTautClause_eq_false_iff.mp hnt
  exact noTautClause_eq_false_iff.mpr ⟨l, hsub l hl, hsub (negLit l) hneg⟩

private def elimKeepNone {n : Nat} {cnf : CNF n} {origPrev : List (Clause n)}
    (st : ElimState n cnf origPrev) (cOrig : Clause n) (hnt : noTautClause cOrig = false) :
    ElimState n cnf (origPrev ++ [cOrig]) where
  outSteps := st.outSteps
  outValid := st.outValid
  outWF := st.outWF
  len_le := by rw [List.length_append, List.length_singleton]; exact Nat.le_succ_of_le st.len_le
  map := st.map ++ [none]
  map_len := by simp [st.map_len]
  map_spec := fun i hi => by
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < origPrev.length
    · have hi' : i < st.map.length := by rw [st.map_len]; exact hlt
      rw [getD_append_left_by hi', List.getElem_append_left hlt]
      exact st.map_spec i hlt
    · have heq : i = origPrev.length := by omega
      subst heq
      have hget : (st.map ++ [none]).getD origPrev.length none = none := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [st.map_len]),
          st.map_len, Nat.sub_self]
        rfl
      rw [hget]
      dsimp only
      let newPrev := origPrev ++ [cOrig]
      have hcl : newPrev[origPrev.length]'(by simp [newPrev]) = cOrig := by simp [newPrev]
      change noTautClause (newPrev[origPrev.length]'(by simp [newPrev])) = false
      rw [hcl]
      exact hnt

private def elimKeepMapped {n : Nat} {cnf : CNF n} {origPrev : List (Clause n)}
    (st : ElimState n cnf origPrev) (cOrig : Clause n) (entry : Nat × Clause n)
    (hidx : entry.1 < st.outSteps.length)
    (hcl : st.outSteps[entry.1].clause = entry.2)
    (hnt : noTautClause entry.2 = true)
    (hsub : ∀ lt ∈ entry.2, lt ∈ cOrig) :
    ElimState n cnf (origPrev ++ [cOrig]) where
  outSteps := st.outSteps
  outValid := st.outValid
  outWF := st.outWF
  len_le := by rw [List.length_append, List.length_singleton]; exact Nat.le_succ_of_le st.len_le
  map := st.map ++ [some entry]
  map_len := by simp [st.map_len]
  map_spec := fun i hi => by
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < origPrev.length
    · have hi' : i < st.map.length := by rw [st.map_len]; exact hlt
      rw [getD_append_left_by hi', List.getElem_append_left hlt]
      exact st.map_spec i hlt
    · have heq : i = origPrev.length := by omega
      subst heq
      have hget : (st.map ++ [some entry]).getD origPrev.length none = some entry := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [st.map_len]),
          st.map_len, Nat.sub_self]
        rfl
      rw [hget]
      dsimp only
      let newPrev := origPrev ++ [cOrig]
      have hcl_at : newPrev[origPrev.length]'(by simp [newPrev]) = cOrig := by simp [newPrev]
      refine ⟨hidx, hcl, hnt, fun lt hlt => ?_⟩
      change lt ∈ newPrev[origPrev.length]'(by simp [newPrev])
      rw [hcl_at]
      exact hsub lt hlt

private def elimPushNew {n : Nat} {cnf : CNF n} {origPrev : List (Clause n)}
    (st : ElimState n cnf origPrev) (cOrig : Clause n) (s' : DAGResStep n)
    (hv' : s'.isValid cnf ([] ++ st.outSteps.map DAGResStep.clause) = true)
    (hwf' : IsWeakeningFreeStep ([] ++ st.outSteps.map DAGResStep.clause) s')
    (hnt : noTautClause s'.clause = true)
    (hsub : ∀ lt ∈ s'.clause, lt ∈ cOrig) :
    ElimState n cnf (origPrev ++ [cOrig]) where
  outSteps := st.outSteps ++ [s']
  outValid := dagStepsValid_append_singleton cnf st.outSteps [] s' st.outValid hv'
  outWF := isWeakeningFreeSteps_append_singleton st.outSteps [] s' st.outWF hwf'
  len_le := by
    rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton]
    exact Nat.succ_le_succ st.len_le
  map := st.map ++ [some (st.outSteps.length, s'.clause)]
  map_len := by simp [st.map_len]
  map_spec := fun i hi => by
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < origPrev.length
    · have hi' : i < st.map.length := by rw [st.map_len]; exact hlt
      rw [getD_append_left_by hi', List.getElem_append_left hlt]
      rcases hm : st.map.getD i none with _ | ⟨idx, c'⟩
      · have h0 := st.map_spec i hlt
        rw [hm] at h0
        exact h0
      · have h0 := st.map_spec i hlt
        rw [hm] at h0
        rcases h0 with ⟨hidx, hcl, hnt0, hsub0⟩
        refine ⟨by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hidx,
          ?_, hnt0, hsub0⟩
        rw [List.getElem_append_left hidx]
        exact hcl
    · have heq : i = origPrev.length := by omega
      subst heq
      have hget : (st.map ++ [some (st.outSteps.length, s'.clause)]).getD
          origPrev.length none = some (st.outSteps.length, s'.clause) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [st.map_len]),
          st.map_len, Nat.sub_self]
        rfl
      rw [hget]
      dsimp only
      let newPrev := origPrev ++ [cOrig]
      let newOut := st.outSteps ++ [s']
      have hlen_prev : origPrev.length < newPrev.length := by
        dsimp only [newPrev]
        rw [List.length_append, List.length_singleton]
        exact Nat.lt_succ_self _
      have hlen_out : st.outSteps.length < newOut.length := by
        dsimp only [newOut]
        rw [List.length_append, List.length_singleton]
        exact Nat.lt_succ_self _
      have hcl_at : newPrev[origPrev.length]'hlen_prev = cOrig := by
        simp [newPrev]
      have hout_at : newOut[st.outSteps.length]'hlen_out = s' := by
        simp [newOut]
      refine ⟨hlen_out, ?_, hnt, fun lt hlt => ?_⟩
      · exact congrArg DAGResStep.clause hout_at
      · change lt ∈ newPrev[origPrev.length]'hlen_prev
        rw [hcl_at]
        exact hsub lt hlt

private theorem eq_of_negLit_eq {n : Nat} {l : Lit n} {v : Fin n} {b : Bool}
    (h : negLit l = ⟨v, b⟩) : l = ⟨v, !b⟩ := by
  cases l with
  | mk lv ls =>
      have hv : lv = v := congrArg Lit.var h
      have hs : (!ls) = b := congrArg Lit.sign h
      subst hv
      cases ls <;> cases b <;> first | rfl | cases hs

private def elimOneStep {n : Nat} {cnf cnfSup : CNF n}
    (hsup : ∀ c ∈ cnfSup, c ∈ cnf ∨ noTautClause c = false)
    {origPrev : List (Clause n)} (st : ElimState n cnf origPrev)
    (s : DAGResStep n) (hs : s.isValid cnfSup origPrev = true) :
    ElimState n cnf (origPrev ++ [s.clause]) :=
  match s with
  | .axiomClause c =>
      if hnt : noTautClause c = true then
        have hcnf : c ∈ cnf := by
          have hc : c ∈ cnfSup := of_decide_eq_true hs
          rcases hsup c hc with hc1 | hc2
          · exact hc1
          · rw [hc2] at hnt; cases hnt
        elimPushNew st c (.axiomClause c) (decide_eq_true hcnf) hnt hnt fun _ h => h
      else
        elimKeepNone st c (Bool.eq_false_iff.mpr hnt)
  | .weaken idx c =>
      if hidx : idx < origPrev.length then
        have hsub0 : ∀ lt ∈ origPrev[idx], lt ∈ c := by
          dsimp only [DAGResStep.isValid] at hs
          rw [List.getElem?_eq_getElem hidx] at hs
          exact fun lt hlt => of_decide_eq_true (List.all_eq_true.mp hs lt hlt)
        match hm : st.map.getD idx none with
        | none =>
            elimKeepNone st c (by
              have hnt0 := st.map_spec idx hidx
              rw [hm] at hnt0
              exact noTautClause_subset_false hsub0 hnt0)
        | some entry =>
            have hspec : ∃ hidx_e : entry.1 < st.outSteps.length,
                st.outSteps[entry.1].clause = entry.2 ∧
                noTautClause entry.2 = true ∧
                ∀ lt ∈ entry.2, lt ∈ origPrev[idx] := by
              have h := st.map_spec idx hidx
              rw [hm] at h
              exact h
            have hsub_e : ∀ lt ∈ entry.2, lt ∈ origPrev[idx] := by
              rcases hspec with ⟨_, _, _, h⟩; exact h
            elimKeepMapped st c entry
              (by rcases hspec with ⟨h, _⟩; exact h)
              (by rcases hspec with ⟨_, h, _⟩; exact h)
              (by rcases hspec with ⟨_, _, h, _⟩; exact h)
              (fun lt hlt => hsub0 lt (hsub_e lt hlt))
      else
        False.elim (by
          dsimp only [DAGResStep.isValid] at hs
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hidx)] at hs
          cases hs)
  | .resolve v iL iR c =>
      if hb : iL < origPrev.length ∧ iR < origPrev.length then
        let hiL := hb.1
        let hiR := hb.2
        have hval_split : (⟨v, true⟩ ∈ origPrev[iL] ∧ ⟨v, false⟩ ∈ origPrev[iR]) ∧
            (∀ lt ∈ origPrev[iL], lt = ⟨v, true⟩ ∨ lt ∈ c) ∧
            (∀ lt ∈ origPrev[iR], lt = ⟨v, false⟩ ∨ lt ∈ c) := by
          have hv := hs
          dsimp only [DAGResStep.isValid] at hv
          rw [List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem hiR] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
          exact ⟨hv.1.1, hv.1.2, hv.2⟩
        let hsubL := hval_split.2.1
        let hsubR := hval_split.2.2
        match hmL : st.map.getD iL none with
        | none =>
            have hntL : noTautClause origPrev[iL] = false := by
              have h := st.map_spec iL hiL; rw [hmL] at h; exact h
            match hmR : st.map.getD iR none with
            | none =>
                elimKeepNone st c (by
                  have hntR : noTautClause origPrev[iR] = false := by
                    have h := st.map_spec iR hiR; rw [hmR] at h; exact h
                  obtain ⟨l, hl, hneg⟩ := noTautClause_eq_false_iff.mp hntL
                  by_cases hlv : l = ⟨v, true⟩ ∨ negLit l = ⟨v, true⟩
                  · have hnegV_L : ⟨v, false⟩ ∈ origPrev[iL] := by
                      rcases hlv with rfl | heq
                      · exact hneg
                      · exact (eq_of_negLit_eq heq) ▸ hl
                    have hnegV_c : ⟨v, false⟩ ∈ c :=
                      (hsubL ⟨v, false⟩ hnegV_L).resolve_left
                        (fun h => by have hs := congrArg Lit.sign h; cases hs)
                    obtain ⟨r, hr, hnegr⟩ := noTautClause_eq_false_iff.mp hntR
                    by_cases hrv : r = ⟨v, false⟩ ∨ negLit r = ⟨v, false⟩
                    · have hposV_R : ⟨v, true⟩ ∈ origPrev[iR] := by
                        rcases hrv with rfl | heq
                        · exact hnegr
                        · exact (eq_of_negLit_eq heq) ▸ hr
                      have hposV_c : ⟨v, true⟩ ∈ c :=
                        (hsubR ⟨v, true⟩ hposV_R).resolve_left
                          (fun h => by have hs := congrArg Lit.sign h; cases hs)
                      exact noTautClause_eq_false_iff.mpr ⟨⟨v, true⟩, hposV_c, hnegV_c⟩
                    · exact noTautClause_eq_false_iff.mpr ⟨r,
                        (hsubR r hr).resolve_left (fun h => hrv (Or.inl h)),
                        (hsubR _ hnegr).resolve_left (fun h => hrv (Or.inr h))⟩
                  · exact noTautClause_eq_false_iff.mpr ⟨l,
                      (hsubL l hl).resolve_left (fun h => hlv (Or.inl h)),
                      (hsubL _ hneg).resolve_left (fun h => hlv (Or.inr h))⟩)
            | some eR =>
                have hspecR : ∃ hidxR : eR.1 < st.outSteps.length,
                    st.outSteps[eR.1].clause = eR.2 ∧ noTautClause eR.2 = true ∧
                    ∀ lt ∈ eR.2, lt ∈ origPrev[iR] := by
                  have h := st.map_spec iR hiR; rw [hmR] at h; exact h
                if hsubR_ok : ∀ lt ∈ eR.2, lt ∈ c then
                  elimKeepMapped st c eR
                    (by rcases hspecR with ⟨h, _⟩; exact h)
                    (by rcases hspecR with ⟨_, h, _⟩; exact h)
                    (by rcases hspecR with ⟨_, _, h, _⟩; exact h)
                    hsubR_ok
                else
                  elimKeepNone st c (by
                    obtain ⟨l, hl, hneg⟩ := noTautClause_eq_false_iff.mp hntL
                    by_cases hlv : l = ⟨v, true⟩ ∨ negLit l = ⟨v, true⟩
                    · have hnegV_L : ⟨v, false⟩ ∈ origPrev[iL] := by
                        rcases hlv with rfl | heq
                        · exact hneg
                        · exact (eq_of_negLit_eq heq) ▸ hl
                      have hnegV_c : ⟨v, false⟩ ∈ c :=
                        (hsubL ⟨v, false⟩ hnegV_L).resolve_left
                          (fun h => by have hs := congrArg Lit.sign h; cases hs)
                      have hsub_eR : ∀ lt ∈ eR.2, lt ∈ origPrev[iR] := by
                        rcases hspecR with ⟨_, _, _, h⟩; exact h
                      exfalso
                      apply hsubR_ok
                      intro lt hlt
                      rcases hsubR lt (hsub_eR lt hlt) with rfl | hmem
                      · exact hnegV_c
                      · exact hmem
                    · exact noTautClause_eq_false_iff.mpr ⟨l,
                        (hsubL l hl).resolve_left (fun h => hlv (Or.inl h)),
                        (hsubL _ hneg).resolve_left (fun h => hlv (Or.inr h))⟩)
        | some eL =>
            have hspecL : ∃ hidxL : eL.1 < st.outSteps.length,
                st.outSteps[eL.1].clause = eL.2 ∧ noTautClause eL.2 = true ∧
                ∀ lt ∈ eL.2, lt ∈ origPrev[iL] := by
              have h := st.map_spec iL hiL; rw [hmL] at h; exact h
            match hmR : st.map.getD iR none with
            | none =>
                have hntR : noTautClause origPrev[iR] = false := by
                  have h := st.map_spec iR hiR; rw [hmR] at h; exact h
                if hsubL_ok : ∀ lt ∈ eL.2, lt ∈ c then
                  elimKeepMapped st c eL
                    (by rcases hspecL with ⟨h, _⟩; exact h)
                    (by rcases hspecL with ⟨_, h, _⟩; exact h)
                    (by rcases hspecL with ⟨_, _, h, _⟩; exact h)
                    hsubL_ok
                else
                  elimKeepNone st c (by
                    obtain ⟨r, hr, hnegr⟩ := noTautClause_eq_false_iff.mp hntR
                    by_cases hrv : r = ⟨v, false⟩ ∨ negLit r = ⟨v, false⟩
                    · have hposV_R : ⟨v, true⟩ ∈ origPrev[iR] := by
                        rcases hrv with rfl | heq
                        · exact hnegr
                        · exact (eq_of_negLit_eq heq) ▸ hr
                      have hposV_c : ⟨v, true⟩ ∈ c :=
                        (hsubR ⟨v, true⟩ hposV_R).resolve_left
                          (fun h => by have hs := congrArg Lit.sign h; cases hs)
                      have hsub_eL : ∀ lt ∈ eL.2, lt ∈ origPrev[iL] := by
                        rcases hspecL with ⟨_, _, _, h⟩; exact h
                      exfalso
                      apply hsubL_ok
                      intro lt hlt
                      rcases hsubL lt (hsub_eL lt hlt) with rfl | hmem
                      · exact hposV_c
                      · exact hmem
                    · exact noTautClause_eq_false_iff.mpr ⟨r,
                        (hsubR r hr).resolve_left (fun h => hrv (Or.inl h)),
                        (hsubR _ hnegr).resolve_left (fun h => hrv (Or.inr h))⟩)
            | some eR =>
                have hspecR : ∃ hidxR : eR.1 < st.outSteps.length,
                    st.outSteps[eR.1].clause = eR.2 ∧ noTautClause eR.2 = true ∧
                    ∀ lt ∈ eR.2, lt ∈ origPrev[iR] := by
                  have h := st.map_spec iR hiR; rw [hmR] at h; exact h
                if hpos_in : ⟨v, true⟩ ∈ eL.2 then
                  if hneg_in : ⟨v, false⟩ ∈ eR.2 then
                    let resC : Clause n :=
                      (eL.2.filter (fun lt => !(decide (lt = ⟨v, true⟩))) ++
                       eR.2.filter (fun lt => !(decide (lt = ⟨v, false⟩)))).dedup
                    have hres_sub_orig : ∀ lt ∈ resC,
                        (lt ∈ eL.2 ∧ lt ≠ ⟨v, true⟩) ∨ (lt ∈ eR.2 ∧ lt ≠ ⟨v, false⟩) := by
                      intro lt hlt
                      rw [List.mem_dedup, List.mem_append] at hlt
                      rcases hlt with hL1 | hR1
                      · obtain ⟨hm1, hne1⟩ := List.mem_filter.mp hL1
                        exact Or.inl ⟨hm1, fun he => by subst he; simp at hne1⟩
                      · obtain ⟨hm2, hne2⟩ := List.mem_filter.mp hR1
                        exact Or.inr ⟨hm2, fun he => by subst he; simp at hne2⟩
                    have hsub_eL : ∀ lt ∈ eL.2, lt ∈ origPrev[iL] := by
                      rcases hspecL with ⟨_, _, _, h⟩; exact h
                    have hsub_eR : ∀ lt ∈ eR.2, lt ∈ origPrev[iR] := by
                      rcases hspecR with ⟨_, _, _, h⟩; exact h
                    have hres_sub_c : ∀ lt ∈ resC, lt ∈ c := fun lt hlt => by
                      rcases hres_sub_orig lt hlt with ⟨hL1, hne1⟩ | ⟨hR1, hne2⟩
                      · exact (hsubL lt (hsub_eL lt hL1)).resolve_left hne1
                      · exact (hsubR lt (hsub_eR lt hR1)).resolve_left hne2
                    if hnt_res : noTautClause resC = true then
                      let curPrev := [] ++ st.outSteps.map DAGResStep.clause
                      have hgetL : curPrev[eL.1]? = some eL.2 := by
                        rcases hspecL with ⟨hidxL, hclL, _⟩
                        dsimp only [curPrev]
                        rw [List.nil_append, List.getElem?_map, List.getElem?_eq_getElem hidxL,
                          Option.map_some, hclL]
                      have hgetR : curPrev[eR.1]? = some eR.2 := by
                        rcases hspecR with ⟨hidxR, hclR, _⟩
                        dsimp only [curPrev]
                        rw [List.nil_append, List.getElem?_map, List.getElem?_eq_getElem hidxR,
                          Option.map_some, hclR]
                      have hval' : (DAGResStep.resolve v eL.1 eR.1 resC).isValid cnf
                          ([] ++ st.outSteps.map DAGResStep.clause) = true := by
                        have hdef : ([] ++ st.outSteps.map DAGResStep.clause) = curPrev := rfl
                        dsimp only [DAGResStep.isValid]
                        rw [hdef, hgetL, hgetR]
                        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                        refine ⟨⟨⟨hpos_in, hneg_in⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                        · by_cases heq : lt = ⟨v, true⟩
                          · exact Or.inl heq
                          · right
                            exact List.mem_dedup.mpr (List.mem_append_left _
                              (List.mem_filter.mpr ⟨hlt, by simp [heq]⟩))
                        · by_cases heq : lt = ⟨v, false⟩
                          · exact Or.inl heq
                          · right
                            exact List.mem_dedup.mpr (List.mem_append_right _
                              (List.mem_filter.mpr ⟨hlt, by simp [heq]⟩))
                      elimPushNew st c (.resolve v eL.1 eR.1 resC) hval'
                        ⟨hnt_res, eL.2, eR.2, hgetL, hgetR, hres_sub_orig⟩ hnt_res hres_sub_c
                    else
                      elimKeepNone st c (noTautClause_subset_false hres_sub_c (Bool.eq_false_iff.mpr hnt_res))
                  else
                    have hsub_eR : ∀ lt ∈ eR.2, lt ∈ origPrev[iR] := by
                      rcases hspecR with ⟨_, _, _, h⟩; exact h
                    elimKeepMapped st c eR
                      (by rcases hspecR with ⟨h, _⟩; exact h)
                      (by rcases hspecR with ⟨_, h, _⟩; exact h)
                      (by rcases hspecR with ⟨_, _, h, _⟩; exact h)
                      (fun lt hlt =>
                        (hsubR lt (hsub_eR lt hlt)).resolve_left
                          fun he => hneg_in (he ▸ hlt))
                else
                  have hsub_eL : ∀ lt ∈ eL.2, lt ∈ origPrev[iL] := by
                    rcases hspecL with ⟨_, _, _, h⟩; exact h
                  elimKeepMapped st c eL
                    (by rcases hspecL with ⟨h, _⟩; exact h)
                    (by rcases hspecL with ⟨_, h, _⟩; exact h)
                    (by rcases hspecL with ⟨_, _, h, _⟩; exact h)
                    (fun lt hlt =>
                      (hsubL lt (hsub_eL lt hlt)).resolve_left
                        fun he => hpos_in (he ▸ hlt))
      else
        False.elim (by
          dsimp only [DAGResStep.isValid] at hs
          rcases lt_or_ge iL origPrev.length with hiL | hiL
          · have hiR : origPrev.length ≤ iR := by omega
            rw [List.getElem?_eq_none hiR] at hs
            cases prev_L : origPrev[iL]? <;> simp [prev_L] at hs
          · rw [List.getElem?_eq_none hiL] at hs; cases hs)

private def elimWalkSteps {n : Nat} {cnf cnfSup : CNF n}
    (hsup : ∀ c ∈ cnfSup, c ∈ cnf ∨ noTautClause c = false) :
    ∀ (steps : List (DAGResStep n)) (origPrev : List (Clause n)),
      ElimState n cnf origPrev → dagStepsValid cnfSup origPrev steps = true →
      ElimState n cnf (origPrev ++ steps.map DAGResStep.clause)
  | [], origPrev, st, _ => by simpa using st
  | s :: ss, origPrev, st, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have st1 := elimOneStep hsup st s hv.1
      have st2 := elimWalkSteps hsup ss (origPrev ++ [s.clause]) st1 hv.2
      simpa [List.map_cons, List.append_assoc] using st2

/-- **Weakening & Tautology Eliminator (`elimTautAndWeakenFromSuperset`):**
given any valid `DAGResProof cnfSup` where every non-`cnf` clause of `cnfSup` is tautological,
produces a strictly weakening-free, tautology-free `DAGResProof cnf` of size at most `δ.size`. -/
def elimTautAndWeakenFromSuperset {n : Nat} {cnf cnfSup : CNF n}
    (hsup : ∀ c ∈ cnfSup, c ∈ cnf ∨ noTautClause c = false)
    (δ : DAGResProof cnfSup) :
    { D : DAGResProof cnf // IsWeakeningFreeDAG D ∧ D.size ≤ δ.size } := by
  let st0 : ElimState n cnf [] :=
    { outSteps := []
      outValid := rfl
      outWF := trivial
      len_le := Nat.le_refl _
      map := []
      map_len := rfl
      map_spec := fun _ hi => by cases hi }
  let stF := elimWalkSteps hsup δ.steps [] st0 δ.valid
  let clsList : List (Clause n) := [] ++ δ.steps.map DAGResStep.clause
  have hlast_idx : δ.steps.length - 1 < clsList.length := by
    dsimp only [clsList]
    simp only [List.nil_append, List.length_map]
    exact Nat.sub_lt (List.length_pos_of_ne_nil δ.nonempty) Nat.zero_lt_one
  have hlast_eq : clsList[δ.steps.length - 1] = [] := by
    dsimp only [clsList]
    simp only [List.nil_append, List.getElem_map, ← List.getLast_eq_getElem δ.nonempty, δ.last_nil]
  have hspec := stF.map_spec (δ.steps.length - 1) hlast_idx
  rw [hlast_eq] at hspec
  cases hm : stF.map.getD (δ.steps.length - 1) none with
  | none =>
      rw [hm] at hspec
      have hnt_nil : noTautClause ([] : Clause n) = true := rfl
      rw [hnt_nil] at hspec
      cases hspec
  | some entry =>
      have hidx : entry.1 < stF.outSteps.length := by
        rw [hm] at hspec
        rcases hspec with ⟨hidx, _⟩
        exact hidx
      have hcl_nil : stF.outSteps[entry.1].clause = [] := by
        rw [hm] at hspec
        rcases hspec with ⟨_, hcl, _, hsub⟩
        have hc_nil : entry.2 = [] := List.eq_nil_iff_forall_not_mem.mpr fun lt hlt => by
          cases (hsub lt hlt)
        rw [hcl, hc_nil]
      let finalSteps := stF.outSteps.take (entry.1 + 1)
      have hne : finalSteps ≠ [] := by
        intro he
        have hlen : finalSteps.length = 0 := by rw [he]; rfl
        have htk : finalSteps.length = entry.1 + 1 :=
          List.length_take_of_le (Nat.succ_le_of_lt hidx)
        omega
      refine ⟨{
        steps := finalSteps
        valid := dagStepsValid_take cnf stF.outSteps [] (entry.1 + 1) stF.outValid
        nonempty := hne
        last_nil := by
          have htk : finalSteps.length = entry.1 + 1 :=
            List.length_take_of_le (Nat.succ_le_of_lt hidx)
          rw [List.getLast_eq_getElem hne]
          have hget : finalSteps[finalSteps.length - 1] = stF.outSteps[entry.1] := by
            simp only [finalSteps, htk, Nat.add_sub_cancel, List.getElem_take]
          rw [hget, hcl_nil]
      }, isWeakeningFreeSteps_take stF.outSteps [] (entry.1 + 1) stF.outWF, ?_⟩
      dsimp only [DAGResProof.size, finalSteps]
      have hle1 : (stF.outSteps.take (entry.1 + 1)).length ≤ stF.outSteps.length := by
        rw [List.length_take]; exact Nat.min_le_right _ _
      have hle2 := stF.len_le
      simp only [List.nil_append, List.length_map] at hle2
      exact Nat.le_trans hle1 hle2

/-- Normalize any `DAGResProof cnf` into a weakening-free, tautology-free `DAGResProof cnf`
of size at most `δ.size`. -/
def elimTautAndWeaken {n : Nat} {cnf : CNF n} (δ : DAGResProof cnf) :
    { D : DAGResProof cnf // IsWeakeningFreeDAG D ∧ D.size ≤ δ.size } :=
  elimTautAndWeakenFromSuperset (fun _ hc => Or.inl hc) δ

/-- **Projection Back from Buss–Yolcu Translation:** any `DAGResProof (bussYolcuTranslate Γ h)`
projects under `byProjVar` + `elimTautAndWeakenFromSuperset` to a weakening-free `DAGResProof Γ`
of size at most `δ.size` (`0 < n`, `1 ≤ h`). -/
def bussYolcu_project_to_dagRes {n h : Nat} (hn : 0 < n) {Γ : CNF n}
    (δ : DAGResProof (bussYolcuTranslate Γ h)) :
    { D : DAGResProof Γ // D.size ≤ δ.size } :=
  let δsub := substDAGProof (byProjVar hn) δ
  let ⟨D, _, hsz⟩ := elimTautAndWeakenFromSuperset
    (fun _ hc => substCNF_bussYolcuTranslate_subset_or_taut hn Γ hc) δsub
  ⟨D, by rw [substDAGProof_size] at hsz; exact hsz⟩

/-! ## Section 3: `L_D(p) >= 1` Level Maps & Regular Simulation (`≤ 6 * h * n * s`) -/

/-- **Valid Level Assignment `L_D` on a Weakening-Free DAG `D`:**
explicitly enforces `1 ≤ L_D(p) ≤ h` for every node `p`, no weakening steps, no tautological
clauses, and strict topological level monotonicity across `.resolve` edges (`L_D(pL) < L_D(p)`
and `L_D(pR) < L_D(p)`). -/
structure ValidDAGLevels {n : Nat} {cnf : CNF n} (D : DAGResProof cnf) (h : Nat) where
  level : Nat → Nat
  one_le : ∀ i, i < D.steps.length → 1 ≤ level i
  le_h : ∀ i, i < D.steps.length → level i ≤ h
  wf : IsWeakeningFreeDAG D
  resolve_lt : ∀ i (hi : i < D.steps.length) v iL iR c,
    D.steps[i] = .resolve v iL iR c →
    iL < i ∧ iR < i ∧ level iL < level i ∧ level iR < level i

private theorem isWeakeningFreeSteps_lookup {n : Nat} :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      IsWeakeningFreeSteps prev steps →
      ∀ i (hi : i < steps.length),
        IsWeakeningFreeStep (prev ++ (steps.take i).map DAGResStep.clause) steps[i]
  | [], _, _, _, hi => by cases hi
  | s :: ss, prev, ⟨hs, hss⟩, 0, _ => by simpa using hs
  | s :: ss, prev, ⟨_, hss⟩, i + 1, hi => by
      have hi' : i < ss.length := Nat.succ_lt_succ_iff.mp hi
      have h0 := isWeakeningFreeSteps_lookup ss (prev ++ [s.clause]) hss i hi'
      simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using h0

private theorem dagStepsValid_lookup {n : Nat} (cnf : CNF n) :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev steps = true →
      ∀ i (hi : i < steps.length),
        steps[i].isValid cnf (prev ++ (steps.take i).map DAGResStep.clause) = true
  | [], _, _, _, hi => by cases hi
  | s :: ss, prev, hv, 0, _ => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simpa using hv.1
  | s :: ss, prev, hv, i + 1, hi => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have hi' : i < ss.length := Nat.succ_lt_succ_iff.mp hi
      have h0 := dagStepsValid_lookup cnf ss (prev ++ [s.clause]) hv.2 i hi'
      simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using h0

private theorem isWeakeningFreeSteps_noTaut_at {n : Nat} {steps : List (DAGResStep n)}
    (hwf : IsWeakeningFreeSteps [] steps) (i : Nat) (hi : i < steps.length) :
    noTautClause steps[i].clause = true := by
  have hs := isWeakeningFreeSteps_lookup steps [] hwf i hi
  cases hstep : steps[i] with
  | axiomClause c => rw [hstep] at hs; exact hs
  | weaken _ _ => rw [hstep] at hs; exact False.elim hs
  | resolve v iL iR c => rw [hstep] at hs; exact hs.1

private theorem dagStepsRegular_take {n : Nat} :
    ∀ (steps : List (DAGResStep n)) (prev : List (List (Fin n))) (k : Nat),
      dagStepsRegular prev steps = true →
      dagStepsRegular prev (steps.take k) = true
  | _, _, 0, _ => by simp [dagStepsRegular]
  | [], _, _ + 1, _ => by simp [dagStepsRegular]
  | s :: ss, prev, k + 1, hr => by
      simp only [List.take_succ_cons, dagStepsRegular, Bool.and_eq_true] at hr ⊢
      exact ⟨hr.1, dagStepsRegular_take ss (prev ++ [dagStepResolvedVars prev s]) k hr.2⟩

private theorem noTautClause_dedup {n : Nat} {c : Clause n} (hnt : noTautClause c = true) :
    noTautClause c.dedup = true :=
  noTautClause_eq_true_iff.mpr fun l hl hneg =>
    noTautClause_eq_true_iff.mp hnt l (List.mem_dedup.mp hl) (List.mem_dedup.mp hneg)

private theorem nodup_sub_length_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hx_mem : x ∈ ys := hsub x List.mem_cons_self
      have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz => by
        have hne : z ≠ x := fun heq => hx_nin (heq ▸ hz)
        exact (List.mem_erase_of_ne hne).mpr (hsub z (List.mem_cons_of_mem x hz))
      have hih := nodup_sub_length_le xs (ys.erase x) hxs_nd hsub'
      have hlen := List.length_erase_of_mem hx_mem
      have hpos := List.length_pos_of_mem hx_mem
      simp only [List.length_cons] at *
      omega

private theorem prev_eq_take_clauses {n : Nat} {steps : List (DAGResStep n)} {i k : Nat}
    (hk : k < i) (hi : i ≤ steps.length) :
    let tk := steps.take i
    tk[k]?.map DAGResStep.clause = some steps[k].clause := by
  dsimp only
  rw [List.getElem?_take_of_lt hk, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hk hi)]
  rfl

private def stepLevel {n : Nat} (s : DAGResStep n) (acc : List Nat) : Nat :=
  match s with
  | .axiomClause _ => 1
  | .weaken idx _ => acc.getD idx 1 + 1
  | .resolve _ iL iR _ => max (acc.getD iL 1) (acc.getD iR 1) + 1

private def computeLevelsAux {n : Nat} : List (DAGResStep n) → List Nat → List Nat
  | [], acc => acc
  | s :: ss, acc => computeLevelsAux ss (acc ++ [stepLevel s acc])

private theorem computeLevelsAux_length {n : Nat} :
    ∀ (steps : List (DAGResStep n)) (acc : List Nat),
      (computeLevelsAux steps acc).length = acc.length + steps.length
  | [], acc => (Nat.add_zero _).symm
  | s :: ss, acc => by
      dsimp only [computeLevelsAux]
      rw [computeLevelsAux_length ss, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem computeLevelsAux_get_prefix {n : Nat} :
    ∀ (steps : List (DAGResStep n)) (acc : List Nat) (k : Nat),
      k < acc.length →
      (computeLevelsAux steps acc).getD k 1 = acc.getD k 1
  | [], acc, _, _ => rfl
  | s :: ss, acc, k, hk => by
      dsimp only [computeLevelsAux]
      rw [computeLevelsAux_get_prefix ss (acc ++ [stepLevel s acc]) k
        (by rw [List.length_append, List.length_singleton]; omega), getD_append_left_by hk]

private theorem computeLevelsAux_props {n : Nat} :
    ∀ (steps : List (DAGResStep n)) (acc : List Nat) (cnf : CNF n)
      (prev : List (Clause n)),
      acc.length = prev.length →
      dagStepsValid cnf prev steps = true →
      (∀ j, j < acc.length → 1 ≤ acc.getD j 1 ∧ acc.getD j 1 ≤ acc.length) →
      let out := computeLevelsAux steps acc
      (∀ j, j < out.length → 1 ≤ out.getD j 1 ∧ out.getD j 1 ≤ out.length) ∧
      (∀ i (hi : i < steps.length) v iL iR c,
        steps[i] = .resolve v iL iR c →
        iL < prev.length + i ∧ iR < prev.length + i ∧
        out.getD iL 1 < out.getD (prev.length + i) 1 ∧
        out.getD iR 1 < out.getD (prev.length + i) 1)
  | [], acc, _, _, _, _, hacc => by
      refine ⟨hacc, fun i hi => by cases hi⟩
  | s :: ss, acc, cnf, prev, hlen, hv, hacc => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      let lv := stepLevel s acc
      have hlv : 1 ≤ lv ∧ lv ≤ acc.length + 1 := by
        cases hs : s with
        | axiomClause _ =>
            dsimp only [lv, stepLevel]
            rw [hs]
            exact ⟨Nat.le_refl 1, Nat.le_add_left 1 acc.length⟩
        | weaken idx _ =>
            have hv1 := hv.1
            rw [hs] at hv1
            dsimp only [DAGResStep.isValid] at hv1
            rcases hget : prev[idx]? with _ | c₀
            · rw [hget] at hv1; cases hv1
            · have hlt : idx < acc.length := hlen ▸ (List.getElem?_eq_some_iff.mp hget).1
              obtain ⟨hb1, hb2⟩ := hacc idx hlt
              have hlv_eq : lv = acc.getD idx 1 + 1 := by
                dsimp only [lv]; rw [hs]; rfl
              rw [hlv_eq]
              omega
        | resolve v iL iR c =>
            have hv1 := hv.1
            rw [hs] at hv1
            dsimp only [DAGResStep.isValid] at hv1
            rcases hL : prev[iL]? with _ | cL
            · rw [hL] at hv1; cases hv1
            · rcases hR : prev[iR]? with _ | cR
              · rw [hL, hR] at hv1; cases hv1
              · have hiL : iL < acc.length := hlen ▸ (List.getElem?_eq_some_iff.mp hL).1
                have hiR : iR < acc.length := hlen ▸ (List.getElem?_eq_some_iff.mp hR).1
                obtain ⟨hbL1, hbL2⟩ := hacc iL hiL
                obtain ⟨hbR1, hbR2⟩ := hacc iR hiR
                have hlv_eq : lv = max (acc.getD iL 1) (acc.getD iR 1) + 1 := by
                  dsimp only [lv]; rw [hs]; rfl
                rw [hlv_eq]
                omega
      have hacc1 : ∀ j, j < (acc ++ [lv]).length →
          1 ≤ (acc ++ [lv]).getD j 1 ∧ (acc ++ [lv]).getD j 1 ≤ (acc ++ [lv]).length := by
        intro j hj
        rw [List.length_append, List.length_singleton] at hj ⊢
        by_cases hjlt : j < acc.length
        · rw [getD_append_left_by hjlt]
          obtain ⟨h1, h2⟩ := hacc j hjlt
          omega
        · have heq : j = acc.length := by omega
          subst heq
          have hget : (acc ++ [lv]).getD acc.length 1 = lv := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self]
            rfl
          rw [hget]
          exact hlv
      have ih := computeLevelsAux_props ss (acc ++ [lv]) cnf (prev ++ [s.clause])
        (by simp [hlen]) hv.2 hacc1
      refine ⟨ih.1, fun i hi v iL iR c hres => ?_⟩
      cases i with
      | zero =>
          dsimp only [List.getElem_cons_zero] at hres
          have hv1 := hv.1
          rw [hres] at hv1
          dsimp only [DAGResStep.isValid] at hv1
          rcases hL : prev[iL]? with _ | cL
          · rw [hL] at hv1; cases hv1
          · rcases hR : prev[iR]? with _ | cR
            · rw [hL, hR] at hv1; cases hv1
            · have hiL : iL < acc.length := hlen ▸ (List.getElem?_eq_some_iff.mp hL).1
              have hiR : iR < acc.length := hlen ▸ (List.getElem?_eq_some_iff.mp hR).1
              have hiL1 : iL < (acc ++ [lv]).length :=
                by rw [List.length_append, List.length_singleton]; omega
              have hiR1 : iR < (acc ++ [lv]).length :=
                by rw [List.length_append, List.length_singleton]; omega
              have hk : prev.length + 0 = acc.length := by omega
              dsimp only [computeLevelsAux]
              rw [hk]
              rw [computeLevelsAux_get_prefix ss (acc ++ [lv]) iL hiL1,
                computeLevelsAux_get_prefix ss (acc ++ [lv]) iR hiR1,
                computeLevelsAux_get_prefix ss (acc ++ [lv]) acc.length
                  (by rw [List.length_append, List.length_singleton]; omega)]
              rw [getD_append_left_by hiL, getD_append_left_by hiR]
              have hget : (acc ++ [lv]).getD acc.length 1 = lv := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self]
                rfl
              rw [hget]
              have hlv_eq : lv = max (acc.getD iL 1) (acc.getD iR 1) + 1 := by
                dsimp only [lv, stepLevel]; rw [hres]
              rw [hlv_eq]
              exact ⟨hlen ▸ hiL, hlen ▸ hiR, by omega, by omega⟩
      | succ i' =>
          have hi' : i' < ss.length := Nat.succ_lt_succ_iff.mp hi
          have h0 := ih.2 i' hi' v iL iR c hres
          have hidx : prev.length + (i' + 1) = (prev ++ [s.clause]).length + i' := by
            simp [List.length_append]; omega
          dsimp only [computeLevelsAux]
          rw [hidx]
          simpa [List.length_append, Nat.add_assoc] using h0

/-- Canonical `ValidDAGLevels` for any weakening-free `DAGResProof cnf`, with `h = D.size`
(satisfying `1 ≤ L_D(p) ≤ D.size` for every step `p`). -/
def canonicalDAGLevels {n : Nat} {cnf : CNF n} (D : DAGResProof cnf)
    (hwf : IsWeakeningFreeDAG D) : ValidDAGLevels D D.size :=
  let levels := computeLevelsAux D.steps []
  have hlen : levels.length = D.steps.length := by
    simp [levels, computeLevelsAux_length]
  have hprops := computeLevelsAux_props D.steps [] cnf [] rfl D.valid (fun _ hj => by cases hj)
  { level := fun i => levels.getD i 1
    one_le := fun i hi => (hprops.1 i (hlen ▸ hi)).1
    le_h := fun i hi => by
      have hb := (hprops.1 i (hlen ▸ hi)).2
      rw [hlen] at hb
      exact hb
    wf := hwf
    resolve_lt := fun i hi v iL iR c hres => by
      have h0 := hprops.2 i hi v iL iR c hres
      simpa using h0 }

/-- Monotonicity of `ValidDAGLevels` in the maximum level bound `h₁ ≤ h₂`. -/
def ValidDAGLevels.weakenMax {n h₁ h₂ : Nat} {cnf : CNF n} {D : DAGResProof cnf}
    (hle : h₁ ≤ h₂) (LD : ValidDAGLevels D h₁) : ValidDAGLevels D h₂ where
  level := LD.level
  one_le := LD.one_le
  le_h := fun i hi => Nat.le_trans (LD.le_h i hi) hle
  wf := LD.wf
  resolve_lt := LD.resolve_lt

/-- Clauses `baseC` and `liftedC` share the exact same set of literals lifted to level `ℓ`. -/
def IsLiftedAt {n : Nat} (h k : Nat) (hk : k < h) (baseC : Clause n) (liftedC : Clause (h * n)) :
    Prop :=
  (∀ lt ∈ liftedC, ∃ lt₀ ∈ baseC, lt = liftLitAt h ⟨k, hk⟩ lt₀) ∧
  (∀ lt₀ ∈ baseC, liftLitAt h ⟨k, hk⟩ lt₀ ∈ liftedC)

private theorem isLiftedAt_empty {n h k : Nat} (hk : k < h) {liftedC : Clause (h * n)}
    (hlift : IsLiftedAt h k hk [] liftedC) : liftedC = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun lt hlt => ?_
  obtain ⟨_, hmem, _⟩ := hlift.1 lt hlt
  cases hmem

private theorem isLiftedAt_liftClauseAt {n h k : Nat} (hk : k < h) (baseC : Clause n) :
    IsLiftedAt h k hk baseC (liftClauseAt h ⟨k, hk⟩ baseC) :=
  ⟨fun _ hlt =>
      let ⟨lt₀, hm, heq⟩ := List.mem_map.mp hlt
      ⟨lt₀, hm, heq.symm⟩,
   fun lt₀ hlt₀ => List.mem_map.mpr ⟨lt₀, hlt₀, rfl⟩⟩

private structure SimState {n : Nat} (h : Nat) (Γ : CNF n) where
  steps : List (DAGResStep (h * n))
  valid : dagStepsValid (bussYolcuTranslate Γ h) [] steps = true
  reg : dagStepsRegular [] steps = true
  resVars : List (List (Fin (h * n)))
  resVars_eq : resVars = dagResolvedVarsRun [] steps
  resVars_len : resVars.length = steps.length

private def ResVarsBoundAt {n : Nat} {Γ : CNF n} (h k : Nat) (baseC : Clause n)
    (st : SimState h Γ) (idx : Nat) : Prop :=
  ∀ w ∈ st.resVars.getD idx [],
    ∃ (ℓ : Fin h) (u : Fin n),
      ℓ.val ≤ k ∧ w = byVar ℓ u ∧ (ℓ.val = k → ∀ lt ∈ baseC, lt.var ≠ u)

private theorem resVarsBoundAt_lt_of {n : Nat} {Γ : CNF n} {h k₁ k₂ : Nat}
    {baseC : Clause n} {st : SimState h Γ} {idx : Nat}
    (hlt : k₁ < k₂)
    (hstrict : ∀ w ∈ st.resVars.getD idx [],
      ∃ (ℓ : Fin h) (u : Fin n), ℓ.val ≤ k₁ ∧ w = byVar ℓ u) :
    ResVarsBoundAt h k₂ baseC st idx := by
  intro w hw
  obtain ⟨ℓ, u, hℓ, heq⟩ := hstrict w hw
  exact ⟨ℓ, u, by omega, heq, fun heqk => by omega⟩

private theorem simState_push_axiom {n h : Nat} {Γ : CNF n} (st : SimState h Γ)
    (c : Clause (h * n)) (hc : c ∈ bussYolcuTranslate Γ h) :
    ∃ st' : SimState h Γ,
      st'.steps.length = st.steps.length + 1 ∧
      (∀ j, j < st.steps.length → st'.steps[j]? = st.steps[j]? ∧
        st'.resVars.getD j [] = st.resVars.getD j []) ∧
      st'.steps[st.steps.length]?.map DAGResStep.clause = some c ∧
      st'.resVars.getD st.steps.length [] = [] := by
  let s : DAGResStep (h * n) := .axiomClause c
  have hv1 : s.isValid (bussYolcuTranslate Γ h) ([] ++ st.steps.map DAGResStep.clause) = true :=
    decide_eq_true hc
  have hr1 : dagStepRegular st.resVars s = true := rfl
  have hr_run : dagStepsRegular [] (st.steps ++ [s]) = true := by
    rw [dagStepsRegular_append, st.reg, Bool.true_and, ← st.resVars_eq]
    simpa [dagStepsRegular] using hr1
  let st' : SimState h Γ :=
    { steps := st.steps ++ [s]
      valid := dagStepsValid_append_singleton (bussYolcuTranslate Γ h) st.steps [] s st.valid hv1
      reg := hr_run
      resVars := st.resVars ++ [[]]
      resVars_eq := by rw [dagResolvedVarsRun_append, ← st.resVars_eq]; rfl
      resVars_len := by simp [st.resVars_len] }
  refine ⟨st', by simp [st'], fun j hj => ?_, ?_, ?_⟩
  · refine ⟨List.getElem?_append_left hj, ?_⟩
    exact getD_append_left_by (st.resVars_len ▸ hj)
  · dsimp only [st']
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [st.resVars_len]),
      st.resVars_len, Nat.sub_self]
    rfl

private theorem simState_push_resolve {n h : Nat} {Γ : CNF n} (st : SimState h Γ)
    (v : Fin (h * n)) (iL iR : Nat) (c : Clause (h * n))
    (hiL : iL < st.steps.length) (hiR : iR < st.steps.length)
    (hv_step : (DAGResStep.resolve v iL iR c).isValid (bussYolcuTranslate Γ h)
      (st.steps.map DAGResStep.clause) = true)
    (hninL : v ∉ st.resVars.getD iL []) (hninR : v ∉ st.resVars.getD iR []) :
    ∃ st' : SimState h Γ,
      st'.steps.length = st.steps.length + 1 ∧
      (∀ j, j < st.steps.length → st'.steps[j]? = st.steps[j]? ∧
        st'.resVars.getD j [] = st.resVars.getD j []) ∧
      st'.steps[st.steps.length]?.map DAGResStep.clause = some c ∧
      (∀ w, w ∈ st'.resVars.getD st.steps.length [] ↔
        w = v ∨ w ∈ st.resVars.getD iL [] ∨ w ∈ st.resVars.getD iR []) := by
  let s : DAGResStep (h * n) := .resolve v iL iR c
  have hreg1 : dagStepRegular st.resVars s = true := by
    dsimp only [dagStepRegular, s]
    rw [st.resVars_len]
    simp only [hiL, hiR, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨memBool_eq_false_by.mpr hninL, memBool_eq_false_by.mpr hninR⟩
  have hr_run : dagStepsRegular [] (st.steps ++ [s]) = true := by
    rw [dagStepsRegular_append, st.reg, Bool.true_and, ← st.resVars_eq]
    simpa [dagStepsRegular] using hreg1
  let newRV := dagStepResolvedVars st.resVars s
  let st' : SimState h Γ :=
    { steps := st.steps ++ [s]
      valid := dagStepsValid_append_singleton (bussYolcuTranslate Γ h) st.steps [] s st.valid
        (by simpa using hv_step)
      reg := hr_run
      resVars := st.resVars ++ [newRV]
      resVars_eq := by rw [dagResolvedVarsRun_append, ← st.resVars_eq]; rfl
      resVars_len := by simp [st.resVars_len] }
  refine ⟨st', by simp [st'], fun j hj => ?_, ?_, fun w => ?_⟩
  · refine ⟨List.getElem?_append_left hj, ?_⟩
    exact getD_append_left_by (st.resVars_len ▸ hj)
  · dsimp only [st']
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · have hget : st'.resVars.getD st.steps.length [] = newRV := by
      dsimp only [st']
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [st.resVars_len]),
        st.resVars_len, Nat.sub_self]
      rfl
    rw [hget]
    dsimp only [newRV, dagStepResolvedVars, s]
    simp [List.mem_cons, List.mem_append]

/-- Shift clause `curC` at index `curIdx` up by **one level hop** `k → k + 1` along remaining
unique literals `rem`, emitting `2 * rem.length` steps while resolving ONLY on variables
`byVar ⟨k, _⟩ lt.var` for `lt ∈ rem`. -/
private theorem shiftLiteralsLoop {n h k : Nat} (hk1 : k + 1 < h) (Γ : CNF n) :
    ∀ (rem : List (Lit n)) (baseDone baseAll : Clause n)
      (st : SimState h Γ) (curIdx : Nat) (curC : Clause (h * n)),
      (rem.map Lit.var).Nodup →
      noTautClause baseAll = true →
      (∀ lt ∈ rem, lt ∈ baseAll ∧ lt ∉ baseDone) →
      (∀ lt ∈ baseDone, lt ∈ baseAll) →
      (∀ lt₀ ∈ baseAll, lt₀ ∈ rem ∨ lt₀ ∈ baseDone) →
      curIdx < st.steps.length →
      st.steps[curIdx]?.map DAGResStep.clause = some curC →
      (∀ lt ∈ curC,
        (∃ lt₀ ∈ rem, lt = liftLitAt h ⟨k, Nat.lt_of_succ_lt hk1⟩ lt₀) ∨
        (∃ lt₀ ∈ baseDone, lt = liftLitAt h ⟨k + 1, hk1⟩ lt₀)) →
      (∀ lt₀ ∈ rem, liftLitAt h ⟨k, Nat.lt_of_succ_lt hk1⟩ lt₀ ∈ curC) →
      (∀ lt₀ ∈ baseDone, liftLitAt h ⟨k + 1, hk1⟩ lt₀ ∈ curC) →
      (∀ w ∈ st.resVars.getD curIdx [],
        ∃ (ℓ : Fin h) (u : Fin n), ℓ.val ≤ k ∧ w = byVar ℓ u) →
      (∀ lt' ∈ rem, byVar ⟨k, Nat.lt_of_succ_lt hk1⟩ lt'.var ∉ st.resVars.getD curIdx []) →
      ∃ (st' : SimState h Γ) (outIdx : Nat) (outC : Clause (h * n)),
        st.steps.length ≤ st'.steps.length ∧
        st'.steps.length ≤ st.steps.length + 2 * rem.length ∧
        outIdx < st'.steps.length ∧
        st'.steps[outIdx]?.map DAGResStep.clause = some outC ∧
        IsLiftedAt h (k + 1) hk1 baseAll outC ∧
        (∀ j, j < st.steps.length → st'.steps[j]? = st.steps[j]? ∧
          st'.resVars.getD j [] = st.resVars.getD j []) ∧
        (∀ w ∈ st'.resVars.getD outIdx [],
          ∃ (ℓ : Fin h) (u : Fin n), ℓ.val ≤ k ∧ w = byVar ℓ u)
  | [], baseDone, baseAll, st, curIdx, curC, _, _, _, hdone_sub, hcov, hcur_lt, hcur_eq,
      hcur_sub, _, hcur_done, hrv_le, _ => by
      refine ⟨st, curIdx, curC, Nat.le_refl _, by simp, hcur_lt, hcur_eq, ?_,
        fun _ _ => ⟨rfl, rfl⟩, hrv_le⟩
      refine ⟨fun lt hlt => ?_, fun lt₀ hlt₀ => ?_⟩
      · rcases hcur_sub lt hlt with ⟨lt₀, hm, _⟩ | ⟨lt₀, hm, heq⟩
        · cases hm
        · exact ⟨lt₀, hdone_sub lt₀ hm, heq⟩
      · rcases hcov lt₀ hlt₀ with hm | hm
        · cases hm
        · exact hcur_done lt₀ hm
  | lt :: rest, baseDone, baseAll, st, curIdx, curC, hnd_vars, hnt, hrem_sub, hdone_sub, hcov,
      hcur_lt, hcur_eq, hcur_sub, hcur_rem, hcur_done, hrv_le, hrv_fresh => by
      have hk : k < h := Nat.lt_of_succ_lt hk1
      let v : Fin (h * n) := byVar ⟨k, hk⟩ lt.var
      let dropLt : Lit (h * n) := liftLitAt h ⟨k, hk⟩ lt
      let addLt : Lit (h * n) := liftLitAt h ⟨k + 1, hk1⟩ lt
      let equivC := equivStepClause h k hk1 lt
      obtain ⟨st₁, hlen₁, hpref₁, heqv_ax, heqv_rv⟩ :=
        simState_push_axiom st equivC (equivStepClause_mem_bussYolcuTranslate hk1 Γ lt)
      let equivIdx := st.steps.length
      have heqv_lt : equivIdx < st₁.steps.length := by rw [hlen₁]; exact Nat.lt_succ_self _
      have heqv_cl : st₁.steps[equivIdx]?.map DAGResStep.clause = some equivC := by
        dsimp only [equivIdx]; rw [heqv_ax]
      have hcur_lt₁ : curIdx < st₁.steps.length := by rw [hlen₁]; exact Nat.lt_succ_of_lt hcur_lt
      have hcur_cl₁ : st₁.steps[curIdx]?.map DAGResStep.clause = some curC := by
        rw [(hpref₁ curIdx hcur_lt).1]; exact hcur_eq
      have hcur_rv₁ : st₁.resVars.getD curIdx [] = st.resVars.getD curIdx [] :=
        (hpref₁ curIdx hcur_lt).2
      let nextC : Clause (h * n) :=
        curC.filter (fun l => !(decide (l = dropLt))) ++ [addLt]
      have hInCur : dropLt ∈ curC := hcur_rem lt List.mem_cons_self
      have hInEq : ⟨v, !lt.sign⟩ ∈ equivC := List.mem_cons_self
      have hSubCur : ∀ l ∈ curC, l = dropLt ∨ l ∈ nextC := fun l hl => by
        by_cases heq : l = dropLt
        · exact Or.inl heq
        · right
          exact List.mem_append_left _ (List.mem_filter.mpr ⟨hl, by simp [heq]⟩)
      have hSubEq : ∀ l ∈ equivC, l = ⟨v, !lt.sign⟩ ∨ l ∈ nextC := fun l hl => by
        rcases List.mem_cons.mp hl with rfl | hl2
        · exact Or.inl rfl
        · obtain rfl := List.mem_singleton.mp hl2
          exact Or.inr (List.mem_append_right _ List.mem_cons_self)
      have hninCur : v ∉ st₁.resVars.getD curIdx [] := by
        rw [hcur_rv₁]
        exact hrv_fresh lt List.mem_cons_self
      have hninEq : v ∉ st₁.resVars.getD equivIdx [] := by
        dsimp only [equivIdx]; rw [heqv_rv]; exact fun hm => by cases hm
      have hStep2 : ∃ st₂ : SimState h Γ,
          st₂.steps.length = st₁.steps.length + 1 ∧
          (∀ j, j < st₁.steps.length → st₂.steps[j]? = st₁.steps[j]? ∧
            st₂.resVars.getD j [] = st₁.resVars.getD j []) ∧
          st₂.steps[st₁.steps.length]?.map DAGResStep.clause = some nextC ∧
          (∀ w, w ∈ st₂.resVars.getD st₁.steps.length [] ↔
            w = v ∨ w ∈ st₁.resVars.getD curIdx [] ∨ w ∈ st₁.resVars.getD equivIdx []) := by
        cases hsgn : lt.sign with
        | true =>
            have hdrop_eq : dropLt = ⟨v, true⟩ := by
              dsimp only [dropLt, liftLitAt, v]; rw [hsgn]
            have hinv_eq : (⟨v, !lt.sign⟩ : Lit (h * n)) = ⟨v, false⟩ := by rw [hsgn]; rfl
            have hv_step : (DAGResStep.resolve v curIdx equivIdx nextC).isValid
                (bussYolcuTranslate Γ h) (st₁.steps.map DAGResStep.clause) = true := by
              dsimp only [DAGResStep.isValid]
              rw [List.getElem?_map, List.getElem?_map, hcur_cl₁, heqv_cl]
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
              refine ⟨⟨⟨hdrop_eq ▸ hInCur, hinv_eq ▸ hInEq⟩,
                fun l hl => (hSubCur l hl).imp (fun h => hdrop_eq ▸ h) id⟩,
                fun l hl => (hSubEq l hl).imp (fun h => hinv_eq ▸ h) id⟩
            exact simState_push_resolve st₁ v curIdx equivIdx nextC hcur_lt₁ heqv_lt hv_step
              hninCur hninEq
        | false =>
            have hdrop_eq : dropLt = ⟨v, false⟩ := by
              dsimp only [dropLt, liftLitAt, v]; rw [hsgn]
            have hinv_eq : (⟨v, !lt.sign⟩ : Lit (h * n)) = ⟨v, true⟩ := by rw [hsgn]; rfl
            have hv_step : (DAGResStep.resolve v equivIdx curIdx nextC).isValid
                (bussYolcuTranslate Γ h) (st₁.steps.map DAGResStep.clause) = true := by
              dsimp only [DAGResStep.isValid]
              rw [List.getElem?_map, List.getElem?_map, heqv_cl, hcur_cl₁]
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
              refine ⟨⟨⟨hinv_eq ▸ hInEq, hdrop_eq ▸ hInCur⟩,
                fun l hl => (hSubEq l hl).imp (fun h => hinv_eq ▸ h) id⟩,
                fun l hl => (hSubCur l hl).imp (fun h => hdrop_eq ▸ h) id⟩
            obtain ⟨st₂, hlen₂, hpref₂, hcl₂, hrv₂⟩ :=
              simState_push_resolve st₁ v equivIdx curIdx nextC heqv_lt hcur_lt₁ hv_step
                hninEq hninCur
            refine ⟨st₂, hlen₂, hpref₂, hcl₂, fun w => ?_⟩
            rw [hrv₂ w]
            constructor
            · rintro (rfl | h1 | h2)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h1)
              · exact Or.inr (Or.inl h2)
            · rintro (rfl | h1 | h2)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h1)
              · exact Or.inr (Or.inl h2)
      obtain ⟨st₂, hlen₂, hpref₂, hcl₂, hrv₂⟩ := hStep2
      let nextIdx := st₁.steps.length
      have hnext_lt : nextIdx < st₂.steps.length := by rw [hlen₂]; exact Nat.lt_succ_self _
      have hnd_rest : (rest.map Lit.var).Nodup := (List.nodup_cons.mp (by simpa using hnd_vars)).2
      have hlt_nin_rest : lt.var ∉ rest.map Lit.var :=
        (List.nodup_cons.mp (by simpa using hnd_vars)).1
      have hlt_ne_rest : ∀ lt₀ ∈ rest, lt₀.var ≠ lt.var := fun lt₀ hlt₀ heqv =>
        hlt_nin_rest (heqv ▸ List.mem_map.mpr ⟨lt₀, hlt₀, rfl⟩)
      have hlt_mem_all : lt ∈ baseAll := (hrem_sub lt List.mem_cons_self).1
      have hrem_sub' : ∀ l ∈ rest, l ∈ baseAll ∧ l ∉ (lt :: baseDone) := fun l hl => by
        obtain ⟨ha, hnb⟩ := hrem_sub l (List.mem_cons_of_mem lt hl)
        refine ⟨ha, fun hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hb
        · exact hlt_ne_rest l hl rfl
        · exact hnb hb
      have hdone_sub' : ∀ l ∈ lt :: baseDone, l ∈ baseAll := fun l hl => by
        rcases List.mem_cons.mp hl with rfl | hb
        · exact hlt_mem_all
        · exact hdone_sub l hb
      have hcov' : ∀ lt₀ ∈ baseAll, lt₀ ∈ rest ∨ lt₀ ∈ lt :: baseDone := fun lt₀ hlt₀ => by
        rcases hcov lt₀ hlt₀ with hm | hm
        · rcases List.mem_cons.mp hm with rfl | hr
          · exact Or.inr List.mem_cons_self
          · exact Or.inl hr
        · exact Or.inr (List.mem_cons_of_mem lt hm)
      have hnext_sub : ∀ l ∈ nextC,
          (∃ lt₀ ∈ rest, l = liftLitAt h ⟨k, hk⟩ lt₀) ∨
          (∃ lt₀ ∈ lt :: baseDone, l = liftLitAt h ⟨k + 1, hk1⟩ lt₀) := by
        intro l hl
        rcases List.mem_append.mp hl with hflt | hsgl
        · obtain ⟨hl_cur, hne_b⟩ := List.mem_filter.mp hflt
          have hne : l ≠ dropLt := fun he => by rw [he] at hne_b; simp at hne_b
          rcases hcur_sub l hl_cur with ⟨lt₀, hm, rfl⟩ | ⟨lt₀, hm, rfl⟩
          · rcases List.mem_cons.mp hm with rfl | hr
            · exact absurd rfl hne
            · exact Or.inl ⟨lt₀, hr, rfl⟩
          · exact Or.inr ⟨lt₀, List.mem_cons_of_mem lt hm, rfl⟩
        · obtain rfl := List.mem_singleton.mp hsgl
          exact Or.inr ⟨lt, List.mem_cons_self, rfl⟩
      have hnext_rem : ∀ lt₀ ∈ rest, liftLitAt h ⟨k, hk⟩ lt₀ ∈ nextC := fun lt₀ hlt₀ => by
        have h1 := hcur_rem lt₀ (List.mem_cons_of_mem lt hlt₀)
        have hne : liftLitAt h ⟨k, hk⟩ lt₀ ≠ dropLt := fun he =>
          hlt_ne_rest lt₀ hlt₀ (byVar_inj (congrArg Lit.var he)).2
        exact List.mem_append_left _ (List.mem_filter.mpr ⟨h1, by simp [hne]⟩)
      have hnext_done : ∀ lt₀ ∈ lt :: baseDone, liftLitAt h ⟨k + 1, hk1⟩ lt₀ ∈ nextC := fun lt₀ hlt₀ => by
        rcases List.mem_cons.mp hlt₀ with rfl | hb
        · exact List.mem_append_right _ List.mem_cons_self
        · have h1 := hcur_done lt₀ hb
          have hne : liftLitAt h ⟨k + 1, hk1⟩ lt₀ ≠ dropLt := fun he => by
            have hk_eq := Fin.ext_iff.mp (byVar_inj (congrArg Lit.var he)).1
            dsimp only at hk_eq
            omega
          exact List.mem_append_left _ (List.mem_filter.mpr ⟨h1, by simp [hne]⟩)
      have hrv_le' : ∀ w ∈ st₂.resVars.getD nextIdx [],
          ∃ (ℓ : Fin h) (u : Fin n), ℓ.val ≤ k ∧ w = byVar ℓ u := by
        intro w hw
        rw [hrv₂ w] at hw
        rcases hw with rfl | hcur | heqv
        · exact ⟨⟨k, hk⟩, lt.var, Nat.le_refl k, rfl⟩
        · rw [hcur_rv₁] at hcur; exact hrv_le w hcur
        · dsimp only [equivIdx] at heqv; rw [heqv_rv] at heqv; cases heqv
      have hrv_fresh' : ∀ lt' ∈ rest, byVar ⟨k, hk⟩ lt'.var ∉ st₂.resVars.getD nextIdx [] := by
        intro lt' hlt' hm
        rw [hrv₂ _] at hm
        rcases hm with heqv | hcur | heqv
        · exact hlt_ne_rest lt' hlt' (byVar_inj heqv).2
        · rw [hcur_rv₁] at hcur
          exact hrv_fresh lt' (List.mem_cons_of_mem lt hlt') hcur
        · dsimp only [equivIdx] at heqv; rw [heqv_rv] at heqv; cases heqv
      obtain ⟨st', outIdx, outC, hle_st, hlen', hout_lt, hout_cl, hout_lift, hpref', hout_rv⟩ :=
        shiftLiteralsLoop hk1 Γ rest (lt :: baseDone) baseAll st₂ nextIdx nextC
          hnd_rest hnt hrem_sub' hdone_sub' hcov' hnext_lt hcl₂ hnext_sub hnext_rem hnext_done
          hrv_le' hrv_fresh'
      refine ⟨st', outIdx, outC, ?_, ?_, hout_lt, hout_cl, hout_lift, fun j hj => ?_, hout_rv⟩
      · rw [hlen₂, hlen₁] at hle_st; omega
      · rw [hlen₂, hlen₁] at hlen'; simp only [List.length_cons] at *; omega
      · have hj1 : j < st₁.steps.length := Nat.lt_trans hj (by rw [hlen₁]; exact Nat.lt_succ_self _)
        have hj2 : j < st₂.steps.length := Nat.lt_trans hj1 (by rw [hlen₂]; exact Nat.lt_succ_self _)
        have hp' := hpref' j hj2
        have hp2 := hpref₂ j hj1
        have hp1 := hpref₁ j hj
        exact ⟨hp'.1.trans (hp2.1.trans hp1.1), hp'.2.trans (hp2.2.trans hp1.2)⟩

/-- Shift a non-tautological clause `baseC` lifted at level `start` up across `d` levels to
`start + d` (`start + d < h`) using `≤ 2 * d * n` regular resolution steps. -/
private theorem shiftAcrossLevels {n h : Nat} (Γ : CNF n)
    (baseC : Clause n) (hnt : noTautClause baseC = true) :
    ∀ (d start : Nat) (hstart : start + d < h)
      (st : SimState h Γ) (curIdx : Nat) (curC : Clause (h * n)),
      curIdx < st.steps.length →
      st.steps[curIdx]?.map DAGResStep.clause = some curC →
      IsLiftedAt h start (Nat.lt_of_le_of_lt (Nat.le_add_right start d) hstart) baseC curC →
      ResVarsBoundAt h start baseC st curIdx →
      ∃ (st' : SimState h Γ) (outIdx : Nat) (outC : Clause (h * n)),
        st.steps.length ≤ st'.steps.length ∧
        st'.steps.length ≤ st.steps.length + 2 * d * n ∧
        outIdx < st'.steps.length ∧
        st'.steps[outIdx]?.map DAGResStep.clause = some outC ∧
        IsLiftedAt h (start + d) hstart baseC outC ∧
        (∀ j, j < st.steps.length → st'.steps[j]? = st.steps[j]? ∧
          st'.resVars.getD j [] = st.resVars.getD j []) ∧
        (0 < d → ∀ w ∈ st'.resVars.getD outIdx [],
          ∃ (ℓ : Fin h) (u : Fin n), ℓ.val < start + d ∧ w = byVar ℓ u) ∧
        ResVarsBoundAt h (start + d) baseC st' outIdx
  | 0, start, hstart, st, curIdx, curC, hcur_lt, hcur_cl, hlift, hrv =>
      ⟨st, curIdx, curC, Nat.le_refl _, by simp, hcur_lt, hcur_cl, hlift,
       (fun _ _ => ⟨rfl, rfl⟩), (fun h0 => by cases h0), hrv⟩
  | d + 1, start, hstart, st, curIdx, curC, hcur_lt, hcur_cl, hlift, hrv => by
      have hsd : start + d < h := Nat.lt_of_succ_lt hstart
      obtain ⟨st₁, idx₁, C₁, hle₁, hlen₁, hlt₁, hcl₁, hlift₁, hpref₁, _, hrv₁⟩ :=
        shiftAcrossLevels Γ baseC hnt d start hsd st curIdx curC hcur_lt hcur_cl hlift hrv
      have hk1 : (start + d) + 1 < h := hstart
      let rem := baseC.dedup
      have hnt_d : noTautClause rem = true := noTautClause_dedup hnt
      have hnd_d : rem.Nodup := List.nodup_dedup baseC
      have hnd_vars : (rem.map Lit.var).Nodup := nodup_vars_of_noTaut_nodup hnt_d hnd_d
      have hrem_len : rem.length ≤ n := by
        have hm := nodup_sub_length_le (rem.map Lit.var) (List.finRange n) hnd_vars
          fun u _ => List.mem_finRange u
        simpa [List.length_map, List.length_finRange] using hm
      have hrv_le₁ : ∀ w ∈ st₁.resVars.getD idx₁ [],
          ∃ (ℓ : Fin h) (u : Fin n), ℓ.val ≤ start + d ∧ w = byVar ℓ u := fun w hw => by
        obtain ⟨ℓ, u, hℓ, heq, _⟩ := hrv₁ w hw
        exact ⟨ℓ, u, hℓ, heq⟩
      have hrv_fresh₁ : ∀ lt' ∈ rem, byVar ⟨start + d, hsd⟩ lt'.var ∉ st₁.resVars.getD idx₁ [] := by
        intro lt' hlt' hm
        obtain ⟨ℓ, u, _, heq, hne⟩ := hrv₁ _ hm
        obtain ⟨hℓeq, hueq⟩ := byVar_inj heq
        have hℓval : ℓ.val = start + d := Fin.ext_iff.mp hℓeq.symm
        exact hne hℓval lt' (List.mem_dedup.mp hlt') hueq
      have hcur_sub_loop : ∀ lt ∈ C₁,
          (∃ lt₀ ∈ rem, lt = liftLitAt h ⟨start + d, hsd⟩ lt₀) ∨
          (∃ lt₀ ∈ ([] : Clause n), lt = liftLitAt h ⟨start + d + 1, hk1⟩ lt₀) := by
        intro lt hlt
        obtain ⟨lt₀, hlt₀, heq⟩ := hlift₁.1 lt hlt
        exact Or.inl ⟨lt₀, List.mem_dedup.mpr hlt₀, heq⟩
      obtain ⟨st₂, idx₂, C₂, hle₂, hlen₂, hlt₂, hcl₂, hlift₂, hpref₂, hrv₂⟩ :=
        shiftLiteralsLoop hk1 Γ rem [] baseC st₁ idx₁ C₁ hnd_vars hnt
          (fun lt hlt => ⟨List.mem_dedup.mp hlt, fun hm => by cases hm⟩)
          (fun _ hm => by cases hm)
          (fun lt₀ hlt₀ => Or.inl (List.mem_dedup.mpr hlt₀))
          hlt₁ hcl₁ hcur_sub_loop
          (fun lt₀ hlt₀ => hlift₁.2 lt₀ (List.mem_dedup.mp hlt₀))
          (fun _ hm => by cases hm)
          hrv_le₁ hrv_fresh₁
      have hstrict₂ : ∀ w ∈ st₂.resVars.getD idx₂ [],
          ∃ (ℓ : Fin h) (u : Fin n), ℓ.val < start + (d + 1) ∧ w = byVar ℓ u := by
        intro w hw
        obtain ⟨ℓ, u, hℓ, heq⟩ := hrv₂ w hw
        exact ⟨ℓ, u, by omega, heq⟩
      refine ⟨st₂, idx₂, C₂, Nat.le_trans hle₁ hle₂, ?_, hlt₂, hcl₂, hlift₂,
        fun j hj => ?_, fun _ => hstrict₂, ?_⟩
      · have h2le : 2 * rem.length ≤ 2 * n := Nat.mul_le_mul_left 2 hrem_len
        have hmul : 2 * (d + 1) * n = 2 * d * n + 2 * n := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega
      · have hj1 : j < st₁.steps.length := Nat.lt_of_lt_of_le hj hle₁
        have hp2 := hpref₂ j hj1
        have hp1 := hpref₁ j hj
        exact ⟨hp2.1.trans hp1.1, hp2.2.trans hp1.2⟩
      · exact resVarsBoundAt_lt_of (Nat.lt_succ_self (start + d)) hrv₂

private theorem resolve_noTaut_var_nin {n : Nat} {v : Fin n} {cL cR c : Clause n}
    (hntL : noTautClause cL = true) (hntR : noTautClause cR = true)
    (hpos : ⟨v, true⟩ ∈ cL) (hneg : ⟨v, false⟩ ∈ cR)
    (hsub : ∀ lt ∈ c, (lt ∈ cL ∧ lt ≠ ⟨v, true⟩) ∨ (lt ∈ cR ∧ lt ≠ ⟨v, false⟩)) :
    ∀ lt ∈ c, lt.var ≠ v := by
  intro lt hlt hvar
  rcases hsub lt hlt with ⟨hL, hne⟩ | ⟨hR, hne⟩
  · have heq : lt = ⟨v, false⟩ := by
      rcases lt with ⟨u, s⟩
      dsimp only at hvar
      cases s with
      | false => rw [hvar]
      | true => exact absurd (by rw [hvar]) hne
    exact noTautClause_eq_true_iff.mp hntL ⟨v, true⟩ hpos (by simpa [negLit, ← heq] using hL)
  · have heq : lt = ⟨v, true⟩ := by
      rcases lt with ⟨u, s⟩
      dsimp only at hvar
      cases s with
      | true => rw [hvar]
      | false => exact absurd (by rw [hvar]) hne
    exact noTautClause_eq_true_iff.mp hntR ⟨v, false⟩ hneg (by simpa [negLit, ← heq] using hR)

private theorem by_axiom_budget (h n target : Nat) (hh : 1 ≤ h) (hn : 1 ≤ n)
    (ht : target < h) : 1 + 2 * target * n ≤ 6 * h * n := by
  have h1 : 1 ≤ h * n := Nat.mul_pos hh hn
  have h2 : 2 * target * n ≤ 2 * h * n :=
    Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 (Nat.le_of_lt ht))
  have hm2 : 2 * h * n = 2 * (h * n) := Nat.mul_assoc 2 h n
  have hm6 : 6 * h * n = 6 * (h * n) := Nat.mul_assoc 6 h n
  omega

private theorem by_resolve_budget (h n dL dR : Nat) (hh : 1 ≤ h) (hn : 1 ≤ n)
    (hdL : dL ≤ h) (hdR : dR ≤ h) : 2 * dL * n + 2 * dR * n + 1 ≤ 6 * h * n := by
  have h1 : 1 ≤ h * n := Nat.mul_pos hh hn
  have hL : 2 * dL * n ≤ 2 * h * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hdL)
  have hR : 2 * dR * n ≤ 2 * h * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hdR)
  have hm2 : 2 * h * n = 2 * (h * n) := Nat.mul_assoc 2 h n
  have hm6 : 6 * h * n = 6 * (h * n) := Nat.mul_assoc 6 h n
  omega

private structure WalkState {n h : Nat} {Γ : CNF n} {D : DAGResProof Γ}
    (LD : ValidDAGLevels D h) (k : Nat) where
  st : SimState h Γ
  len_le : st.steps.length ≤ 6 * h * n * k
  nodeOut : List (Nat × Clause (h * n))
  nodeOut_len : nodeOut.length = k
  nodeOut_spec : ∀ i (hi : i < k) (hiD : i < D.steps.length),
    let target := LD.level i - 1
    have htarget : target < h := by
      have h1 := LD.one_le i hiD
      have h2 := LD.le_h i hiD
      omega
    let entry := nodeOut[i]'(by rw [nodeOut_len]; exact hi)
    entry.1 < st.steps.length ∧
    st.steps[entry.1]?.map DAGResStep.clause = some entry.2 ∧
    IsLiftedAt h target htarget D.steps[i].clause entry.2 ∧
    ResVarsBoundAt h target D.steps[i].clause st entry.1

private theorem simulateOneStep {n h : Nat} (hh : 1 ≤ h) (hn : 1 ≤ n)
    {Γ : CNF n} {D : DAGResProof Γ} (LD : ValidDAGLevels D h)
    {k : Nat} (hk : k < D.steps.length) (ws : WalkState LD k) :
    Nonempty (WalkState LD (k + 1)) := by
  let s := D.steps[k]
  let target := LD.level k - 1
  have h1 := LD.one_le k hk
  have h2 := LD.le_h k hk
  have htarget : target < h := by omega
  have hnt_k : noTautClause s.clause = true := isWeakeningFreeSteps_noTaut_at LD.wf k hk
  have hwf_k : IsWeakeningFreeStep ([] ++ (D.steps.take k).map DAGResStep.clause) s :=
    isWeakeningFreeSteps_lookup D.steps [] LD.wf k hk
  have hval_k : s.isValid Γ ([] ++ (D.steps.take k).map DAGResStep.clause) = true :=
    dagStepsValid_lookup Γ D.steps [] D.valid k hk
  have hFinish : ∃ (stF : SimState h Γ) (outIdx : Nat) (outC : Clause (h * n)),
      ws.st.steps.length ≤ stF.steps.length ∧
      stF.steps.length ≤ ws.st.steps.length + 6 * h * n ∧
      outIdx < stF.steps.length ∧
      stF.steps[outIdx]?.map DAGResStep.clause = some outC ∧
      IsLiftedAt h target htarget s.clause outC ∧
      (∀ j, j < ws.st.steps.length → stF.steps[j]? = ws.st.steps[j]? ∧
        stF.resVars.getD j [] = ws.st.resVars.getD j []) ∧
      ResVarsBoundAt h target s.clause stF outIdx := by
    cases hs : s with
    | axiomClause c =>
        have hs_cl : s.clause = c := by rw [hs]; rfl
        have hc : c ∈ Γ := by
          rw [hs] at hval_k
          exact of_decide_eq_true hval_k
        let c0 := liftClauseAt h ⟨0, hh⟩ c
        have hc0 : c0 ∈ bussYolcuTranslate Γ h := liftClauseAt_zero_mem_bussYolcuTranslate hh hc
        obtain ⟨st₁, hlen₁, hpref₁, hcl₁, hrv₁⟩ := simState_push_axiom ws.st c0 hc0
        let idx₁ := ws.st.steps.length
        have hlt₁ : idx₁ < st₁.steps.length := by rw [hlen₁]; exact Nat.lt_succ_self _
        have hrvB₁ : ResVarsBoundAt h 0 c st₁ idx₁ := by
          intro w hw
          dsimp only [idx₁] at hw; rw [hrv₁] at hw; cases hw
        have hnt_c : noTautClause c = true := by rw [← hs_cl]; exact hnt_k
        obtain ⟨st₂, outIdx, outC, _, hlen₂, hout_lt, hout_cl, hout_lift, hpref₂, _, hout_rv⟩ :=
          shiftAcrossLevels Γ c hnt_c target 0 (by omega) st₁ idx₁ c0 hlt₁ hcl₁
            (isLiftedAt_liftClauseAt hh c) hrvB₁
        have hbud := by_axiom_budget h n target hh hn htarget
        refine ⟨st₂, outIdx, outC, by omega, by omega, hout_lt, hout_cl, ?_, fun j hj => ?_, ?_⟩
        · dsimp only [DAGResStep.clause]; simpa [Nat.zero_add] using hout_lift
        · have hj1 : j < st₁.steps.length := by rw [hlen₁]; exact Nat.lt_succ_of_lt hj
          have hp2 := hpref₂ j hj1
          have hp1 := hpref₁ j hj
          exact ⟨hp2.1.trans hp1.1, hp2.2.trans hp1.2⟩
        · dsimp only [DAGResStep.clause]; simpa [Nat.zero_add] using hout_rv
    | weaken _ _ =>
        rw [hs] at hwf_k
        exact False.elim hwf_k
    | resolve v iL iR c =>
        have hs_cl : s.clause = c := by rw [hs]; rfl
        obtain ⟨hiL, hiR, hLL, hLR⟩ := LD.resolve_lt k hk v iL iR c hs
        have hiLD : iL < D.steps.length := Nat.lt_trans hiL hk
        have hiRD : iR < D.steps.length := Nat.lt_trans hiR hk
        have h1L := LD.one_le iL hiLD
        have h1R := LD.one_le iR hiRD
        let ℓL := LD.level iL - 1
        let ℓR := LD.level iR - 1
        have hℓL_lt : ℓL < target := by omega
        have hℓR_lt : ℓR < target := by omega
        let dL := target - ℓL
        let dR := target - ℓR
        have hdL_pos : 0 < dL := by omega
        have hdR_pos : 0 < dR := by omega
        have hsumL : ℓL + dL = target := by omega
        have hsumR : ℓR + dR = target := by omega
        have hspecL := ws.nodeOut_spec iL hiL hiLD
        have hspecR := ws.nodeOut_spec iR hiR hiRD
        let eL := ws.nodeOut[iL]'(by rw [ws.nodeOut_len]; exact hiL)
        let eR := ws.nodeOut[iR]'(by rw [ws.nodeOut_len]; exact hiR)
        obtain ⟨heL_lt, heL_cl, heL_lift, heL_rv⟩ := hspecL
        obtain ⟨heR_lt, heR_cl, heR_lift, heR_rv⟩ := hspecR
        have hntL : noTautClause D.steps[iL].clause = true :=
          isWeakeningFreeSteps_noTaut_at LD.wf iL hiLD
        have hntR : noTautClause D.steps[iR].clause = true :=
          isWeakeningFreeSteps_noTaut_at LD.wf iR hiRD
        have hℓL_lt_h : ℓL + dL < h := by rw [hsumL]; exact htarget
        have heL_lift' : IsLiftedAt h ℓL (Nat.lt_of_le_of_lt (Nat.le_add_right ℓL dL) hℓL_lt_h)
            D.steps[iL].clause eL.2 := heL_lift
        obtain ⟨st₁, idxL', cL', hle₁, hlen₁, hltL', hclL', hliftL', hpref₁, hstrictL', _⟩ :=
          shiftAcrossLevels Γ D.steps[iL].clause hntL dL ℓL hℓL_lt_h
            ws.st eL.1 eL.2 heL_lt heL_cl heL_lift' heL_rv
        have hstrictL'' := hstrictL' hdL_pos
        have hsumL_lift : IsLiftedAt h target htarget D.steps[iL].clause cL' := by
          simpa [hsumL] using hliftL'
        have heR_lt₁ : eR.1 < st₁.steps.length := Nat.lt_of_lt_of_le heR_lt hle₁
        have heR_cl₁ : st₁.steps[eR.1]?.map DAGResStep.clause = some eR.2 := by
          rw [(hpref₁ eR.1 heR_lt).1]; exact heR_cl
        have heR_rv₁ : ResVarsBoundAt h ℓR D.steps[iR].clause st₁ eR.1 := by
          intro w hw
          rw [(hpref₁ eR.1 heR_lt).2] at hw
          exact heR_rv w hw
        have hℓR_lt_h : ℓR + dR < h := by rw [hsumR]; exact htarget
        have heR_lift' : IsLiftedAt h ℓR (Nat.lt_of_le_of_lt (Nat.le_add_right ℓR dR) hℓR_lt_h)
            D.steps[iR].clause eR.2 := heR_lift
        obtain ⟨st₂, idxR', cR', hle₂, hlen₂, hltR', hclR', hliftR', hpref₂, hstrictR', _⟩ :=
          shiftAcrossLevels Γ D.steps[iR].clause hntR dR ℓR hℓR_lt_h
            st₁ eR.1 eR.2 heR_lt₁ heR_cl₁ heR_lift' heR_rv₁
        have hstrictR'' := hstrictR' hdR_pos
        have hsumR_lift : IsLiftedAt h target htarget D.steps[iR].clause cR' := by
          simpa [hsumR] using hliftR'
        have hltL'' : idxL' < st₂.steps.length := Nat.lt_of_lt_of_le hltL' hle₂
        have hclL'' : st₂.steps[idxL']?.map DAGResStep.clause = some cL' := by
          rw [(hpref₂ idxL' hltL').1]; exact hclL'
        have hrvL'' : ∀ w ∈ st₂.resVars.getD idxL' [],
            ∃ (ℓ : Fin h) (u : Fin n), ℓ.val < target ∧ w = byVar ℓ u := by
          intro w hw
          rw [(hpref₂ idxL' hltL').2] at hw
          simpa [hsumL] using hstrictL'' w hw
        have hrvR'' : ∀ w ∈ st₂.resVars.getD idxR' [],
            ∃ (ℓ : Fin h) (u : Fin n), ℓ.val < target ∧ w = byVar ℓ u := by
          intro w hw
          simpa [hsumR] using hstrictR'' w hw
        let vT : Fin (h * n) := byVar ⟨target, htarget⟩ v
        let cT : Clause (h * n) := liftClauseAt h ⟨target, htarget⟩ c
        have hninL : vT ∉ st₂.resVars.getD idxL' [] := by
          intro hm
          obtain ⟨ℓ, _, hℓ, heq⟩ := hrvL'' vT hm
          have heqℓ := Fin.ext_iff.mp (byVar_inj heq).1
          dsimp only at heqℓ
          omega
        have hninR : vT ∉ st₂.resVars.getD idxR' [] := by
          intro hm
          obtain ⟨ℓ, _, hℓ, heq⟩ := hrvR'' vT hm
          have heqℓ := Fin.ext_iff.mp (byVar_inj heq).1
          dsimp only at heqℓ
          omega
        let prevK : List (Clause n) := [] ++ (D.steps.take k).map DAGResStep.clause
        have hprevL : prevK[iL]? = some D.steps[iL].clause := by
          dsimp only [prevK]
          rw [List.nil_append, List.getElem?_map]
          exact prev_eq_take_clauses hiL (Nat.le_of_lt hk)
        have hprevR : prevK[iR]? = some D.steps[iR].clause := by
          dsimp only [prevK]
          rw [List.nil_append, List.getElem?_map]
          exact prev_eq_take_clauses hiR (Nat.le_of_lt hk)
        have hval_res : (DAGResStep.resolve v iL iR c).isValid Γ prevK = true := by
          rw [← hs]; exact hval_k
        dsimp only [DAGResStep.isValid] at hval_res
        rw [hprevL, hprevR] at hval_res
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hval_res
        rcases hval_res with ⟨⟨⟨hpos, hneg⟩, hallL⟩, hallR⟩
        have hv_step : (DAGResStep.resolve vT idxL' idxR' cT).isValid
            (bussYolcuTranslate Γ h) (st₂.steps.map DAGResStep.clause) = true := by
          dsimp only [DAGResStep.isValid]
          rw [List.getElem?_map, List.getElem?_map, hclL'', hclR']
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · exact hsumL_lift.2 ⟨v, true⟩ hpos
          · exact hsumR_lift.2 ⟨v, false⟩ hneg
          · intro lt hlt
            obtain ⟨lt₀, hlt₀, rfl⟩ := hsumL_lift.1 lt hlt
            rcases hallL lt₀ hlt₀ with rfl | hmem
            · exact Or.inl rfl
            · exact Or.inr (List.mem_map.mpr ⟨lt₀, hmem, rfl⟩)
          · intro lt hlt
            obtain ⟨lt₀, hlt₀, rfl⟩ := hsumR_lift.1 lt hlt
            rcases hallR lt₀ hlt₀ with rfl | hmem
            · exact Or.inl rfl
            · exact Or.inr (List.mem_map.mpr ⟨lt₀, hmem, rfl⟩)
        obtain ⟨st₃, hlen₃, hpref₃, hcl₃, hrv₃⟩ :=
          simState_push_resolve st₂ vT idxL' idxR' cT hltL'' hltR' hv_step hninL hninR
        let outIdx := st₂.steps.length
        have hout_lt : outIdx < st₃.steps.length := by rw [hlen₃]; exact Nat.lt_succ_self _
        have hwf_res : IsWeakeningFreeStep prevK (.resolve v iL iR c) := by
          rw [← hs]; exact hwf_k
        obtain ⟨_, cL0, cR0, hgetL0, hgetR0, hwf_sub⟩ := hwf_res
        rw [hprevL, Option.some.injEq] at hgetL0
        rw [hprevR, Option.some.injEq] at hgetR0
        subst hgetL0; subst hgetR0
        have hvar_nin := resolve_noTaut_var_nin hntL hntR hpos hneg hwf_sub
        have hout_rv : ResVarsBoundAt h target c st₃ outIdx := by
          intro w hw
          dsimp only [outIdx] at hw
          rw [hrv₃ w] at hw
          rcases hw with rfl | hwL | hwR
          · exact ⟨⟨target, htarget⟩, v, Nat.le_refl target, rfl, fun _ => hvar_nin⟩
          · obtain ⟨ℓ, u, hℓ, heq⟩ := hrvL'' w hwL
            exact ⟨ℓ, u, Nat.le_of_lt hℓ, heq, fun heq_t => by omega⟩
          · obtain ⟨ℓ, u, hℓ, heq⟩ := hrvR'' w hwR
            exact ⟨ℓ, u, Nat.le_of_lt hℓ, heq, fun heq_t => by omega⟩
        have hbud := by_resolve_budget h n dL dR hh hn (by omega) (by omega)
        refine ⟨st₃, outIdx, cT, by omega, by omega, hout_lt, hcl₃, ?_, fun j hj => ?_, ?_⟩
        · dsimp only [DAGResStep.clause]; exact isLiftedAt_liftClauseAt htarget c
        · have hj1 : j < st₁.steps.length := Nat.lt_of_lt_of_le hj hle₁
          have hj2 : j < st₂.steps.length := Nat.lt_of_lt_of_le hj1 hle₂
          have hp3 := hpref₃ j hj2
          have hp2 := hpref₂ j hj1
          have hp1 := hpref₁ j hj
          exact ⟨hp3.1.trans (hp2.1.trans hp1.1), hp3.2.trans (hp2.2.trans hp1.2)⟩
        · dsimp only [DAGResStep.clause]; exact hout_rv
  obtain ⟨stF, outIdx, outC, hleF, hlenF, hout_lt, hout_cl, hout_lift, hprefF, hout_rv⟩ := hFinish
  let newNodeOut := ws.nodeOut ++ [(outIdx, outC)]
  refine ⟨{
    st := stF
    len_le := by
      have hmul : 6 * h * n * (k + 1) = 6 * h * n * k + 6 * h * n := by
        rw [Nat.mul_add, Nat.mul_one]
      have hws := ws.len_le
      omega
    nodeOut := newNodeOut
    nodeOut_len := by simp [newNodeOut, ws.nodeOut_len]
    nodeOut_spec := fun i hi hiD => by
      by_cases hik : i < k
      · have hi' : i < ws.nodeOut.length := by rw [ws.nodeOut_len]; exact hik
        have hget : newNodeOut[i]'(by rw [List.length_append, ws.nodeOut_len]; exact hi) =
            ws.nodeOut[i]'hi' := List.getElem_append_left hi'
        obtain ⟨hprev_lt, hprev_cl, hprev_lift, hprev_rv⟩ := ws.nodeOut_spec i hik hiD
        have hp := hprefF (ws.nodeOut[i]'hi').1 hprev_lt
        refine ⟨by simpa only [hget] using Nat.lt_of_lt_of_le hprev_lt hleF, ?_, ?_, fun w hw => ?_⟩
        · simp only [hget]; rw [hp.1]; exact hprev_cl
        · simpa only [hget] using hprev_lift
        · simp only [hget] at hw; rw [hp.2] at hw; exact hprev_rv w hw
      · have heq : i = k := by omega
        subst i
        have hget : newNodeOut[k]'(by rw [List.length_append, ws.nodeOut_len]; exact hi) =
            (outIdx, outC) := by
          have hlen_w : ws.nodeOut.length = k := ws.nodeOut_len
          dsimp only [newNodeOut]
          simp [hlen_w]
        refine ⟨by simpa only [hget] using hout_lt, by simpa only [hget] using hout_cl,
          by simpa only [hget] using hout_lift, by simpa only [hget] using hout_rv⟩ }⟩

private theorem simulateLoop {n h : Nat} (hh : 1 ≤ h) (hn : 1 ≤ n)
    {Γ : CNF n} {D : DAGResProof Γ} (LD : ValidDAGLevels D h) :
    ∀ k, k ≤ D.steps.length → Nonempty (WalkState LD k)
  | 0, _ =>
      ⟨{ st :=
           { steps := []
             valid := rfl
             reg := rfl
             resVars := []
             resVars_eq := rfl
             resVars_len := rfl }
         len_le := Nat.zero_le _
         nodeOut := []
         nodeOut_len := rfl
         nodeOut_spec := fun _ hi => by cases hi }⟩
  | k + 1, hk => by
      obtain ⟨ws⟩ := simulateLoop hh hn LD k (Nat.le_of_lt hk)
      exact simulateOneStep hh hn LD hk ws

/-- **Theorem (`bussYolcu_dagRes_to_regularRes_bounded`, Buss–Yolcu *IPL* 2024):**
under `1 ≤ n` and `ValidDAGLevels D h` (`1 ≤ L_D(p) ≤ h`), there exists a
`RegularResProof (bussYolcuTranslate Γ h)` of size at most `6 * h * n * D.size`. -/
theorem bussYolcu_dagRes_to_regularRes_bounded {n h : Nat} (hn : 1 ≤ n) {Γ : CNF n}
    {D : DAGResProof Γ} (LD : ValidDAGLevels D h) :
    ∃ π : RegularResProof (bussYolcuTranslate Γ h), π.size ≤ 6 * h * n * D.size := by
  have hpos : 0 < D.steps.length := List.length_pos_of_ne_nil D.nonempty
  have hh : 1 ≤ h := Nat.le_trans (LD.one_le 0 hpos) (LD.le_h 0 hpos)
  obtain ⟨ws⟩ := simulateLoop hh hn LD D.steps.length (Nat.le_refl _)
  let last := D.steps.length - 1
  have hlast_lt : last < D.steps.length := Nat.sub_lt hpos Nat.zero_lt_one
  have hspec := ws.nodeOut_spec last hlast_lt hlast_lt
  let entry := ws.nodeOut[last]'(by rw [ws.nodeOut_len]; exact hlast_lt)
  have hidx_lt : entry.1 < ws.st.steps.length := hspec.1
  have hcl_eq : ws.st.steps[entry.1]?.map DAGResStep.clause = some entry.2 := hspec.2.1
  have hlift : IsLiftedAt h (LD.level last - 1) _ D.steps[last].clause entry.2 := hspec.2.2.1
  have hlast_nil : D.steps[last].clause = [] := by
    dsimp only [last]
    rw [← List.getLast_eq_getElem D.nonempty]
    exact D.last_nil
  rw [hlast_nil] at hlift
  have hentry_nil : entry.2 = [] := isLiftedAt_empty _ hlift
  let finalSteps := ws.st.steps.take (entry.1 + 1)
  have hne : finalSteps ≠ [] := by
    intro he
    have h0 : finalSteps.length = 0 := by rw [he]; rfl
    have htk : finalSteps.length = entry.1 + 1 :=
      List.length_take_of_le (Nat.succ_le_of_lt hidx_lt)
    omega
  refine ⟨{
    steps := finalSteps
    valid := dagStepsValid_take (bussYolcuTranslate Γ h) ws.st.steps [] (entry.1 + 1) ws.st.valid
    regular := dagStepsRegular_take ws.st.steps [] (entry.1 + 1) ws.st.reg
    nonempty := hne
    last_nil := by
      have htk : finalSteps.length = entry.1 + 1 :=
        List.length_take_of_le (Nat.succ_le_of_lt hidx_lt)
      rw [List.getLast_eq_getElem hne]
      have hget : finalSteps[finalSteps.length - 1] = ws.st.steps[entry.1] := by
        simp only [finalSteps, htk, Nat.add_sub_cancel, List.getElem_take]
      have hstep_cl : ws.st.steps[entry.1].clause = entry.2 := by
        rw [List.getElem?_eq_getElem hidx_lt, Option.map_some, Option.some.injEq] at hcl_eq
        exact hcl_eq
      rw [hget, hstep_cl, hentry_nil]
  }, ?_⟩
  dsimp only [RegularResProof.size, DAGResProof.size, finalSteps]
  have h1 : (ws.st.steps.take (entry.1 + 1)).length ≤ ws.st.steps.length := by
    rw [List.length_take]; exact Nat.min_le_right _ _
  exact Nat.le_trans h1 ws.len_le

/-- General-`n` variant of `bussYolcu_dagRes_to_regularRes_bounded` accommodating `n = 0` via
`max 1 n` (`≤ 6 * h * max 1 n * D.size`). -/
theorem bussYolcu_dagRes_to_regularRes_anyN {n h : Nat} {Γ : CNF n}
    {D : DAGResProof Γ} (LD : ValidDAGLevels D h) :
    ∃ π : RegularResProof (bussYolcuTranslate Γ h), π.size ≤ 6 * h * max 1 n * D.size := by
  by_cases hn : 1 ≤ n
  · obtain ⟨π, hsz⟩ := bussYolcu_dagRes_to_regularRes_bounded hn LD
    rw [Nat.max_eq_right hn]
    exact ⟨π, hsz⟩
  · have hn0 : n = 0 := by omega
    subst hn0
    have hpos : 0 < D.steps.length := List.length_pos_of_ne_nil D.nonempty
    have hh : 1 ≤ h := Nat.le_trans (LD.one_le 0 hpos) (LD.le_h 0 hpos)
    have hwf0 := isWeakeningFreeSteps_lookup D.steps [] LD.wf 0 hpos
    have hval0 := dagStepsValid_lookup Γ D.steps [] D.valid 0 hpos
    have hc_nil : ∃ c ∈ Γ, c = [] := by
      cases hs0 : D.steps[0] with
      | axiomClause c =>
          rw [hs0] at hval0
          have hc : c ∈ Γ := of_decide_eq_true hval0
          have heq : c = [] := List.eq_nil_iff_forall_not_mem.mpr fun lt _ =>
            Nat.not_lt_zero _ lt.var.isLt
          exact ⟨c, hc, heq⟩
      | weaken _ _ => rw [hs0] at hwf0; exact False.elim hwf0
      | resolve v _ _ _ => exact False.elim (Nat.not_lt_zero _ v.isLt)
    obtain ⟨c, hc, rfl⟩ := hc_nil
    have hmem : ([] : Clause (h * 0)) ∈ bussYolcuTranslate Γ h := by
      simpa [liftClauseAt] using liftClauseAt_zero_mem_bussYolcuTranslate hh hc
    refine ⟨{
      steps := [.axiomClause []]
      valid := by simpa [dagStepsValid, DAGResStep.isValid] using decide_eq_true hmem
      regular := rfl
      nonempty := List.cons_ne_nil _ _
      last_nil := rfl
    }, ?_⟩
    have hD1 : 1 ≤ D.size := D.one_le_size
    have hmax : max 1 0 = 1 := rfl
    rw [hmax, Nat.mul_one]
    have hle : 1 ≤ 6 * h * D.size := by
      calc 1 = 1 * 1 * 1 := rfl
        _ ≤ 6 * h * D.size := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hh) hD1
    exact hle

/-! ## Section 4: General `DAGRes` Simulation & `CNFProofSystem` Effective Simulation -/

/-- **Buss–Yolcu (*IPL* 2024) General `DAGRes → RegularRes` Theorem (`1 ≤ n`):**
every general `DAGResProof Γ` of size `s` effectively yields a `RegularResProof` of
`bussYolcuTranslate Γ s` of size `≤ 6 * s * n * s`. -/
theorem bussYolcu_general_dagRes_to_regularRes {n : Nat} (hn : 1 ≤ n) {Γ : CNF n}
    (δ : DAGResProof Γ) :
    ∃ π : RegularResProof (bussYolcuTranslate Γ δ.size),
      π.size ≤ 6 * δ.size * n * δ.size := by
  let ⟨D, hwf, hsz⟩ := elimTautAndWeaken δ
  let LD := (canonicalDAGLevels D hwf).weakenMax hsz
  obtain ⟨π, hpi⟩ := bussYolcu_dagRes_to_regularRes_bounded hn LD
  exact ⟨π, Nat.le_trans hpi (Nat.mul_le_mul_left (6 * δ.size * n) hsz)⟩

/-- General-`n` corollary of `bussYolcu_general_dagRes_to_regularRes` accommodating `n = 0`. -/
theorem bussYolcu_general_dagRes_to_regularRes_anyN {n : Nat} {Γ : CNF n} (δ : DAGResProof Γ) :
    ∃ π : RegularResProof (bussYolcuTranslate Γ δ.size),
      π.size ≤ 6 * δ.size * max 1 n * δ.size := by
  let ⟨D, hwf, hsz⟩ := elimTautAndWeaken δ
  let LD := (canonicalDAGLevels D hwf).weakenMax hsz
  obtain ⟨π, hpi⟩ := bussYolcu_dagRes_to_regularRes_anyN LD
  exact ⟨π, Nat.le_trans hpi (Nat.mul_le_mul_left (6 * δ.size * max 1 n) hsz)⟩

/-- **Buss–Yolcu `CNFProofSystem` Effective Simulation (`bussYolcu_cnf_effPSim`):**
synthesizes the full constructive effective simulation properties of `bussYolcuTranslate`:
1. Unsatisfiability equivalence (`bussYolcuTranslate_unsat_iff` for `1 ≤ h`).
2. Linear formula-size overhead `(bussYolcuTranslate Γ h).length ≤ Γ.length + 2 * h * n`.
3. Bounded-level regular simulation `≤ 6 * h * n * D.size` under `ValidDAGLevels D h` (`1 ≤ n`).
4. General unconstrained `DAGRes → regularResSystem` simulation `≤ 6 * s * max 1 n * s`.
5. Sound projection back to `DAGResProof Γ` with non-increasing size (`0 < n`). -/
theorem bussYolcu_cnf_effPSim :
    (∀ {n h : Nat}, 1 ≤ h → ∀ Γ : CNF n,
      (bussYolcuTranslate Γ h).Unsatisfiable ↔ Γ.Unsatisfiable) ∧
    (∀ {n h : Nat} (Γ : CNF n),
      (bussYolcuTranslate Γ h).length ≤ Γ.length + 2 * h * n) ∧
    (∀ {n h : Nat}, 1 ≤ n → ∀ {Γ : CNF n} {D : DAGResProof Γ},
      ValidDAGLevels D h →
      ∃ π : regularResSystem.Proof (bussYolcuTranslate Γ h),
        regularResSystem.size π ≤ 6 * h * n * D.size) ∧
    (∀ {n : Nat} {Γ : CNF n} (δ : DAGResProof Γ),
      ∃ π : regularResSystem.Proof (bussYolcuTranslate Γ δ.size),
        regularResSystem.size π ≤ 6 * δ.size * max 1 n * δ.size) ∧
    (∀ {n h : Nat}, 0 < n → ∀ {Γ : CNF n} (δ : DAGResProof (bussYolcuTranslate Γ h)),
      ∃ D : DAGResProof Γ, D.size ≤ δ.size) :=
  ⟨fun hh Γ => bussYolcuTranslate_unsat_iff hh Γ,
   fun Γ => bussYolcuTranslate_length_le Γ,
   fun {_ _} hn {_ _} LD => bussYolcu_dagRes_to_regularRes_bounded hn LD,
   fun {_ _} δ => bussYolcu_general_dagRes_to_regularRes_anyN δ,
   fun {_ _} hn {_} δ => let ⟨D, hsz⟩ := bussYolcu_project_to_dagRes hn δ; ⟨D, hsz⟩⟩

end PNP.BussYolcuRegularResEffSimCore
