/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.QueryTFNPAndReductionsCore
import PNP.RazborovPCPHPLowerBound
import PNP.SheraliAdamsPHPLowerBound
import PNP.TreeCPCommunicationCore

/-!
# Query-TFNP to Propositional Proof-Complexity Degree and Size Bridge

This module implements the classical Beame–Cook–Edmonds–Impagliazzo–Pitassi (1998) and
Buss–Johnson (2012) dictionary compiling black-box `QueryReduces` reductions into low-degree
Nullstellensatz (`NS`), low-degree Sherali–Adams (`SA`), and bounded-size / bounded-depth
Resolution (`DAGRes` / `TreeRes`) refutations:

1. **CNF Search Problems & Generic Partial-Leaf Decomposition:**
   - `cnfSearchProblem cnf hunsat`: canonical black-box search problem for an unsatisfiable CNF
     formula `cnf`, plus `treeRes_solves_cnfSearch` and `dpll_solves_cnfSearch`.
   - `partialLeaves`: generic choice-free partial-assignment leaf enumeration for any
     `QueryDT Q Ans Out` over a finite answer list `ansList`.

2. **Nullstellensatz Compilation (`PPA_p` → `NS_{ZMod p}` Degree `O(p · d)`):**
   - `SparsePoly` algebraic combinators (`spAdd`, `spMul`, `spMaxDeg`) and modular ideal
     combinations `NSAlgComb` (`toNSProof`, `dtPartitionComb`, `pathMulReduce`).
   - `queryRed_to_modPCount_yields_ns_domain`: compiles any `QueryReduces qd sd` from an
     `NSQueryDomain`-equipped problem to `modPCountProblem p m` into `NSProof (ZMod p)` of degree
     `≤ (p + 1) * qd + sd + dom.degMul`.
   - `pigeon_queryRed_to_modPCount_yields_ns_deg`: specializes to `pigeonProblem n` (`n ≥ 1`),
     yielding `NSProof (ZMod p) (fphpAxioms (ZMod p) (n + 1) n)` of degree
     `≤ (p + 1) * qd + sd + 2`.

3. **Companion Sherali–Adams & Resolution Bridge (`PNP.QueryTFNPProofComplexitySAResBridge`):**
   - To keep each module modular and concise, the Sherali–Adams (`PPADS` / `PPAD` → `SA`
     degree) and Resolution (`PLS` ↔ `TreeRes` / `DAGRes`) compilers are placed in the
     companion module `PNP.QueryTFNPProofComplexitySAResBridge`.
-/

namespace PNP.QueryTFNPBridge

open PNP.QueryTFNP
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.RazborovPCPHPLowerBound
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.TreeCPCommunicationCore

/-! ## Section 1: CNF Search Problems & Generic `partialLeaves` -/

/-- Choice-free index finder locating a falsified clause of an unsatisfiable CNF under `x`. -/
def findFalsifiedClauseIdx {n : Nat} (cnf : CNF n) (x : Fin n → Bool) : Nat :=
  cnf.findIdx fun c => !c.eval x

/-- On an unsatisfiable CNF `cnf`, `findFalsifiedClauseIdx cnf x < cnf.length` and the
selected clause evaluates to `false`. -/
theorem findFalsifiedClauseIdx_spec {n : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable)
    (x : Fin n → Bool) :
    ∃ (h : findFalsifiedClauseIdx cnf x < cnf.length),
      (cnf[findFalsifiedClauseIdx cnf x]'h).eval x = false := by
  have hfalse : cnf.eval x = false := hunsat x
  have hex : ∃ c ∈ cnf, (!c.eval x) = true := by
    by_contra hnone
    have hall : ∀ c ∈ cnf, c.eval x = true := fun c hc => by
      cases hc_ev : c.eval x with
      | true => rfl
      | false => exact False.elim (hnone ⟨c, hc, by simp [hc_ev]⟩)
    have htrue : cnf.eval x = true := by
      dsimp only [CNF.eval]
      exact List.all_eq_true.mpr hall
    rw [htrue] at hfalse
    cases hfalse
  have hlen : findFalsifiedClauseIdx cnf x < cnf.length :=
    List.findIdx_lt_length_of_exists hex
  refine ⟨hlen, ?_⟩
  have hget : (!(cnf[cnf.findIdx (fun c => !c.eval x)]'hlen).eval x) = true :=
    List.findIdx_getElem (w := hlen)
  dsimp only [findFalsifiedClauseIdx]
  cases hc : (cnf[cnf.findIdx (fun c => !c.eval x)]'hlen).eval x with
  | false => rfl
  | true => rw [hc] at hget; cases hget

/-- Canonical black-box search problem for an unsatisfiable CNF `cnf`: given oracle
`x : Fin n → Bool`, return a clause index `s : Fin cnf.length` falsified by `x`. -/
def cnfSearchProblem {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable) :
    QueryTFNPProblem where
  Q := Fin n
  Ans := Bool
  Sol := Fin cnf.length
  Verify x s := (cnf[s.val]'s.isLt).eval x = false
  total x :=
    let ⟨hlen, hev⟩ := findFalsifiedClauseIdx_spec hunsat x
    ⟨⟨findFalsifiedClauseIdx cnf x, hlen⟩, hev⟩

/-- Generic partial-assignment leaf enumeration of a `QueryDT Q Ans Out`, skipping queries
already present in `ρ` to preserve `Nodup` keys along every path. -/
def partialLeaves {Q Ans Out : Type*} [DecidableEq Q] (ansList : List Ans) :
    QueryDT Q Ans Out → List (Q × Ans) → List (List (Q × Ans) × Out)
  | .leaf out, ρ => [(ρ, out)]
  | .branch q k, ρ =>
    match ρ.lookup q with
    | some a => partialLeaves ansList (k a) ρ
    | none => ansList.flatMap fun a => partialLeaves ansList (k a) ((q, a) :: ρ)

/-- Length of every leaf path returned by `partialLeaves` is bounded by `ρ.length + d`. -/
theorem partialLeaves_length_le {Q Ans Out : Type*} [DecidableEq Q] (ansList : List Ans)
    {d : Nat} {t : QueryDT Q Ans Out} (ht : t.DepthLe d) :
    ∀ {ρ₀ ρ : List (Q × Ans)} {out : Out},
      (ρ, out) ∈ partialLeaves ansList t ρ₀ → ρ.length ≤ ρ₀.length + d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf v =>
      intro ρ₀ ρ out hmem
      simp only [partialLeaves, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact Nat.le_refl _
    | branch _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf v =>
      intro ρ₀ ρ out hmem
      simp only [partialLeaves, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      omega
    | branch q k =>
      intro ρ₀ ρ out hmem
      unfold partialLeaves at hmem
      cases hlu : ρ₀.lookup q with
      | some a =>
        rw [hlu] at hmem
        have hle := ih (ht a) hmem
        omega
      | none =>
        rw [hlu] at hmem
        obtain ⟨a, _, hmem_a⟩ := List.mem_flatMap.mp hmem
        have hle := ih (ht a) hmem_a
        simp only [List.length_cons] at hle
        omega

/-- Every path returned by `partialLeaves` extends `ρ₀` (`ρ₀ ⊆ ρ`). -/
theorem partialLeaves_subset {Q Ans Out : Type*} [DecidableEq Q] (ansList : List Ans)
    (t : QueryDT Q Ans Out) :
    ∀ {ρ₀ ρ : List (Q × Ans)} {out : Out},
      (ρ, out) ∈ partialLeaves ansList t ρ₀ → ρ₀ ⊆ ρ := by
  induction t with
  | leaf _ =>
    intro ρ₀ ρ out hmem
    simp only [partialLeaves, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact List.Subset.refl _
  | branch q k ih =>
    intro ρ₀ ρ out hmem
    unfold partialLeaves at hmem
    cases hlu : ρ₀.lookup q with
    | some a =>
      rw [hlu] at hmem
      exact ih a hmem
    | none =>
      rw [hlu] at hmem
      obtain ⟨a, _, hmem_a⟩ := List.mem_flatMap.mp hmem
      exact List.Subset.trans (List.subset_cons_self _ _) (ih a hmem_a)

/-- Predicate asserting that no two entries in `ρ : List (Q × Ans)` share the same query key. -/
def NodupKeys {Q Ans : Type*} (ρ : List (Q × Ans)) : Prop :=
  (ρ.map Prod.fst).Nodup

/-- Membership follows from `ρ.lookup q = some a`. -/
theorem mem_of_lookup_some {Q Ans : Type*} [DecidableEq Q] {ρ : List (Q × Ans)}
    {q : Q} {a : Ans} (h : ρ.lookup q = some a) : (q, a) ∈ ρ := by
  induction ρ with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨q₀, a₀⟩
    dsimp only [List.lookup] at h
    by_cases heq : q == q₀
    · rw [heq] at h
      injection h with ha
      subst ha
      have hqq : q = q₀ := beq_iff_eq.mp heq
      subst hqq
      exact List.mem_cons_self
    · rw [Bool.eq_false_iff.mpr heq] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Lookup hits any member of a `NodupKeys` list. -/
theorem lookup_eq_some_of_mem {Q Ans : Type*} [DecidableEq Q] {ρ : List (Q × Ans)}
    (hnd : NodupKeys ρ) {q : Q} {a : Ans} (hmem : (q, a) ∈ ρ) :
    ρ.lookup q = some a := by
  induction ρ with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨q₀, a₀⟩
    have hnd_rest : NodupKeys rest := (List.nodup_cons.mp hnd).2
    have hnq₀ : q₀ ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
    rcases List.mem_cons.mp hmem with hpair | hrest
    · cases hpair
      simp [List.lookup]
    · have hne : q ≠ q₀ := by
        intro heq; subst heq
        exact hnq₀ (List.mem_map.mpr ⟨(q, a), hrest, rfl⟩)
      have hbf : (q == q₀) = false := beq_false_of_ne hne
      dsimp only [List.lookup]
      rw [hbf, ih hnd_rest hrest]

/-- If `ρ.lookup q = none`, then `q ∉ ρ.map Prod.fst`. -/
theorem not_mem_fst_of_lookup_none {Q Ans : Type*} [DecidableEq Q] {ρ : List (Q × Ans)}
    {q : Q} (h : ρ.lookup q = none) : q ∉ ρ.map Prod.fst := by
  induction ρ with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨q₀, a₀⟩
    dsimp only [List.lookup] at h
    by_cases heq : q == q₀
    · rw [heq] at h; cases h
    · simp only [heq] at h
      have hne : q ≠ q₀ := fun hqq => heq (beq_iff_eq.mpr hqq)
      intro hmem
      simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact hne rfl
      · exact ih h hrest

/-- `partialLeaves` preserves `NodupKeys`. -/
theorem partialLeaves_nodupKeys {Q Ans Out : Type*} [DecidableEq Q] (ansList : List Ans)
    (t : QueryDT Q Ans Out) :
    ∀ {ρ₀ ρ : List (Q × Ans)} {out : Out},
      NodupKeys ρ₀ → (ρ, out) ∈ partialLeaves ansList t ρ₀ → NodupKeys ρ := by
  induction t with
  | leaf _ =>
    intro ρ₀ ρ out hnd hmem
    simp only [partialLeaves, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact hnd
  | branch q k ih =>
    intro ρ₀ ρ out hnd hmem
    unfold partialLeaves at hmem
    cases hlu : ρ₀.lookup q with
    | some a =>
      rw [hlu] at hmem
      exact ih a hnd hmem
    | none =>
      rw [hlu] at hmem
      obtain ⟨a, _, hmem_a⟩ := List.mem_flatMap.mp hmem
      apply ih a _ hmem_a
      exact List.nodup_cons.mpr ⟨not_mem_fst_of_lookup_none hlu, hnd⟩

/-- Every leaf `(ρ, out) ∈ partialLeaves ansList t ρ₀` satisfies `t.eval f = out` on every
oracle `f` agreeing with `ρ`. -/
theorem partialLeaves_eval {Q Ans Out : Type*} [DecidableEq Q] (ansList : List Ans)
    (t : QueryDT Q Ans Out) :
    ∀ {ρ₀ ρ : List (Q × Ans)} {out : Out} (f : Q → Ans),
      (ρ, out) ∈ partialLeaves ansList t ρ₀ →
      (∀ p ∈ ρ, f p.1 = p.2) → t.eval f = out := by
  induction t with
  | leaf _ =>
    intro ρ₀ ρ out f hmem _
    simp only [partialLeaves, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    rfl
  | branch q k ih =>
    intro ρ₀ ρ out f hmem hagree
    unfold partialLeaves at hmem
    cases hlu : ρ₀.lookup q with
    | some a =>
      rw [hlu] at hmem
      have hmem_q : (q, a) ∈ ρ₀ := mem_of_lookup_some hlu
      have hsub := partialLeaves_subset ansList (k a) hmem
      have hfq : f q = a := hagree (q, a) (hsub hmem_q)
      dsimp only [QueryDT.eval]
      rw [hfq]
      exact ih a f hmem hagree
    | none =>
      rw [hlu] at hmem
      obtain ⟨a, _, hmem_a⟩ := List.mem_flatMap.mp hmem
      have hsub := partialLeaves_subset ansList (k a) hmem_a
      have hfq : f q = a := hagree (q, a) (hsub List.mem_cons_self)
      dsimp only [QueryDT.eval]
      rw [hfq]
      exact ih a f hmem_a hagree

/-- Number of leaves emitted by `partialLeaves` is bounded by `(max ansList.length 1) ^ d`. -/
theorem partialLeaves_card_le {Q Ans Out : Type*} [DecidableEq Q] (ansList : List Ans)
    {d : Nat} {t : QueryDT Q Ans Out} (ht : t.DepthLe d) :
    ∀ ρ₀, (partialLeaves ansList t ρ₀).length ≤ (max ansList.length 1) ^ d := by
  have hbase : 0 < max ansList.length 1 := by omega
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf _ => intro _; simp [partialLeaves]
    | branch _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ =>
      intro _
      simp only [partialLeaves, List.length_singleton]
      exact Nat.one_le_pow _ _ hbase
    | branch q k =>
      intro ρ₀
      unfold partialLeaves
      cases hlu : ρ₀.lookup q with
      | some a =>
        have h1 := ih (ht a) ρ₀
        have h2 : (max ansList.length 1) ^ d ≤ (max ansList.length 1) ^ (d + 1) := by
          rw [Nat.pow_succ]
          exact Nat.le_mul_of_pos_right _ hbase
        exact le_trans h1 h2
      | none =>
        rw [List.length_flatMap]
        have hsum_gen : ∀ (ls : List Ans),
            (ls.map fun a => (partialLeaves ansList (k a) ((q, a) :: ρ₀)).length).sum ≤
              ls.length * (max ansList.length 1) ^ d := by
          intro ls
          induction ls with
          | nil => simp
          | cons b bs ihbs =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have hb := ih (ht b) ((q, b) :: ρ₀)
            omega
        calc
          (ansList.map fun a => (partialLeaves ansList (k a) ((q, a) :: ρ₀)).length).sum
              ≤ ansList.length * (max ansList.length 1) ^ d := hsum_gen ansList
          _ ≤ max ansList.length 1 * (max ansList.length 1) ^ d :=
              Nat.mul_le_mul_right _ (le_max_left _ _)
          _ = (max ansList.length 1) ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Sub-leaf compatibility: if `(ρ, out) ∈ partialLeaves ansList t τ₁` (`NodupKeys ρ`) and
`τ₀ ⊆ ρ`, then there exists a leaf `(τ', out) ∈ partialLeaves ansList t τ₀` with `τ' ⊆ ρ`. -/
theorem partialLeaves_sub_of_subset {Q Ans Out : Type*} [DecidableEq Q] (ansList : List Ans)
    (hcomplete : ∀ a : Ans, a ∈ ansList)
    (t : QueryDT Q Ans Out) :
    ∀ {τ₀ τ₁ ρ : List (Q × Ans)} {out : Out},
      NodupKeys ρ → τ₀ ⊆ ρ → (ρ, out) ∈ partialLeaves ansList t τ₁ →
      ∃ τ', (τ', out) ∈ partialLeaves ansList t τ₀ ∧ τ' ⊆ ρ := by
  induction t with
  | leaf out' =>
    intro τ₀ τ₁ ρ out _ hsub hmem
    simp only [partialLeaves, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact ⟨τ₀, by simp [partialLeaves], hsub⟩
  | branch q k ih =>
    intro τ₀ τ₁ ρ out hndρ hsub₀ hmem
    have hsub₁ := partialLeaves_subset ansList (.branch q k) hmem
    unfold partialLeaves at hmem
    have hq_in_ρ : ∃ a, (q, a) ∈ ρ ∧ (ρ, out) ∈ partialLeaves ansList (k a)
        (match τ₁.lookup q with | some _ => τ₁ | none => (q, a) :: τ₁) := by
      cases hlu₁ : τ₁.lookup q with
      | some a =>
        rw [hlu₁] at hmem
        exact ⟨a, hsub₁ (mem_of_lookup_some hlu₁), hmem⟩
      | none =>
        rw [hlu₁] at hmem
        obtain ⟨a, _, ha_mem⟩ := List.mem_flatMap.mp hmem
        have hsub_a := partialLeaves_subset ansList (k a) ha_mem
        exact ⟨a, hsub_a List.mem_cons_self, ha_mem⟩
    rcases hq_in_ρ with ⟨a, ha_ρ, ha_mem⟩
    unfold partialLeaves
    cases hlu₀ : τ₀.lookup q with
    | some a₀ =>
      have ha₀_ρ : (q, a₀) ∈ ρ := hsub₀ (mem_of_lookup_some hlu₀)
      have heq1 := lookup_eq_some_of_mem hndρ ha_ρ
      have heq0 := lookup_eq_some_of_mem hndρ ha₀_ρ
      rw [heq1] at heq0
      injection heq0 with haa
      subst haa
      exact ih a hndρ hsub₀ ha_mem
    | none =>
      have hsub_ext : (q, a) :: τ₀ ⊆ ρ := List.cons_subset.mpr ⟨ha_ρ, hsub₀⟩
      obtain ⟨τ', hτ'_mem, hτ'_sub⟩ := ih a hndρ hsub_ext ha_mem
      exact ⟨τ', List.mem_flatMap.mpr ⟨a, hcomplete a, hτ'_mem⟩, hτ'_sub⟩

/-- Depth of a `TreeResTree n`. -/
def treeResDepth {n : Nat} : TreeResTree n → Nat
  | .leaf _ => 0
  | .resolve _ _ l r => max (treeResDepth l) (treeResDepth r) + 1

/-- Depth of a `DPLLTree n`. -/
def dpllDepth {n : Nat} : DPLLTree n → Nat
  | .falsified _ => 0
  | .branch _ l r => max (dpllDepth l) (dpllDepth r) + 1

/-- Depth of `treeResToDPLL t ρ` is at most `treeResDepth t`. -/
theorem treeResToDPLL_depth_le {n : Nat} (t : TreeResTree n) (ρ : PartialAssign n) :
    dpllDepth (treeResToDPLL t ρ) ≤ treeResDepth t := by
  induction t generalizing ρ with
  | leaf _ => exact Nat.le_refl 0
  | resolve v _ l r ihL ihR =>
    dsimp only [treeResToDPLL, treeResDepth]
    cases ρ v with
    | some b =>
      cases b
      · exact le_trans (ihL ρ) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _))
      · exact le_trans (ihR ρ) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _))
    | none =>
      dsimp only [dpllDepth]
      exact Nat.succ_le_succ (max_le_max (ihL _) (ihR _))

/-- Locate the index of clause `c` in `cnf` (returning `0` if absent). -/
def findClauseIdx {n : Nat} (cnf : CNF n) (c : Clause n) : Nat :=
  cnf.findIdx fun c' => decide (c' = c)

/-- If `c ∈ cnf`, then `findClauseIdx cnf c < cnf.length` and selects `c`. -/
theorem findClauseIdx_spec {n : Nat} {cnf : CNF n} {c : Clause n} (hc : c ∈ cnf) :
    ∃ h : findClauseIdx cnf c < cnf.length, (cnf[findClauseIdx cnf c]'h) = c := by
  have hlen : findClauseIdx cnf c < cnf.length :=
    List.findIdx_lt_length_of_exists ⟨c, hc, decide_eq_true rfl⟩
  refine ⟨hlen, ?_⟩
  have hget := List.findIdx_getElem (w := hlen)
  exact of_decide_eq_true hget

/-- Translate a `DPLLTree n` into a `QueryDT (Fin n) Bool (Fin cnf.length)` solving `cnfSearchProblem`. -/
def dpllToQueryDT {n : Nat} (cnf : CNF n) (hne : 0 < cnf.length) :
    DPLLTree n → QueryDT (Fin n) Bool (Fin cnf.length)
  | .falsified c =>
    .leaf (if h : findClauseIdx cnf c < cnf.length then ⟨findClauseIdx cnf c, h⟩ else ⟨0, hne⟩)
  | .branch v l r =>
    .branch v (fun b => if b then dpllToQueryDT cnf hne r else dpllToQueryDT cnf hne l)

/-- `dpllToQueryDT` has depth at most `dpllDepth t`. -/
theorem dpllToQueryDT_depthLe {n : Nat} (cnf : CNF n) (hne : 0 < cnf.length) (t : DPLLTree n) :
    (dpllToQueryDT cnf hne t).DepthLe (dpllDepth t) := by
  induction t with
  | falsified _ => exact trivial
  | branch v l r ihL ihR =>
    intro b
    cases b
    · exact QueryDT.depthLe_mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_refl _)) ihL
    · exact QueryDT.depthLe_mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_refl _)) ihR

/-- Correctness of `dpllToQueryDT` on any valid `DPLLTree`: every total oracle agreeing with `ρ`
outputs a falsified clause index of `cnf`. -/
theorem dpllToQueryDT_spec {n : Nat} (cnf : CNF n) (hne : 0 < cnf.length)
    (ρ : PartialAssign n) (t : DPLLTree n) (hv : t.isValid cnf ρ = true)
    (x : Fin n → Bool) (hagree : ∀ v b, ρ v = some b → x v = b) :
    let s := (dpllToQueryDT cnf hne t).eval x
    (cnf[s.val]'s.isLt).eval x = false := by
  induction t generalizing ρ with
  | falsified c =>
    simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hc_mem, hc_fals⟩ := hv
    obtain ⟨hlt, heq⟩ := findClauseIdx_spec hc_mem
    have heval : (dpllToQueryDT cnf hne (.falsified c)).eval x = ⟨findClauseIdx cnf c, hlt⟩ := by
      dsimp only [dpllToQueryDT, QueryDT.eval]
      split_ifs
      · rfl
    dsimp only
    rw [heval]
    dsimp only
    rw [heq]
    cases hce : c.eval x with
    | false => rfl
    | true =>
      obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff c x).mp hce
      have hf := (Clause.falsifiedBy_iff ρ c).mp hc_fals l hl
      have hxl := hagree l.var (!l.sign) hf
      dsimp only [Lit.eval] at hlev
      rw [hxl] at hlev
      cases hs : l.sign <;> simp [hs] at hlev
  | branch v l r ihL ihR =>
    simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
    obtain ⟨⟨_, hlv⟩, hrv⟩ := hv
    have hset : ∀ {b : Bool}, x v = b → ∀ u b', assignSet ρ v b u = some b' → x u = b' := by
      intro b hxb u b' hub
      by_cases hu : u = v
      · subst hu; simp only [assignSet_self, Option.some.injEq] at hub; rw [hxb, hub]
      · rw [assignSet_ne ρ hu] at hub; exact hagree u b' hub
    dsimp only [dpllToQueryDT, QueryDT.eval]
    cases hxv : x v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ihL (assignSet ρ v false) hlv (hset hxv)
    · simp only [↓reduceIte]
      exact ihR (assignSet ρ v true) hrv (hset hxv)

/-- Every `DPLLRefutation cnf` induces a `SolvesDT (dpllDepth d.tree) (cnfSearchProblem cnf hunsat)`. -/
theorem dpll_solves_cnfSearch {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable)
    (d : DPLLRefutation cnf) :
    SolvesDT (dpllDepth d.tree) (cnfSearchProblem cnf hunsat) := by
  have hne : 0 < cnf.length := by
    by_contra h0
    have hnil : cnf = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    have hf := hunsat (fun _ => false)
    simp [hnil, CNF.eval] at hf
  refine ⟨dpllToQueryDT cnf hne d.tree, dpllToQueryDT_depthLe cnf hne d.tree, fun x => ?_⟩
  exact dpllToQueryDT_spec cnf hne (emptyAssign n) d.tree d.valid x (fun _ _ h => by cases h)

/-- Every `TreeResProof cnf` induces a `SolvesDT (treeResDepth p.tree) (cnfSearchProblem cnf hunsat)`. -/
theorem treeRes_solves_cnfSearch {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable)
    (p : TreeResProof cnf) :
    SolvesDT (treeResDepth p.tree) (cnfSearchProblem cnf hunsat) := by
  obtain ⟨t, ht_le, hdt⟩ := dpll_solves_cnfSearch cnf hunsat p.toDPLL
  refine ⟨t, QueryDT.depthLe_mono ?_ ht_le, hdt⟩
  exact treeResToDPLL_depth_le p.tree (emptyAssign n)

/-! ## Section 2: Nullstellensatz Compilation (`PPA_p` → `NS_{ZMod p}` Degree `O(p · d)`) -/

/-! ### `SparsePoly` Algebra and Syntactic Degree -/

/-- Constant sparse polynomial `c`. -/
def spConst {R : Type} {n : Nat} (c : R) : SparsePoly R n := [(c, [])]

/-- Multiplicative identity `1` as a `SparsePoly`. -/
def spOne (R : Type) [One R] {n : Nat} : SparsePoly R n := [(1, [])]

/-- Single-variable sparse polynomial `x_v`. -/
def spVar (R : Type) [One R] {n : Nat} (v : Fin n) : SparsePoly R n := [(1, [v])]

/-- Sum of two `SparsePoly` values, preserving emptiness when an operand is `[]`. -/
def spAdd {R : Type} {n : Nat} (p q : SparsePoly R n) : SparsePoly R n :=
  if p.isEmpty then q else if q.isEmpty then p else p ++ q

/-- Scalar multiplication of a `SparsePoly` by `c : R`. -/
def spScale {R : Type} [Mul R] {n : Nat} (c : R) (p : SparsePoly R n) : SparsePoly R n :=
  p.map fun (a, m) => (c * a, m)

/-- Negation of a `SparsePoly`. -/
def spNeg {R : Type} [Ring R] {n : Nat} (p : SparsePoly R n) : SparsePoly R n :=
  spScale (-1) p

/-- Product of two `SparsePoly` values by termwise list expansion. -/
def spMul {R : Type} [Mul R] {n : Nat} (p q : SparsePoly R n) : SparsePoly R n :=
  p.flatMap fun (a, m₁) => q.map fun (b, m₂) => (a * b, m₁ ++ m₂)

/-- Sum of a list of `SparsePoly` values. -/
def spSum {R : Type} {n : Nat} (ps : List (SparsePoly R n)) : SparsePoly R n :=
  ps.foldr spAdd []

/-- Syntactic maximum monomial length in a `SparsePoly`. -/
def spMaxDeg {R : Type} {n : Nat} (p : SparsePoly R n) : Nat :=
  p.foldl (fun d t => max d t.2.length) 0

/-- Additivity of `SparsePoly.evalHom` under `spAdd`. -/
@[simp] theorem spAdd_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (p q : SparsePoly R n) (x : Fin n → S) :
    SparsePoly.evalHom ι (spAdd p q) x =
      SparsePoly.evalHom ι p x + SparsePoly.evalHom ι q x := by
  dsimp only [spAdd]
  split_ifs with hp hq
  · rw [List.isEmpty_iff.mp hp]
    simp [SparsePoly.evalHom]
  · rw [List.isEmpty_iff.mp hq]
    simp [SparsePoly.evalHom]
  · simp [SparsePoly.evalHom, List.map_append, List.sum_append]

/-- Evaluation of the empty `SparsePoly` is `0`. -/
@[simp] theorem spZero_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    SparsePoly.evalHom ι ([] : SparsePoly R n) x = 0 := by
  simp [SparsePoly.evalHom]

/-- Evaluation of `spOne` is `1`. -/
@[simp] theorem spOne_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    SparsePoly.evalHom ι (spOne R : SparsePoly R n) x = 1 := by
  simp [spOne, SparsePoly.evalHom]

/-- Evaluation of `spVar R v` is `x v`. -/
@[simp] theorem spVar_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (v : Fin n) (x : Fin n → S) :
    SparsePoly.evalHom ι (spVar R v : SparsePoly R n) x = x v := by
  simp [spVar, SparsePoly.evalHom]

/-- Evaluation of `spConst c` is `ι c`. -/
@[simp] theorem spConst_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (c : R) (x : Fin n → S) :
    SparsePoly.evalHom ι (spConst c : SparsePoly R n) x = ι c := by
  simp [spConst, SparsePoly.evalHom]

/-- Linearity of `SparsePoly.evalHom` under `spScale`. -/
@[simp] theorem spScale_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (c : R) (p : SparsePoly R n) (x : Fin n → S) :
    SparsePoly.evalHom ι (spScale c p) x = ι c * SparsePoly.evalHom ι p x := by
  induction p with
  | nil => simp [spScale, SparsePoly.evalHom]
  | cons t rest ih =>
    rcases t with ⟨a, m⟩
    simp only [spScale, List.map_cons, SparsePoly.evalHom, List.sum_cons] at ih ⊢
    rw [ih, map_mul]
    ring

/-- Negation property of `SparsePoly.evalHom` under `spNeg`. -/
@[simp] theorem spNeg_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (p : SparsePoly R n) (x : Fin n → S) :
    SparsePoly.evalHom ι (spNeg p) x = -SparsePoly.evalHom ι p x := by
  simp [spNeg]

private theorem spMul_row_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (a : R) (m₁ : AlgMonomial n) (q : SparsePoly R n) (x : Fin n → S) :
    SparsePoly.evalHom ι (q.map fun (b, m₂) => (a * b, m₁ ++ m₂)) x =
      ι a * (m₁.map x).prod * SparsePoly.evalHom ι q x := by
  induction q with
  | nil => simp [SparsePoly.evalHom]
  | cons t₂ qrest ihq =>
    rcases t₂ with ⟨b, m₂⟩
    dsimp only [List.map_cons]
    change ι (a * b) * ((m₁ ++ m₂).map x).prod +
        SparsePoly.evalHom ι (qrest.map fun (b, m₂) => (a * b, m₁ ++ m₂)) x =
      ι a * (m₁.map x).prod *
        (ι b * (m₂.map x).prod + SparsePoly.evalHom ι qrest x)
    rw [ihq]
    simp only [List.map_append, List.prod_append, map_mul]
    ring

/-- Multiplicativity of `SparsePoly.evalHom` under `spMul`. -/
@[simp] theorem spMul_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (p q : SparsePoly R n) (x : Fin n → S) :
    SparsePoly.evalHom ι (spMul p q) x =
      SparsePoly.evalHom ι p x * SparsePoly.evalHom ι q x := by
  induction p with
  | nil => simp [spMul, SparsePoly.evalHom]
  | cons t rest ih =>
    rcases t with ⟨a, m₁⟩
    have hsplit : SparsePoly.evalHom ι
        ((q.map fun (b, m₂) => (a * b, m₁ ++ m₂)) ++ spMul rest q) x =
        SparsePoly.evalHom ι (q.map fun (b, m₂) => (a * b, m₁ ++ m₂)) x +
          SparsePoly.evalHom ι (spMul rest q) x := by
      simp [SparsePoly.evalHom, List.map_append, List.sum_append]
    change SparsePoly.evalHom ι
        ((q.map fun (b, m₂) => (a * b, m₁ ++ m₂)) ++ spMul rest q) x =
      (ι a * (m₁.map x).prod + SparsePoly.evalHom ι rest x) * SparsePoly.evalHom ι q x
    rw [hsplit, spMul_row_evalHom, ih]
    ring

/-- Evaluation homomorphism of `spSum` equals the sum of individual evaluations. -/
@[simp] theorem spSum_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (ps : List (SparsePoly R n)) (x : Fin n → S) :
    SparsePoly.evalHom ι (spSum ps) x =
      (ps.map fun p => SparsePoly.evalHom ι p x).sum := by
  induction ps with
  | nil => simp [spSum]
  | cons p ps ih => simp [spSum] at ih ⊢; rw [ih]

private theorem foldl_max_len_spec {R : Type} {n : Nat}
    (ps : List (R × AlgMonomial n)) (init : Nat) :
    init ≤ ps.foldl (fun d t => max d t.2.length) init ∧
      ∀ t ∈ ps, t.2.length ≤ ps.foldl (fun d t => max d t.2.length) init := by
  induction ps generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons a rest ih =>
    obtain ⟨h1, h2⟩ := ih (max init a.2.length)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | hr
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 t hr

private theorem foldl_max_len_le {R : Type} {n : Nat}
    (ps : List (R × AlgMonomial n)) (init B : Nat)
    (hi : init ≤ B) (hall : ∀ t ∈ ps, t.2.length ≤ B) :
    ps.foldl (fun d t => max d t.2.length) init ≤ B := by
  induction ps generalizing init with
  | nil => exact hi
  | cons a rest ih =>
    exact ih (max init a.2.length) (Nat.max_le.mpr ⟨hi, hall a List.mem_cons_self⟩)
      fun t ht => hall t (List.mem_cons_of_mem _ ht)

/-- Every term `(c, m) ∈ p` has `m.length ≤ spMaxDeg p`. -/
theorem mem_length_le_spMaxDeg {R : Type} {n : Nat} {p : SparsePoly R n}
    {t : R × AlgMonomial n} (ht : t ∈ p) : t.2.length ≤ spMaxDeg p :=
  (foldl_max_len_spec p 0).2 t ht

/-- Characterize `spMaxDeg p ≤ B`. -/
theorem spMaxDeg_le_iff {R : Type} {n : Nat} {p : SparsePoly R n} {B : Nat} :
    spMaxDeg p ≤ B ↔ ∀ t ∈ p, t.2.length ≤ B :=
  ⟨fun h _ ht => le_trans (mem_length_le_spMaxDeg ht) h,
   fun h => foldl_max_len_le p 0 B (Nat.zero_le _) h⟩

/-- `spMaxDeg [] = 0`. -/
@[simp] theorem spMaxDeg_nil {R : Type} {n : Nat} : spMaxDeg ([] : SparsePoly R n) = 0 := rfl

/-- `spMaxDeg (spOne R) = 0`. -/
@[simp] theorem spMaxDeg_one (R : Type) [One R] {n : Nat} :
    spMaxDeg (spOne R : SparsePoly R n) = 0 := rfl

/-- `spMaxDeg (spConst c) = 0`. -/
@[simp] theorem spMaxDeg_const {R : Type} {n : Nat} (c : R) :
    spMaxDeg (spConst c : SparsePoly R n) = 0 := rfl

/-- `spMaxDeg (spVar R v) = 1`. -/
@[simp] theorem spMaxDeg_var (R : Type) [One R] {n : Nat} (v : Fin n) :
    spMaxDeg (spVar R v : SparsePoly R n) = 1 := rfl

/-- `spMaxDeg (spAdd p q) ≤ max (spMaxDeg p) (spMaxDeg q)`. -/
theorem spMaxDeg_add_le {R : Type} {n : Nat} (p q : SparsePoly R n) :
    spMaxDeg (spAdd p q) ≤ max (spMaxDeg p) (spMaxDeg q) := by
  dsimp only [spAdd]
  split_ifs
  · exact le_max_right _ _
  · exact le_max_left _ _
  · rw [spMaxDeg_le_iff]
    intro t ht
    rcases List.mem_append.mp ht with hp | hq
    · exact le_trans (mem_length_le_spMaxDeg hp) (le_max_left _ _)
    · exact le_trans (mem_length_le_spMaxDeg hq) (le_max_right _ _)

/-- `spMaxDeg (spScale c p) ≤ spMaxDeg p`. -/
theorem spMaxDeg_scale_le {R : Type} [Mul R] {n : Nat} (c : R) (p : SparsePoly R n) :
    spMaxDeg (spScale c p) ≤ spMaxDeg p := by
  rw [spMaxDeg_le_iff]
  intro t ht
  obtain ⟨⟨a, m⟩, hmem, heq⟩ := List.mem_map.mp ht
  have hm : t.2 = m := by rw [← heq]
  rw [hm]
  exact mem_length_le_spMaxDeg hmem

/-- `spMaxDeg (spNeg p) ≤ spMaxDeg p`. -/
theorem spMaxDeg_neg_le {R : Type} [Ring R] {n : Nat} (p : SparsePoly R n) :
    spMaxDeg (spNeg p) ≤ spMaxDeg p :=
  spMaxDeg_scale_le (-1) p

/-- `spMaxDeg (spMul p q) ≤ spMaxDeg p + spMaxDeg q`. -/
theorem spMaxDeg_mul_le {R : Type} [Mul R] {n : Nat} (p q : SparsePoly R n) :
    spMaxDeg (spMul p q) ≤ spMaxDeg p + spMaxDeg q := by
  rw [spMaxDeg_le_iff]
  intro t ht
  obtain ⟨⟨a, m₁⟩, hm₁, hmap⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨b, m₂⟩, hm₂, heq⟩ := List.mem_map.mp hmap
  have hm : t.2 = m₁ ++ m₂ := by rw [← heq]
  rw [hm, List.length_append]
  exact Nat.add_le_add (mem_length_le_spMaxDeg hm₁) (mem_length_le_spMaxDeg hm₂)

/-- `spMul p [] = []`. -/
theorem spMul_nil_right {R : Type} [Mul R] {n : Nat} (p : SparsePoly R n) :
    spMul p [] = [] := by
  induction p with
  | nil => rfl
  | cons _ rest ih =>
    change ([] : SparsePoly R n) ++ spMul rest [] = []
    rw [ih, List.nil_append]

/-- `spSum` degree bound. -/
theorem spMaxDeg_sum_le {R : Type} {n : Nat} {ps : List (SparsePoly R n)} {B : Nat}
    (h : ∀ p ∈ ps, spMaxDeg p ≤ B) : spMaxDeg (spSum ps) ≤ B := by
  induction ps with
  | nil => exact Nat.zero_le B
  | cons p rest ih =>
    refine le_trans (spMaxDeg_add_le _ _) (max_le (h p List.mem_cons_self) ?_)
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

private theorem totalDegree_list_X_prod_le {R : Type} [CommRing R] {n : Nat}
    (m : AlgMonomial n) : (m.map (MvPolynomial.X (R := R))).prod.totalDegree ≤ m.length := by
  induction m with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.X (R := R) v)
      (vs.map (MvPolynomial.X (R := R))).prod
    have h2 : (MvPolynomial.X (R := R) v).totalDegree ≤ 1 := totalDegree_X_le_one v
    omega

/-- Semantic `totalDegree` of `sparsePolyToMvPoly p` is bounded by syntactic `spMaxDeg p`. -/
theorem totalDegree_sparsePolyToMvPoly_le_spMaxDeg {R : Type} [CommRing R] {n : Nat}
    (p : SparsePoly R n) : (sparsePolyToMvPoly p).totalDegree ≤ spMaxDeg p := by
  induction p with
  | nil => simp
  | cons term rest ih =>
    rcases term with ⟨c, m⟩
    have hhead : (MvPolynomial.C c * (m.map (MvPolynomial.X (R := R))).prod).totalDegree ≤
        spMaxDeg ((c, m) :: rest) := by
      have h1 : (MvPolynomial.C c * (m.map (MvPolynomial.X (R := R))).prod).totalDegree ≤
          (MvPolynomial.C c).totalDegree +
            (m.map (MvPolynomial.X (R := R))).prod.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      have h2 : (MvPolynomial.C c : MvPolynomial (Fin n) R).totalDegree = 0 := by simp
      rw [h2, zero_add] at h1
      exact le_trans (le_trans h1 (totalDegree_list_X_prod_le m))
        (mem_length_le_spMaxDeg (t := (c, m)) List.mem_cons_self)
    have htail : (sparsePolyToMvPoly rest).totalDegree ≤ spMaxDeg ((c, m) :: rest) := by
      refine le_trans ih ?_
      rw [spMaxDeg_le_iff]
      intro t ht
      exact mem_length_le_spMaxDeg (List.mem_cons_of_mem _ ht)
    have hadd : sparsePolyToMvPoly ((c, m) :: rest) =
        MvPolynomial.C c * (m.map (MvPolynomial.X (R := R))).prod +
          sparsePolyToMvPoly rest := by
      simp [sparsePolyToMvPoly, SparsePoly.evalHom]
    rw [hadd]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hhead htail)

/-- Every Boolean axiom circuit `boolAxiomCircuit R v` has `totalDegree ≤ 2`. -/
theorem totalDegree_boolAxiomCircuit_le_two (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    (boolAxiomCircuit R v).toMvPoly.totalDegree ≤ 2 := by
  rw [toMvPoly_boolAxiomCircuit, sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · rw [pow_two]
    exact le_trans (MvPolynomial.totalDegree_mul _ _)
      (Nat.add_le_add (totalDegree_X_le_one v) (totalDegree_X_le_one v))
  · rw [totalDegree_neg_eq]
    exact le_trans (totalDegree_X_le_one v) (by omega)

/-! ### Modular Nullstellensatz Ideal Combinations (`NSAlgComb`) -/

/-- A modular linear combination `∑_j P_j · axioms[j] + ∑_i Q_i · (x_i² - x_i)` over `R`. -/
structure NSAlgComb (R : Type) [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) where
  axPolys : List (SparsePoly R n)
  axLen : axPolys.length = axioms.length
  boolPolys : Fin n → SparsePoly R n

namespace NSAlgComb

/-- Evaluate an `NSAlgComb` in any commutative `R`-algebra `(S, ι)` at `x`. -/
def evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} (c : NSAlgComb R axioms)
    (ι : R →+* S) (x : Fin n → S) : S :=
  ((List.finRange axioms.length).map fun j =>
    SparsePoly.evalHom ι (c.axPolys[j.val]'(by rw [c.axLen]; exact j.isLt)) x *
      (axioms[j.val]'j.isLt).evalHom ι x).sum +
  ((List.finRange n).map fun i =>
    SparsePoly.evalHom ι (c.boolPolys i) x * (x i ^ 2 - x i)).sum

/-- Degree bound `≤ d` for every non-empty product in `c : NSAlgComb R axioms`. -/
def degBound {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (c : NSAlgComb R axioms) (d : Nat) : Prop :=
  (∀ j : Fin axioms.length,
    let p := c.axPolys[j.val]'(by rw [c.axLen]; exact j.isLt)
    p ≠ [] → spMaxDeg p + (axioms[j.val]'j.isLt).toMvPoly.totalDegree ≤ d) ∧
  (∀ v : Fin n, c.boolPolys v ≠ [] → spMaxDeg (c.boolPolys v) + 2 ≤ d)

/-- Relaxing `degBound`. -/
theorem degBound_mono {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} {c : NSAlgComb R axioms} {d₁ d₂ : Nat}
    (hle : d₁ ≤ d₂) (hd : c.degBound d₁) : c.degBound d₂ :=
  ⟨fun j hp => le_trans (hd.1 j hp) hle, fun v hv => le_trans (hd.2 v hv) hle⟩

private theorem list_map_add_sum {α S : Type*} [AddCommMonoid S]
    (l : List α) (f g : α → S) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

private theorem list_map_mul_left_sum {α S : Type*} [NonUnitalNonAssocSemiring S]
    (l : List α) (c : S) (f : α → S) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem foldr_max_le_bound (xs : List Nat) (d : Nat)
    (h : ∀ x ∈ xs, x ≤ d) : xs.foldr max 0 ≤ d := by
  induction xs with
  | nil => exact Nat.zero_le d
  | cons a rest ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem finRange_map_sum {α : Type*} [AddCommMonoid α] (m : Nat) (f : Fin m → α) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i :=
  Fin.sum_univ_def (f := f) |>.symm

/-- Convert an `NSAlgComb` witnessing `1` with `degBound d` into an `NSProof` of degree `≤ d`. -/
def toNSProof {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (c : NSAlgComb R axioms) {d : Nat}
    (hd : c.degBound d)
    (hone : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      c.evalHom ι x = 1) :
    { π : NSProof R axioms // π.degree ≤ d } := by
  let π : NSProof R axioms :=
    { axPolys := c.axPolys
      axLen := c.axLen
      boolPolys := c.boolPolys
      sum_eq_one := hone }
  refine ⟨π, ?_⟩
  let _ := Classical.propDecidable
  unfold NSProof.degree
  refine max_le (foldr_max_le_bound _ d ?_) (foldr_max_le_bound _ d ?_)
  · intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    dsimp only
    split_ifs with hz
    · exact Nat.zero_le d
    · have hne : c.axPolys[j.val]'(by rw [c.axLen]; exact j.isLt) ≠ [] := by
        intro hemp
        apply hz
        left
        change sparsePolyToMvPoly (c.axPolys[j.val]'(by rw [c.axLen]; exact j.isLt)) = 0
        rw [hemp]
        exact sparsePolyToMvPoly_nil
      exact le_trans
        (Nat.add_le_add_right (totalDegree_sparsePolyToMvPoly_le_spMaxDeg _) _)
        (hd.1 j hne)
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    dsimp only
    split_ifs with hz
    · exact Nat.zero_le d
    · have hne : c.boolPolys i ≠ [] := by
        intro hemp
        apply hz
        left
        change sparsePolyToMvPoly (c.boolPolys i) = 0
        rw [hemp]
        exact sparsePolyToMvPoly_nil
      exact le_trans
        (Nat.add_le_add (totalDegree_sparsePolyToMvPoly_le_spMaxDeg _)
          (totalDegree_boolAxiomCircuit_le_two R i))
        (hd.2 i hne)

/-- Zero combination (`0`). -/
def zero (R : Type) [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) : NSAlgComb R axioms where
  axPolys := List.replicate axioms.length []
  axLen := List.length_replicate
  boolPolys _ := []

/-- Evaluation of `NSAlgComb.zero` is `0`. -/
@[simp] theorem evalHom_zero {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (axioms : List (AlgCircuit R n)) (ι : R →+* S) (x : Fin n → S) :
    (zero R axioms).evalHom ι x = 0 := by
  dsimp only [evalHom, zero]
  let emptyAx : List (SparsePoly R n) := List.replicate axioms.length []
  have h1 : ((List.finRange axioms.length).map fun j =>
      SparsePoly.evalHom ι (emptyAx[j.val]'(by
        simp [emptyAx])) x *
        (axioms[j.val]'j.isLt).evalHom ι x).sum = 0 := by
    apply List.sum_eq_zero
    intro u hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    simp [emptyAx, SparsePoly.evalHom]
  have h2 : ((List.finRange n).map fun i =>
      SparsePoly.evalHom ι ([] : SparsePoly R n) x * (x i ^ 2 - x i)).sum = 0 := by
    apply List.sum_eq_zero
    intro u hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    simp [SparsePoly.evalHom]
  change _ + _ = 0
  rw [h1, h2, add_zero]

/-- `NSAlgComb.zero` satisfies every `degBound`. -/
theorem degBound_zero {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (d : Nat) : (zero R axioms).degBound d := by
  refine ⟨fun j hp => ?_, fun _ hp => False.elim (hp rfl)⟩
  exfalso
  apply hp
  let xs : List (SparsePoly R n) := List.replicate axioms.length []
  change xs[j.val]'(by simp [xs]) = []
  simp [xs]

/-- Pointwise addition of two `NSAlgComb` values. -/
def add {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgCircuit R n)}
    (c₁ c₂ : NSAlgComb R axioms) : NSAlgComb R axioms where
  axPolys := List.zipWith spAdd c₁.axPolys c₂.axPolys
  axLen := by simp [c₁.axLen, c₂.axLen]
  boolPolys v := spAdd (c₁.boolPolys v) (c₂.boolPolys v)

/-- Evaluation of `NSAlgComb.add` distributes additively. -/
@[simp] theorem evalHom_add {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} (c₁ c₂ : NSAlgComb R axioms)
    (ι : R →+* S) (x : Fin n → S) :
    (add c₁ c₂).evalHom ι x = c₁.evalHom ι x + c₂.evalHom ι x := by
  dsimp only [evalHom, add]
  let zs := List.zipWith spAdd c₁.axPolys c₂.axPolys
  have hax : ((List.finRange axioms.length).map fun j =>
      SparsePoly.evalHom ι (zs[j.val]'(by simp [zs, c₁.axLen, c₂.axLen])) x *
        (axioms[j.val]'j.isLt).evalHom ι x).sum =
      ((List.finRange axioms.length).map fun j =>
        SparsePoly.evalHom ι (c₁.axPolys[j.val]'(by rw [c₁.axLen]; exact j.isLt)) x *
          (axioms[j.val]'j.isLt).evalHom ι x).sum +
      ((List.finRange axioms.length).map fun j =>
        SparsePoly.evalHom ι (c₂.axPolys[j.val]'(by rw [c₂.axLen]; exact j.isLt)) x *
          (axioms[j.val]'j.isLt).evalHom ι x).sum := by
    rw [← list_map_add_sum]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [zs, List.getElem_zipWith, spAdd_evalHom]
    ring
  have hbool : ((List.finRange n).map fun i =>
      SparsePoly.evalHom ι (spAdd (c₁.boolPolys i) (c₂.boolPolys i)) x * (x i ^ 2 - x i)).sum =
      ((List.finRange n).map fun i =>
        SparsePoly.evalHom ι (c₁.boolPolys i) x * (x i ^ 2 - x i)).sum +
      ((List.finRange n).map fun i =>
        SparsePoly.evalHom ι (c₂.boolPolys i) x * (x i ^ 2 - x i)).sum := by
    rw [← list_map_add_sum]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [spAdd_evalHom]
    ring
  change ((List.finRange axioms.length).map fun j =>
      SparsePoly.evalHom ι (zs[j.val]'(by simp [zs, c₁.axLen, c₂.axLen])) x *
        (axioms[j.val]'j.isLt).evalHom ι x).sum + _ = _
  rw [hax, hbool]
  ring

/-- `NSAlgComb.add` preserves `degBound d`. -/
theorem degBound_add {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} {c₁ c₂ : NSAlgComb R axioms} {d : Nat}
    (h₁ : c₁.degBound d) (h₂ : c₂.degBound d) : (add c₁ c₂).degBound d := by
  refine ⟨fun j hne => ?_, fun v hne => ?_⟩
  · let zs := List.zipWith spAdd c₁.axPolys c₂.axPolys
    have hzip : zs[j.val]'(by simp [zs, c₁.axLen, c₂.axLen]) =
        spAdd (c₁.axPolys[j.val]'(by rw [c₁.axLen]; exact j.isLt))
          (c₂.axPolys[j.val]'(by rw [c₂.axLen]; exact j.isLt)) := by
      simp [zs]
    dsimp only [add] at hne ⊢
    change spMaxDeg (zs[j.val]'(by simp [zs, c₁.axLen, c₂.axLen])) + _ ≤ d
    change zs[j.val]'(by simp [zs, c₁.axLen, c₂.axLen]) ≠ [] at hne
    rw [hzip] at hne ⊢
    dsimp only [spAdd] at hne ⊢
    split_ifs at hne ⊢
    · exact h₂.1 j hne
    · exact h₁.1 j hne
    · next hp hq =>
      have hp' : c₁.axPolys[j.val]'(by rw [c₁.axLen]; exact j.isLt) ≠ [] :=
        fun he => hp (List.isEmpty_iff.mpr he)
      have hq' : c₂.axPolys[j.val]'(by rw [c₂.axLen]; exact j.isLt) ≠ [] :=
        fun he => hq (List.isEmpty_iff.mpr he)
      have hmax : spMaxDeg ((c₁.axPolys[j.val]'(by rw [c₁.axLen]; exact j.isLt)) ++
          (c₂.axPolys[j.val]'(by rw [c₂.axLen]; exact j.isLt))) ≤
          max (spMaxDeg (c₁.axPolys[j.val]'(by rw [c₁.axLen]; exact j.isLt)))
            (spMaxDeg (c₂.axPolys[j.val]'(by rw [c₂.axLen]; exact j.isLt))) := by
        rw [spMaxDeg_le_iff]
        intro t ht
        rcases List.mem_append.mp ht with ht1 | ht2
        · exact le_trans (mem_length_le_spMaxDeg ht1) (le_max_left _ _)
        · exact le_trans (mem_length_le_spMaxDeg ht2) (le_max_right _ _)
      have h1 := h₁.1 j hp'
      have h2 := h₂.1 j hq'
      omega
  · dsimp only [add, spAdd] at hne ⊢
    split_ifs at hne ⊢
    · exact h₂.2 v hne
    · exact h₁.2 v hne
    · next hp hq =>
      have hp' : c₁.boolPolys v ≠ [] := fun he => hp (List.isEmpty_iff.mpr he)
      have hq' : c₂.boolPolys v ≠ [] := fun he => hq (List.isEmpty_iff.mpr he)
      have hmax : spMaxDeg (c₁.boolPolys v ++ c₂.boolPolys v) ≤
          max (spMaxDeg (c₁.boolPolys v)) (spMaxDeg (c₂.boolPolys v)) := by
        rw [spMaxDeg_le_iff]
        intro t ht
        rcases List.mem_append.mp ht with ht1 | ht2
        · exact le_trans (mem_length_le_spMaxDeg ht1) (le_max_left _ _)
        · exact le_trans (mem_length_le_spMaxDeg ht2) (le_max_right _ _)
      have h1 := h₁.2 v hp'
      have h2 := h₂.2 v hq'
      omega

/-- Scale an `NSAlgComb` by a scalar `a : R`. -/
def scale {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgCircuit R n)}
    (a : R) (c : NSAlgComb R axioms) : NSAlgComb R axioms where
  axPolys := c.axPolys.map (spScale a)
  axLen := by simp [c.axLen]
  boolPolys v := spScale a (c.boolPolys v)

/-- Evaluation of `NSAlgComb.scale`. -/
@[simp] theorem evalHom_scale {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} (a : R) (c : NSAlgComb R axioms)
    (ι : R →+* S) (x : Fin n → S) :
    (scale a c).evalHom ι x = ι a * c.evalHom ι x := by
  dsimp only [evalHom, scale]
  let ss := c.axPolys.map (spScale a)
  have h1 : ((List.finRange axioms.length).map fun j =>
      SparsePoly.evalHom ι (ss[j.val]'(by simp [ss, c.axLen])) x *
        (axioms[j.val]'j.isLt).evalHom ι x).sum =
      ι a * ((List.finRange axioms.length).map fun j =>
        SparsePoly.evalHom ι (c.axPolys[j.val]'(by rw [c.axLen]; exact j.isLt)) x *
          (axioms[j.val]'j.isLt).evalHom ι x).sum := by
    rw [← list_map_mul_left_sum]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [ss, List.getElem_map, spScale_evalHom]
    ring
  have h2 : ((List.finRange n).map fun i =>
      SparsePoly.evalHom ι (spScale a (c.boolPolys i)) x * (x i ^ 2 - x i)).sum =
      ι a * ((List.finRange n).map fun i =>
        SparsePoly.evalHom ι (c.boolPolys i) x * (x i ^ 2 - x i)).sum := by
    rw [← list_map_mul_left_sum]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [spScale_evalHom]
    ring
  change ((List.finRange axioms.length).map fun j =>
      SparsePoly.evalHom ι (ss[j.val]'(by simp [ss, c.axLen])) x *
        (axioms[j.val]'j.isLt).evalHom ι x).sum + _ = _
  rw [h1, h2, mul_add]

/-- `NSAlgComb.scale` preserves `degBound d`. -/
theorem degBound_scale {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (a : R) {c : NSAlgComb R axioms} {d : Nat}
    (hc : c.degBound d) : (scale a c).degBound d := by
  refine ⟨fun j hne => ?_, fun v hne => ?_⟩
  · let ss := c.axPolys.map (spScale a)
    have hget : ss[j.val]'(by simp [ss, c.axLen]) =
        spScale a (c.axPolys[j.val]'(by rw [c.axLen]; exact j.isLt)) := by
      simp [ss]
    dsimp only [scale] at hne ⊢
    change spMaxDeg (ss[j.val]'(by simp [ss, c.axLen])) + _ ≤ d
    change ss[j.val]'(by simp [ss, c.axLen]) ≠ [] at hne
    rw [hget] at hne ⊢
    have hne' : c.axPolys[j.val]'(by rw [c.axLen]; exact j.isLt) ≠ [] := fun he => by
      apply hne; simp [spScale, he]
    exact le_trans (Nat.add_le_add_right (spMaxDeg_scale_le a _) _) (hc.1 j hne')
  · have hne' : c.boolPolys v ≠ [] := fun he => by apply hne; simp [scale, spScale, he]
    exact le_trans (Nat.add_le_add_right (spMaxDeg_scale_le a _) _) (hc.2 v hne')

/-- Negate an `NSAlgComb`. -/
def neg {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgCircuit R n)}
    (c : NSAlgComb R axioms) : NSAlgComb R axioms :=
  scale (-1) c

/-- Evaluation of `NSAlgComb.neg`. -/
@[simp] theorem evalHom_neg {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} (c : NSAlgComb R axioms)
    (ι : R →+* S) (x : Fin n → S) :
    (neg c).evalHom ι x = -c.evalHom ι x := by
  simp [neg]

/-- `NSAlgComb.neg` preserves `degBound d`. -/
theorem degBound_neg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} {c : NSAlgComb R axioms} {d : Nat}
    (hc : c.degBound d) : (neg c).degBound d :=
  degBound_scale (-1) hc

/-- Subtract two `NSAlgComb` values (`c₁ - c₂`). -/
def sub {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgCircuit R n)}
    (c₁ c₂ : NSAlgComb R axioms) : NSAlgComb R axioms :=
  add c₁ (neg c₂)

/-- Evaluation of `NSAlgComb.sub`. -/
@[simp] theorem evalHom_sub {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} (c₁ c₂ : NSAlgComb R axioms)
    (ι : R →+* S) (x : Fin n → S) :
    (sub c₁ c₂).evalHom ι x = c₁.evalHom ι x - c₂.evalHom ι x := by
  simp [sub, sub_eq_add_neg]

/-- `NSAlgComb.sub` preserves `degBound d`. -/
theorem degBound_sub {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} {c₁ c₂ : NSAlgComb R axioms} {d : Nat}
    (h₁ : c₁.degBound d) (h₂ : c₂.degBound d) : (sub c₁ c₂).degBound d :=
  degBound_add h₁ (degBound_neg h₂)

/-- Multiply an `NSAlgComb` by a sparse polynomial `p`. -/
def mulPoly {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgCircuit R n)}
    (p : SparsePoly R n) (c : NSAlgComb R axioms) : NSAlgComb R axioms where
  axPolys := c.axPolys.map (spMul p)
  axLen := by simp [c.axLen]
  boolPolys v := spMul p (c.boolPolys v)

/-- Evaluation of `NSAlgComb.mulPoly`. -/
@[simp] theorem evalHom_mulPoly {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {axioms : List (AlgCircuit R n)} (p : SparsePoly R n) (c : NSAlgComb R axioms)
    (ι : R →+* S) (x : Fin n → S) :
    (mulPoly p c).evalHom ι x = SparsePoly.evalHom ι p x * c.evalHom ι x := by
  dsimp only [evalHom, mulPoly]
  let ms := c.axPolys.map (spMul p)
  have h1 : ((List.finRange axioms.length).map fun j =>
      SparsePoly.evalHom ι (ms[j.val]'(by simp [ms, c.axLen])) x *
        (axioms[j.val]'j.isLt).evalHom ι x).sum =
      SparsePoly.evalHom ι p x * ((List.finRange axioms.length).map fun j =>
        SparsePoly.evalHom ι (c.axPolys[j.val]'(by rw [c.axLen]; exact j.isLt)) x *
          (axioms[j.val]'j.isLt).evalHom ι x).sum := by
    rw [← list_map_mul_left_sum]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [ms, List.getElem_map, spMul_evalHom]
    ring
  have h2 : ((List.finRange n).map fun i =>
      SparsePoly.evalHom ι (spMul p (c.boolPolys i)) x * (x i ^ 2 - x i)).sum =
      SparsePoly.evalHom ι p x * ((List.finRange n).map fun i =>
        SparsePoly.evalHom ι (c.boolPolys i) x * (x i ^ 2 - x i)).sum := by
    rw [← list_map_mul_left_sum]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [spMul_evalHom]
    ring
  change ((List.finRange axioms.length).map fun j =>
      SparsePoly.evalHom ι (ms[j.val]'(by simp [ms, c.axLen])) x *
        (axioms[j.val]'j.isLt).evalHom ι x).sum + _ = _
  rw [h1, h2, mul_add]

/-- Degree bound of `NSAlgComb.mulPoly`. -/
theorem degBound_mulPoly {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} {p : SparsePoly R n} {c : NSAlgComb R axioms}
    {dp dc : Nat} (hp : spMaxDeg p ≤ dp) (hc : c.degBound dc) :
    (mulPoly p c).degBound (dp + dc) := by
  refine ⟨fun j hne => ?_, fun v hne => ?_⟩
  · let ms := c.axPolys.map (spMul p)
    have hget : ms[j.val]'(by simp [ms, c.axLen]) =
        spMul p (c.axPolys[j.val]'(by rw [c.axLen]; exact j.isLt)) := by
      simp [ms]
    dsimp only [mulPoly] at hne ⊢
    change spMaxDeg (ms[j.val]'(by simp [ms, c.axLen])) + _ ≤ dp + dc
    change ms[j.val]'(by simp [ms, c.axLen]) ≠ [] at hne
    rw [hget] at hne ⊢
    have hne' : c.axPolys[j.val]'(by rw [c.axLen]; exact j.isLt) ≠ [] := fun he => by
      apply hne; rw [he, spMul_nil_right]
    have hm := le_trans (spMaxDeg_mul_le p (c.axPolys[j.val]'(by rw [c.axLen]; exact j.isLt)))
      (Nat.add_le_add_right hp _)
    have h1 := hc.1 j hne'
    omega
  · dsimp only [mulPoly] at hne ⊢
    have hne' : c.boolPolys v ≠ [] := fun he => by
      apply hne; rw [he, spMul_nil_right]
    have hm := le_trans (spMaxDeg_mul_le p (c.boolPolys v)) (Nat.add_le_add_right hp _)
    have h2 := hc.2 v hne'
    omega

/-- Sum a list of `NSAlgComb` values. -/
def sumList {R : Type} [CommRing R] {n : Nat} (axioms : List (AlgCircuit R n))
    (cs : List (NSAlgComb R axioms)) : NSAlgComb R axioms :=
  cs.foldr add (zero R axioms)

/-- Evaluation of `NSAlgComb.sumList`. -/
@[simp] theorem evalHom_sumList {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (axioms : List (AlgCircuit R n)) (cs : List (NSAlgComb R axioms))
    (ι : R →+* S) (x : Fin n → S) :
    (sumList axioms cs).evalHom ι x = (cs.map fun c => c.evalHom ι x).sum := by
  induction cs with
  | nil => simp [sumList]
  | cons c rest ih => simp [sumList] at ih ⊢; rw [ih]

/-- Degree bound for `NSAlgComb.sumList`. -/
theorem degBound_sumList {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) {cs : List (NSAlgComb R axioms)} {d : Nat}
    (h : ∀ c ∈ cs, c.degBound d) : (sumList axioms cs).degBound d := by
  induction cs with
  | nil => exact degBound_zero axioms d
  | cons c rest ih =>
    exact degBound_add (h c List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Single-axiom multiplier `p · axioms[idx]`. -/
def singleAx {R : Type} [CommRing R] {n : Nat} (axioms : List (AlgCircuit R n))
    (idx : Fin axioms.length) (p : SparsePoly R n) : NSAlgComb R axioms where
  axPolys := (List.replicate axioms.length []).set idx.val p
  axLen := by simp
  boolPolys _ := []

/-- Evaluation of `NSAlgComb.singleAx`. -/
@[simp] theorem evalHom_singleAx {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (axioms : List (AlgCircuit R n)) (idx : Fin axioms.length) (p : SparsePoly R n)
    (ι : R →+* S) (x : Fin n → S) :
    (singleAx axioms idx p).evalHom ι x =
      SparsePoly.evalHom ι p x * (axioms[idx.val]'idx.isLt).evalHom ι x := by
  dsimp only [evalHom, singleAx]
  have h2 : ((List.finRange n).map fun i =>
      SparsePoly.evalHom ι ([] : SparsePoly R n) x * (x i ^ 2 - x i)).sum = 0 := by
    apply List.sum_eq_zero; intro u hu; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; simp
  rw [h2, add_zero, finRange_map_sum]
  rw [Finset.sum_eq_single idx]
  · simp [List.getElem_set_self]
  · intro j _ hne
    have hne' : idx.val ≠ j.val := fun he => hne (Fin.ext he.symm)
    simp [List.getElem_set_ne hne', SparsePoly.evalHom]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ idx))

/-- Degree bound for `NSAlgComb.singleAx`. -/
theorem degBound_singleAx {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (idx : Fin axioms.length) (p : SparsePoly R n) :
    (singleAx axioms idx p).degBound
      (spMaxDeg p + (axioms[idx.val]'idx.isLt).toMvPoly.totalDegree) := by
  refine ⟨fun j hne => ?_, fun _ hne => False.elim (hne rfl)⟩
  dsimp only [singleAx] at hne ⊢
  let xs : List (SparsePoly R n) := (List.replicate axioms.length []).set idx.val p
  change spMaxDeg (xs[j.val]'(by simp [xs])) + _ ≤ _
  change xs[j.val]'(by simp [xs]) ≠ [] at hne
  by_cases heq : idx.val = j.val
  · have hj : j = idx := Fin.ext heq.symm
    subst hj
    have hget : xs[j.val]'(by simp [xs]) = p := by simp [xs]
    rw [hget]
  · exfalso
    apply hne
    simp [xs, List.getElem_set_ne heq]

/-- Single-Boolean multiplier `p · (x_v² - x_v)`. -/
def singleBool {R : Type} [CommRing R] {n : Nat} (axioms : List (AlgCircuit R n))
    (v : Fin n) (p : SparsePoly R n) : NSAlgComb R axioms where
  axPolys := List.replicate axioms.length []
  axLen := List.length_replicate
  boolPolys u := if u = v then p else []

/-- Evaluation of `NSAlgComb.singleBool`. -/
@[simp] theorem evalHom_singleBool {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (axioms : List (AlgCircuit R n)) (v : Fin n) (p : SparsePoly R n)
    (ι : R →+* S) (x : Fin n → S) :
    (singleBool axioms v p).evalHom ι x = SparsePoly.evalHom ι p x * (x v ^ 2 - x v) := by
  dsimp only [evalHom, singleBool]
  let emptyAx : List (SparsePoly R n) := List.replicate axioms.length []
  have h1 : ((List.finRange axioms.length).map fun j =>
      SparsePoly.evalHom ι (emptyAx[j.val]'(by
        simp [emptyAx])) x *
        (axioms[j.val]'j.isLt).evalHom ι x).sum = 0 := by
    apply List.sum_eq_zero; intro u hu; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    simp [emptyAx, SparsePoly.evalHom]
  change ((List.finRange axioms.length).map fun j =>
      SparsePoly.evalHom ι (emptyAx[j.val]'(by simp [emptyAx])) x *
        (axioms[j.val]'j.isLt).evalHom ι x).sum + _ = _
  rw [h1, zero_add, finRange_map_sum, Finset.sum_eq_single v]
  · simp
  · intro i _ hne; simp [hne, SparsePoly.evalHom]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ v))

/-- Degree bound for `NSAlgComb.singleBool`. -/
theorem degBound_singleBool {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (v : Fin n) (p : SparsePoly R n) :
    (singleBool axioms v p).degBound (spMaxDeg p + 2) := by
  refine ⟨fun j hne => ?_, fun u hne => ?_⟩
  · exfalso; apply hne
    let xs : List (SparsePoly R n) := List.replicate axioms.length []
    change xs[j.val]'(by simp [xs]) = []
    simp [xs]
  · dsimp only [singleBool] at hne ⊢
    by_cases huv : u = v
    · simp [huv]
    · simp [huv] at hne

end NSAlgComb

/-! ### Domain Interface & Generic Nullstellensatz Compiler for `ModPCount` (`PPA_p`) -/

/-- Algebraic bridge equipping a `QueryTFNPProblem` over oracle ring `R` and circuit system
`axioms : List (AlgCircuit R V)` with linear indicators, partition of unity, mutual-exclusion,
Boolean idempotence, and partial-leaf axiom contradiction rules. -/
structure NSQueryDomain (R : Type) [CommRing R] {V : Nat}
    (axioms : List (AlgCircuit R V)) (P : QueryTFNPProblem) where
  ansList : List P.Ans
  ansComplete : ∀ a, a ∈ ansList
  degMul : Nat
  degMul_ge : 2 ≤ degMul
  litPoly : P.Q → P.Ans → SparsePoly R V
  litDeg : ∀ q a, spMaxDeg (litPoly q a) ≤ 1
  partComb : P.Q → NSAlgComb R axioms
  partDeg : ∀ q, (partComb q).degBound degMul
  part_eq : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S) (q : P.Q),
    1 - (ansList.map fun a => SparsePoly.evalHom ι (litPoly q a) x).sum =
      (partComb q).evalHom ι x
  conflictComb : P.Q → ∀ a₁ a₂ : P.Ans, a₁ ≠ a₂ → NSAlgComb R axioms
  conflictDeg : ∀ (q : P.Q) (a₁ a₂ : P.Ans) (h : a₁ ≠ a₂), (conflictComb q a₁ a₂ h).degBound degMul
  conflict_eq : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S)
      (q : P.Q) {a₁ a₂ : P.Ans} (h : a₁ ≠ a₂),
    SparsePoly.evalHom ι (litPoly q a₁) x * SparsePoly.evalHom ι (litPoly q a₂) x =
      (conflictComb q a₁ a₂ h).evalHom ι x
  idemComb : P.Q → P.Ans → NSAlgComb R axioms
  idemDeg : ∀ q a, (idemComb q a).degBound degMul
  idem_eq : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S) (q : P.Q) (a : P.Ans),
    SparsePoly.evalHom ι (litPoly q a) x * SparsePoly.evalHom ι (litPoly q a) x -
      SparsePoly.evalHom ι (litPoly q a) x = (idemComb q a).evalHom ι x
  extendTotal : ∀ ρ : List (P.Q × P.Ans), NodupKeys ρ →
    ∃ f : P.Q → P.Ans, ∀ p ∈ ρ, f p.1 = p.2
  pathKills : ∀ (ρ : List (P.Q × P.Ans)) (s : P.Sol),
    NodupKeys ρ →
    (∀ f : P.Q → P.Ans, (∀ p ∈ ρ, f p.1 = p.2) → P.Verify f s) →
    Σ' c : NSAlgComb R axioms,
      c.degBound (ρ.length + degMul) ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
        (ρ.map fun p => SparsePoly.evalHom ι (litPoly p.1 p.2) x).prod = c.evalHom ι x

/-- Sparse polynomial product of all indicator literals along partial path `ρ`. -/
def pathPoly {R : Type} [CommRing R] {V : Nat} {axioms : List (AlgCircuit R V)}
    {P : QueryTFNPProblem} (dom : NSQueryDomain R axioms P) :
    List (P.Q × P.Ans) → SparsePoly R V
  | [] => spOne R
  | (q, a) :: rest => spMul (dom.litPoly q a) (pathPoly dom rest)

/-- Evaluation of `pathPoly dom ρ` equals the product of literal evaluations along `ρ`. -/
@[simp] theorem evalHom_pathPoly {R S : Type} [CommRing R] [CommRing S] {V : Nat}
    {axioms : List (AlgCircuit R V)} {P : QueryTFNPProblem} (dom : NSQueryDomain R axioms P)
    (ι : R →+* S) (ρ : List (P.Q × P.Ans)) (x : Fin V → S) :
    SparsePoly.evalHom ι (pathPoly dom ρ) x =
      (ρ.map fun p => SparsePoly.evalHom ι (dom.litPoly p.1 p.2) x).prod := by
  induction ρ with
  | nil => simp [pathPoly]
  | cons p rest ih =>
    rcases p with ⟨q, a⟩
    simp only [pathPoly, spMul_evalHom, ih, List.map_cons, List.prod_cons]

/-- Syntactic degree bound `spMaxDeg (pathPoly dom ρ) ≤ ρ.length`. -/
theorem spMaxDeg_pathPoly_le {R : Type} [CommRing R] {V : Nat}
    {axioms : List (AlgCircuit R V)} {P : QueryTFNPProblem} (dom : NSQueryDomain R axioms P)
    (ρ : List (P.Q × P.Ans)) : spMaxDeg (pathPoly dom ρ) ≤ ρ.length := by
  induction ρ with
  | nil => simp [pathPoly]
  | cons p rest ih =>
    rcases p with ⟨q, a⟩
    refine le_trans (spMaxDeg_mul_le _ _) ?_
    simp only [List.length_cons]
    have hl := dom.litDeg q a
    omega

private theorem list_map_mul_right_sum {α S : Type*} [NonUnitalNonAssocSemiring S]
    (l : List α) (f : α → S) (c : S) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

private theorem list_map_sub_sum {α S : Type*} [Ring S]
    (l : List α) (f g : α → S) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons, ih]
    abel

/-- Partition of unity along any decision tree `t` starting from partial assignment `ρ₀`:
`pathPoly ρ₀ - ∑_{(ρ, _) ∈ partialLeaves t ρ₀} pathPoly ρ` lies in the Nullstellensatz
ideal of `axioms` with degree at most `ρ₀.length + d + dom.degMul`. -/
def dtPartitionComb {R : Type} [CommRing R] {V : Nat}
    {axioms : List (AlgCircuit R V)} {P : QueryTFNPProblem} [DecidableEq P.Q]
    (dom : NSQueryDomain R axioms P) {Out : Type*} :
    ∀ {d : Nat} (t : QueryDT P.Q P.Ans Out), t.DepthLe d →
      ∀ ρ₀ : List (P.Q × P.Ans),
      Σ' c : NSAlgComb R axioms,
        c.degBound (ρ₀.length + d + dom.degMul) ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
          SparsePoly.evalHom ι (pathPoly dom ρ₀) x -
            ((partialLeaves dom.ansList t ρ₀).map fun leaf =>
              SparsePoly.evalHom ι (pathPoly dom leaf.1) x).sum =
            c.evalHom ι x
  | 0, .leaf _, _, ρ₀ =>
    ⟨NSAlgComb.zero R axioms, NSAlgComb.degBound_zero axioms _, fun ι x => by
      simp [partialLeaves]⟩
  | 0, .branch _ _, ht, _ => False.elim ht
  | _ + 1, .leaf _, _, ρ₀ =>
    ⟨NSAlgComb.zero R axioms, NSAlgComb.degBound_zero axioms _, fun ι x => by
      simp [partialLeaves]⟩
  | d + 1, .branch q k, ht, ρ₀ =>
    match hlu : ρ₀.lookup q with
    | some a =>
      let res := dtPartitionComb dom (k a) (ht a) ρ₀
      ⟨res.1,
        NSAlgComb.degBound_mono (by omega) res.2.1,
        fun ι x => by
          unfold partialLeaves
          rw [hlu]
          exact res.2.2 ι x⟩
    | none =>
      let stepComb := NSAlgComb.mulPoly (pathPoly dom ρ₀) (dom.partComb q)
      let branchCombs : List (NSAlgComb R axioms) :=
        dom.ansList.map fun a => (dtPartitionComb dom (k a) (ht a) ((q, a) :: ρ₀)).1
      let totalComb := NSAlgComb.add stepComb (NSAlgComb.sumList axioms branchCombs)
      have hstepDeg : stepComb.degBound (ρ₀.length + (d + 1) + dom.degMul) :=
        NSAlgComb.degBound_mono (by omega)
          (NSAlgComb.degBound_mulPoly (spMaxDeg_pathPoly_le dom ρ₀) (dom.partDeg q))
      have hbranchDeg : (NSAlgComb.sumList axioms branchCombs).degBound
          (ρ₀.length + (d + 1) + dom.degMul) := by
        apply NSAlgComb.degBound_sumList
        intro c hc
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
        have hd := (dtPartitionComb dom (k a) (ht a) ((q, a) :: ρ₀)).2.1
        simp only [List.length_cons] at hd
        exact NSAlgComb.degBound_mono (by omega) hd
      ⟨totalComb, NSAlgComb.degBound_add hstepDeg hbranchDeg, fun ι x => by
        unfold partialLeaves
        rw [hlu]
        have hstepEq : stepComb.evalHom ι x =
            SparsePoly.evalHom ι (pathPoly dom ρ₀) x -
              (dom.ansList.map fun a =>
                SparsePoly.evalHom ι (pathPoly dom ((q, a) :: ρ₀)) x).sum := by
          dsimp only [stepComb]
          rw [NSAlgComb.evalHom_mulPoly, ← dom.part_eq ι x q]
          have hsum_mul : (dom.ansList.map fun a =>
              SparsePoly.evalHom ι (pathPoly dom ((q, a) :: ρ₀)) x).sum =
              (dom.ansList.map fun a =>
                SparsePoly.evalHom ι (dom.litPoly q a) x).sum *
                SparsePoly.evalHom ι (pathPoly dom ρ₀) x := by
            rw [← list_map_mul_right_sum]
            congr 1
            apply List.map_congr_left
            intro a _
            simp [pathPoly]
          rw [hsum_mul]
          ring
        have hbrEq : (NSAlgComb.sumList axioms branchCombs).evalHom ι x =
            (dom.ansList.map fun a =>
              SparsePoly.evalHom ι (pathPoly dom ((q, a) :: ρ₀)) x).sum -
            ((dom.ansList.flatMap fun a =>
              partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun leaf =>
                SparsePoly.evalHom ι (pathPoly dom leaf.1) x).sum := by
          rw [NSAlgComb.evalHom_sumList]
          dsimp only [branchCombs]
          rw [List.map_map]
          have hcomp : ((dom.ansList.map (fun a =>
              ((dtPartitionComb dom (k a) (ht a) ((q, a) :: ρ₀)).1).evalHom ι x)).sum) =
              ((dom.ansList.map fun a =>
                SparsePoly.evalHom ι (pathPoly dom ((q, a) :: ρ₀)) x -
                ((partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun leaf =>
                  SparsePoly.evalHom ι (pathPoly dom leaf.1) x).sum).sum) := by
            congr 1
            apply List.map_congr_left
            intro a _
            exact ((dtPartitionComb dom (k a) (ht a) ((q, a) :: ρ₀)).2.2 ι x).symm
          have hmap_comp : (dom.ansList.map ((fun c : NSAlgComb R axioms => c.evalHom ι x) ∘
              fun a => (dtPartitionComb dom (k a) (ht a) ((q, a) :: ρ₀)).1)).sum =
              (dom.ansList.map fun a =>
                ((dtPartitionComb dom (k a) (ht a) ((q, a) :: ρ₀)).1).evalHom ι x).sum := rfl
          rw [hmap_comp, hcomp, list_map_sub_sum, List.map_flatMap]
          have hsumFlat : ∀ ls : List P.Ans,
              (ls.flatMap fun a =>
                (partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun leaf =>
                  SparsePoly.evalHom ι (pathPoly dom leaf.1) x).sum =
              (ls.map fun a =>
                ((partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun leaf =>
                  SparsePoly.evalHom ι (pathPoly dom leaf.1) x).sum).sum := by
            intro ls
            induction ls with
            | nil => simp
            | cons _ _ ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
          rw [hsumFlat dom.ansList]
        dsimp only [totalComb]
        rw [NSAlgComb.evalHom_add, hstepEq, hbrEq]
        ring⟩

private def pathPolyEraseFactor {R : Type} [CommRing R] {V : Nat}
    {axioms : List (AlgCircuit R V)} {P : QueryTFNPProblem} (dom : NSQueryDomain R axioms P)
    [DecidableEq P.Q] [DecidableEq P.Ans] :
    ∀ (ρ : List (P.Q × P.Ans)) (q : P.Q) (a : P.Ans), (q, a) ∈ ρ →
      Σ' rem : SparsePoly R V,
        spMaxDeg rem + 1 ≤ ρ.length ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
          SparsePoly.evalHom ι (pathPoly dom ρ) x =
            SparsePoly.evalHom ι (dom.litPoly q a) x * SparsePoly.evalHom ι rem x
  | [], _, _, hm => False.elim (by cases hm)
  | (q₀, a₀) :: rest, q, a, hm =>
    if hpair : (q₀, a₀) = (q, a) then
      ⟨pathPoly dom rest, Nat.add_le_add_right (spMaxDeg_pathPoly_le dom rest) 1,
        fun ι x => by cases hpair; simp [pathPoly]⟩
    else
      have hrest : (q, a) ∈ rest := by
        rcases List.mem_cons.mp hm with h1 | h2
        · exact False.elim (hpair h1.symm)
        · exact h2
      let sub := pathPolyEraseFactor dom rest q a hrest
      ⟨spMul (dom.litPoly q₀ a₀) sub.1,
        by
          have hm1 := spMaxDeg_mul_le (dom.litPoly q₀ a₀) sub.1
          have hl := dom.litDeg q₀ a₀
          have hsub := sub.2.1
          simp only [List.length_cons]
          omega,
        fun ι x => by
          simp only [pathPoly, spMul_evalHom, sub.2.2 ι x]
          ring⟩

/-- Reduce product `pathPoly ρ₁ * pathPoly ρ₂` modulo `(axioms, bool)` into either `none` (zero mod
ideal due to conflicting assignments) or `some ρ` extending both `ρ₁` and `ρ₂` with `NodupKeys`
and `ρ.length ≤ ρ₁.length + ρ₂.length`, all in degree at most `ρ₁.length + ρ₂.length + dom.degMul`. -/
def pathMulReduce {R : Type} [CommRing R] {V : Nat}
    {axioms : List (AlgCircuit R V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : NSQueryDomain R axioms P) :
    ∀ (ρ₁ ρ₂ : List (P.Q × P.Ans)), NodupKeys ρ₁ →
      Σ' out : Option (List (P.Q × P.Ans)) × NSAlgComb R axioms,
        out.2.degBound (ρ₁.length + ρ₂.length + dom.degMul) ∧
        match out.1 with
        | none =>
          ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
            SparsePoly.evalHom ι (pathPoly dom ρ₁) x *
              SparsePoly.evalHom ι (pathPoly dom ρ₂) x = out.2.evalHom ι x
        | some ρ =>
          NodupKeys ρ ∧
          ρ.length ≤ ρ₁.length + ρ₂.length ∧
          (∀ p ∈ ρ₁, p ∈ ρ) ∧ (∀ p ∈ ρ₂, p ∈ ρ) ∧
          ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
            SparsePoly.evalHom ι (pathPoly dom ρ₁) x *
              SparsePoly.evalHom ι (pathPoly dom ρ₂) x -
              SparsePoly.evalHom ι (pathPoly dom ρ) x = out.2.evalHom ι x
  | ρ₁, [], hnd₁ =>
    ⟨(some ρ₁, NSAlgComb.zero R axioms), NSAlgComb.degBound_zero axioms _,
      ⟨hnd₁, by simp, fun _ hp => hp, fun _ hp => False.elim (by cases hp),
        fun ι x => by simp [pathPoly]⟩⟩
  | ρ₁, (q, a) :: rest, hnd₁ =>
    match hlu : ρ₁.lookup q with
    | none =>
      let ρ₁' := (q, a) :: ρ₁
      have hnd₁' : NodupKeys ρ₁' := List.nodup_cons.mpr ⟨not_mem_fst_of_lookup_none hlu, hnd₁⟩
      let recRes := pathMulReduce dom ρ₁' rest hnd₁'
      have hdeg : recRes.1.2.degBound (ρ₁.length + ((q, a) :: rest).length + dom.degMul) := by
        refine NSAlgComb.degBound_mono ?_ recRes.2.1
        simp only [ρ₁', List.length_cons]
        omega
      match hrec : recRes.1.1 with
      | none =>
        ⟨(none, recRes.1.2), hdeg, fun ι x => by
          have he := recRes.2.2
          rw [hrec] at he
          dsimp only at he
          have heq : SparsePoly.evalHom ι (pathPoly dom ρ₁) x *
              SparsePoly.evalHom ι (pathPoly dom ((q, a) :: rest)) x =
              SparsePoly.evalHom ι (pathPoly dom ρ₁') x *
                SparsePoly.evalHom ι (pathPoly dom rest) x := by
            simp [ρ₁', pathPoly]
            ring
          rw [heq]
          exact he ι x⟩
      | some ρ =>
        ⟨(some ρ, recRes.1.2), hdeg, by
          have hr := recRes.2.2
          rw [hrec] at hr
          rcases hr with ⟨hndρ, hlenρ, hs1, hs2, heval⟩
          refine ⟨hndρ, ?_, fun p hp => hs1 p (List.mem_cons_of_mem _ hp), fun p hp => ?_,
              fun ι x => ?_⟩
          · simp only [ρ₁', List.length_cons] at hlenρ ⊢; omega
          · rcases List.mem_cons.mp hp with rfl | hrest
            · exact hs1 _ List.mem_cons_self
            · exact hs2 p hrest
          · have heq : SparsePoly.evalHom ι (pathPoly dom ρ₁) x *
                SparsePoly.evalHom ι (pathPoly dom ((q, a) :: rest)) x =
                SparsePoly.evalHom ι (pathPoly dom ρ₁') x *
                  SparsePoly.evalHom ι (pathPoly dom rest) x := by
              simp [ρ₁', pathPoly]
              ring
            rw [heq]
            exact heval ι x⟩
    | some a' =>
      if haeq : a' = a then
        let rem := pathPolyEraseFactor dom ρ₁ q a' (mem_of_lookup_some hlu)
        let stepComb := NSAlgComb.mulPoly (spMul rem.1 (pathPoly dom rest)) (dom.idemComb q a)
        have hstepDeg : stepComb.degBound (ρ₁.length + ((q, a) :: rest).length + dom.degMul) := by
          have hrem1 := rem.2.1
          have hl_rest := spMaxDeg_pathPoly_le dom rest
          have hm1 : spMaxDeg rem.1 + spMaxDeg (pathPoly dom rest) ≤ ρ₁.length + rest.length := by
            omega
          exact NSAlgComb.degBound_mono (by simp only [List.length_cons]; omega)
            (NSAlgComb.degBound_mulPoly (le_trans (spMaxDeg_mul_le _ _) hm1) (dom.idemDeg q a))
        let recRes := pathMulReduce dom ρ₁ rest hnd₁
        have hrecDeg : recRes.1.2.degBound (ρ₁.length + ((q, a) :: rest).length + dom.degMul) :=
          NSAlgComb.degBound_mono (by simp only [List.length_cons]; omega) recRes.2.1
        let comb := NSAlgComb.add stepComb recRes.1.2
        have hstepEval : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
            SparsePoly.evalHom ι (pathPoly dom ρ₁) x *
              SparsePoly.evalHom ι (pathPoly dom ((q, a) :: rest)) x -
              SparsePoly.evalHom ι (pathPoly dom ρ₁) x *
                SparsePoly.evalHom ι (pathPoly dom rest) x =
              stepComb.evalHom ι x := by
          intro S _ ι x
          have hr := rem.2.2 ι x
          subst haeq
          have heq1 : SparsePoly.evalHom ι (pathPoly dom ρ₁) x *
              SparsePoly.evalHom ι (pathPoly dom ((q, a') :: rest)) x -
              SparsePoly.evalHom ι (pathPoly dom ρ₁) x *
                SparsePoly.evalHom ι (pathPoly dom rest) x =
              SparsePoly.evalHom ι (spMul rem.1 (pathPoly dom rest)) x *
                (SparsePoly.evalHom ι (dom.litPoly q a') x *
                  SparsePoly.evalHom ι (dom.litPoly q a') x -
                  SparsePoly.evalHom ι (dom.litPoly q a') x) := by
            rw [hr]
            simp [pathPoly, spMul_evalHom]
            ring
          rw [heq1, dom.idem_eq]
          dsimp only [stepComb]
          rw [NSAlgComb.evalHom_mulPoly]
        match hrec : recRes.1.1 with
        | none =>
          ⟨(none, comb), NSAlgComb.degBound_add hstepDeg hrecDeg, fun ι x => by
            have hr := recRes.2.2
            rw [hrec] at hr
            dsimp only at hr
            dsimp only [comb]
            rw [NSAlgComb.evalHom_add, ← hstepEval ι x, ← hr ι x]
            ring⟩
        | some ρ =>
          ⟨(some ρ, comb), NSAlgComb.degBound_add hstepDeg hrecDeg, by
            have hr := recRes.2.2
            rw [hrec] at hr
            rcases hr with ⟨hndρ, hlenρ, hs1, hs2, heval⟩
            refine ⟨hndρ, Nat.le_trans hlenρ (by simp), hs1, fun p hp => ?_, fun ι x => ?_⟩
            · rcases List.mem_cons.mp hp with rfl | hrest
              · subst haeq; exact hs1 _ (mem_of_lookup_some hlu)
              · exact hs2 p hrest
            · dsimp only [comb]
              rw [NSAlgComb.evalHom_add, ← hstepEval ι x, ← heval ι x]
              ring⟩
      else
        let rem := pathPolyEraseFactor dom ρ₁ q a' (mem_of_lookup_some hlu)
        let comb := NSAlgComb.mulPoly (spMul rem.1 (pathPoly dom rest))
          (dom.conflictComb q a' a haeq)
        have hdeg : comb.degBound (ρ₁.length + ((q, a) :: rest).length + dom.degMul) := by
          have hrem1 := rem.2.1
          have hl_rest := spMaxDeg_pathPoly_le dom rest
          have hm1 : spMaxDeg rem.1 + spMaxDeg (pathPoly dom rest) ≤ ρ₁.length + rest.length := by
            omega
          exact NSAlgComb.degBound_mono (by simp only [List.length_cons]; omega)
            (NSAlgComb.degBound_mulPoly (le_trans (spMaxDeg_mul_le _ _) hm1)
              (dom.conflictDeg q a' a haeq))
        ⟨(none, comb), hdeg, fun ι x => by
          have hr := rem.2.2 ι x
          dsimp only [comb]
          rw [NSAlgComb.evalHom_mulPoly, ← dom.conflict_eq ι x q haeq]
          simp only [spMul_evalHom, pathPoly]
          rw [hr]
          ring⟩

/-- When `ρ₁` and `ρ₂` have no common total oracle extension, `pathPoly ρ₁ * pathPoly ρ₂`
vanishes modulo `(axioms, bool)` in degree at most `ρ₁.length + ρ₂.length + dom.degMul`. -/
def pathMulIncompatibleComb {R : Type} [CommRing R] {V : Nat}
    {axioms : List (AlgCircuit R V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : NSQueryDomain R axioms P)
    {ρ₁ ρ₂ : List (P.Q × P.Ans)} (hnd₁ : NodupKeys ρ₁)
    (hincompat : ∀ f : P.Q → P.Ans, (∀ p ∈ ρ₁, f p.1 = p.2) → ¬(∀ p ∈ ρ₂, f p.1 = p.2)) :
    Σ' c : NSAlgComb R axioms,
      c.degBound (ρ₁.length + ρ₂.length + dom.degMul) ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
        SparsePoly.evalHom ι (pathPoly dom ρ₁) x *
          SparsePoly.evalHom ι (pathPoly dom ρ₂) x = c.evalHom ι x :=
  let red := pathMulReduce dom ρ₁ ρ₂ hnd₁
  match hopt : red.1.1 with
  | none =>
    ⟨red.1.2, red.2.1, fun ι x => by
      have h := red.2.2
      rw [hopt] at h
      exact h ι x⟩
  | some ρ =>
    False.elim (by
      have h := red.2.2
      rw [hopt] at h
      rcases h with ⟨hndρ, _, hs1, hs2, _⟩
      obtain ⟨f, hf⟩ := dom.extendTotal ρ hndρ
      exact hincompat f (fun p hp => hf p (hs1 p hp)) (fun p hp => hf p (hs2 p hp)))

/-- Recursive leaf-sum helper mapping a predicate-guarded leaf list to an `NSAlgComb`. -/
def sumPathListComb {R : Type} [CommRing R] {V : Nat}
    {axioms : List (AlgCircuit R V)} {P : QueryTFNPProblem}
    (dom : NSQueryDomain R axioms P) {Out : Type*} {B : Nat}
    (pred : List (P.Q × P.Ans) × Out → Prop)
    (kill : ∀ leaf, pred leaf →
      Σ' c : NSAlgComb R axioms,
        c.degBound B ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
          SparsePoly.evalHom ι (pathPoly dom leaf.1) x = c.evalHom ι x) :
    ∀ (leaves : List (List (P.Q × P.Ans) × Out)), (∀ leaf ∈ leaves, pred leaf) →
      Σ' c : NSAlgComb R axioms,
        c.degBound B ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
          (leaves.map fun leaf => SparsePoly.evalHom ι (pathPoly dom leaf.1) x).sum =
            c.evalHom ι x
  | [], _ => ⟨NSAlgComb.zero R axioms, NSAlgComb.degBound_zero axioms B, fun ι x => by simp⟩
  | leaf :: rest, hl =>
    let head := kill leaf (hl leaf List.mem_cons_self)
    let tail := sumPathListComb dom pred kill rest (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    ⟨NSAlgComb.add head.1 tail.1, NSAlgComb.degBound_add head.2.1 tail.2.1, fun ι x => by
      simp only [List.map_cons, List.sum_cons, NSAlgComb.evalHom_add]
      rw [head.2.2 ι x, tail.2.2 ι x]⟩

/-- Kill a `NodupKeys` partial path `ρ` whenever all total extensions verify `s₂` under the
simulated oracle of `r : QueryReduces qd sd P Q`. -/
def simPathKillsComb {R : Type} [CommRing R] {V : Nat}
    {axioms : List (AlgCircuit R V)} {P Q : QueryTFNPProblem}
    [DecidableEq P.Q]
    (dom : NSQueryDomain R axioms P) {qd sd : Nat} (r : QueryReduces qd sd P Q)
    (ρ : List (P.Q × P.Ans)) (hnd : NodupKeys ρ) (s₂ : Q.Sol)
    (hbad : ∀ f : P.Q → P.Ans, (∀ p ∈ ρ, f p.1 = p.2) →
      Q.Verify (fun q₂ => (r.queryMap q₂).eval f) s₂) :
    Σ' c : NSAlgComb R axioms,
      c.degBound (ρ.length + sd + dom.degMul) ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
        SparsePoly.evalHom ι (pathPoly dom ρ) x = c.evalHom ι x :=
  let part := dtPartitionComb dom (r.solMap s₂) (r.solDepth s₂) ρ
  let leaves := partialLeaves dom.ansList (r.solMap s₂) ρ
  have hl : ∀ leaf ∈ leaves,
      NodupKeys leaf.1 ∧ leaf.1.length ≤ ρ.length + sd ∧
      ∀ f : P.Q → P.Ans, (∀ p ∈ leaf.1, f p.1 = p.2) → P.Verify f leaf.2 := by
    intro leaf hmem
    refine ⟨partialLeaves_nodupKeys dom.ansList (r.solMap s₂) hnd hmem,
      partialLeaves_length_le dom.ansList (r.solDepth s₂) hmem, fun f hf => ?_⟩
    have hsub := partialLeaves_subset dom.ansList (r.solMap s₂) hmem
    have hver := hbad f (fun p hp => hf p (hsub hp))
    have hsol := r.sound f s₂ hver
    have hev := partialLeaves_eval dom.ansList (r.solMap s₂) f hmem hf
    rw [hev] at hsol
    exact hsol
  let killSum := sumPathListComb dom
    (fun leaf => NodupKeys leaf.1 ∧ leaf.1.length ≤ ρ.length + sd ∧
      ∀ f : P.Q → P.Ans, (∀ p ∈ leaf.1, f p.1 = p.2) → P.Verify f leaf.2)
    (fun leaf ⟨hndL, hlenL, hverL⟩ =>
      let res := dom.pathKills leaf.1 leaf.2 hndL hverL
      ⟨res.1, NSAlgComb.degBound_mono (by omega) res.2.1, fun ι x => by
        rw [evalHom_pathPoly]
        exact res.2.2 ι x⟩)
    leaves hl
  ⟨NSAlgComb.add part.1 killSum.1, NSAlgComb.degBound_add part.2.1 killSum.2.1, fun ι x => by
    have hp := part.2.2 ι x
    have hk := killSum.2.2 ι x
    rw [NSAlgComb.evalHom_add, ← hp, ← hk]
    ring⟩

/-- Enumerate all tuples `Fin k → α` drawn from `xs : List α`. -/
def allFuncs {α : Type*} : ∀ (k : Nat), List α → List (Fin k → α)
  | 0, _ => [Fin.elim0]
  | _ + 1, xs => xs.flatMap fun a => (allFuncs _ xs).map fun f => Fin.cons a f

/-- `allFuncs k xs` contains every `g : Fin k → α` whose coordinates lie in `xs`. -/
theorem mem_allFuncs {α : Type*} : ∀ (k : Nat) (xs : List α) (g : Fin k → α),
    (∀ i, g i ∈ xs) → g ∈ allFuncs k xs
  | 0, _, g, _ => by
    simp only [allFuncs, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | k + 1, xs, g, hg => by
    dsimp only [allFuncs]
    refine List.mem_flatMap.mpr ⟨g 0, hg 0, List.mem_map.mpr
      ⟨fun i => g i.succ, mem_allFuncs k xs (fun i => g i.succ) (fun i => hg i.succ), ?_⟩⟩
    funext i
    refine Fin.cases rfl (fun j => rfl) i

/-- `allFuncs k xs` is duplicate-free when `xs.Nodup`. -/
theorem nodup_allFuncs {α : Type*} : ∀ (k : Nat) {xs : List α}, xs.Nodup → (allFuncs k xs).Nodup
  | 0, _, _ => by simp [allFuncs]
  | k + 1, xs, hxs => by
    dsimp only [allFuncs]
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · refine (nodup_allFuncs k hxs).map ?_
      intro f₁ f₂ heq
      funext i
      have hi := congrFun heq i.succ
      simpa using hi
    · refine (List.nodup_iff_pairwise_ne.mp hxs).imp ?_
      intro a₁ a₂ hne g hg₁ hg₂
      rw [List.mem_map] at hg₁ hg₂
      rcases hg₁ with ⟨f₁, _, rfl⟩
      rcases hg₂ with ⟨f₂, _, heq⟩
      have h0 := congrFun heq 0
      simp only [Fin.cons_zero] at h0
      exact hne h0.symm

/-- Duplicate-free list of all strictly increasing `p`-tuples in `Fin (p * m + 1)`. -/
def allIncBlocks (p m : Nat) : List (Fin p → Fin (p * m + 1)) :=
  (allFuncs p (List.finRange (p * m + 1))).filter
    fun B => decide (∀ i j : Fin p, i < j → B i < B j)

/-- `allIncBlocks p m` is duplicate-free. -/
theorem nodup_allIncBlocks (p m : Nat) : (allIncBlocks p m).Nodup :=
  (nodup_allFuncs p (List.nodup_finRange _)).filter _

/-- Membership characterization of `allIncBlocks p m`. -/
theorem mem_allIncBlocks_iff {p m : Nat} (B : Fin p → Fin (p * m + 1)) :
    B ∈ allIncBlocks p m ↔ ∀ i j : Fin p, i < j → B i < B j := by
  simp only [allIncBlocks, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro _
  exact mem_allFuncs p (List.finRange (p * m + 1)) B (fun i => List.mem_finRange _)

/-- Every member of `allIncBlocks p m` is injective. -/
theorem injective_of_mem_allIncBlocks {p m : Nat} {B : Fin p → Fin (p * m + 1)}
    (hB : B ∈ allIncBlocks p m) : Function.Injective B := by
  have hinc := (mem_allIncBlocks_iff B).mp hB
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim ((Nat.ne_of_lt (hinc i j hlt)) (congrArg Fin.val hij))
  · rfl
  · exact False.elim ((Nat.ne_of_gt (hinc j i hgt)) (congrArg Fin.val hij))

/-- Canonical decision tree checking `r.queryMap (B k) = B` across a list `ks : List (Fin p)`. -/
def queryBlockSeq {p m qd sd : Nat} (hp : 2 ≤ p) {P : QueryTFNPProblem}
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (B : Fin p → Fin (p * m + 1)) : List (Fin p) → QueryDT P.Q P.Ans Bool
  | [] => .leaf true
  | k :: ks =>
    (r.queryMap (B k)).bind fun ans =>
      if (List.finRange p).all (fun i => decide (ans i = B i)) then
        queryBlockSeq hp r B ks
      else .leaf false

/-- `queryBlockSeq` has depth at most `ks.length * qd`. -/
theorem queryBlockSeq_depthLe {p m qd sd : Nat} (hp : 2 ≤ p) {P : QueryTFNPProblem}
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (B : Fin p → Fin (p * m + 1)) (ks : List (Fin p)) :
    (queryBlockSeq hp r B ks).DepthLe (ks.length * qd) := by
  induction ks with
  | nil => simp only [queryBlockSeq, List.length_nil, Nat.zero_mul]; trivial
  | cons k rest ih =>
    dsimp only [queryBlockSeq, List.length_cons]
    refine QueryDT.depthLe_mono (by rw [Nat.succ_mul, Nat.add_comm])
      (QueryDT.bind_depthLe (r.queryDepth (B k)) fun ans => ?_)
    split_ifs
    · exact ih
    · exact QueryDT.depthLe_mono (Nat.zero_le _) trivial

/-- Semantic specification of `queryBlockSeq`. -/
theorem queryBlockSeq_eval_iff {p m qd sd : Nat} (hp : 2 ≤ p) {P : QueryTFNPProblem}
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (B : Fin p → Fin (p * m + 1)) (ks : List (Fin p)) (f : P.Q → P.Ans) :
    (queryBlockSeq hp r B ks).eval f = true ↔
      ∀ k ∈ ks, (r.queryMap (B k)).eval f = B := by
  induction ks with
  | nil =>
    dsimp only [queryBlockSeq]
    exact ⟨fun _ _ hk => (nomatch hk), fun _ => rfl⟩
  | cons k rest ih =>
    dsimp only [queryBlockSeq]
    rw [QueryDT.bind_eval]
    split_ifs with heq
    · rw [ih]
      have hfun : (r.queryMap (B k)).eval f = B := funext fun i =>
        decide_eq_true_eq.mp (List.all_eq_true.mp heq i (List.mem_finRange i))
      exact ⟨fun hr j hj => by
        rcases List.mem_cons.mp hj with rfl | hrest
        · exact hfun
        · exact hr j hrest,
        fun hall j hj => hall j (List.mem_cons_of_mem _ hj)⟩
    · simp only [QueryDT.eval, Bool.false_eq_true, false_iff, not_forall]
      refine ⟨k, List.mem_cons_self, fun h => heq ?_⟩
      exact List.all_eq_true.mpr fun i _ => decide_eq_true (congrFun h i)

/-- Canonical `p * qd`-depth decision tree verifying `validPBlock (sim f) B`. -/
def canonicalBlockTree {p m qd sd : Nat} (hp : 2 ≤ p) {P : QueryTFNPProblem}
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (B : Fin p → Fin (p * m + 1)) : QueryDT P.Q P.Ans Bool :=
  queryBlockSeq hp r B (List.finRange p)

/-- Depth bound `p * qd` for `canonicalBlockTree`. -/
theorem canonicalBlockTree_depthLe {p m qd sd : Nat} (hp : 2 ≤ p) {P : QueryTFNPProblem}
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (B : Fin p → Fin (p * m + 1)) :
    (canonicalBlockTree hp r B).DepthLe (p * qd) := by
  simpa [canonicalBlockTree, List.length_finRange] using
    queryBlockSeq_depthLe hp r B (List.finRange p)

/-- Characterization of `canonicalBlockTree` returning `true`. -/
theorem canonicalBlockTree_eval_iff {p m qd sd : Nat} (hp : 2 ≤ p) {P : QueryTFNPProblem}
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (B : Fin p → Fin (p * m + 1)) (f : P.Q → P.Ans) :
    (canonicalBlockTree hp r B).eval f = true ↔
      ∀ k : Fin p, (r.queryMap (B k)).eval f = B := by
  rw [canonicalBlockTree, queryBlockSeq_eval_iff]
  exact ⟨fun h k => h k (List.mem_finRange k), fun h k _ => h k⟩

private theorem list_map_const_sum {S : Type*} [AddCommMonoid S] [Module ℕ S] {α : Type*}
    (xs : List α) (c : S) : (xs.map fun _ => c).sum = xs.length • c := by
  induction xs with
  | nil => simp
  | cons _ rest ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, succ_nsmul, add_comm]

/-- Universal-algebra evaluation-summing helper over an arbitrary typed list `xs`. -/
def foldCombMap {R : Type} [CommRing R] {V : Nat} {axioms : List (AlgCircuit R V)}
    {α : Type*} {B : Nat} (P : α → Prop)
    (termEval : α → ∀ {S : Type} [CommRing S], (R →+* S) → (Fin V → S) → S)
    (mk : ∀ a, P a →
      Σ' c : NSAlgComb R axioms,
        c.degBound B ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
          termEval a ι x = c.evalHom ι x) :
    ∀ (xs : List α), (∀ a ∈ xs, P a) →
      Σ' c : NSAlgComb R axioms,
        c.degBound B ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
          (xs.map fun a => termEval a ι x).sum = c.evalHom ι x
  | [], _ => ⟨NSAlgComb.zero R axioms, NSAlgComb.degBound_zero axioms B, fun ι x => by simp⟩
  | a :: rest, ha =>
    let head := mk a (ha a List.mem_cons_self)
    let tail := foldCombMap P termEval mk rest (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    ⟨NSAlgComb.add head.1 tail.1, NSAlgComb.degBound_add head.2.1 tail.2.1, fun ι x => by
      simp only [List.map_cons, List.sum_cons, NSAlgComb.evalHom_add]
      rw [head.2.2 ι x, tail.2.2 ι x]⟩

/-- Canonical indicator polynomial sum for a `canonicalBlockTree r B` leaf list. -/
def blockIndEval {R S : Type} [CommRing R] [CommRing S] {V p m qd sd : Nat} {hp : 2 ≤ p}
    {axioms : List (AlgCircuit R V)} {P : QueryTFNPProblem} [DecidableEq P.Q]
    (dom : NSQueryDomain R axioms P)
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (B : Fin p → Fin (p * m + 1)) (ι : R →+* S) (x : Fin V → S) : S :=
  (((partialLeaves dom.ansList (canonicalBlockTree hp r B) []).filter (fun b => b.2)).map
    fun b => SparsePoly.evalHom ι (pathPoly dom b.1) x).sum

private theorem list_sum_filter_ite {S : Type*} [AddCommMonoid S] {α : Type*}
    (xs : List α) (pred : α → Bool) (f : α → S) :
    ((xs.filter pred).map f).sum = (xs.map fun a => if pred a then f a else 0).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.filter_cons]
    cases hp : pred a
    · simp [hp, ih]
    · simp [hp, ih]

private theorem list_sum_sum_swap {S : Type*} [AddCommMonoid S] {α β : Type*}
    (xs : List α) (ys : List β) (f : α → β → S) :
    (xs.map fun a => (ys.map fun b => f a b).sum).sum =
      (ys.map fun b => (xs.map fun a => f a b).sum).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons b yrest ihy =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        ← ihy]
      abel

private theorem zmod_p_mul_m_add_one {p : Nat} (m : Nat) :
    ((p * m + 1 : Nat) : ZMod p) = 1 := by
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]

private theorem modPCount_verify_false_of_eq {p m qd sd : Nat} (hp : 2 ≤ p)
    {P : QueryTFNPProblem} (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (v : Fin (p * m + 1)) (B : Fin p → Fin (p * m + 1)) (f : P.Q → P.Ans)
    (hfeq : (r.queryMap v).eval f = B)
    (hbad : ¬((∀ i j : Fin p, i < j → B i < B j) ∧ ∃ k : Fin p, B k = v) ∨
      ¬∀ k : Fin p, (r.queryMap (B k)).eval f = B) :
    (modPCountProblem p m hp).Verify (fun q₂ => (r.queryMap q₂).eval f) v := by
  change inValidPBlock (fun q₂ => (r.queryMap q₂).eval f) v = false
  dsimp only [inValidPBlock, validPBlock]
  rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
  have hfeq' : (r.queryMap v).eval f = B := hfeq
  rcases hbad with h1 | h2
  · rcases not_and_or.mp h1 with hinc | hk
    · left; intro h; apply hinc
      intro i j hij
      have := h.1 i j hij
      rwa [hfeq'] at this
    · right; intro h; apply hk
      obtain ⟨k, hk⟩ := h
      exact ⟨k, by rwa [← hfeq']⟩
  · left; intro h; apply h2
    intro k
    have hk := h.2 k
    rwa [hfeq'] at hk

private instance decEqPBlock {p N : Nat} : DecidableEq (Fin p → Fin N) :=
  fun a b => decidable_of_iff (∀ i : Fin p, a i = b i)
    ⟨fun h => funext h, fun h i => congrFun h i⟩

private instance decIncPBlock {p N : Nat} (B : Fin p → Fin N) :
    Decidable (∀ i j : Fin p, i < j → B i < B j) :=
  inferInstanceAs (Decidable (∀ i : Fin p, ∀ j : Fin p, i < j → B i < B j))

private theorem list_sum_ite_eq_unique {α S : Type*} [AddCommMonoid S] [DecidableEq α]
    (bs : List α) (x : α) (f : α → S) (hnd : bs.Nodup) (hmem : x ∈ bs) :
    (bs.map fun b => if x = b then f b else 0).sum = f x := by
  induction bs with
  | nil => cases hmem
  | cons b₀ rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnb, hndRest⟩
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | hr
    · have hz : (rest.map fun b => if x = b then f b else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro u hu
        obtain ⟨b, hbr, rfl⟩ := List.mem_map.mp hu
        split_ifs with he
        · exact False.elim (hnb (he ▸ hbr))
        · rfl
      simp [hz]
    · have hne : x ≠ b₀ := fun he => hnb (he ▸ hr)
      simp [hne, ih hndRest hr]

private def modPLeavesV {p m qd sd V : Nat} (hp : 2 ≤ p)
    {axioms : List (AlgCircuit (ZMod p) V)} {P : QueryTFNPProblem} [DecidableEq P.Q]
    (dom : NSQueryDomain (ZMod p) axioms P)
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (v : Fin (p * m + 1)) :
    List (List (P.Q × P.Ans) × (Fin p → Fin (p * m + 1))) :=
  partialLeaves dom.ansList (r.queryMap v) []

private def modPPart1Step {p m qd sd V : Nat} (hp : 2 ≤ p)
    {axioms : List (AlgCircuit (ZMod p) V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : NSQueryDomain (ZMod p) axioms P)
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (v : Fin (p * m + 1)) :
    Σ' c : NSAlgComb (ZMod p) axioms,
      c.degBound ((p + 1) * qd + sd + dom.degMul) ∧
      ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S),
        1 - (((modPLeavesV hp dom r v).map fun leaf =>
          if decide ((∀ i j : Fin p, i < j → leaf.2 i < leaf.2 j) ∧
              ∃ k : Fin p, leaf.2 k = v) then
            SparsePoly.evalHom ι (pathPoly dom leaf.1) x * blockIndEval dom r leaf.2 ι x
          else 0).sum) = c.evalHom ι x := by
  let D := (p + 1) * qd + sd + dom.degMul
  let pTop := dtPartitionComb dom (r.queryMap v) (r.queryDepth v) []
  let leaves₀ : List (List (P.Q × P.Ans) × (Fin p → Fin (p * m + 1))) := modPLeavesV hp dom r v
  have hl₀ : ∀ leaf ∈ leaves₀,
      NodupKeys leaf.1 ∧ leaf.1.length ≤ qd ∧
      ∀ f : P.Q → P.Ans, (∀ p ∈ leaf.1, f p.1 = p.2) →
        (r.queryMap v).eval f = leaf.2 := by
    intro leaf hm
    have hm' : leaf ∈ partialLeaves dom.ansList (r.queryMap v) [] := hm
    exact ⟨partialLeaves_nodupKeys dom.ansList (r.queryMap v) (by simp [NodupKeys]) hm',
      (by simpa using partialLeaves_length_le dom.ansList (r.queryDepth v) hm'),
      fun f hf => partialLeaves_eval dom.ansList (r.queryMap v) f hm' hf⟩
  let leafComb (leaf : List (P.Q × P.Ans) × (Fin p → Fin (p * m + 1)))
      (hle : NodupKeys leaf.1 ∧ leaf.1.length ≤ qd ∧
        ∀ f : P.Q → P.Ans, (∀ p ∈ leaf.1, f p.1 = p.2) →
          (r.queryMap v).eval f = leaf.2) :
      Σ' c : NSAlgComb (ZMod p) axioms,
        c.degBound D ∧
        ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S),
          SparsePoly.evalHom ι (pathPoly dom leaf.1) x -
            (if decide ((∀ i j : Fin p, i < j → leaf.2 i < leaf.2 j) ∧
                ∃ k : Fin p, leaf.2 k = v) then
              SparsePoly.evalHom ι (pathPoly dom leaf.1) x * blockIndEval dom r leaf.2 ι x
            else 0) = c.evalHom ι x :=
    if hvalid : (∀ i j : Fin p, i < j → leaf.2 i < leaf.2 j) ∧ ∃ k : Fin p, leaf.2 k = v then
      let pBlock := dtPartitionComb dom (canonicalBlockTree hp r leaf.2)
        (canonicalBlockTree_depthLe hp r leaf.2) []
      let mulBlock := NSAlgComb.mulPoly (pathPoly dom leaf.1) pBlock.1
      have hmulDeg : mulBlock.degBound D := by
        have hm := NSAlgComb.degBound_mulPoly (spMaxDeg_pathPoly_le dom leaf.1) pBlock.2.1
        have := hle.2.1
        exact NSAlgComb.degBound_mono (by dsimp only [D]; simp; nlinarith) hm
      let bLeaves := partialLeaves dom.ansList (canonicalBlockTree hp r leaf.2) []
      have hbl : ∀ b ∈ bLeaves, NodupKeys b.1 ∧ b.1.length ≤ p * qd ∧
          ∀ f : P.Q → P.Ans, (∀ q ∈ b.1, f q.1 = q.2) →
            (canonicalBlockTree hp r leaf.2).eval f = b.2 := by
        intro b hmb
        have hndb := partialLeaves_nodupKeys dom.ansList (canonicalBlockTree hp r leaf.2)
          (by simp [NodupKeys]) hmb
        have hlenb : b.1.length ≤ p * qd := by
          simpa using partialLeaves_length_le dom.ansList
            (canonicalBlockTree_depthLe hp r leaf.2) hmb
        exact ⟨hndb, hlenb,
          fun f hf => partialLeaves_eval dom.ansList (canonicalBlockTree hp r leaf.2) f hmb hf⟩
      let falseLeafComb (b : List (P.Q × P.Ans) × Bool)
          (hb : NodupKeys b.1 ∧ b.1.length ≤ p * qd ∧
            ∀ f : P.Q → P.Ans, (∀ q ∈ b.1, f q.1 = q.2) →
              (canonicalBlockTree hp r leaf.2).eval f = b.2) :
          Σ' c : NSAlgComb (ZMod p) axioms,
            c.degBound D ∧
            ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S),
              SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
                SparsePoly.evalHom ι (pathPoly dom b.1) x -
                (if b.2 then SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
                  SparsePoly.evalHom ι (pathPoly dom b.1) x else 0) = c.evalHom ι x :=
        if hbt : b.2 then
          ⟨NSAlgComb.zero _ _, NSAlgComb.degBound_zero _ _, fun ι x => by
            rw [NSAlgComb.evalHom_zero]
            simp [hbt]⟩
        else
          let red := pathMulReduce dom leaf.1 b.1 hle.1
          match hred : red.1.1 with
          | none =>
            ⟨red.1.2, NSAlgComb.degBound_mono (by
              have := hle.2.1; have := hb.2.1
              dsimp only [D]; nlinarith) red.2.1, fun ι x => by
              have he := red.2.2
              rw [hred] at he
              dsimp only at he
              have hb_false : b.2 = false := Bool.eq_false_iff.mpr hbt
              simp only [hb_false, Bool.false_eq_true, ↓reduceIte, sub_zero]
              exact he ι x⟩
          | some ρm =>
            have hr := red.2.2
            have hndm : NodupKeys ρm := by rw [hred] at hr; exact hr.1
            have hbadm : ∀ f : P.Q → P.Ans, (∀ q ∈ ρm, f q.1 = q.2) →
                (modPCountProblem p m hp).Verify (fun q₂ => (r.queryMap q₂).eval f) v := by
              intro f hf
              rw [hred] at hr
              have hf_leaf := hle.2.2 f (fun q hq => hf q (hr.2.2.1 q hq))
              have hf_b := hb.2.2 f (fun q hq => hf q (hr.2.2.2.1 q hq))
              have hb_false : b.2 = false := Bool.eq_false_iff.mpr hbt
              rw [hb_false] at hf_b
              refine modPCount_verify_false_of_eq hp r v leaf.2 f hf_leaf (Or.inr fun h => ?_)
              have hct : (canonicalBlockTree hp r leaf.2).eval f = true :=
                (canonicalBlockTree_eval_iff hp r leaf.2 f).mpr h
              rw [hf_b] at hct
              cases hct
            let sk := simPathKillsComb dom r ρm hndm v hbadm
            ⟨NSAlgComb.add red.1.2 sk.1,
              NSAlgComb.degBound_add
                (NSAlgComb.degBound_mono (by
                  have := hle.2.1; have := hb.2.1; dsimp only [D]; nlinarith) red.2.1)
                (NSAlgComb.degBound_mono (by
                  have := hle.2.1; have := hb.2.1
                  have hlenm : ρm.length ≤ leaf.1.length + b.1.length := by
                    rw [hred] at hr; exact hr.2.1
                  dsimp only [D]; nlinarith) sk.2.1),
              fun ι x => by
                rw [hred] at hr
                have hev := hr.2.2.2.2 ι x
                have hsk := sk.2.2 ι x
                have hb_false : b.2 = false := Bool.eq_false_iff.mpr hbt
                simp only [hb_false, Bool.false_eq_true, ↓reduceIte, sub_zero,
                  NSAlgComb.evalHom_add]
                rw [← hev, ← hsk]
                ring⟩
      let falseSum := foldCombMap
        (fun b => NodupKeys b.1 ∧ b.1.length ≤ p * qd ∧
          ∀ f : P.Q → P.Ans, (∀ q ∈ b.1, f q.1 = q.2) →
            (canonicalBlockTree hp r leaf.2).eval f = b.2)
        (fun b {_} _ ι x => SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
            SparsePoly.evalHom ι (pathPoly dom b.1) x -
            (if b.2 then SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
              SparsePoly.evalHom ι (pathPoly dom b.1) x else 0))
        falseLeafComb bLeaves hbl
      ⟨NSAlgComb.add mulBlock falseSum.1, NSAlgComb.degBound_add hmulDeg falseSum.2.1,
        fun ι x => by
          have h1 : mulBlock.evalHom ι x =
              SparsePoly.evalHom ι (pathPoly dom leaf.1) x -
              (bLeaves.map fun b =>
                SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
                  SparsePoly.evalHom ι (pathPoly dom b.1) x).sum := by
            dsimp only [mulBlock]
            rw [NSAlgComb.evalHom_mulPoly, ← pBlock.2.2 ι x]
            simp only [pathPoly, spOne_evalHom]
            have hm_sum : SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
                (bLeaves.map fun b => SparsePoly.evalHom ι (pathPoly dom b.1) x).sum =
                (bLeaves.map fun b =>
                  SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
                    SparsePoly.evalHom ι (pathPoly dom b.1) x).sum := by
              rw [← NSAlgComb.list_map_mul_left_sum]
            rw [mul_sub, mul_one, hm_sum]
          have h2 := falseSum.2.2 ι x
          rw [list_map_sub_sum] at h2
          have hbind : blockIndEval dom r leaf.2 ι x *
              SparsePoly.evalHom ι (pathPoly dom leaf.1) x =
              (bLeaves.map fun b => if b.2 then
                SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
                  SparsePoly.evalHom ι (pathPoly dom b.1) x else 0).sum := by
            dsimp only [blockIndEval, bLeaves]
            rw [← list_map_mul_right_sum, list_sum_filter_ite]
            congr 1
            apply List.map_congr_left
            intro b _
            split_ifs
            · ring
            · ring
          simp only [decide_eq_true hvalid, ↓reduceIte, NSAlgComb.evalHom_add]
          rw [h1, ← h2]
          have hmcomm : SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
              blockIndEval dom r leaf.2 ι x =
              blockIndEval dom r leaf.2 ι x *
                SparsePoly.evalHom ι (pathPoly dom leaf.1) x := mul_comm _ _
          rw [hmcomm, hbind]
          ring⟩
    else
      have hbad : ∀ f : P.Q → P.Ans, (∀ p ∈ leaf.1, f p.1 = p.2) →
          (modPCountProblem p m hp).Verify (fun q₂ => (r.queryMap q₂).eval f) v :=
        fun f hf => modPCount_verify_false_of_eq hp r v leaf.2 f (hle.2.2 f hf) (Or.inl hvalid)
      let sk := simPathKillsComb dom r leaf.1 hle.1 v hbad
      ⟨sk.1, NSAlgComb.degBound_mono (by have := hle.2.1; dsimp only [D]; nlinarith) sk.2.1,
        fun ι x => by
          simp only [decide_eq_false hvalid, Bool.false_eq_true, ↓reduceIte, sub_zero]
          exact sk.2.2 ι x⟩
  let leafSum := foldCombMap
    (fun leaf => NodupKeys leaf.1 ∧ leaf.1.length ≤ qd ∧
      ∀ f : P.Q → P.Ans, (∀ p ∈ leaf.1, f p.1 = p.2) →
        (r.queryMap v).eval f = leaf.2)
    (fun leaf {_} _ ι x => SparsePoly.evalHom ι (pathPoly dom leaf.1) x -
      (if decide ((∀ i j : Fin p, i < j → leaf.2 i < leaf.2 j) ∧
          ∃ k : Fin p, leaf.2 k = v) then
        SparsePoly.evalHom ι (pathPoly dom leaf.1) x * blockIndEval dom r leaf.2 ι x
      else 0))
    leafComb leaves₀ hl₀
  exact ⟨NSAlgComb.add pTop.1 leafSum.1,
    NSAlgComb.degBound_add
      (NSAlgComb.degBound_mono (by simp; nlinarith) pTop.2.1)
      leafSum.2.1,
      fun {S} _ ι x => by
      have hp1 := pTop.2.2 ι x
      simp only [pathPoly, spOne_evalHom] at hp1
      have hp2 := leafSum.2.2 ι x
      rw [list_map_sub_sum] at hp2
      dsimp only [leaves₀, modPLeavesV] at hp2
      rw [NSAlgComb.evalHom_add, ← hp1, ← hp2]
      dsimp only [modPLeavesV]
      exact (sub_add_sub_cancel (1 : S) _ _).symm⟩

private def modPBComb {p m qd sd V : Nat} (hp : 2 ≤ p)
    {axioms : List (AlgCircuit (ZMod p) V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : NSQueryDomain (ZMod p) axioms P)
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (v : Fin (p * m + 1)) (B : Fin p → Fin (p * m + 1))
    (hk₀ : ∃ k : Fin p, B k = v)
    (b : List (P.Q × P.Ans) × Bool)
    (hb : NodupKeys b.1 ∧ b.1.length ≤ p * qd ∧
      ∀ f : P.Q → P.Ans, (∀ q ∈ b.1, f q.1 = q.2) →
        (canonicalBlockTree hp r B).eval f = true) :
    Σ' c : NSAlgComb (ZMod p) axioms,
      c.degBound ((p + 1) * qd + sd + dom.degMul) ∧
      ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S),
        SparsePoly.evalHom ι (pathPoly dom b.1) x -
          ((modPLeavesV hp dom r v).map fun leaf =>
            if leaf.2 = B then
              SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
                SparsePoly.evalHom ι (pathPoly dom b.1) x
            else 0).sum = c.evalHom ι x := by
  let D := (p + 1) * qd + sd + dom.degMul
  let pTop := dtPartitionComb dom (r.queryMap v) (r.queryDepth v) []
  let mulTop := NSAlgComb.mulPoly (pathPoly dom b.1) pTop.1
  have hmulDeg : mulTop.degBound D := by
    have := hb.2.1
    exact NSAlgComb.degBound_mono (by dsimp only [D]; simp; nlinarith)
      (NSAlgComb.degBound_mulPoly (spMaxDeg_pathPoly_le dom b.1) pTop.2.1)
  let leaves₀ : List (List (P.Q × P.Ans) × (Fin p → Fin (p * m + 1))) := modPLeavesV hp dom r v
  have hl₀ : ∀ leaf ∈ leaves₀, NodupKeys leaf.1 ∧ leaf.1.length ≤ qd ∧
      ∀ f : P.Q → P.Ans, (∀ q ∈ leaf.1, f q.1 = q.2) →
        (r.queryMap v).eval f = leaf.2 := by
    intro leaf hm
    have hm' : leaf ∈ partialLeaves dom.ansList (r.queryMap v) [] := hm
    exact ⟨partialLeaves_nodupKeys dom.ansList (r.queryMap v) (by simp [NodupKeys]) hm',
      (by simpa using partialLeaves_length_le dom.ansList (r.queryDepth v) hm'),
      fun f hf => partialLeaves_eval dom.ansList (r.queryMap v) f hm' hf⟩
  let mismatchComb (leaf : List (P.Q × P.Ans) × (Fin p → Fin (p * m + 1)))
      (hle : NodupKeys leaf.1 ∧ leaf.1.length ≤ qd ∧
        ∀ f : P.Q → P.Ans, (∀ q ∈ leaf.1, f q.1 = q.2) →
          (r.queryMap v).eval f = leaf.2) :
      Σ' c : NSAlgComb (ZMod p) axioms,
        c.degBound D ∧
        ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S),
          SparsePoly.evalHom ι (pathPoly dom b.1) x *
            SparsePoly.evalHom ι (pathPoly dom leaf.1) x -
            (if leaf.2 = B then
              SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
                SparsePoly.evalHom ι (pathPoly dom b.1) x
            else 0) = c.evalHom ι x :=
    if hbeq : leaf.2 = B then
      ⟨NSAlgComb.zero _ _, NSAlgComb.degBound_zero _ _, fun ι x => by
        rw [NSAlgComb.evalHom_zero]
        simp only [hbeq, ↓reduceIte]
        ring⟩
    else
      have hincompat : ∀ f : P.Q → P.Ans,
          (∀ q ∈ b.1, f q.1 = q.2) → ¬(∀ q ∈ leaf.1, f q.1 = q.2) := by
        intro f hfb hfl
        obtain ⟨k₀, hk₀_eq⟩ := hk₀
        have hB := (canonicalBlockTree_eval_iff hp r B f).mp (hb.2.2 f hfb) k₀
        rw [hk₀_eq] at hB
        have hL := hle.2.2 f hfl
        exact hbeq (hL.symm.trans hB)
      let ic := pathMulIncompatibleComb dom hb.1 hincompat
      ⟨ic.1, NSAlgComb.degBound_mono (by
          have := hb.2.1; have := hle.2.1; dsimp only [D]; nlinarith) ic.2.1,
        fun ι x => by
          simp only [hbeq, ↓reduceIte, sub_zero]
          exact ic.2.2 ι x⟩
  let misSum := foldCombMap (B := D)
    (fun leaf => NodupKeys leaf.1 ∧ leaf.1.length ≤ qd ∧
      ∀ f : P.Q → P.Ans, (∀ q ∈ leaf.1, f q.1 = q.2) →
        (r.queryMap v).eval f = leaf.2)
    (fun leaf {_} _ ι x => SparsePoly.evalHom ι (pathPoly dom b.1) x *
      SparsePoly.evalHom ι (pathPoly dom leaf.1) x -
      (if leaf.2 = B then
        SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
          SparsePoly.evalHom ι (pathPoly dom b.1) x
      else 0))
    mismatchComb leaves₀ hl₀
  have hproof_b : ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S),
      SparsePoly.evalHom ι (pathPoly dom b.1) x -
        ((modPLeavesV hp dom r v).map fun leaf =>
          if leaf.2 = B then
            SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
              SparsePoly.evalHom ι (pathPoly dom b.1) x
          else 0).sum = (NSAlgComb.add mulTop misSum.1).evalHom ι x := by
    intro S _ ι x
    have hp1 := pTop.2.2 ι x
    simp only [pathPoly, spOne_evalHom] at hp1
    have hm1 : mulTop.evalHom ι x =
        SparsePoly.evalHom ι (pathPoly dom b.1) x -
        ((modPLeavesV hp dom r v).map fun leaf =>
          SparsePoly.evalHom ι (pathPoly dom b.1) x *
            SparsePoly.evalHom ι (pathPoly dom leaf.1) x).sum := by
      dsimp only [mulTop, modPLeavesV]
      rw [NSAlgComb.evalHom_mulPoly, ← hp1, mul_sub, mul_one, ← NSAlgComb.list_map_mul_left_sum]
      rfl
    have hm2 := misSum.2.2 ι x
    rw [list_map_sub_sum] at hm2
    dsimp only [leaves₀] at hm2
    let T1 := ((modPLeavesV hp dom r v).map fun leaf =>
      SparsePoly.evalHom ι (pathPoly dom b.1) x *
        SparsePoly.evalHom ι (pathPoly dom leaf.1) x).sum
    let T2 := ((modPLeavesV hp dom r v).map fun leaf =>
      if leaf.2 = B then
        SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
          SparsePoly.evalHom ι (pathPoly dom b.1) x
      else 0).sum
    change mulTop.evalHom ι x = SparsePoly.evalHom ι (pathPoly dom b.1) x - T1 at hm1
    change T1 - T2 = misSum.1.evalHom ι x at hm2
    rw [NSAlgComb.evalHom_add, hm1, ← hm2]
    exact (sub_add_sub_cancel (SparsePoly.evalHom ι (pathPoly dom b.1) x) T1 T2).symm
  exact ⟨NSAlgComb.add mulTop misSum.1, NSAlgComb.degBound_add hmulDeg misSum.2.1, hproof_b⟩

private def modPPart2Step {p m qd sd V : Nat} (hp : 2 ≤ p)
    {axioms : List (AlgCircuit (ZMod p) V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : NSQueryDomain (ZMod p) axioms P)
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (v : Fin (p * m + 1)) (B : Fin p → Fin (p * m + 1))
    (hk₀ : ∃ k : Fin p, B k = v) :
    Σ' c : NSAlgComb (ZMod p) axioms,
      c.degBound ((p + 1) * qd + sd + dom.degMul) ∧
      ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S),
        blockIndEval dom r B ι x -
          ((modPLeavesV hp dom r v).map fun leaf =>
            if leaf.2 = B then
              SparsePoly.evalHom ι (pathPoly dom leaf.1) x * blockIndEval dom r B ι x
            else 0).sum = c.evalHom ι x := by
  let D := (p + 1) * qd + sd + dom.degMul
  let bPosLeaves := (partialLeaves dom.ansList (canonicalBlockTree hp r B) []).filter (fun b => b.2)
  have hbp : ∀ b ∈ bPosLeaves, NodupKeys b.1 ∧ b.1.length ≤ p * qd ∧
      ∀ f : P.Q → P.Ans, (∀ q ∈ b.1, f q.1 = q.2) →
        (canonicalBlockTree hp r B).eval f = true := by
    intro b hmb
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hmb
    refine ⟨partialLeaves_nodupKeys dom.ansList (canonicalBlockTree hp r B)
        (by simp [NodupKeys]) hm1,
      (by simpa using partialLeaves_length_le dom.ansList (canonicalBlockTree_depthLe hp r B) hm1),
      fun f hf => ?_⟩
    have hev := partialLeaves_eval dom.ansList (canonicalBlockTree hp r B) f hm1 hf
    rwa [hm2] at hev
  let bAll := foldCombMap (B := D)
    (fun b => NodupKeys b.1 ∧ b.1.length ≤ p * qd ∧
      ∀ f : P.Q → P.Ans, (∀ q ∈ b.1, f q.1 = q.2) →
        (canonicalBlockTree hp r B).eval f = true)
    (fun b {_} _ ι x => SparsePoly.evalHom ι (pathPoly dom b.1) x -
      ((modPLeavesV hp dom r v).map fun leaf =>
        if leaf.2 = B then
          SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
            SparsePoly.evalHom ι (pathPoly dom b.1) x
        else 0).sum)
    (modPBComb hp dom r v B hk₀) bPosLeaves hbp
  have hproof_all : ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S),
      blockIndEval dom r B ι x -
        ((modPLeavesV hp dom r v).map fun leaf =>
          if leaf.2 = B then
            SparsePoly.evalHom ι (pathPoly dom leaf.1) x * blockIndEval dom r B ι x
          else 0).sum = bAll.1.evalHom ι x := by
    intro S _ ι x
    have hba := bAll.2.2 ι x
    rw [list_map_sub_sum] at hba
    dsimp only [blockIndEval, bPosLeaves]
    rw [list_sum_sum_swap] at hba
    have hrew : ((modPLeavesV hp dom r v).map fun leaf =>
        (bPosLeaves.map fun b =>
          if leaf.2 = B then
            SparsePoly.evalHom ι (pathPoly dom leaf.1) x *
              SparsePoly.evalHom ι (pathPoly dom b.1) x
          else 0).sum).sum =
        ((modPLeavesV hp dom r v).map fun leaf =>
          if leaf.2 = B then
            SparsePoly.evalHom ι (pathPoly dom leaf.1) x * blockIndEval dom r B ι x
          else 0).sum := by
      congr 1
      apply List.map_congr_left
      intro leaf _
      by_cases heq : leaf.2 = B
      · simp only [heq, ↓reduceIte]
        dsimp only [blockIndEval, bPosLeaves]
        rw [← NSAlgComb.list_map_mul_left_sum]
      · simp only [eq_false heq, ite_false]
        apply List.sum_eq_zero
        simp
    rw [hrew] at hba
    exact hba
  exact ⟨bAll.1, bAll.2.1, hproof_all⟩

private def blocksForVertex (p m : Nat) (v : Fin (p * m + 1)) :
    List (Fin p → Fin (p * m + 1)) :=
  (allIncBlocks p m).filter fun B => decide (∃ k : Fin p, B k = v)

private theorem blocksForVertex_nodup (p m : Nat) (v : Fin (p * m + 1)) :
    (blocksForVertex p m v).Nodup := by
  dsimp only [blocksForVertex]
  exact (nodup_allIncBlocks p m).filter _

private theorem mem_blocksForVertex_iff {p m : Nat} {v : Fin (p * m + 1)}
    (B : Fin p → Fin (p * m + 1)) :
    B ∈ blocksForVertex p m v ↔
      (∀ i j : Fin p, i < j → B i < B j) ∧ ∃ k : Fin p, B k = v := by
  simp only [blocksForVertex, List.mem_filter, decide_eq_true_eq, mem_allIncBlocks_iff]

private theorem modPVertexSwap_pos {p m qd sd V : Nat} (hp : 2 ≤ p)
    {axioms : List (AlgCircuit (ZMod p) V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : NSQueryDomain (ZMod p) axioms P)
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (v : Fin (p * m + 1)) {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S)
    (leaf : List (P.Q × P.Ans) × (Fin p → Fin (p * m + 1)))
    (hval : (∀ i j : Fin p, i < j → leaf.2 i < leaf.2 j) ∧ ∃ k : Fin p, leaf.2 k = v) :
    ((blocksForVertex p m v).map fun B =>
      if leaf.2 = B then
        SparsePoly.evalHom ι (pathPoly dom leaf.1) x * blockIndEval dom r B ι x
      else 0).sum =
      SparsePoly.evalHom ι (pathPoly dom leaf.1) x * blockIndEval dom r leaf.2 ι x :=
  list_sum_ite_eq_unique (blocksForVertex p m v) leaf.2
    (fun B => SparsePoly.evalHom ι (pathPoly dom leaf.1) x * blockIndEval dom r B ι x)
    (blocksForVertex_nodup p m v) ((mem_blocksForVertex_iff leaf.2).mpr hval)

private theorem modPVertexSwap_neg {p m qd sd V : Nat} (hp : 2 ≤ p)
    {axioms : List (AlgCircuit (ZMod p) V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : NSQueryDomain (ZMod p) axioms P)
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (v : Fin (p * m + 1)) {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S)
    (leaf : List (P.Q × P.Ans) × (Fin p → Fin (p * m + 1)))
    (hval : ¬((∀ i j : Fin p, i < j → leaf.2 i < leaf.2 j) ∧ ∃ k : Fin p, leaf.2 k = v)) :
    ((blocksForVertex p m v).map fun B =>
      if leaf.2 = B then
        SparsePoly.evalHom ι (pathPoly dom leaf.1) x * blockIndEval dom r B ι x
      else 0).sum = 0 := by
  apply List.sum_eq_zero
  intro u hu
  rw [List.mem_map] at hu
  rcases hu with ⟨B, hBV, rfl⟩
  by_cases he : leaf.2 = B
  · exfalso
    rw [← he, mem_blocksForVertex_iff] at hBV
    exact hval hBV
  · simp only [eq_false he, ite_false]

private theorem modPVertexSwap {p m qd sd V : Nat} (hp : 2 ≤ p)
    {axioms : List (AlgCircuit (ZMod p) V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : NSQueryDomain (ZMod p) axioms P)
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (v : Fin (p * m + 1)) {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S) :
    ((blocksForVertex p m v).map fun B =>
      ((modPLeavesV hp dom r v).map fun leaf =>
        if leaf.2 = B then
          SparsePoly.evalHom ι (pathPoly dom leaf.1) x * blockIndEval dom r B ι x
        else 0).sum).sum =
      ((modPLeavesV hp dom r v).map fun leaf =>
        if decide ((∀ i j : Fin p, i < j → leaf.2 i < leaf.2 j) ∧
            ∃ k : Fin p, leaf.2 k = v) then
          SparsePoly.evalHom ι (pathPoly dom leaf.1) x * blockIndEval dom r leaf.2 ι x
        else 0).sum := by
  rw [list_sum_sum_swap]
  congr 1
  apply List.map_congr_left
  intro leaf _
  by_cases hval : (∀ i j : Fin p, i < j → leaf.2 i < leaf.2 j) ∧
      ∃ k : Fin p, leaf.2 k = v
  · have hc : decide ((∀ i j : Fin p, i < j → leaf.2 i < leaf.2 j) ∧
        ∃ k : Fin p, leaf.2 k = v) = true := decide_eq_true hval
    simp only [hc, ↓reduceIte]
    exact modPVertexSwap_pos hp dom r v ι x leaf hval
  · have hc : decide ((∀ i j : Fin p, i < j → leaf.2 i < leaf.2 j) ∧
        ∃ k : Fin p, leaf.2 k = v) = false := decide_eq_false hval
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact modPVertexSwap_neg hp dom r v ι x leaf hval

private theorem modPVertexInd {p m qd sd V : Nat} (hp : 2 ≤ p)
    {axioms : List (AlgCircuit (ZMod p) V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : NSQueryDomain (ZMod p) axioms P)
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (v : Fin (p * m + 1)) {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S) :
    ((blocksForVertex p m v).map fun B => blockIndEval dom r B ι x).sum =
      ((allIncBlocks p m).map fun B =>
        if decide (∃ k : Fin p, B k = v) then blockIndEval dom r B ι x else 0).sum := by
  dsimp only [blocksForVertex]
  exact list_sum_filter_ite (allIncBlocks p m)
    (fun B => decide (∃ k : Fin p, B k = v)) (fun B => blockIndEval dom r B ι x)

private theorem modPVertexProof {p m qd sd V : Nat} (hp : 2 ≤ p)
    {axioms : List (AlgCircuit (ZMod p) V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : NSQueryDomain (ZMod p) axioms P)
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (v : Fin (p * m + 1)) (c₁ c₂ : NSAlgComb (ZMod p) axioms)
    (hp1 : ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S),
      1 - ((modPLeavesV hp dom r v).map fun leaf =>
        if decide ((∀ i j : Fin p, i < j → leaf.2 i < leaf.2 j) ∧
            ∃ k : Fin p, leaf.2 k = v) then
          SparsePoly.evalHom ι (pathPoly dom leaf.1) x * blockIndEval dom r leaf.2 ι x
        else 0).sum = c₁.evalHom ι x)
    (hp2 : ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S),
      ((blocksForVertex p m v).map fun B =>
        blockIndEval dom r B ι x -
          ((modPLeavesV hp dom r v).map fun leaf =>
            if leaf.2 = B then
              SparsePoly.evalHom ι (pathPoly dom leaf.1) x * blockIndEval dom r B ι x
            else 0).sum).sum = c₂.evalHom ι x) :
    ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S),
      1 - ((allIncBlocks p m).map fun B =>
        if decide (∃ k : Fin p, B k = v) then blockIndEval dom r B ι x else 0).sum =
        (NSAlgComb.sub c₁ c₂).evalHom ι x := by
  intro S _ ι x
  rw [NSAlgComb.evalHom_sub, ← hp1 ι x, ← hp2 ι x, list_map_sub_sum,
    modPVertexSwap hp dom r v ι x, modPVertexInd hp dom r v ι x]
  rw [sub_eq_add_neg (1 - _), neg_sub, ← add_sub_assoc, sub_add_cancel]

private def modPVertexComb {p m qd sd V : Nat} (hp : 2 ≤ p)
    {axioms : List (AlgCircuit (ZMod p) V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : NSQueryDomain (ZMod p) axioms P)
    (r : QueryReduces qd sd P (modPCountProblem p m hp))
    (v : Fin (p * m + 1)) :
    Σ' c : NSAlgComb (ZMod p) axioms,
      c.degBound ((p + 1) * qd + sd + dom.degMul) ∧
      ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S),
        1 - ((allIncBlocks p m).map fun B =>
          if decide (∃ k : Fin p, B k = v) then blockIndEval dom r B ι x else 0).sum =
          c.evalHom ι x :=
  let p1 := modPPart1Step hp dom r v
  let p2Sum := foldCombMap (B := (p + 1) * qd + sd + dom.degMul)
    (fun B => ∃ k : Fin p, B k = v)
    (fun B {_} _ ι x => blockIndEval dom r B ι x -
      ((modPLeavesV hp dom r v).map fun leaf =>
        if leaf.2 = B then
          SparsePoly.evalHom ι (pathPoly dom leaf.1) x * blockIndEval dom r B ι x
        else 0).sum)
    (modPPart2Step hp dom r v) (blocksForVertex p m v)
    (fun B hB => ((mem_blocksForVertex_iff B).mp hB).2)
  @PSigma.mk (NSAlgComb (ZMod p) axioms)
    (fun c =>
      c.degBound ((p + 1) * qd + sd + dom.degMul) ∧
      ∀ {S : Type} [CommRing S] (ι : ZMod p →+* S) (x : Fin V → S),
        1 - ((allIncBlocks p m).map fun B =>
          if decide (∃ k : Fin p, B k = v) then blockIndEval dom r B ι x else 0).sum =
          c.evalHom ι x)
    (NSAlgComb.sub p1.1 p2Sum.1)
    ⟨NSAlgComb.degBound_sub p1.2.1 p2Sum.2.1,
      modPVertexProof hp dom r v p1.1 p2Sum.1 p1.2.2 p2Sum.2.2⟩

/-- **Generic BCEIP Nullstellensatz Compiler for `ModPCount` (`PPA_p` → `NS_{ZMod p}`):**
Any `QueryReduces qd sd P (modPCountProblem p m hp)` over an `NSQueryDomain (ZMod p) axioms P`
yields an explicit `NSProof (ZMod p) axioms` refutation of degree at most
`(p + 1) * qd + sd + dom.degMul`. -/
def queryRed_to_modPCount_yields_ns_domain {p m qd sd V : Nat} (hp : 2 ≤ p)
    {axioms : List (AlgCircuit (ZMod p) V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : NSQueryDomain (ZMod p) axioms P)
    (r : QueryReduces qd sd P (modPCountProblem p m hp)) :
    { π : NSProof (ZMod p) axioms // π.degree ≤ (p + 1) * qd + sd + dom.degMul } := by
  let D := (p + 1) * qd + sd + dom.degMul
  let allV := foldCombMap (B := D)
    (fun (_ : Fin (p * m + 1)) => True)
    (fun v {_} _ ι x => 1 - ((allIncBlocks p m).map fun B =>
      if decide (∃ k : Fin p, B k = v) then blockIndEval dom r B ι x else 0).sum)
    (fun v _ => modPVertexComb hp dom r v)
    (List.finRange (p * m + 1)) (fun _ _ => trivial)
  refine NSAlgComb.toNSProof allV.1 allV.2.1 (fun {S} _ ι x => ?_)
  have hall := allV.2.2 ι x
  rw [list_map_sub_sum] at hall
  have hones : ((List.finRange (p * m + 1)).map fun (_ : Fin (p * m + 1)) => (1 : S)).sum = 1 := by
    rw [list_map_const_sum, List.length_finRange, nsmul_one]
    have hc : ((p * m + 1 : Nat) : S) = ι ((p * m + 1 : Nat) : ZMod p) :=
      (map_natCast ι (p * m + 1)).symm
    rw [hc, zmod_p_mul_m_add_one, map_one]
  have hzeros : ((List.finRange (p * m + 1)).map fun v =>
      ((allIncBlocks p m).map fun B =>
        if decide (∃ k : Fin p, B k = v) then blockIndEval dom r B ι x else 0).sum).sum = 0 := by
    rw [list_sum_sum_swap]
    apply List.sum_eq_zero
    intro u hu
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hu
    have hinj := injective_of_mem_allIncBlocks hB
    have hcount : ((List.finRange (p * m + 1)).map fun v =>
        if decide (∃ k : Fin p, B k = v) then blockIndEval dom r B ι x else 0).sum =
        ((List.finRange p).map fun (_ : Fin p) => blockIndEval dom r B ι x).sum := by
      have hflt : (∑ v : Fin (p * m + 1),
          if decide (∃ k : Fin p, B k = v) then blockIndEval dom r B ι x else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin (p * m + 1) => ∃ k : Fin p, B k = v),
            blockIndEval dom r B ι x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [decide_eq_true_eq]
      rw [NSAlgComb.finRange_map_sum, NSAlgComb.finRange_map_sum, hflt]
      symm
      refine Finset.sum_bij (fun k _ => B k) ?_ ?_ ?_ ?_
      · intro k _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨k, rfl⟩
      · intro k₁ _ k₂ _ heq; exact hinj heq
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨k, hk⟩ := hv
        exact ⟨k, Finset.mem_univ k, hk⟩
      · intro _ _; rfl
    rw [hcount, list_map_const_sum, List.length_finRange]
    have hp_cast : (p : S) * blockIndEval dom r B ι x =
        ι ((p : Nat) : ZMod p) * blockIndEval dom r B ι x := by
      rw [map_natCast]
    rw [nsmul_eq_mul, hp_cast, ZMod.natCast_self, map_zero, zero_mul]
  rw [← hall, hones, hzeros, sub_zero]

/-! ### Specialization to `Pigeon` (`fphpAxioms`) and `CNF` Search (`cnfToPolySystem`) -/

private noncomputable def findAxiomIdx {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    {C : AlgCircuit R n} (hC : C ∈ axioms) : Fin axioms.length :=
  ⟨Classical.choose (List.mem_iff_getElem.mp hC),
    (Classical.choose_spec (List.mem_iff_getElem.mp hC)).1⟩

private theorem findAxiomIdx_spec {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    {C : AlgCircuit R n} (hC : C ∈ axioms) :
    (axioms[(findAxiomIdx hC).val]'(findAxiomIdx hC).isLt) = C :=
  (Classical.choose_spec (List.mem_iff_getElem.mp hC)).2

private theorem fphpPigeonCircuit_mem (R : Type) [CommRing R] (m n : Nat) (i : Fin m) :
    fphpPigeonCircuit R m n i ∈ fphpAxioms R m n :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

private theorem fphpColCircuit_mem (R : Type) [CommRing R] (m n : Nat)
    {i₁ i₂ : Fin m} (hlt : i₁.val < i₂.val) (j : Fin n) :
    fphpColCircuit R m n i₁ i₂ j ∈ fphpAxioms R m n := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  unfold fphpColBlock
  exact List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁,
    List.mem_flatMap.mpr ⟨i₂, List.mem_filter.mpr ⟨List.mem_finRange i₂, decide_eq_true hlt⟩,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩⟩

private theorem fphpFuncCircuit_mem (R : Type) [CommRing R] (m n : Nat) (i : Fin m)
    {j₁ j₂ : Fin n} (hlt : j₁.val < j₂.val) :
    fphpFuncCircuit R m n i j₁ j₂ ∈ fphpAxioms R m n := by
  refine List.mem_append_right _ ?_
  unfold fphpFuncBlock
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_flatMap.mpr ⟨j₁, List.mem_finRange j₁,
      List.mem_map.mpr ⟨j₂, List.mem_filter.mpr ⟨List.mem_finRange j₂, decide_eq_true hlt⟩, rfl⟩⟩⟩

private def listEraseOnePhp {R : Type} [CommRing R] {m n : Nat} (q : Fin m) (a : Fin n) :
    ∀ (l : List (Fin m × Fin n)), (q, a) ∈ l →
      Σ' rem : SparsePoly R (m * n),
        spMaxDeg rem + 1 ≤ l.length ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (m * n) → S),
          (l.map fun p => SparsePoly.evalHom ι (spVar R (phpVarIdx m n p.1 p.2)) x).prod =
            x (phpVarIdx m n q a) * SparsePoly.evalHom ι rem x
  | [], hml => False.elim (by cases hml)
  | (u, b) :: rs, hml =>
    if hub : (u, b) = (q, a) then
      let rPoly : SparsePoly R (m * n) :=
        rs.foldr (fun p acc => spMul (spVar R (phpVarIdx m n p.1 p.2)) acc) (spOne R)
      have hrDeg : ∀ (l' : List (Fin m × Fin n)),
          spMaxDeg (l'.foldr (fun p acc => spMul (spVar R (phpVarIdx m n p.1 p.2)) acc)
            (spOne R)) ≤ l'.length := by
        intro l'
        induction l' with
        | nil => simp
        | cons p ps ihp =>
          refine le_trans (spMaxDeg_mul_le _ _) ?_
          simp only [spMaxDeg_var, List.length_cons]
          omega
      have hrEval : ∀ (l' : List (Fin m × Fin n)) {S : Type} [CommRing S]
          (ι : R →+* S) (x : Fin (m * n) → S),
          SparsePoly.evalHom ι (l'.foldr
            (fun p acc => spMul (spVar R (phpVarIdx m n p.1 p.2)) acc) (spOne R)) x =
            (l'.map fun p => SparsePoly.evalHom ι (spVar R (phpVarIdx m n p.1 p.2)) x).prod := by
        intro l' S _ ι x
        induction l' with
        | nil => simp
        | cons p ps ihp => simp only [List.foldr_cons, spMul_evalHom, ihp, List.map_cons,
            List.prod_cons]
      ⟨rPoly, Nat.add_le_add_right (hrDeg rs) 1, fun ι x => by
        cases hub
        dsimp only [rPoly]
        rw [List.map_cons, List.prod_cons, spVar_evalHom, hrEval rs ι x]⟩
    else
      have hrs : (q, a) ∈ rs := by
        rcases List.mem_cons.mp hml with h | h
        · exact False.elim (hub h.symm)
        · exact h
      let sub := listEraseOnePhp q a rs hrs
      ⟨spMul (spVar R (phpVarIdx m n u b)) sub.1,
        by
          have hm := spMaxDeg_mul_le (spVar R (phpVarIdx m n u b)) sub.1
          simp only [spMaxDeg_var, List.length_cons] at hm ⊢
          have hs := sub.2.1
          omega,
        fun ι x => by
          rw [List.map_cons, List.prod_cons, spMul_evalHom, sub.2.2 ι x, spVar_evalHom]
          ring⟩

private def listEraseTwoPhp {R : Type} [CommRing R] {m n : Nat}
    (i₁ i₂ : Fin m) (j : Fin n) (hne : i₁ ≠ i₂) :
    ∀ (ρ : List (Fin m × Fin n)), (i₁, j) ∈ ρ → (i₂, j) ∈ ρ →
      Σ' rem : SparsePoly R (m * n),
        spMaxDeg rem + 2 ≤ ρ.length ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (m * n) → S),
          (ρ.map fun p => SparsePoly.evalHom ι (spVar R (phpVarIdx m n p.1 p.2)) x).prod =
            x (phpVarIdx m n i₁ j) * x (phpVarIdx m n i₂ j) * SparsePoly.evalHom ι rem x
  | [], hm1, _ => False.elim (by cases hm1)
  | (i₀, j₀) :: rest, hm1, hm2 =>
    if h1 : (i₀, j₀) = (i₁, j) then
      have hm2_rest : (i₂, j) ∈ rest := by
        rcases List.mem_cons.mp hm2 with h2 | hr
        · exfalso; exact hne (congrArg Prod.fst (h1.symm.trans h2.symm))
        · exact hr
      let e1 := listEraseOnePhp (R := R) i₂ j rest hm2_rest
      ⟨e1.1, by simp only [List.length_cons]; have := e1.2.1; omega, fun ι x => by
        cases h1
        rw [List.map_cons, List.prod_cons, e1.2.2 ι x, spVar_evalHom]
        ring⟩
    else if h2 : (i₀, j₀) = (i₂, j) then
      have hm1_rest : (i₁, j) ∈ rest := by
        rcases List.mem_cons.mp hm1 with h1' | hr
        · exfalso; exact hne (congrArg Prod.fst (h1'.trans h2))
        · exact hr
      let e1 := listEraseOnePhp (R := R) i₁ j rest hm1_rest
      ⟨e1.1, by simp only [List.length_cons]; have := e1.2.1; omega, fun ι x => by
        cases h2
        rw [List.map_cons, List.prod_cons, e1.2.2 ι x, spVar_evalHom]
        ring⟩
    else
      have hm1_rest : (i₁, j) ∈ rest := by
        rcases List.mem_cons.mp hm1 with h | h
        · exact False.elim (h1 h.symm)
        · exact h
      have hm2_rest : (i₂, j) ∈ rest := by
        rcases List.mem_cons.mp hm2 with h | h
        · exact False.elim (h2 h.symm)
        · exact h
      let sub := listEraseTwoPhp i₁ i₂ j hne rest hm1_rest hm2_rest
      ⟨spMul (spVar R (phpVarIdx m n i₀ j₀)) sub.1,
        by
          have hm := spMaxDeg_mul_le (spVar R (phpVarIdx m n i₀ j₀)) sub.1
          simp only [spMaxDeg_var, List.length_cons] at hm ⊢
          have hs := sub.2.1
          omega,
        fun ι x => by
          rw [List.map_cons, List.prod_cons, spMul_evalHom, sub.2.2 ι x, spVar_evalHom]
          ring⟩

private def listFphpProdPoly {R : Type} [CommRing R] {m n : Nat}
    (ρ : List (Fin m × Fin n)) : SparsePoly R (m * n) :=
  ρ.foldr (fun p acc => spMul (spVar R (phpVarIdx m n p.1 p.2)) acc) (spOne R)

private theorem spMaxDeg_listFphpProdPoly {R : Type} [CommRing R] {m n : Nat}
    (ρ : List (Fin m × Fin n)) : spMaxDeg (listFphpProdPoly (R := R) ρ) ≤ ρ.length := by
  induction ρ with
  | nil => simp [listFphpProdPoly]
  | cons p rest ih =>
    let tail := listFphpProdPoly (R := R) rest
    have hmul := spMaxDeg_mul_le (spVar R (phpVarIdx m n p.1 p.2)) tail
    have hv := spMaxDeg_var R (phpVarIdx m n p.1 p.2)
    have hrest : spMaxDeg tail ≤ rest.length := ih
    change spMaxDeg (spMul (spVar R (phpVarIdx m n p.1 p.2)) tail) ≤ rest.length + 1
    omega

private theorem evalHom_listFphpProdPoly {R S : Type} [CommRing R] [CommRing S] {m n : Nat}
    (ι : R →+* S) (ρ : List (Fin m × Fin n)) (x : Fin (m * n) → S) :
    SparsePoly.evalHom ι (listFphpProdPoly (R := R) ρ) x =
      (ρ.map fun p => SparsePoly.evalHom ι (spVar R (phpVarIdx m n p.1 p.2)) x).prod := by
  induction ρ with
  | nil => simp [listFphpProdPoly]
  | cons p rest ih =>
    dsimp only [listFphpProdPoly]
    rw [List.foldr_cons, spMul_evalHom, List.map_cons, List.prod_cons]
    exact congrArg (SparsePoly.evalHom ι (spVar R (phpVarIdx m n p.1 p.2)) x * ·) ih

private theorem fphpPartEq_aux (R : Type) [CommRing R] (n : Nat)
    {S : Type} [CommRing S] (ι : R →+* S) (x : Fin ((n + 1) * n) → S)
    (i : Fin (n + 1)) :
    1 - ((List.finRange n).map fun a => SparsePoly.evalHom ι (spVar R (phpVarIdx (n + 1) n i a)) x).sum =
      (NSAlgComb.singleAx (fphpAxioms R (n + 1) n)
        (findAxiomIdx (fphpPigeonCircuit_mem R (n + 1) n i)) (spOne R)).evalHom ι x := by
  rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, evalHom_fphpPigeonCircuit, spOne_evalHom,
    one_mul]
  simp only [spVar_evalHom]

private theorem fphpConflictEq_aux (R : Type) [CommRing R] (n : Nat)
    {S : Type} [CommRing S] (ι : R →+* S) (x : Fin ((n + 1) * n) → S)
    (i : Fin (n + 1)) (j₁ j₂ : Fin n) (hne : j₁ ≠ j₂) :
    SparsePoly.evalHom ι (spVar R (phpVarIdx (n + 1) n i j₁)) x *
        SparsePoly.evalHom ι (spVar R (phpVarIdx (n + 1) n i j₂)) x =
      (if hlt : j₁.val < j₂.val then
        NSAlgComb.singleAx (fphpAxioms R (n + 1) n)
          (findAxiomIdx (fphpFuncCircuit_mem R (n + 1) n i hlt)) (spOne R)
      else
        have hgt : j₂.val < j₁.val := by
          have hnv : j₁.val ≠ j₂.val := fun he => hne (Fin.ext he)
          omega
        NSAlgComb.singleAx (fphpAxioms R (n + 1) n)
          (findAxiomIdx (fphpFuncCircuit_mem R (n + 1) n i hgt)) (spOne R)).evalHom ι x := by
  split_ifs with hlt
  · rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, evalHom_fphpFuncCircuit, spOne_evalHom,
      one_mul]
    simp only [spVar_evalHom]
  · rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, evalHom_fphpFuncCircuit, spOne_evalHom,
      one_mul]
    simp only [spVar_evalHom, mul_comm]

private theorem fphpIdemEq_aux (R : Type) [CommRing R] (n : Nat)
    {S : Type} [CommRing S] (ι : R →+* S) (x : Fin ((n + 1) * n) → S)
    (i : Fin (n + 1)) (j : Fin n) :
    SparsePoly.evalHom ι (spVar R (phpVarIdx (n + 1) n i j)) x *
        SparsePoly.evalHom ι (spVar R (phpVarIdx (n + 1) n i j)) x -
      SparsePoly.evalHom ι (spVar R (phpVarIdx (n + 1) n i j)) x =
      (NSAlgComb.singleBool (fphpAxioms R (n + 1) n) (phpVarIdx (n + 1) n i j) (spOne R)).evalHom ι x := by
  rw [NSAlgComb.evalHom_singleBool, spOne_evalHom, one_mul, spVar_evalHom, pow_two]

private theorem fphpExtendTotal_aux {n : Nat} (hn : 1 ≤ n)
    (ρ : List (Fin (n + 1) × Fin n)) (hnd : NodupKeys ρ) :
    ∃ f : Fin (n + 1) → Fin n, ∀ p ∈ ρ, f p.1 = p.2 := by
  refine ⟨fun i => (ρ.lookup i).getD ⟨0, hn⟩, fun ⟨i, j⟩ hmem => ?_⟩
  dsimp only
  rw [lookup_eq_some_of_mem hnd hmem]
  rfl

private noncomputable def fphpPathKills_aux (R : Type) [CommRing R] {n : Nat} (hn : 1 ≤ n)
    (ρ : List (Fin (n + 1) × Fin n)) (s : (pigeonProblem n).Sol)
    (hnd : NodupKeys ρ)
    (hver : ∀ f : Fin (n + 1) → Fin n, (∀ p ∈ ρ, f p.1 = p.2) →
      (pigeonProblem n).Verify f s) :
    Σ' comb : NSAlgComb R (fphpAxioms R (n + 1) n),
      comb.degBound (ρ.length + 2) ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin ((n + 1) * n) → S),
        (ρ.map fun p => SparsePoly.evalHom ι (spVar R (phpVarIdx (n + 1) n p.1 p.2)) x).prod =
          comb.evalHom ι x := by
  rcases s with ⟨i₁, i₂⟩
  have hne : i₁ ≠ i₂ :=
    (hver (fun i => (ρ.lookup i).getD ⟨0, hn⟩) fun ⟨i, j⟩ hm => by
      dsimp only
      rw [lookup_eq_some_of_mem hnd hm]
      rfl).1
  let a : Fin (n + 1) := if i₁.val < i₂.val then i₁ else i₂
  let b : Fin (n + 1) := if i₁.val < i₂.val then i₂ else i₁
  have hab : a.val < b.val := by
    dsimp only [a, b]
    split_ifs with hlt
    · exact hlt
    · have hnv : i₁.val ≠ i₂.val := fun he => hne (Fin.ext he)
      omega
  have hne_ab : a ≠ b := fun he => Nat.ne_of_lt hab (congrArg Fin.val he)
  cases hfind : (List.finRange n).find? fun j => decide ((a, j) ∈ ρ ∧ (b, j) ∈ ρ) with
  | some j =>
    have hj_mem : (a, j) ∈ ρ ∧ (b, j) ∈ ρ :=
      decide_eq_true_eq.mp (List.find?_some (p := fun k => decide ((a, k) ∈ ρ ∧ (b, k) ∈ ρ)) hfind)
    let e2 := listEraseTwoPhp (R := R) a b j hne_ab ρ hj_mem.1 hj_mem.2
    let idxCol := findAxiomIdx (fphpColCircuit_mem R (n + 1) n hab j)
    refine ⟨NSAlgComb.singleAx (fphpAxioms R (n + 1) n) idxCol e2.1, ?_, fun ι x => ?_⟩
    · have hd := NSAlgComb.degBound_singleAx (fphpAxioms R (n + 1) n) idxCol e2.1
      rw [findAxiomIdx_spec] at hd
      have hc := totalDegree_fphpColCircuit_le (R := R) (n + 1) n a b j
      have he := e2.2.1
      exact NSAlgComb.degBound_mono (by omega) hd
    · rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, evalHom_fphpColCircuit]
      exact e2.2.2 ι x |>.trans (by ring)
  | none =>
    have hn1 : n = 1 := by
      by_contra hne1
      have hn2 : 2 ≤ n := by omega
      let j0 : Fin n := ⟨0, hn⟩
      let j1 : Fin n := ⟨1, hn2⟩
      have hj01 : j0 ≠ j1 := fun he => by
        have hval := congrArg Fin.val he
        dsimp only [j0, j1] at hval
        omega
      cases hlu_a : ρ.lookup a with
      | none =>
        have hna : a ∉ ρ.map Prod.fst := not_mem_fst_of_lookup_none hlu_a
        let fb := (ρ.lookup b).getD j0
        let alt := if fb = j0 then j1 else j0
        have halt : alt ≠ fb := by
          dsimp only [alt]
          split_ifs with h0
          · rw [h0]; exact hj01.symm
          · exact Ne.symm h0
        let f' : Fin (n + 1) → Fin n := fun i =>
          if i = a then alt else (ρ.lookup i).getD j0
        have hagree : ∀ p ∈ ρ, f' p.1 = p.2 := by
          intro ⟨i, j⟩ hm
          have hia : i ≠ a := fun he => hna (he ▸ List.mem_map.mpr ⟨(i, j), hm, rfl⟩)
          dsimp only [f']
          simp only [hia, ↓reduceIte]
          rw [lookup_eq_some_of_mem hnd hm]
          rfl
        have hcoll := (hver f' hagree).2
        dsimp only at hcoll
        have hcoll_ab : f' a = f' b := by
          dsimp only [a, b]
          split_ifs
          · exact hcoll
          · exact hcoll.symm
        have hfa : f' a = alt := by simp [f']
        have hfb : f' b = fb := by simp [f', hne_ab.symm, fb]
        rw [hfa, hfb] at hcoll_ab
        exact halt hcoll_ab
      | some ja =>
        cases hlu_b : ρ.lookup b with
        | none =>
          have hnb : b ∉ ρ.map Prod.fst := not_mem_fst_of_lookup_none hlu_b
          let alt := if ja = j0 then j1 else j0
          have halt : ja ≠ alt := by
            dsimp only [alt]
            split_ifs with h0
            · rw [h0]; exact hj01
            · exact h0
          let f' : Fin (n + 1) → Fin n := fun i =>
            if i = b then alt else (ρ.lookup i).getD j0
          have hagree : ∀ p ∈ ρ, f' p.1 = p.2 := by
            intro ⟨i, j⟩ hm
            have hib : i ≠ b := fun he => hnb (he ▸ List.mem_map.mpr ⟨(i, j), hm, rfl⟩)
            dsimp only [f']
            simp only [hib, ↓reduceIte]
            rw [lookup_eq_some_of_mem hnd hm]
            rfl
          have hcoll := (hver f' hagree).2
          dsimp only at hcoll
          have hcoll_ab : f' a = f' b := by
            dsimp only [a, b]
            split_ifs
            · exact hcoll
            · exact hcoll.symm
          have hfa : f' a = ja := by simp [f', hne_ab, hlu_a]
          have hfb : f' b = alt := by simp [f']
          rw [hfa, hfb] at hcoll_ab
          exact halt hcoll_ab
        | some jb =>
          let f₀ : Fin (n + 1) → Fin n := fun i => (ρ.lookup i).getD j0
          have hcoll := (hver f₀ fun ⟨i, j⟩ hm => by
            dsimp only [f₀]
            rw [lookup_eq_some_of_mem hnd hm]
            rfl).2
          dsimp only at hcoll
          have hcoll_ab : f₀ a = f₀ b := by
            dsimp only [a, b]
            split_ifs
            · exact hcoll
            · exact hcoll.symm
          have hfa : f₀ a = ja := by simp [f₀, hlu_a]
          have hfb : f₀ b = jb := by simp [f₀, hlu_b]
          rw [hfa, hfb] at hcoll_ab
          subst hcoll_ab
          have hmem_a := mem_of_lookup_some hlu_a
          have hmem_b := mem_of_lookup_some hlu_b
          have hnone := List.find?_eq_none.mp hfind ja (List.mem_finRange ja)
          simp [hmem_a, hmem_b] at hnone
    subst hn1
    let j0 : Fin 1 := ⟨0, by omega⟩
    let ρPoly := listFphpProdPoly (R := R) ρ
    let c1 := NSAlgComb.singleAx (fphpAxioms R (1 + 1) 1)
      (findAxiomIdx (fphpPigeonCircuit_mem R (1 + 1) 1 a)) ρPoly
    let c2 := NSAlgComb.singleAx (fphpAxioms R (1 + 1) 1)
      (findAxiomIdx (fphpPigeonCircuit_mem R (1 + 1) 1 b))
      (spMul ρPoly (spVar R (phpVarIdx (1 + 1) 1 a j0)))
    let c3 := NSAlgComb.singleAx (fphpAxioms R (1 + 1) 1)
      (findAxiomIdx (fphpColCircuit_mem R (1 + 1) 1 hab j0)) ρPoly
    let comb := NSAlgComb.add c1 (NSAlgComb.add c2 c3)
    have hdeg1 : c1.degBound (ρ.length + 2) := by
      have hd := NSAlgComb.degBound_singleAx (fphpAxioms R (1 + 1) 1)
        (findAxiomIdx (fphpPigeonCircuit_mem R (1 + 1) 1 a)) ρPoly
      rw [findAxiomIdx_spec] at hd
      have hp := totalDegree_fphpPigeonCircuit_le (R := R) (1 + 1) 1 a
      have hr : spMaxDeg ρPoly ≤ ρ.length := spMaxDeg_listFphpProdPoly (R := R) ρ
      exact NSAlgComb.degBound_mono (by omega) hd
    have hdeg2 : c2.degBound (ρ.length + 2) := by
      have hd := NSAlgComb.degBound_singleAx (fphpAxioms R (1 + 1) 1)
        (findAxiomIdx (fphpPigeonCircuit_mem R (1 + 1) 1 b))
        (spMul ρPoly (spVar R (phpVarIdx (1 + 1) 1 a j0)))
      rw [findAxiomIdx_spec] at hd
      have hp := totalDegree_fphpPigeonCircuit_le (R := R) (1 + 1) 1 b
      have hr : spMaxDeg ρPoly ≤ ρ.length := spMaxDeg_listFphpProdPoly (R := R) ρ
      have hm := spMaxDeg_mul_le ρPoly (spVar R (phpVarIdx (1 + 1) 1 a j0))
      simp only [spMaxDeg_var] at hm
      exact NSAlgComb.degBound_mono (by omega) hd
    have hdeg3 : c3.degBound (ρ.length + 2) := by
      have hd := NSAlgComb.degBound_singleAx (fphpAxioms R (1 + 1) 1)
        (findAxiomIdx (fphpColCircuit_mem R (1 + 1) 1 hab j0)) ρPoly
      rw [findAxiomIdx_spec] at hd
      have hc := totalDegree_fphpColCircuit_le (R := R) (1 + 1) 1 a b j0
      have hr : spMaxDeg ρPoly ≤ ρ.length := spMaxDeg_listFphpProdPoly (R := R) ρ
      exact NSAlgComb.degBound_mono (by omega) hd
    refine ⟨comb, NSAlgComb.degBound_add hdeg1 (NSAlgComb.degBound_add hdeg2 hdeg3),
      fun ι x => ?_⟩
    have hfr1 : List.finRange 1 = [⟨0, Nat.zero_lt_one⟩] := by decide
    have hj0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = j0 := Subsingleton.elim _ _
    dsimp only [comb, c1, c2, c3]
    rw [NSAlgComb.evalHom_add, NSAlgComb.evalHom_add, NSAlgComb.evalHom_singleAx,
      NSAlgComb.evalHom_singleAx, NSAlgComb.evalHom_singleAx,
      findAxiomIdx_spec, findAxiomIdx_spec, findAxiomIdx_spec,
      evalHom_fphpPigeonCircuit, evalHom_fphpPigeonCircuit, evalHom_fphpColCircuit,
      hfr1, hj0]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      spMul_evalHom, spVar_evalHom]
    dsimp only [ρPoly]
    rw [evalHom_listFphpProdPoly]
    simp only [spVar_evalHom]
    ring

/-- Canonical `NSQueryDomain` for `pigeonProblem n` (`n ≥ 1`) over `fphpAxioms R (n + 1) n`. -/
noncomputable def fphpNSQueryDomain (R : Type) [CommRing R] {n : Nat} (hn : 1 ≤ n) :
    NSQueryDomain R (fphpAxioms R (n + 1) n) (pigeonProblem n) where
  ansList := List.finRange n
  ansComplete j := List.mem_finRange j
  degMul := 2
  degMul_ge := le_refl 2
  litPoly i j := spVar R (phpVarIdx (n + 1) n i j)
  litDeg _ _ := by simp
  partComb i :=
    let idx := findAxiomIdx (fphpPigeonCircuit_mem R (n + 1) n i)
    NSAlgComb.singleAx (fphpAxioms R (n + 1) n) idx (spOne R)
  partDeg i := by
    let idx := findAxiomIdx (fphpPigeonCircuit_mem R (n + 1) n i)
    have hdeg := NSAlgComb.degBound_singleAx (fphpAxioms R (n + 1) n) idx (spOne R)
    rw [findAxiomIdx_spec] at hdeg
    refine NSAlgComb.degBound_mono ?_ hdeg
    simpa using le_trans (totalDegree_fphpPigeonCircuit_le (R := R) (n + 1) n i) (by omega)
  part_eq ι x i := fphpPartEq_aux R n ι x i
  conflictComb i j₁ j₂ hne :=
    if hlt : j₁.val < j₂.val then
      NSAlgComb.singleAx (fphpAxioms R (n + 1) n)
        (findAxiomIdx (fphpFuncCircuit_mem R (n + 1) n i hlt)) (spOne R)
    else
      have hgt : j₂.val < j₁.val := by
        have hnv : j₁.val ≠ j₂.val := fun he => hne (Fin.ext he)
        omega
      NSAlgComb.singleAx (fphpAxioms R (n + 1) n)
        (findAxiomIdx (fphpFuncCircuit_mem R (n + 1) n i hgt)) (spOne R)
  conflictDeg i j₁ j₂ hne := by
    dsimp only
    split_ifs with hlt
    · have hd := NSAlgComb.degBound_singleAx (fphpAxioms R (n + 1) n)
        (findAxiomIdx (fphpFuncCircuit_mem R (n + 1) n i hlt)) (spOne R)
      rw [findAxiomIdx_spec] at hd
      exact NSAlgComb.degBound_mono (by
        simpa using totalDegree_fphpFuncCircuit_le (R := R) (n + 1) n i j₁ j₂) hd
    · have hgt : j₂.val < j₁.val := by
        have hnv : j₁.val ≠ j₂.val := fun he => hne (Fin.ext he)
        omega
      have hd := NSAlgComb.degBound_singleAx (fphpAxioms R (n + 1) n)
        (findAxiomIdx (fphpFuncCircuit_mem R (n + 1) n i hgt)) (spOne R)
      rw [findAxiomIdx_spec] at hd
      exact NSAlgComb.degBound_mono (by
        simpa using totalDegree_fphpFuncCircuit_le (R := R) (n + 1) n i j₂ j₁) hd
  conflict_eq ι x i j₁ j₂ hne := fphpConflictEq_aux R n ι x i j₁ j₂ hne
  idemComb i j :=
    NSAlgComb.singleBool (fphpAxioms R (n + 1) n) (phpVarIdx (n + 1) n i j) (spOne R)
  idemDeg i j := by
    simpa using NSAlgComb.degBound_singleBool (fphpAxioms R (n + 1) n)
      (phpVarIdx (n + 1) n i j) (spOne R)
  idem_eq ι x i j := fphpIdemEq_aux R n ι x i j
  extendTotal ρ hnd := fphpExtendTotal_aux hn ρ hnd
  pathKills ρ s hnd hver := fphpPathKills_aux R hn ρ s hnd hver

/-- **BCEIP Nullstellensatz Compiler for `Pigeon` (`PPP` → `PPA_p` → `NS_{ZMod p}`):**
Any `QueryReduces qd sd (pigeonProblem n) (modPCountProblem p m hp)` (`n ≥ 1`, `2 ≤ p`) produces
an explicit Nullstellensatz refutation `π : NSProof (ZMod p) (fphpAxioms (ZMod p) (n + 1) n)` of
degree at most `(p + 1) * qd + sd + 2`. -/
theorem pigeon_queryRed_to_modPCount_yields_ns_deg {p m n qd sd : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (r : QueryReduces qd sd (pigeonProblem n) (modPCountProblem p m hp)) :
    ∃ π : NSProof (ZMod p) (fphpAxioms (ZMod p) (n + 1) n),
      π.degree ≤ (p + 1) * qd + sd + 2 := by
  let _ : DecidableEq (pigeonProblem n).Q := inferInstanceAs (DecidableEq (Fin (n + 1)))
  let _ : DecidableEq (pigeonProblem n).Ans := inferInstanceAs (DecidableEq (Fin n))
  obtain ⟨π, hdeg⟩ := queryRed_to_modPCount_yields_ns_domain hp (fphpNSQueryDomain (ZMod p) hn) r
  exact ⟨π, hdeg⟩

/-- Helper maximum clause width of a CNF formula. -/
def cnfMaxWidth {n : Nat} (cnf : CNF n) : Nat :=
  cnf.foldl (fun m c => max m c.length) 0

/-- Every clause `c ∈ cnf` satisfies `c.length ≤ cnfMaxWidth cnf`. -/
theorem mem_length_le_cnfMaxWidth {n : Nat} {cnf : CNF n} {c : Clause n} (hc : c ∈ cnf) :
    c.length ≤ cnfMaxWidth cnf := by
  suffices h : ∀ (cs : CNF n) (init : Nat),
      init ≤ cs.foldl (fun m c => max m c.length) init ∧
      ∀ c ∈ cs, c.length ≤ cs.foldl (fun m c => max m c.length) init from
    (h cnf 0).2 c hc
  intro cs
  induction cs with
  | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons a rest ih =>
    intro init
    obtain ⟨h1, h2⟩ := ih (max init a.length)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 x hrest

private def boolLitSp (R : Type) [CommRing R] {n : Nat} (v : Fin n) (b : Bool) : SparsePoly R n :=
  if b then spVar R v else spAdd (spOne R) (spNeg (spVar R v))

private theorem spMaxDeg_boolLitSp_le (R : Type) [CommRing R] {n : Nat} (v : Fin n) (b : Bool) :
    spMaxDeg (boolLitSp R v b) ≤ 1 := by
  cases b
  · simp only [boolLitSp, Bool.false_eq_true, ↓reduceIte]
    refine le_trans (spMaxDeg_add_le _ _) (Nat.max_le.mpr ⟨by rw [spMaxDeg_one]; omega, ?_⟩)
    exact le_trans (spMaxDeg_neg_le _) (by rw [spMaxDeg_var])
  · simp [boolLitSp]

private def listBoolProdPoly {R : Type} [CommRing R] {n : Nat}
    (ρ : List (Fin n × Bool)) : SparsePoly R n :=
  ρ.foldr (fun p acc => spMul (boolLitSp R p.1 p.2) acc) (spOne R)

private theorem spMaxDeg_listBoolProdPoly {R : Type} [CommRing R] {n : Nat}
    (ρ : List (Fin n × Bool)) : spMaxDeg (listBoolProdPoly (R := R) ρ) ≤ ρ.length := by
  induction ρ with
  | nil => simp [listBoolProdPoly]
  | cons p rest ih =>
    let tail := listBoolProdPoly (R := R) rest
    have hmul : spMaxDeg (spMul (boolLitSp R p.1 p.2) tail) ≤
        spMaxDeg (boolLitSp R p.1 p.2) + spMaxDeg tail :=
      spMaxDeg_mul_le (boolLitSp R p.1 p.2) tail
    have hl := spMaxDeg_boolLitSp_le R p.1 p.2
    have hrest : spMaxDeg tail ≤ rest.length := ih
    change spMaxDeg (spMul (boolLitSp R p.1 p.2) tail) ≤ rest.length + 1
    omega

private theorem evalHom_listBoolProdPoly {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (ρ : List (Fin n × Bool)) (x : Fin n → S) :
    SparsePoly.evalHom ι (listBoolProdPoly (R := R) ρ) x =
      (ρ.map fun p => SparsePoly.evalHom ι (boolLitSp R p.1 p.2) x).prod := by
  induction ρ with
  | nil => simp [listBoolProdPoly]
  | cons p rest ih =>
    dsimp only [listBoolProdPoly]
    rw [List.foldr_cons, spMul_evalHom, List.map_cons, List.prod_cons]
    exact congrArg (SparsePoly.evalHom ι (boolLitSp R p.1 p.2) x * ·) ih

private def listEraseOneBool {R : Type} [CommRing R] {n : Nat} (v : Fin n) (b : Bool) :
    ∀ (l : List (Fin n × Bool)), (v, b) ∈ l →
      Σ' rem : SparsePoly R n,
        spMaxDeg rem + 1 ≤ l.length ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
          SparsePoly.evalHom ι (listBoolProdPoly (R := R) l) x =
            SparsePoly.evalHom ι (boolLitSp R v b) x * SparsePoly.evalHom ι rem x
  | [], hml => False.elim (by cases hml)
  | (u, a) :: rs, hml =>
    if hub : (u, a) = (v, b) then
      ⟨listBoolProdPoly rs, Nat.add_le_add_right (spMaxDeg_listBoolProdPoly rs) 1, fun ι x => by
        cases hub
        simp [listBoolProdPoly]⟩
    else
      have hrs : (v, b) ∈ rs := by
        rcases List.mem_cons.mp hml with h | h
        · exact False.elim (hub h.symm)
        · exact h
      let sub := listEraseOneBool v b rs hrs
      ⟨spMul (boolLitSp R u a) sub.1,
        by
          have hm := spMaxDeg_mul_le (boolLitSp R u a) sub.1
          have hl := spMaxDeg_boolLitSp_le R u a
          have hs := sub.2.1
          simp only [List.length_cons]
          omega,
        fun ι x => by
          rw [evalHom_listBoolProdPoly]
          simp only [List.map_cons, List.prod_cons, ← evalHom_listBoolProdPoly, sub.2.2 ι x,
            spMul_evalHom]
          ring⟩

private def clauseAbsorbBoolComb {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (ρ : List (Fin n × Bool)) :
    ∀ (cs : List (Lit n)), (∀ l ∈ cs, (l.var, !l.sign) ∈ ρ) →
      Σ' comb : NSAlgComb R axioms,
        comb.degBound (ρ.length + cs.length + 2) ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
          SparsePoly.evalHom ι (listBoolProdPoly (R := R) ρ) x -
            SparsePoly.evalHom ι (listBoolProdPoly (R := R) ρ) x *
              (cs.map fun l => if l.sign then 1 - x l.var else x l.var).prod =
            comb.evalHom ι x
  | [], _ => ⟨NSAlgComb.zero R axioms, NSAlgComb.degBound_zero axioms _, fun ι x => by simp⟩
  | l :: rest, hl =>
    let e := listEraseOneBool (R := R) l.var (!l.sign) ρ (hl l List.mem_cons_self)
    let stepComb := NSAlgComb.singleBool axioms l.var (spNeg e.1)
    have hstepDeg : stepComb.degBound (ρ.length + (l :: rest).length + 2) := by
      have hd := NSAlgComb.degBound_singleBool axioms l.var (spNeg e.1)
      have hn := spMaxDeg_neg_le e.1
      have he := e.2.1
      exact NSAlgComb.degBound_mono (by simp only [List.length_cons]; omega) hd
    let recRes := clauseAbsorbBoolComb axioms ρ rest (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    let mulRec := NSAlgComb.mulPoly (boolLitSp R l.var (!l.sign)) recRes.1
    have hmulDeg : mulRec.degBound (ρ.length + (l :: rest).length + 2) := by
      have hm := NSAlgComb.degBound_mulPoly (spMaxDeg_boolLitSp_le R l.var (!l.sign)) recRes.2.1
      exact NSAlgComb.degBound_mono (by simp only [List.length_cons]; omega) hm
    ⟨NSAlgComb.add stepComb mulRec, NSAlgComb.degBound_add hstepDeg hmulDeg, fun ι x => by
      have hlit : SparsePoly.evalHom ι (boolLitSp R l.var (!l.sign)) x =
          if l.sign then 1 - x l.var else x l.var := by
        cases l.sign <;>
          simp [boolLitSp, sub_eq_add_neg]
      have hstep : stepComb.evalHom ι x =
          SparsePoly.evalHom ι (listBoolProdPoly (R := R) ρ) x -
            SparsePoly.evalHom ι (listBoolProdPoly (R := R) ρ) x *
              (if l.sign then 1 - x l.var else x l.var) := by
        dsimp only [stepComb]
        rw [NSAlgComb.evalHom_singleBool, spNeg_evalHom, e.2.2 ι x, hlit]
        by_cases hsign : l.sign
        · simp only [hsign, ↓reduceIte]
          ring
        · have hf : l.sign = false := Bool.eq_false_iff.mpr hsign
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          ring
      have hrec := recRes.2.2 ι x
      have hmul : mulRec.evalHom ι x =
          (if l.sign then 1 - x l.var else x l.var) *
            (SparsePoly.evalHom ι (listBoolProdPoly (R := R) ρ) x -
              SparsePoly.evalHom ι (listBoolProdPoly (R := R) ρ) x *
                (rest.map fun l => if l.sign then 1 - x l.var else x l.var).prod) := by
        dsimp only [mulRec]
        rw [NSAlgComb.evalHom_mulPoly, hlit, hrec]
      rw [NSAlgComb.evalHom_add, hstep, hmul]
      simp only [List.map_cons, List.prod_cons]
      ring⟩

private theorem cnfClauseToPolySystem_mem {R : Type} [CommRing R] {n : Nat}
    {cnf : CNF n} {c : Clause n} (hc : c ∈ cnf) :
    clauseToCircuit R c ∈ cnfToPolySystem R cnf :=
  List.mem_map.mpr ⟨c, hc, rfl⟩

private theorem cnfAnsComplete_aux (b : Bool) : b ∈ [false, true] := by
  cases b <;> simp

private theorem cnfPartEq_aux (R : Type) [CommRing R] {n : Nat} (cnf : CNF n)
    {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S) (v : Fin n) :
    1 - ([false, true].map fun b => SparsePoly.evalHom ι (boolLitSp R v b) x).sum =
      (NSAlgComb.zero R (cnfToPolySystem R cnf)).evalHom ι x := by
  rw [NSAlgComb.evalHom_zero]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    boolLitSp, Bool.false_eq_true, ↓reduceIte, spAdd_evalHom, spOne_evalHom, spNeg_evalHom,
    spVar_evalHom]
  ring

private theorem cnfConflictEq_aux (R : Type) [CommRing R] {n : Nat} (cnf : CNF n)
    {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S) (v : Fin n) (b₁ b₂ : Bool)
    (hne : b₁ ≠ b₂) :
    SparsePoly.evalHom ι (boolLitSp R v b₁) x * SparsePoly.evalHom ι (boolLitSp R v b₂) x =
      (NSAlgComb.neg (NSAlgComb.singleBool (cnfToPolySystem R cnf) v (spOne R))).evalHom ι x := by
  cases b₁ <;> cases b₂
  · exact False.elim (hne rfl)
  · simp only [boolLitSp, Bool.false_eq_true, ↓reduceIte, NSAlgComb.evalHom_neg,
      NSAlgComb.evalHom_singleBool, spAdd_evalHom, spOne_evalHom, spNeg_evalHom, spVar_evalHom]
    ring
  · simp only [boolLitSp, Bool.false_eq_true, ↓reduceIte, NSAlgComb.evalHom_neg,
      NSAlgComb.evalHom_singleBool, spAdd_evalHom, spOne_evalHom, spNeg_evalHom, spVar_evalHom]
    ring
  · exact False.elim (hne rfl)

private theorem cnfIdemEq_aux (R : Type) [CommRing R] {n : Nat} (cnf : CNF n)
    {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S) (v : Fin n) (b : Bool) :
    SparsePoly.evalHom ι (boolLitSp R v b) x * SparsePoly.evalHom ι (boolLitSp R v b) x -
        SparsePoly.evalHom ι (boolLitSp R v b) x =
      (NSAlgComb.singleBool (cnfToPolySystem R cnf) v (spOne R)).evalHom ι x := by
  rw [NSAlgComb.evalHom_singleBool, spOne_evalHom, one_mul]
  cases b <;>
    simp only [boolLitSp, Bool.false_eq_true, ↓reduceIte,
      spAdd_evalHom, spOne_evalHom, spNeg_evalHom, spVar_evalHom] <;>
    ring

private theorem cnfExtendTotal_aux {n : Nat} (ρ : List (Fin n × Bool)) (hnd : NodupKeys ρ) :
    ∃ f : Fin n → Bool, ∀ p ∈ ρ, f p.1 = p.2 := by
  refine ⟨fun v => (ρ.lookup v).getD false, fun ⟨v, b⟩ hm => ?_⟩
  dsimp only
  rw [lookup_eq_some_of_mem hnd hm]
  rfl

private noncomputable def cnfPathKills_aux (R : Type) [CommRing R] {n : Nat}
    (cnf : CNF n) (hunsat : cnf.Unsatisfiable)
    (ρ : List (Fin n × Bool)) (s : (cnfSearchProblem cnf hunsat).Sol)
    (hnd : NodupKeys ρ)
    (hver : ∀ f : Fin n → Bool, (∀ p ∈ ρ, f p.1 = p.2) →
      (cnfSearchProblem cnf hunsat).Verify f s) :
    Σ' comb : NSAlgComb R (cnfToPolySystem R cnf),
      comb.degBound (ρ.length + (cnfMaxWidth cnf + 2)) ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
        (ρ.map fun p => SparsePoly.evalHom ι (boolLitSp R p.1 p.2) x).prod =
          comb.evalHom ι x := by
  let c : Clause n := cnf[s.val]'s.isLt
  have hc_mem : c ∈ cnf := List.getElem_mem s.isLt
  let idx := findAxiomIdx (cnfClauseToPolySystem_mem (R := R) hc_mem)
  have hlits : ∀ l ∈ c, (l.var, !l.sign) ∈ ρ := by
    intro l hl
    by_cases hmem : l.var ∈ ρ.map Prod.fst
    · obtain ⟨⟨v, b⟩, hmem_vb, hv_eq⟩ := List.mem_map.mp hmem
      dsimp only at hv_eq
      subst hv_eq
      have hfb : b = !l.sign := by
        by_contra hnb
        have hb_eq : b = l.sign := by
          revert hnb
          cases b <;> cases l.sign <;> decide
        let f' : Fin n → Bool := fun v => (ρ.lookup v).getD false
        have hf' : ∀ p ∈ ρ, f' p.1 = p.2 := fun ⟨u, a⟩ hu => by
          dsimp only [f']
          rw [lookup_eq_some_of_mem hnd hu]
          rfl
        have hfalse : c.eval f' = false := hver f' hf'
        have hf'v : f' l.var = l.sign := by
          rw [← hb_eq]
          exact hf' (l.var, b) hmem_vb
        have hce : c.eval f' = true :=
          (Clause.eval_eq_true_iff c f').mpr ⟨l, hl, by simp [Lit.eval, hf'v]⟩
        rw [hce] at hfalse
        cases hfalse
      rwa [← hfb]
    · exfalso
      let f' : Fin n → Bool := fun v =>
        if v = l.var then l.sign else (ρ.lookup v).getD false
      have hf' : ∀ p ∈ ρ, f' p.1 = p.2 := fun ⟨u, a⟩ hu => by
        have hne : u ≠ l.var := fun he => hmem (he ▸ List.mem_map.mpr ⟨(u, a), hu, rfl⟩)
        dsimp only [f']
        simp only [hne, ↓reduceIte]
        rw [lookup_eq_some_of_mem hnd hu]
        rfl
      have hfalse : c.eval f' = false := hver f' hf'
      have hce : c.eval f' = true :=
        (Clause.eval_eq_true_iff c f').mpr ⟨l, hl, by simp [Lit.eval, f']⟩
      rw [hce] at hfalse
      cases hfalse
  let abs := clauseAbsorbBoolComb (cnfToPolySystem R cnf) ρ c hlits
  let ρPoly := listBoolProdPoly (R := R) ρ
  let axTerm := NSAlgComb.singleAx (cnfToPolySystem R cnf) idx ρPoly
  have haxDeg : axTerm.degBound (ρ.length + (cnfMaxWidth cnf + 2)) := by
    have hd := NSAlgComb.degBound_singleAx (cnfToPolySystem R cnf) idx ρPoly
    rw [findAxiomIdx_spec] at hd
    have ht1 := AlgCircuit.totalDegree_toMvPoly_le (clauseToCircuit R c)
    have ht2 := (clauseToCircuit_bounds R c).2
    have hcw := mem_length_le_cnfMaxWidth hc_mem
    have hρ : spMaxDeg ρPoly ≤ ρ.length := spMaxDeg_listBoolProdPoly (R := R) ρ
    exact NSAlgComb.degBound_mono (by omega) hd
  have habsDeg : abs.1.degBound (ρ.length + (cnfMaxWidth cnf + 2)) :=
    NSAlgComb.degBound_mono (by have hcw := mem_length_le_cnfMaxWidth hc_mem; omega) abs.2.1
  refine ⟨NSAlgComb.add axTerm abs.1, NSAlgComb.degBound_add haxDeg habsDeg, fun ι x => ?_⟩
  have h1 : axTerm.evalHom ι x =
      SparsePoly.evalHom ι ρPoly x *
        (c.map fun l => if l.sign then 1 - x l.var else x l.var).prod := by
    dsimp only [axTerm]
    rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, evalHom_clauseToCircuit]
  have h2 := abs.2.2 ι x
  rw [NSAlgComb.evalHom_add, h1, ← h2]
  dsimp only [ρPoly]
  rw [← evalHom_listBoolProdPoly (R := R) ι ρ x]
  ring

/-- Canonical `NSQueryDomain` for `cnfSearchProblem cnf hunsat` over `cnfToPolySystem R cnf`. -/
noncomputable def cnfNSQueryDomain (R : Type) [CommRing R] {n : Nat}
    (cnf : CNF n) (hunsat : cnf.Unsatisfiable) :
    NSQueryDomain R (cnfToPolySystem R cnf) (cnfSearchProblem cnf hunsat) where
  ansList := [false, true]
  ansComplete b := cnfAnsComplete_aux b
  degMul := cnfMaxWidth cnf + 2
  degMul_ge := by omega
  litPoly v b := boolLitSp R v b
  litDeg v b := spMaxDeg_boolLitSp_le R v b
  partComb _ := NSAlgComb.zero R (cnfToPolySystem R cnf)
  partDeg _ := NSAlgComb.degBound_zero _ _
  part_eq ι x v := cnfPartEq_aux R cnf ι x v
  conflictComb v _ _ _ := NSAlgComb.neg (NSAlgComb.singleBool (cnfToPolySystem R cnf) v (spOne R))
  conflictDeg v _ _ _ :=
    NSAlgComb.degBound_mono (by
        have h1 : spMaxDeg (spOne R (n := n)) = 0 := spMaxDeg_one R
        omega)
      (NSAlgComb.degBound_neg (NSAlgComb.degBound_singleBool _ v (spOne R)))
  conflict_eq ι x v b₁ b₂ hne := cnfConflictEq_aux R cnf ι x v b₁ b₂ hne
  idemComb v _ := NSAlgComb.singleBool (cnfToPolySystem R cnf) v (spOne R)
  idemDeg v _ :=
    NSAlgComb.degBound_mono (by
        have h1 : spMaxDeg (spOne R (n := n)) = 0 := spMaxDeg_one R
        omega)
      (NSAlgComb.degBound_singleBool _ v (spOne R))
  idem_eq ι x v b := cnfIdemEq_aux R cnf ι x v b
  extendTotal ρ hnd := cnfExtendTotal_aux ρ hnd
  pathKills ρ s hnd hver := cnfPathKills_aux R cnf hunsat ρ s hnd hver

/-- **BCEIP Nullstellensatz Compiler for CNF Search (`cnfSearchProblem` → `NS_{ZMod p}`):**
Any `QueryReduces qd sd (cnfSearchProblem cnf hunsat) (modPCountProblem p m hp)` produces an
explicit `NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf)` refutation of degree at most
`(p + 1) * qd + sd + cnfMaxWidth cnf + 2`. -/
theorem cnf_queryRed_to_modPCount_yields_ns_deg {p m n qd sd : Nat} (hp : 2 ≤ p)
    {cnf : CNF n} (hunsat : cnf.Unsatisfiable)
    (r : QueryReduces qd sd (cnfSearchProblem cnf hunsat) (modPCountProblem p m hp)) :
    ∃ π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf),
      π.degree ≤ (p + 1) * qd + sd + cnfMaxWidth cnf + 2 := by
  let _ : DecidableEq (cnfSearchProblem cnf hunsat).Q := inferInstanceAs (DecidableEq (Fin n))
  let _ : DecidableEq (cnfSearchProblem cnf hunsat).Ans := inferInstanceAs (DecidableEq Bool)
  obtain ⟨π, hdeg⟩ := queryRed_to_modPCount_yields_ns_domain hp
    (cnfNSQueryDomain (ZMod p) cnf hunsat) r
  exact ⟨π, hdeg⟩

end PNP.QueryTFNPBridge
