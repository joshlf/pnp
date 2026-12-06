/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.QueryTFNPProofComplexitySACore

/-!
# Query-TFNP to Sherali–Adams Compiler (`PPADS` / `PPAD` → `SA`)

This module extends `PNP.QueryTFNPProofComplexitySACore` and `PNP.QueryTFNPProofComplexityBridge`
with the generic Beame–Cook–Edmonds–Impagliazzo–Pitassi (*JCSS* 1998) and Buss–Johnson (*APAL* 2012)
compilation from query reductions into `sinkOfLineProblem` (`PPADS`) / `endOfLineProblem` (`PPAD`)
into static Sherali–Adams (`SAPolyProof`) refutations of degree at most `4 * qd + sd + 2` (with
explicit polynomial-exponential junta-weight bounds under `NoJunta`).
-/

namespace PNP.QueryTFNPBridge

open PNP.QueryTFNP
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.PigeonholeTreeResolution
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.DAGResolutionWidthSize
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append
  intSum_map intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right
  intSum_const intSum_comm)

/-! ## Section 3: `PPADS` / `PPAD` → Static Sherali–Adams Degree `≤ 4 * qd + sd + 2` -/

/-- Query-domain interface for compiling Query-`TFNP` reductions (`QueryReduces`) into static
Sherali–Adams polynomial proofs (`SAPolyProof axioms`) over `{0, 1}^V`. -/
structure SAQueryDomain {V : Nat} (axioms : List (MLPoly V)) (P : QueryTFNPProblem) where
  -- Exhaustive finite list of all possible oracle answers `P.Ans`.
  ansList : List P.Ans
  -- Completeness of `ansList`.
  ansComplete : ∀ a : P.Ans, a ∈ ansList
  -- Encoding of a single query-answer observation `(q, a)` as a Boolean junta term.
  litJunta : P.Q → P.Ans → JuntaTerm V
  -- Every answer junta has syntactic degree at most `1`.
  litDeg : ∀ q a, (litJunta q a).deg ≤ 1
  -- Conical representation of `(∑_{a ∈ ansList} litJunta q a) - 1` (completeness `≥ 0`).
  partPos : P.Q → SAAlgComb axioms
  -- Degree bound `1` for `partPos q`.
  partPosDeg : ∀ q, (partPos q).degBound 1
  -- Soundness of `partPos q` on `{0, 1}^V`.
  partPos_eq : ∀ q (x : Assignment V),
    (partPos q).eval x = (ansList.map fun a => (litJunta q a).toMLPoly.eval x).sum - 1
  -- Conical representation of `1 - ∑_{a ∈ ansList} litJunta q a` (at-most-one `≥ 0`).
  partNeg : P.Q → SAAlgComb axioms
  -- Degree bound `1` for `partNeg q`.
  partNegDeg : ∀ q, (partNeg q).degBound 1
  -- Soundness of `partNeg q` on `{0, 1}^V`.
  partNeg_eq : ∀ q (x : Assignment V),
    (partNeg q).eval x = 1 - (ansList.map fun a => (litJunta q a).toMLPoly.eval x).sum
  -- Conical representation of `- (J.toMLPoly * litJunta q a₁ * litJunta q a₂)` when `a₁ ≠ a₂`.
  conflictNeg : JuntaTerm V → (q : P.Q) → (a₁ a₂ : P.Ans) → a₁ ≠ a₂ → SAAlgComb axioms
  -- Degree bound `J.deg + 2` for `conflictNeg J q a₁ a₂ hne`.
  conflictNegDeg : ∀ (J : JuntaTerm V) q a₁ a₂ (hne : a₁ ≠ a₂),
    (conflictNeg J q a₁ a₂ hne).degBound (J.deg + 2)
  -- Soundness of `conflictNeg` on `{0, 1}^V`.
  conflictNeg_eq : ∀ (J : JuntaTerm V) q a₁ a₂ (hne : a₁ ≠ a₂) (x : Assignment V),
    (conflictNeg J q a₁ a₂ hne).eval x =
      - (J.toMLPoly.eval x * ((litJunta q a₁).toMLPoly.eval x * (litJunta q a₂).toMLPoly.eval x))
  -- Oracle reconstruction: every `NodupKeys` partial transcript extends to an agreeing `P.Q → P.Ans`.
  extendTotal : ∀ (ρ : List (P.Q × P.Ans)), NodupKeys ρ → ∃ f : P.Q → P.Ans, ∀ p ∈ ρ, f p.1 = p.2
  -- Leaf killer: if `sol` verifies for every total extension of `ρ`, then `- pathJunta ρ` is
  -- derivable in `SAAlgComb axioms` of degree at most `ρ.length + 2`.
  pathKills : ∀ (ρ : List (P.Q × P.Ans)) (s : P.Sol), NodupKeys ρ →
    (∀ f : P.Q → P.Ans, (∀ p ∈ ρ, f p.1 = p.2) → P.Verify f s) →
    Σ' c : SAAlgComb axioms,
      c.degBound (ρ.length + 2) ∧
      ∀ x : Assignment V,
        c.eval x = - ((ρ.foldr (fun p acc => (litJunta p.1 p.2).mul acc)
          (JuntaTerm.one V)).toMLPoly.eval x)

/-- Predicate stating that an `SAQueryDomain` uses zero pure conical junta terms in its primitive
completeness, conflict, and leaf-killing certificates (`juntaWeight = 0`). -/
structure SAQueryDomain.NoJunta {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) : Prop where
  partPos_jw : ∀ q, (dom.partPos q).juntaWeight = 0
  partNeg_jw : ∀ q, (dom.partNeg q).juntaWeight = 0
  conflictNeg_jw : ∀ J q a₁ a₂ hne, (dom.conflictNeg J q a₁ a₂ hne).juntaWeight = 0
  pathKills_jw : ∀ ρ s hnd hv, (dom.pathKills ρ s hnd hv).1.juntaWeight = 0

/-- Product `JuntaTerm V` encoding a partial query transcript `ρ`. -/
def pathJunta {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) : List (P.Q × P.Ans) → JuntaTerm V
  | [] => JuntaTerm.one V
  | (q, a) :: rest => (dom.litJunta q a).mul (pathJunta dom rest)

private theorem foldr_litJunta_eq_pathJunta {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} (dom : SAQueryDomain axioms P) (ρ : List (P.Q × P.Ans)) :
    ρ.foldr (fun p acc => (dom.litJunta p.1 p.2).mul acc) (JuntaTerm.one V) =
      pathJunta dom ρ := by
  induction ρ with
  | nil => rfl
  | cons p rest ih => dsimp only [List.foldr_cons, pathJunta]; rw [ih]

/-- Evaluate `JuntaTerm.toMLPoly` of a product `ρ.foldr ...`. -/
theorem eval_pathJunta_mul {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (_dom : SAQueryDomain axioms P) (J₁ J₂ : JuntaTerm V) (x : Assignment V) :
    (J₁.mul J₂).toMLPoly.eval x = J₁.toMLPoly.eval x * J₂.toMLPoly.eval x := by
  rw [JuntaTerm.toMLPoly_eval, JuntaTerm.toMLPoly_eval, JuntaTerm.toMLPoly_eval]
  have hmul : (J₁.mul J₂).evalBool x = (J₁.evalBool x && J₂.evalBool x) := by
    simp [JuntaTerm.evalBool, JuntaTerm.mul, List.all_append]
  rw [hmul]
  cases J₁.evalBool x <;> cases J₂.evalBool x <;> simp

private theorem pathJunta_deg_le {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (ρ : List (P.Q × P.Ans)) :
    (pathJunta dom ρ).deg ≤ ρ.length := by
  induction ρ with
  | nil => simp [pathJunta, JuntaTerm.deg_one]
  | cons p rest ih =>
    rcases p with ⟨q, a⟩
    dsimp only [pathJunta, List.length_cons]
    have hm := JuntaTerm.deg_mul_le (dom.litJunta q a) (pathJunta dom rest)
    have hl := dom.litDeg q a
    omega

private theorem eval_pathJunta_cons {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (q : P.Q) (a : P.Ans) (ρ : List (P.Q × P.Ans))
    (x : Assignment V) :
    (pathJunta dom ((q, a) :: ρ)).toMLPoly.eval x =
      (dom.litJunta q a).toMLPoly.eval x * (pathJunta dom ρ).toMLPoly.eval x := by
  exact eval_pathJunta_mul dom (dom.litJunta q a) (pathJunta dom ρ) x

private theorem eval_pathJunta_one {V : Nat} (x : Assignment V) :
    (JuntaTerm.one V).toMLPoly.eval x = 1 := by
  rw [JuntaTerm.toMLPoly_eval]
  simp [JuntaTerm.one, JuntaTerm.evalBool]

private theorem eval_pathJunta_nil {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (x : Assignment V) :
    (pathJunta dom []).toMLPoly.eval x = 1 :=
  eval_pathJunta_one x

private theorem eval_pathJunta_append {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (ρ₁ ρ₂ : List (P.Q × P.Ans)) (x : Assignment V) :
    (pathJunta dom (ρ₁ ++ ρ₂)).toMLPoly.eval x =
      (pathJunta dom ρ₁).toMLPoly.eval x * (pathJunta dom ρ₂).toMLPoly.eval x := by
  induction ρ₁ with
  | nil =>
    rw [List.nil_append]
    change (pathJunta dom ρ₂).toMLPoly.eval x = (JuntaTerm.one V).toMLPoly.eval x * _
    rw [eval_pathJunta_one, Int.one_mul]
  | cons p rest ih =>
    rcases p with ⟨q, a⟩
    rw [List.cons_append, eval_pathJunta_cons, eval_pathJunta_cons, ih, Int.mul_assoc]

private theorem eval_pathJunta_eq_if {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (ρ : List (P.Q × P.Ans)) (x : Assignment V) :
    (pathJunta dom ρ).toMLPoly.eval x =
      if ρ.all (fun p => (dom.litJunta p.1 p.2).evalBool x) then 1 else 0 := by
  induction ρ with
  | nil =>
    change (JuntaTerm.one V).toMLPoly.eval x = _
    rw [eval_pathJunta_one]
    simp
  | cons p rest ih =>
    rcases p with ⟨q, a⟩
    rw [eval_pathJunta_cons, ih, JuntaTerm.toMLPoly_eval, List.all_cons]
    cases (dom.litJunta q a).evalBool x <;>
      cases rest.all (fun p => (dom.litJunta p.1 p.2).evalBool x) <;> simp

private theorem eval_pathJunta_sub_of_mem {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) {ρ₁ ρ₂ : List (P.Q × P.Ans)} (hsub : ρ₁ ⊆ ρ₂)
    (x : Assignment V) :
    (pathJunta dom ρ₂).toMLPoly.eval x =
      (pathJunta dom ρ₂).toMLPoly.eval x * (pathJunta dom ρ₁).toMLPoly.eval x := by
  rw [eval_pathJunta_eq_if, eval_pathJunta_eq_if]
  cases h2 : ρ₂.all (fun p => (dom.litJunta p.1 p.2).evalBool x) with
  | false => simp
  | true =>
    have h1 : ρ₁.all (fun p => (dom.litJunta p.1 p.2).evalBool x) = true :=
      List.all_eq_true.mpr fun p hp => (List.all_eq_true.mp h2) p (hsub hp)
    simp [h1]

/-- Sum of evaluations of `pathJunta dom` across a list of partial transcripts `ls`. -/
def pathJuntaSum {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (ls : List (List (P.Q × P.Ans))) (x : Assignment V) : Int :=
  (ls.map fun ρ => (pathJunta dom ρ).toMLPoly.eval x).sum

private theorem list_map_sub_sum_int {α : Type*} (l : List α) (f g : α → Int) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_map_add_sum_int {α : Type*} (l : List α) (f g : α → Int) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_map_mul_left_sum_int {α : Type*} (l : List α) (c : Int) (f : α → Int) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem list_sum_sum_swap_int {α β : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    (l₁.map fun a => (l₂.map fun b => f a b).sum).sum =
      (l₂.map fun b => (l₁.map fun a => f a b).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, list_map_add_sum_int]

private theorem pathJuntaSum_nil {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (x : Assignment V) :
    pathJuntaSum dom [] x = 0 := rfl

private theorem pathJuntaSum_cons {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (ρ : List (P.Q × P.Ans)) (rest : List (List (P.Q × P.Ans)))
    (x : Assignment V) :
    pathJuntaSum dom (ρ :: rest) x =
      (pathJunta dom ρ).toMLPoly.eval x + pathJuntaSum dom rest x := rfl

private theorem list_sum_flatMap_int {α β : Type*} (xs : List α) (f : α → List β) (g : β → Int) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem pathJuntaSum_append {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (l₁ l₂ : List (List (P.Q × P.Ans))) (x : Assignment V) :
    pathJuntaSum dom (l₁ ++ l₂) x = pathJuntaSum dom l₁ x + pathJuntaSum dom l₂ x := by
  simp [pathJuntaSum, List.map_append, List.sum_append]

private theorem pathJuntaSum_flatMap {α : Type*} {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (xs : List α) (f : α → List (List (P.Q × P.Ans)))
    (x : Assignment V) :
    pathJuntaSum dom (xs.flatMap f) x = (xs.map fun y => pathJuntaSum dom (f y) x).sum := by
  induction xs with
  | nil => simp [pathJuntaSum]
  | cons y ys ih =>
    rw [List.flatMap_cons, pathJuntaSum_append, ih, List.map_cons, List.sum_cons]

/-- Fold a list of `SAAlgComb axioms` using `SAAlgComb.add` and `SAAlgComb.zero`. -/
def SAAlgComb.sumList {N : Nat} (axioms : List (MLPoly N)) :
    List (SAAlgComb axioms) → SAAlgComb axioms
  | [] => SAAlgComb.zero axioms
  | c :: cs => SAAlgComb.add c (SAAlgComb.sumList axioms cs)

/-- Evaluation of `SAAlgComb.sumList`. -/
theorem SAAlgComb.eval_sumList {N : Nat} (axioms : List (MLPoly N))
    (cs : List (SAAlgComb axioms)) (a : Assignment N) :
    (SAAlgComb.sumList axioms cs).eval a = (cs.map fun c => c.eval a).sum := by
  induction cs with
  | nil => simp [SAAlgComb.sumList]
  | cons c cs ih => simp [SAAlgComb.sumList, ih]

/-- Degree bound for `SAAlgComb.sumList`. -/
theorem SAAlgComb.degBound_sumList {N : Nat} (axioms : List (MLPoly N))
    {cs : List (SAAlgComb axioms)} {d : Nat}
    (h : ∀ c ∈ cs, c.degBound d) : (SAAlgComb.sumList axioms cs).degBound d := by
  induction cs with
  | nil => exact SAAlgComb.degBound_zero axioms d
  | cons c cs ih =>
    exact SAAlgComb.degBound_add (h c List.mem_cons_self)
      (ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

/-- `juntaWeight` of `SAAlgComb.sumList` equals the sum of component `juntaWeight`s. -/
theorem SAAlgComb.juntaWeight_sumList {N : Nat} (axioms : List (MLPoly N))
    (cs : List (SAAlgComb axioms)) :
    (SAAlgComb.sumList axioms cs).juntaWeight = (cs.map SAAlgComb.juntaWeight).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [SAAlgComb.sumList, SAAlgComb.juntaWeight_add, List.map_cons, List.sum_cons, ih]

/-- Decision-tree partition in `SAAlgComb`: BOTH `+ (pathJunta ρ₀ - ∑ leaves)` and
`- (pathJunta ρ₀ - ∑ leaves)` lie in `SAAlgComb axioms` of degree `≤ ρ₀.length + d + 1`. -/
private theorem pathJunta_mul_ansList_sum {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} (dom : SAQueryDomain axioms P) (q : P.Q)
    (ρ₀ : List (P.Q × P.Ans)) (x : Assignment V) :
    (pathJunta dom ρ₀).toMLPoly.eval x *
        (dom.ansList.map fun a => (dom.litJunta q a).toMLPoly.eval x).sum =
      (dom.ansList.map fun a => (pathJunta dom ((q, a) :: ρ₀)).toMLPoly.eval x).sum := by
  rw [← list_map_mul_left_sum_int]
  congr 1; apply List.map_congr_left; intro a _
  rw [eval_pathJunta_cons, Int.mul_comm]

private def saDTPartitionData {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] (dom : SAQueryDomain axioms P) {Out : Type*} :
    Nat → QueryDT P.Q P.Ans Out → List (P.Q × P.Ans) → SAAlgComb axioms × SAAlgComb axioms
  | _, .leaf _, _ => (SAAlgComb.zero axioms, SAAlgComb.zero axioms)
  | 0, .branch _ _, _ => (SAAlgComb.zero axioms, SAAlgComb.zero axioms)
  | d + 1, .branch q k, ρ₀ =>
    match ρ₀.lookup q with
    | some a => saDTPartitionData dom d (k a) ρ₀
    | none =>
      let pj := pathJunta dom ρ₀
      let ch := dom.ansList.map fun a => saDTPartitionData dom d (k a) ((q, a) :: ρ₀)
      (SAAlgComb.add (SAAlgComb.mulJunta pj (dom.partNeg q))
         (SAAlgComb.sumList axioms (ch.map Prod.fst)),
       SAAlgComb.add (SAAlgComb.mulJunta pj (dom.partPos q))
         (SAAlgComb.sumList axioms (ch.map Prod.snd)))

private theorem saDTPartitionData_deg {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} [DecidableEq P.Q] (dom : SAQueryDomain axioms P) {Out : Type*} :
    ∀ {d : Nat} (t : QueryDT P.Q P.Ans Out), t.DepthLe d →
      ∀ ρ₀ : List (P.Q × P.Ans),
      (saDTPartitionData dom d t ρ₀).1.degBound (ρ₀.length + d + 1) ∧
      (saDTPartitionData dom d t ρ₀).2.degBound (ρ₀.length + d + 1)
  | 0, .leaf _, _, _ => ⟨SAAlgComb.degBound_zero axioms _, SAAlgComb.degBound_zero axioms _⟩
  | 0, .branch _ _, ht, _ => False.elim ht
  | _ + 1, .leaf _, _, _ => ⟨SAAlgComb.degBound_zero axioms _, SAAlgComb.degBound_zero axioms _⟩
  | d + 1, .branch q k, ht, ρ₀ => by
    dsimp only [saDTPartitionData]
    cases hlu : ρ₀.lookup q with
    | some a =>
      have ih := saDTPartitionData_deg dom (k a) (ht a) ρ₀
      exact ⟨SAAlgComb.degBound_mono (by omega) ih.1, SAAlgComb.degBound_mono (by omega) ih.2⟩
    | none =>
      have hj0 := pathJunta_deg_le dom ρ₀
      have hstep1 : (SAAlgComb.mulJunta (pathJunta dom ρ₀) (dom.partNeg q)).degBound
          (ρ₀.length + (d + 1) + 1) := by
        refine SAAlgComb.degBound_mono ?_
          (SAAlgComb.degBound_mulJunta (pathJunta dom ρ₀) (dom.partNegDeg q))
        omega
      have hstep2 : (SAAlgComb.mulJunta (pathJunta dom ρ₀) (dom.partPos q)).degBound
          (ρ₀.length + (d + 1) + 1) := by
        refine SAAlgComb.degBound_mono ?_
          (SAAlgComb.degBound_mulJunta (pathJunta dom ρ₀) (dom.partPosDeg q))
        omega
      have hch1 : ∀ c ∈ (dom.ansList.map fun a =>
          (saDTPartitionData dom d (k a) ((q, a) :: ρ₀)).1),
          c.degBound (ρ₀.length + (d + 1) + 1) := by
        intro c hc; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
        have hd := (saDTPartitionData_deg dom (k a) (ht a) ((q, a) :: ρ₀)).1
        rw [List.length_cons] at hd
        exact SAAlgComb.degBound_mono (by omega) hd
      have hch2 : ∀ c ∈ (dom.ansList.map fun a =>
          (saDTPartitionData dom d (k a) ((q, a) :: ρ₀)).2),
          c.degBound (ρ₀.length + (d + 1) + 1) := by
        intro c hc; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
        have hd := (saDTPartitionData_deg dom (k a) (ht a) ((q, a) :: ρ₀)).2
        rw [List.length_cons] at hd
        exact SAAlgComb.degBound_mono (by omega) hd
      simp only [List.map_map, Function.comp_def]
      exact ⟨SAAlgComb.degBound_add hstep1 (SAAlgComb.degBound_sumList axioms hch1),
        SAAlgComb.degBound_add hstep2 (SAAlgComb.degBound_sumList axioms hch2)⟩

private theorem saDTPartitionData_eval {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} [DecidableEq P.Q] (dom : SAQueryDomain axioms P) {Out : Type*} :
    ∀ {d : Nat} (t : QueryDT P.Q P.Ans Out), t.DepthLe d →
      ∀ (ρ₀ : List (P.Q × P.Ans)) (x : Assignment V),
      (saDTPartitionData dom d t ρ₀).1.eval x =
        (pathJunta dom ρ₀).toMLPoly.eval x -
          ((partialLeaves dom.ansList t ρ₀).map fun lf => (pathJunta dom lf.1).toMLPoly.eval x).sum ∧
      (saDTPartitionData dom d t ρ₀).2.eval x =
        ((partialLeaves dom.ansList t ρ₀).map fun lf => (pathJunta dom lf.1).toMLPoly.eval x).sum -
          (pathJunta dom ρ₀).toMLPoly.eval x
  | 0, .leaf _, _, _, _ => by simp [saDTPartitionData, partialLeaves]
  | 0, .branch _ _, ht, _, _ => False.elim ht
  | _ + 1, .leaf _, _, _, _ => by simp [saDTPartitionData, partialLeaves]
  | d + 1, .branch q k, ht, ρ₀, x => by
    dsimp only [saDTPartitionData]
    unfold partialLeaves
    cases hlu : ρ₀.lookup q with
    | some a => exact saDTPartitionData_eval dom (k a) (ht a) ρ₀ x
    | none =>
      dsimp only
      have hmul := pathJunta_mul_ansList_sum dom q ρ₀ x
      have hflt : ((dom.ansList.flatMap fun a =>
          partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun lf =>
            (pathJunta dom lf.1).toMLPoly.eval x).sum =
          (dom.ansList.map fun a =>
            ((partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun lf =>
              (pathJunta dom lf.1).toMLPoly.eval x).sum).sum :=
        list_sum_flatMap_int dom.ansList _ _
      have hstep1 : (SAAlgComb.mulJunta (pathJunta dom ρ₀) (dom.partNeg q)).eval x =
          (pathJunta dom ρ₀).toMLPoly.eval x -
            (dom.ansList.map fun a => (pathJunta dom ((q, a) :: ρ₀)).toMLPoly.eval x).sum := by
        rw [SAAlgComb.eval_mulJunta, dom.partNeg_eq q x, Int.mul_sub, Int.mul_one, hmul]
      have hstep2 : (SAAlgComb.mulJunta (pathJunta dom ρ₀) (dom.partPos q)).eval x =
          (dom.ansList.map fun a => (pathJunta dom ((q, a) :: ρ₀)).toMLPoly.eval x).sum -
            (pathJunta dom ρ₀).toMLPoly.eval x := by
        rw [SAAlgComb.eval_mulJunta, dom.partPos_eq q x, Int.mul_sub, Int.mul_one, hmul]
      have hcg1 : (dom.ansList.map fun a =>
          (saDTPartitionData dom d (k a) ((q, a) :: ρ₀)).1.eval x).sum =
          (dom.ansList.map fun a =>
            (pathJunta dom ((q, a) :: ρ₀)).toMLPoly.eval x -
              ((partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun lf =>
                (pathJunta dom lf.1).toMLPoly.eval x).sum).sum := by
        congr 1; apply List.map_congr_left; intro a _
        exact (saDTPartitionData_eval dom (k a) (ht a) ((q, a) :: ρ₀) x).1
      have hcg2 : (dom.ansList.map fun a =>
          (saDTPartitionData dom d (k a) ((q, a) :: ρ₀)).2.eval x).sum =
          (dom.ansList.map fun a =>
            ((partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun lf =>
              (pathJunta dom lf.1).toMLPoly.eval x).sum -
              (pathJunta dom ((q, a) :: ρ₀)).toMLPoly.eval x).sum := by
        congr 1; apply List.map_congr_left; intro a _
        exact (saDTPartitionData_eval dom (k a) (ht a) ((q, a) :: ρ₀) x).2
      rw [SAAlgComb.eval_add, SAAlgComb.eval_add, SAAlgComb.eval_sumList, SAAlgComb.eval_sumList,
        List.map_map, List.map_map, List.map_map, List.map_map]
      simp only [Function.comp_def] at hstep1 hstep2 ⊢
      rw [hstep1, hstep2, hcg1, hcg2, list_map_sub_sum_int, list_map_sub_sum_int, hflt]
      exact ⟨by omega, by omega⟩

private theorem saDTPartitionData_juntaWeight {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} [DecidableEq P.Q] (dom : SAQueryDomain axioms P)
    (hnoj : dom.NoJunta) {Out : Type*} :
    ∀ (d : Nat) (t : QueryDT P.Q P.Ans Out) (ρ₀ : List (P.Q × P.Ans)),
      (saDTPartitionData dom d t ρ₀).1.juntaWeight = 0 ∧
      (saDTPartitionData dom d t ρ₀).2.juntaWeight = 0
  | 0, .leaf _, _ => ⟨rfl, rfl⟩
  | _ + 1, .leaf _, _ => ⟨rfl, rfl⟩
  | 0, .branch _ _, _ => ⟨rfl, rfl⟩
  | d + 1, .branch q k, ρ₀ => by
    dsimp only [saDTPartitionData]
    cases ρ₀.lookup q with
    | some a => exact saDTPartitionData_juntaWeight dom hnoj d (k a) ρ₀
    | none =>
      simp only [SAAlgComb.juntaWeight_add, SAAlgComb.juntaWeight_mulJunta,
        SAAlgComb.juntaWeight_sumList, hnoj.partNeg_jw q, hnoj.partPos_jw q, Nat.zero_add,
        List.map_map]
      refine ⟨?_, ?_⟩ <;> apply List.sum_eq_zero <;>
        · intro w hw; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw
          first
          | exact (saDTPartitionData_juntaWeight dom hnoj d (k a) ((q, a) :: ρ₀)).1
          | exact (saDTPartitionData_juntaWeight dom hnoj d (k a) ((q, a) :: ρ₀)).2

/-- Decision-tree partition in `SAAlgComb`: BOTH `+ (pathJunta ρ₀ - ∑ leaves)` and
`- (pathJunta ρ₀ - ∑ leaves)` lie in `SAAlgComb axioms` of degree `≤ ρ₀.length + d + 1`. -/
def saDTPartition {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem} [DecidableEq P.Q]
    (dom : SAQueryDomain axioms P) {Out : Type*}
    {d : Nat} (t : QueryDT P.Q P.Ans Out) (ht : t.DepthLe d)
    (ρ₀ : List (P.Q × P.Ans)) :
    Σ' p : SAAlgComb axioms × SAAlgComb axioms,
      p.1.degBound (ρ₀.length + d + 1) ∧
      p.2.degBound (ρ₀.length + d + 1) ∧
      (∀ x : Assignment V,
        p.1.eval x =
          (pathJunta dom ρ₀).toMLPoly.eval x -
            ((partialLeaves dom.ansList t ρ₀).map fun lf =>
              (pathJunta dom lf.1).toMLPoly.eval x).sum) ∧
      (∀ x : Assignment V,
        p.2.eval x =
          ((partialLeaves dom.ansList t ρ₀).map fun lf =>
            (pathJunta dom lf.1).toMLPoly.eval x).sum -
            (pathJunta dom ρ₀).toMLPoly.eval x) :=
  ⟨saDTPartitionData dom d t ρ₀,
    (saDTPartitionData_deg dom t ht ρ₀).1,
    (saDTPartitionData_deg dom t ht ρ₀).2,
    fun x => (saDTPartitionData_eval dom t ht ρ₀ x).1,
    fun x => (saDTPartitionData_eval dom t ht ρ₀ x).2⟩

private theorem saDTPartition_juntaWeight {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} [DecidableEq P.Q] (dom : SAQueryDomain axioms P)
    (hnoj : dom.NoJunta) {Out : Type*} {d : Nat} (t : QueryDT P.Q P.Ans Out)
    (ht : t.DepthLe d) (ρ₀ : List (P.Q × P.Ans)) :
    (saDTPartition dom t ht ρ₀).1.1.juntaWeight = 0 ∧
    (saDTPartition dom t ht ρ₀).1.2.juntaWeight = 0 :=
  saDTPartitionData_juntaWeight dom hnoj d t ρ₀

private def eraseQueryRaw {Q Ans : Type*} [DecidableEq Q] (q : Q) :
    List (Q × Ans) → Option (Ans × List (Q × Ans))
  | [] => none
  | (q₀, a₀) :: rest =>
    if q₀ = q then some (a₀, rest)
    else
      match eraseQueryRaw q rest with
      | none => none
      | some (a, rem) => some (a, (q₀, a₀) :: rem)

private theorem eraseQueryRaw_none {Q Ans : Type*} [DecidableEq Q] {q : Q}
    {ρ : List (Q × Ans)} (h : eraseQueryRaw q ρ = none) : q ∉ ρ.map Prod.fst := by
  induction ρ with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨q₀, a₀⟩
    dsimp only [eraseQueryRaw] at h
    by_cases hq : q₀ = q
    · simp [hq] at h
    · simp only [hq, ↓reduceIte] at h
      cases hsub : eraseQueryRaw q rest with
      | none =>
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨Ne.symm hq, ih hsub⟩
      | some p => rw [hsub] at h; cases h

private theorem eraseQueryRaw_some {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] (dom : SAQueryDomain axioms P) {q : P.Q}
    {ρ : List (P.Q × P.Ans)} (hnd : NodupKeys ρ) {a : P.Ans} {rem : List (P.Q × P.Ans)}
    (h : eraseQueryRaw q ρ = some (a, rem)) :
    NodupKeys rem ∧ q ∉ rem.map Prod.fst ∧ (q, a) ∈ ρ ∧ rem.length + 1 = ρ.length ∧
    (∀ p ∈ rem, p ∈ ρ) ∧ (∀ p ∈ ρ, p = (q, a) ∨ p ∈ rem) ∧
    ∀ x : Assignment V, (pathJunta dom ρ).toMLPoly.eval x =
      (dom.litJunta q a).toMLPoly.eval x * (pathJunta dom rem).toMLPoly.eval x := by
  induction ρ generalizing a rem with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨q₀, a₀⟩
    dsimp only [eraseQueryRaw] at h
    by_cases hq : q₀ = q
    · simp only [hq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      subst hq
      refine ⟨(List.nodup_cons.mp hnd).2, (List.nodup_cons.mp hnd).1, List.mem_cons_self,
        rfl, fun _ hp => List.mem_cons_of_mem _ hp, fun _ hp => ?_, fun x => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hr
        · exact Or.inl rfl
        · exact Or.inr hr
      · exact eval_pathJunta_cons dom _ _ _ x
    · simp only [hq, ↓reduceIte] at h
      cases hsub : eraseQueryRaw q rest with
      | none => rw [hsub] at h; cases h
      | some pr =>
        rw [hsub] at h
        rcases pr with ⟨a', rem'⟩
        cases h
        rcases ih (List.nodup_cons.mp hnd).2 hsub with
          ⟨hndRem, hq_not_rem, hmem, hlen, hsubm, hor, hev⟩
        have hq0_not_rest : q₀ ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
        have hq0_not_rem : q₀ ∉ rem'.map Prod.fst := by
          intro hm
          obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hm
          exact hq0_not_rest (List.mem_map.mpr ⟨p, hsubm p hp, hpf⟩)
        have hq_not_cons : q ∉ ((q₀, a₀) :: rem').map Prod.fst := by
          simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨Ne.symm hq, hq_not_rem⟩
        refine ⟨List.nodup_cons.mpr ⟨hq0_not_rem, hndRem⟩, hq_not_cons,
          List.mem_cons_of_mem _ hmem, by simp [hlen], fun p hp => ?_, fun p hp => ?_,
          fun x => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsubm p hr)
        · rcases List.mem_cons.mp hp with rfl | hr
          · exact Or.inr List.mem_cons_self
          · rcases hor p hr with rfl | hmr
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ hmr)
        · rw [eval_pathJunta_cons, eval_pathJunta_cons, hev x]
          ring

/-- Pure data pass of `saMergePaths` (decoupled from proof terms for fast kernel reduction). -/
private def saMergeStep {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (q : P.Q) (a : P.Ans)
    (recRes : Option (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms)) :
    Option (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms) :=
  match recRes.1 with
  | none =>
    (none, SAAlgComb.mulJunta (dom.litJunta q a) recRes.2.1,
           SAAlgComb.mulJunta (dom.litJunta q a) recRes.2.2)
  | some σ =>
    (some ((q, a) :: σ), SAAlgComb.zero axioms, SAAlgComb.zero axioms)

private def saMergeRaw {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans] (dom : SAQueryDomain axioms P) :
    List (P.Q × P.Ans) → List (P.Q × P.Ans) →
      Option (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms)
  | [], ρ₂ => (some ρ₂, SAAlgComb.zero axioms, SAAlgComb.zero axioms)
  | (q, a) :: rest, ρ₂ =>
    match eraseQueryRaw q ρ₂ with
    | none => saMergeStep dom q a (saMergeRaw dom rest ρ₂)
    | some (a₂, rem) =>
      if haeq : a = a₂ then
        saMergeStep dom q a (saMergeRaw dom rest rem)
      else
        let J := (pathJunta dom rest).mul (pathJunta dom rem)
        (none, SAAlgComb.ofJunta axioms ((J.mul (dom.litJunta q a)).mul (dom.litJunta q a₂)),
               dom.conflictNeg J q a a₂ haeq)

private theorem litJunta_mul_self {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (q : P.Q) (a : P.Ans) (x : Assignment V) :
    (dom.litJunta q a).toMLPoly.eval x * (dom.litJunta q a).toMLPoly.eval x =
      (dom.litJunta q a).toMLPoly.eval x := by
  rw [JuntaTerm.toMLPoly_eval]
  cases (dom.litJunta q a).evalBool x <;> simp

private def saMergeRawProp {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (ρ₁ ρ₂ : List (P.Q × P.Ans))
    (out : Option (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms)) : Prop :=
  out.2.1.degBound (ρ₁.length + ρ₂.length) ∧
  out.2.2.degBound (ρ₁.length + ρ₂.length) ∧
  match out.1 with
  | none =>
    (∀ x : Assignment V, out.2.1.eval x =
      (pathJunta dom ρ₁).toMLPoly.eval x * (pathJunta dom ρ₂).toMLPoly.eval x) ∧
    (∀ x : Assignment V, out.2.2.eval x =
      - ((pathJunta dom ρ₁).toMLPoly.eval x * (pathJunta dom ρ₂).toMLPoly.eval x))
  | some σ =>
    NodupKeys σ ∧ σ.length ≤ ρ₁.length + ρ₂.length ∧
    (∀ p ∈ ρ₁, p ∈ σ) ∧ (∀ p ∈ ρ₂, p ∈ σ) ∧ (∀ p ∈ σ, p ∈ ρ₁ ∨ p ∈ ρ₂) ∧
    (∀ x : Assignment V, out.2.1.eval x = 0) ∧
    (∀ x : Assignment V, out.2.2.eval x = 0) ∧
    ∀ x : Assignment V, (pathJunta dom σ).toMLPoly.eval x =
      (pathJunta dom ρ₁).toMLPoly.eval x * (pathJunta dom ρ₂).toMLPoly.eval x

private theorem saMergeStep_spec {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) {q : P.Q} {a : P.Ans}
    {rest ρ₂ ρ₂' : List (P.Q × P.Ans)}
    (hq_not_rest : q ∉ rest.map Prod.fst) (hq_not_ρ₂' : q ∉ ρ₂'.map Prod.fst)
    (hlen₂' : ρ₂'.length ≤ ρ₂.length)
    (hsub₂' : ∀ p ∈ ρ₂', p ∈ ρ₂) (hor₂' : ∀ p ∈ ρ₂, p = (q, a) ∨ p ∈ ρ₂')
    (hmul : ∀ x : Assignment V,
      (pathJunta dom ((q, a) :: rest)).toMLPoly.eval x * (pathJunta dom ρ₂).toMLPoly.eval x =
        (dom.litJunta q a).toMLPoly.eval x *
          ((pathJunta dom rest).toMLPoly.eval x * (pathJunta dom ρ₂').toMLPoly.eval x))
    {recRes : Option (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms)}
    (hrec : saMergeRawProp dom rest ρ₂' recRes) :
    saMergeRawProp dom ((q, a) :: rest) ρ₂ (saMergeStep dom q a recRes) := by
  rcases hrec with ⟨hd1, hd2, hbody⟩
  dsimp only [saMergeStep]
  cases hopt : recRes.1 with
  | none =>
    rw [hopt] at hbody
    rcases hbody with ⟨hev1, hev2⟩
    have hl₁ := dom.litDeg q a
    refine ⟨SAAlgComb.degBound_mono (by simp only [List.length_cons]; omega)
        (SAAlgComb.degBound_mulJunta (dom.litJunta q a) hd1),
      SAAlgComb.degBound_mono (by simp only [List.length_cons]; omega)
        (SAAlgComb.degBound_mulJunta (dom.litJunta q a) hd2),
      ⟨fun x => by rw [SAAlgComb.eval_mulJunta, hev1 x, ← hmul x],
       fun x => by rw [SAAlgComb.eval_mulJunta, hev2 x, Int.mul_neg, ← hmul x]⟩⟩
  | some σ =>
    rw [hopt] at hbody
    rcases hbody with ⟨hndσ, hlenσ, hs1, hs2, hs_mem, _, _, hevσ⟩
    have hq_not_σ : q ∉ σ.map Prod.fst := by
      intro hm
      obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hm
      rcases hs_mem p hp with h1 | h2
      · exact hq_not_rest (List.mem_map.mpr ⟨p, h1, hpf⟩)
      · exact hq_not_ρ₂' (List.mem_map.mpr ⟨p, h2, hpf⟩)
    refine ⟨SAAlgComb.degBound_zero axioms _, SAAlgComb.degBound_zero axioms _,
      ⟨List.nodup_cons.mpr ⟨hq_not_σ, hndσ⟩, by simp only [List.length_cons]; omega,
        fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hs1 p hr),
        fun p hp => by
          rcases hor₂' p hp with rfl | h2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hs2 p h2),
        fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hσ
          · exact Or.inl List.mem_cons_self
          · rcases hs_mem p hσ with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr (hsub₂' p h2),
        fun _ => rfl, fun _ => rfl,
        fun x => by rw [eval_pathJunta_cons, hevσ x, ← hmul x]⟩⟩

private theorem saMergeRaw_spec {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans] (dom : SAQueryDomain axioms P) :
    ∀ (ρ₁ ρ₂ : List (P.Q × P.Ans)), NodupKeys ρ₁ → NodupKeys ρ₂ →
      saMergeRawProp dom ρ₁ ρ₂ (saMergeRaw dom ρ₁ ρ₂) := by
  intro ρ₁
  induction ρ₁ with
  | nil =>
    intro ρ₂ _ hnd₂
    refine ⟨SAAlgComb.degBound_zero axioms _, SAAlgComb.degBound_zero axioms _,
      ⟨hnd₂, by omega, fun _ h => False.elim (List.not_mem_nil h), fun _ h => h,
        fun _ h => Or.inr h, fun _ => rfl, fun _ => rfl, fun x => ?_⟩⟩
    change (pathJunta dom ρ₂).toMLPoly.eval x = (JuntaTerm.one V).toMLPoly.eval x * _
    rw [eval_pathJunta_one, Int.one_mul]
  | cons p rest ih =>
    rcases p with ⟨q, a⟩
    intro ρ₂ hnd₁ hnd₂
    have hndRest : NodupKeys rest := (List.nodup_cons.mp hnd₁).2
    have hq_not_rest : q ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd₁).1
    dsimp only [saMergeRaw]
    cases her : eraseQueryRaw q ρ₂ with
    | none =>
      exact saMergeStep_spec dom hq_not_rest (eraseQueryRaw_none her) (le_refl _)
        (fun _ h => h) (fun _ h => Or.inr h)
        (fun x => by rw [eval_pathJunta_cons, Int.mul_assoc])
        (ih ρ₂ hndRest hnd₂)
    | some pr =>
      rcases pr with ⟨a₂, rem⟩
      rcases eraseQueryRaw_some dom hnd₂ her with
        ⟨hndRem, hq_not_rem, _hmem_a2, hlenRem, hsubRem, horRem, hevRem⟩
      dsimp only; split_ifs with haeq
      · have hmul : ∀ x : Assignment V,
            (pathJunta dom ((q, a) :: rest)).toMLPoly.eval x * (pathJunta dom ρ₂).toMLPoly.eval x =
              (dom.litJunta q a).toMLPoly.eval x *
                ((pathJunta dom rest).toMLPoly.eval x * (pathJunta dom rem).toMLPoly.eval x) := by
          intro x
          rw [eval_pathJunta_cons, hevRem x, ← haeq]
          have hsq := litJunta_mul_self dom q a x
          calc ((dom.litJunta q a).toMLPoly.eval x * (pathJunta dom rest).toMLPoly.eval x) *
                ((dom.litJunta q a).toMLPoly.eval x * (pathJunta dom rem).toMLPoly.eval x)
              = ((dom.litJunta q a).toMLPoly.eval x * (dom.litJunta q a).toMLPoly.eval x) *
                  ((pathJunta dom rest).toMLPoly.eval x * (pathJunta dom rem).toMLPoly.eval x) := by
                  ring
            _ = _ := by rw [hsq]
        have hor' : ∀ p ∈ ρ₂, p = (q, a) ∨ p ∈ rem := by
          intro p hp; simpa [haeq] using horRem p hp
        exact saMergeStep_spec dom hq_not_rest hq_not_rem (by omega) hsubRem hor' hmul
          (ih rem hndRest hndRem)
      · have hJdeg : ((pathJunta dom rest).mul (pathJunta dom rem)).deg ≤
            rest.length + rem.length := by
          have hm := JuntaTerm.deg_mul_le (pathJunta dom rest) (pathJunta dom rem)
          have h1 := pathJunta_deg_le dom rest
          have h2 := pathJunta_deg_le dom rem
          omega
        refine ⟨?_, ?_, ⟨fun x => ?_, fun x => ?_⟩⟩
        · apply SAAlgComb.degBound_ofJunta
          have hm1 := JuntaTerm.deg_mul_le
            (((pathJunta dom rest).mul (pathJunta dom rem)).mul (dom.litJunta q a))
            (dom.litJunta q a₂)
          have hm2 := JuntaTerm.deg_mul_le
            ((pathJunta dom rest).mul (pathJunta dom rem)) (dom.litJunta q a)
          have hl1 := dom.litDeg q a
          have hl2 := dom.litDeg q a₂
          simp only [List.length_cons]; omega
        · exact SAAlgComb.degBound_mono (by simp only [List.length_cons]; omega)
            (dom.conflictNegDeg ((pathJunta dom rest).mul (pathJunta dom rem)) q a a₂ haeq)
        · rw [SAAlgComb.eval_ofJunta, eval_pathJunta_mul dom, eval_pathJunta_mul dom,
            eval_pathJunta_mul dom, eval_pathJunta_cons, hevRem x]
          ring
        · rw [dom.conflictNeg_eq ((pathJunta dom rest).mul (pathJunta dom rem)) q a a₂ haeq x,
            eval_pathJunta_mul dom, eval_pathJunta_cons, hevRem x]
          ring

private def saMergeOneWithListData {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans] (dom : SAQueryDomain axioms P)
    (ρ : List (P.Q × P.Ans)) :
    List (List (P.Q × P.Ans)) →
      List (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms)
  | [] => ([], SAAlgComb.zero axioms, SAAlgComb.zero axioms)
  | τ :: rest =>
    let m := saMergeRaw dom ρ τ
    let recRes := saMergeOneWithListData dom ρ rest
    let c1 := SAAlgComb.add m.2.1 recRes.2.1
    let c2 := SAAlgComb.add m.2.2 recRes.2.2
    match m.1 with
    | none => (recRes.1, c1, c2)
    | some σ => (σ :: recRes.1, c1, c2)

private theorem saMergeOneWithListData_spec {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : SAQueryDomain axioms P) (ρ : List (P.Q × P.Ans)) (hndρ : NodupKeys ρ)
    (ls : List (List (P.Q × P.Ans))) (hndLs : ∀ τ ∈ ls, NodupKeys τ) :
    let out := saMergeOneWithListData dom ρ ls
    (∀ σ ∈ out.1, NodupKeys σ ∧ (∃ τ ∈ ls, σ.length ≤ ρ.length + τ.length ∧
      (∀ p ∈ ρ, p ∈ σ) ∧ (∀ p ∈ τ, p ∈ σ))) ∧
    (∀ d : Nat, (∀ τ ∈ ls, ρ.length + τ.length ≤ d) →
      out.2.1.degBound d ∧ out.2.2.degBound d) ∧
    (∀ x : Assignment V,
      out.2.1.eval x =
        (pathJunta dom ρ).toMLPoly.eval x * pathJuntaSum dom ls x - pathJuntaSum dom out.1 x) ∧
    (∀ x : Assignment V,
      out.2.2.eval x =
        pathJuntaSum dom out.1 x - (pathJunta dom ρ).toMLPoly.eval x * pathJuntaSum dom ls x) := by
  induction ls with
  | nil =>
    exact ⟨fun _ h => False.elim (List.not_mem_nil h),
      fun _ _ => ⟨SAAlgComb.degBound_zero axioms _, SAAlgComb.degBound_zero axioms _⟩,
      fun _ => by simp [saMergeOneWithListData, pathJuntaSum],
      fun _ => by simp [saMergeOneWithListData, pathJuntaSum]⟩
  | cons τ rest ih =>
    have hndτ : NodupKeys τ := hndLs τ List.mem_cons_self
    have hndRest : ∀ τ' ∈ rest, NodupKeys τ' := fun τ' h => hndLs τ' (List.mem_cons_of_mem _ h)
    rcases ih hndRest with ⟨ih_mem, ih_deg, ih_ev1, ih_ev2⟩
    have hm := saMergeRaw_spec dom ρ τ hndρ hndτ
    rcases hm with ⟨hm_d1, hm_d2, hm_body⟩
    have hdeg_fn : ∀ d : Nat, (∀ τ' ∈ τ :: rest, ρ.length + τ'.length ≤ d) →
        (SAAlgComb.add (saMergeRaw dom ρ τ).2.1 (saMergeOneWithListData dom ρ rest).2.1).degBound d ∧
        (SAAlgComb.add (saMergeRaw dom ρ τ).2.2 (saMergeOneWithListData dom ρ rest).2.2).degBound d := by
      intro d hd
      have hd_τ : ρ.length + τ.length ≤ d := hd τ List.mem_cons_self
      have hd_r := ih_deg d fun τ' h => hd τ' (List.mem_cons_of_mem _ h)
      exact ⟨SAAlgComb.degBound_add (SAAlgComb.degBound_mono hd_τ hm_d1) hd_r.1,
        SAAlgComb.degBound_add (SAAlgComb.degBound_mono hd_τ hm_d2) hd_r.2⟩
    dsimp only [saMergeOneWithListData]
    cases hm_opt : (saMergeRaw dom ρ τ).1 with
    | none =>
      rw [hm_opt] at hm_body
      refine ⟨fun σ' hσ' => ?_, hdeg_fn, fun x => ?_, fun x => ?_⟩
      · obtain ⟨hndσ, τ', hτ', hlen, hp1, hp2⟩ := ih_mem σ' hσ'
        exact ⟨hndσ, τ', List.mem_cons_of_mem _ hτ', hlen, hp1, hp2⟩
      · dsimp only
        rw [SAAlgComb.eval_add, hm_body.1 x, ih_ev1 x, pathJuntaSum_cons dom τ rest x, Int.mul_add]
        omega
      · dsimp only
        rw [SAAlgComb.eval_add, hm_body.2 x, ih_ev2 x, pathJuntaSum_cons dom τ rest x, Int.mul_add]
        omega
    | some σ =>
      rw [hm_opt] at hm_body
      rcases hm_body with ⟨hndσ, hlenσ, hs1, hs2, _, hev01, hev02, hevσ⟩
      refine ⟨fun σ' hσ' => ?_, hdeg_fn, fun x => ?_, fun x => ?_⟩
      · rcases List.mem_cons.mp hσ' with rfl | hr
        · exact ⟨hndσ, τ, List.mem_cons_self, hlenσ, hs1, hs2⟩
        · obtain ⟨hndσ', τ', hτ', hlen', hp1, hp2⟩ := ih_mem σ' hr
          exact ⟨hndσ', τ', List.mem_cons_of_mem _ hτ', hlen', hp1, hp2⟩
      · dsimp only
        rw [SAAlgComb.eval_add, hev01 x, ih_ev1 x, pathJuntaSum_cons dom τ rest x,
          pathJuntaSum_cons dom σ _ x, Int.mul_add, hevσ x]
        omega
      · dsimp only
        rw [SAAlgComb.eval_add, hev02 x, ih_ev2 x, pathJuntaSum_cons dom τ rest x,
          pathJuntaSum_cons dom σ _ x, Int.mul_add, hevσ x]
        omega

private def saMergeLeafListsData {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans] (dom : SAQueryDomain axioms P) :
    List (List (P.Q × P.Ans)) → List (List (P.Q × P.Ans)) →
      List (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms)
  | [], _ => ([], SAAlgComb.zero axioms, SAAlgComb.zero axioms)
  | ρ :: rest, ls₂ =>
    let cur := saMergeOneWithListData dom ρ ls₂
    let tail := saMergeLeafListsData dom rest ls₂
    (cur.1 ++ tail.1, SAAlgComb.add cur.2.1 tail.2.1, SAAlgComb.add cur.2.2 tail.2.2)

private theorem saMergeLeafListsData_spec {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : SAQueryDomain axioms P) (ls₁ ls₂ : List (List (P.Q × P.Ans)))
    (hnd₁ : ∀ ρ ∈ ls₁, NodupKeys ρ) (hnd₂ : ∀ τ ∈ ls₂, NodupKeys τ) :
    let out := saMergeLeafListsData dom ls₁ ls₂
    (∀ σ ∈ out.1, NodupKeys σ ∧ ∃ ρ ∈ ls₁, ∃ τ ∈ ls₂,
      σ.length ≤ ρ.length + τ.length ∧ (∀ p ∈ ρ, p ∈ σ) ∧ (∀ p ∈ τ, p ∈ σ)) ∧
    (∀ d : Nat, (∀ ρ ∈ ls₁, ∀ τ ∈ ls₂, ρ.length + τ.length ≤ d) →
      out.2.1.degBound d ∧ out.2.2.degBound d) ∧
    (∀ x : Assignment V,
      out.2.1.eval x = pathJuntaSum dom ls₁ x * pathJuntaSum dom ls₂ x - pathJuntaSum dom out.1 x) ∧
    (∀ x : Assignment V,
      out.2.2.eval x = pathJuntaSum dom out.1 x - pathJuntaSum dom ls₁ x * pathJuntaSum dom ls₂ x) := by
  induction ls₁ with
  | nil =>
    exact ⟨fun _ h => False.elim (List.not_mem_nil h),
      fun _ _ => ⟨SAAlgComb.degBound_zero axioms _, SAAlgComb.degBound_zero axioms _⟩,
      fun _ => by simp [saMergeLeafListsData, pathJuntaSum],
      fun _ => by simp [saMergeLeafListsData, pathJuntaSum]⟩
  | cons ρ rest ih =>
    have hndρ : NodupKeys ρ := hnd₁ ρ List.mem_cons_self
    have hndRest : ∀ ρ' ∈ rest, NodupKeys ρ' := fun ρ' h => hnd₁ ρ' (List.mem_cons_of_mem _ h)
    rcases saMergeOneWithListData_spec dom ρ hndρ ls₂ hnd₂ with ⟨cm, cd, ce1, ce2⟩
    rcases ih hndRest with ⟨tm, td, te1, te2⟩
    refine ⟨fun σ hσ => ?_, fun d hd => ?_, fun x => ?_, fun x => ?_⟩
    · rcases List.mem_append.mp hσ with hc | ht
      · obtain ⟨hndσ, τ, hτ, hlen, hp1, hp2⟩ := cm σ hc
        exact ⟨hndσ, ρ, List.mem_cons_self, τ, hτ, hlen, hp1, hp2⟩
      · obtain ⟨hndσ, ρ', hρ', τ, hτ, hlen, hp1, hp2⟩ := tm σ ht
        exact ⟨hndσ, ρ', List.mem_cons_of_mem _ hρ', τ, hτ, hlen, hp1, hp2⟩
    · have hc := cd d fun τ hτ => hd ρ List.mem_cons_self τ hτ
      have ht := td d fun ρ' hρ' τ hτ => hd ρ' (List.mem_cons_of_mem _ hρ') τ hτ
      exact ⟨SAAlgComb.degBound_add hc.1 ht.1, SAAlgComb.degBound_add hc.2 ht.2⟩
    · rw [saMergeLeafListsData, SAAlgComb.eval_add, ce1 x, te1 x, pathJuntaSum_append,
        pathJuntaSum_cons dom ρ rest x, Int.add_mul]
      omega
    · rw [saMergeLeafListsData, SAAlgComb.eval_add, ce2 x, te2 x, pathJuntaSum_append,
        pathJuntaSum_cons dom ρ rest x, Int.add_mul]
      omega

/-- Pairwise compatible merge of two lists of `NodupKeys` transcripts with `SAAlgComb` difference
certificates for `pathJuntaSum ls₁ * pathJuntaSum ls₂ - pathJuntaSum merged` in both signs. -/
def saMergeLeafLists {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans] (dom : SAQueryDomain axioms P)
    (ls₁ ls₂ : List (List (P.Q × P.Ans)))
    (hnd₁ : ∀ ρ ∈ ls₁, NodupKeys ρ) (hnd₂ : ∀ τ ∈ ls₂, NodupKeys τ) :
    Σ' out : List (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms),
      (∀ σ ∈ out.1, NodupKeys σ ∧ ∃ ρ ∈ ls₁, ∃ τ ∈ ls₂,
        σ.length ≤ ρ.length + τ.length ∧ (∀ p ∈ ρ, p ∈ σ) ∧ (∀ p ∈ τ, p ∈ σ)) ∧
      (∀ d : Nat, (∀ ρ ∈ ls₁, ∀ τ ∈ ls₂, ρ.length + τ.length ≤ d) →
        out.2.1.degBound d ∧ out.2.2.degBound d) ∧
      (∀ x : Assignment V,
        out.2.1.eval x = pathJuntaSum dom ls₁ x * pathJuntaSum dom ls₂ x - pathJuntaSum dom out.1 x) ∧
      (∀ x : Assignment V,
        out.2.2.eval x = pathJuntaSum dom out.1 x - pathJuntaSum dom ls₁ x * pathJuntaSum dom ls₂ x) :=
  ⟨saMergeLeafListsData dom ls₁ ls₂, saMergeLeafListsData_spec dom ls₁ ls₂ hnd₁ hnd₂⟩

private theorem saMergeRaw_juntaWeight {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : SAQueryDomain axioms P) (hnoj : dom.NoJunta) :
    ∀ ρ₁ ρ₂ : List (P.Q × P.Ans),
      (saMergeRaw dom ρ₁ ρ₂).2.1.juntaWeight ≤ 1 ∧ (saMergeRaw dom ρ₁ ρ₂).2.2.juntaWeight = 0 := by
  intro ρ₁
  induction ρ₁ with
  | nil => intro _; exact ⟨by simp [saMergeRaw], by simp [saMergeRaw]⟩
  | cons p rest ih =>
    rcases p with ⟨q, a⟩
    intro ρ₂
    dsimp only [saMergeRaw]
    cases eraseQueryRaw q ρ₂ with
    | none =>
      have hi := ih ρ₂
      dsimp only [saMergeStep]
      cases (saMergeRaw dom rest ρ₂).1 <;> simp [hi.1, hi.2]
    | some pr =>
      by_cases haeq : a = pr.1
      · simp only [haeq, ↓reduceDIte, saMergeStep]
        have hi := ih pr.2
        cases (saMergeRaw dom rest pr.2).1 <;> simp [hi.1, hi.2]
      · simp [haeq, hnoj.conflictNeg_jw]

private theorem saMergeOneWithListData_juntaWeight {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : SAQueryDomain axioms P) (hnoj : dom.NoJunta) (ρ : List (P.Q × P.Ans)) :
    ∀ ls : List (List (P.Q × P.Ans)),
      (saMergeOneWithListData dom ρ ls).1.length ≤ ls.length ∧
      (saMergeOneWithListData dom ρ ls).2.1.juntaWeight ≤ ls.length ∧
      (saMergeOneWithListData dom ρ ls).2.2.juntaWeight = 0 := by
  intro ls
  induction ls with
  | nil => simp [saMergeOneWithListData]
  | cons τ rest ih =>
    dsimp only [saMergeOneWithListData]
    have hm := saMergeRaw_juntaWeight dom hnoj ρ τ
    cases (saMergeRaw dom ρ τ).1 <;>
      simp only [List.length_cons, SAAlgComb.juntaWeight_add] <;> omega

private theorem saMergeLeafListsData_juntaWeight {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : SAQueryDomain axioms P) (hnoj : dom.NoJunta) :
    ∀ ls₁ ls₂ : List (List (P.Q × P.Ans)),
      (saMergeLeafListsData dom ls₁ ls₂).1.length ≤ ls₁.length * ls₂.length ∧
      (saMergeLeafListsData dom ls₁ ls₂).2.1.juntaWeight ≤ ls₁.length * ls₂.length ∧
      (saMergeLeafListsData dom ls₁ ls₂).2.2.juntaWeight = 0 := by
  intro ls₁ ls₂
  induction ls₁ with
  | nil => simp [saMergeLeafListsData]
  | cons ρ rest ih =>
    dsimp only [saMergeLeafListsData]
    have hc := saMergeOneWithListData_juntaWeight dom hnoj ρ ls₂
    simp only [List.length_append, List.length_cons, Nat.succ_mul, SAAlgComb.juntaWeight_add]
    omega

private theorem saPartialLeaves_nodupKeys {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] (dom : SAQueryDomain axioms P) {Out : Type*}
    (t : QueryDT P.Q P.Ans Out) :
    ∀ {ρ₀ : List (P.Q × P.Ans)}, NodupKeys ρ₀ →
      ∀ lf ∈ partialLeaves dom.ansList t ρ₀, NodupKeys lf.1 := by
  induction t with
  | leaf _ =>
    intro ρ₀ hnd lf hlf
    simp only [partialLeaves, List.mem_singleton] at hlf
    rw [hlf]; exact hnd
  | branch q k ih =>
    intro ρ₀ hnd lf hlf
    unfold partialLeaves at hlf
    cases hlu : ρ₀.lookup q with
    | some a =>
      rw [hlu] at hlf
      exact ih a hnd lf hlf
    | none =>
      rw [hlu] at hlf
      obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hlf
      have hnd' : NodupKeys ((q, a) :: ρ₀) := by
        simp only [NodupKeys, List.map_cons, List.nodup_cons]
        exact ⟨not_mem_fst_of_lookup_none hlu, hnd⟩
      exact ih a hnd' lf ha

private theorem saPartialLeaves_length_le {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] (dom : SAQueryDomain axioms P) {Out : Type*} :
    ∀ {d : Nat} (t : QueryDT P.Q P.Ans Out), t.DepthLe d →
      ∀ {ρ₀ : List (P.Q × P.Ans)} {lf}, lf ∈ partialLeaves dom.ansList t ρ₀ →
        lf.1.length ≤ ρ₀.length + d
  | 0, .leaf _, _, _, _, hlf => by
    simp only [partialLeaves, List.mem_singleton] at hlf; subst hlf; dsimp only; omega
  | 0, .branch _ _, ht, _, _, _ => False.elim ht
  | _ + 1, .leaf _, _, _, _, hlf => by
    simp only [partialLeaves, List.mem_singleton] at hlf; subst hlf; dsimp only; omega
  | d + 1, .branch q k, ht, ρ₀, lf, hlf => by
    unfold partialLeaves at hlf
    cases hlu : ρ₀.lookup q with
    | some a =>
      rw [hlu] at hlf
      have hrec := saPartialLeaves_length_le dom (k a) (ht a) hlf
      omega
    | none =>
      rw [hlu] at hlf
      obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hlf
      have hrec := saPartialLeaves_length_le dom (k a) (ht a) ha
      simp only [List.length_cons] at hrec
      omega

private theorem partialLeaves_length_le_pow {Q Ans Out : Type*} [DecidableEq Q]
    (ansList : List Ans) :
    ∀ {d : Nat} (t : QueryDT Q Ans Out), t.DepthLe d →
      ∀ ρ₀ : List (Q × Ans), (partialLeaves ansList t ρ₀).length ≤ (max ansList.length 2) ^ d
  | 0, .leaf _, _, _ => by simp [partialLeaves]
  | 0, .branch _ _, ht, _ => False.elim ht
  | _ + 1, .leaf _, _, _ => by simp [partialLeaves]; exact Nat.one_le_pow _ _ (by omega)
  | d + 1, .branch q k, ht, ρ₀ => by
    unfold partialLeaves
    cases ρ₀.lookup q with
    | some a =>
      exact le_trans (partialLeaves_length_le_pow ansList (k a) (ht a) ρ₀)
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    | none =>
      have hflat : ∀ (xs : List Ans),
          (xs.flatMap fun a => partialLeaves ansList (k a) ((q, a) :: ρ₀)).length ≤
            xs.length * (max ansList.length 2) ^ d := by
        intro xs
        induction xs with
        | nil => simp
        | cons a rest ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have h := partialLeaves_length_le_pow ansList (k a) (ht a) ((q, a) :: ρ₀)
          omega
      calc (ansList.flatMap fun a => partialLeaves ansList (k a) ((q, a) :: ρ₀)).length
          ≤ ansList.length * (max ansList.length 2) ^ d := hflat ansList
        _ ≤ (max ansList.length 2) * (max ansList.length 2) ^ d :=
            Nat.mul_le_mul_right _ (le_max_left _ _)
        _ = (max ansList.length 2) ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private def pathJuntaSumMulComb {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (c : SAAlgComb axioms) :
    List (List (P.Q × P.Ans)) → SAAlgComb axioms
  | [] => SAAlgComb.zero axioms
  | ρ :: rest => SAAlgComb.add (SAAlgComb.mulJunta (pathJunta dom ρ) c)
      (pathJuntaSumMulComb dom c rest)

private theorem pathJuntaSumMulComb_deg {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (ls : List (List (P.Q × P.Ans))) (c : SAAlgComb axioms)
    {d₁ d₂ : Nat} (hlen : ∀ ρ ∈ ls, ρ.length ≤ d₁) (hc : c.degBound d₂) :
    (pathJuntaSumMulComb dom c ls).degBound (d₁ + d₂) := by
  induction ls with
  | nil => exact SAAlgComb.degBound_zero axioms _
  | cons ρ rest ih =>
    have hdρ : (pathJunta dom ρ).deg ≤ d₁ :=
      le_trans (pathJunta_deg_le dom ρ) (hlen ρ List.mem_cons_self)
    have hcur : (SAAlgComb.mulJunta (pathJunta dom ρ) c).degBound (d₁ + d₂) := by
      refine SAAlgComb.degBound_mono ?_ (SAAlgComb.degBound_mulJunta (pathJunta dom ρ) hc)
      omega
    exact SAAlgComb.degBound_add hcur (ih fun r hr => hlen r (List.mem_cons_of_mem _ hr))

private theorem pathJuntaSumMulComb_eval {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} (dom : SAQueryDomain axioms P) (ls : List (List (P.Q × P.Ans)))
    (c : SAAlgComb axioms) (x : Assignment V) :
    (pathJuntaSumMulComb dom c ls).eval x = pathJuntaSum dom ls x * c.eval x := by
  induction ls with
  | nil => simp [pathJuntaSumMulComb, pathJuntaSum]
  | cons ρ rest ih =>
    rw [pathJuntaSumMulComb, SAAlgComb.eval_add, SAAlgComb.eval_mulJunta, ih,
      pathJuntaSum_cons dom ρ rest x, Int.add_mul]

private theorem pathJuntaSumMulComb_juntaWeight {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} (dom : SAQueryDomain axioms P) (ls : List (List (P.Q × P.Ans)))
    (c : SAAlgComb axioms) :
    (pathJuntaSumMulComb dom c ls).juntaWeight ≤ ls.length * c.juntaWeight := by
  induction ls with
  | nil => simp [pathJuntaSumMulComb]
  | cons ρ rest ih =>
    simp only [pathJuntaSumMulComb, SAAlgComb.juntaWeight_add, SAAlgComb.juntaWeight_mulJunta,
      List.length_cons, Nat.succ_mul]
    omega

private theorem saAlgComb_sum_spec {V : Nat} {axioms : List (MLPoly V)} {α : Type*}
    (xs : List α) (f : α → SAAlgComb axioms) (g : α → Assignment V → Int)
    (d : Nat) (hdeg : ∀ a ∈ xs, (f a).degBound d)
    (heval : ∀ a ∈ xs, ∀ x : Assignment V, (f a).eval x = g a x) :
    (SAAlgComb.sumList axioms (xs.map f)).degBound d ∧
      ∀ x : Assignment V, (SAAlgComb.sumList axioms (xs.map f)).eval x = (xs.map fun a => g a x).sum := by
  refine ⟨SAAlgComb.degBound_sumList axioms fun c hc => ?_, fun x => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact hdeg a ha
  · rw [SAAlgComb.eval_sumList, List.map_map]
    congr 1; apply List.map_congr_left; intro a ha
    exact heval a ha x

private theorem sum_filter_partition_int {α : Type*} (xs : List α) (p : α → Bool) (f : α → Int) :
    ((xs.filter p).map f).sum + ((xs.filter (fun x => !p x)).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases hpx : p x with
    | true =>
      simp only [List.filter_cons, hpx, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.map_cons, List.sum_cons]
      omega
    | false =>
      simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.map_cons, List.sum_cons]
      omega

private theorem list_sum_ite_zero {α : Type*} [DecidableEq α] (xs : List α)
    {w : α} (hw : w ∉ xs) (c : Int) :
    (xs.map fun v => if v = w then c else 0).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ihy =>
    simp only [List.map_cons, List.sum_cons]
    have hyw : y ≠ w := fun hy => hw (hy ▸ List.mem_cons_self)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hyw), Int.zero_add]
    exact ihy (fun h => hw (List.mem_cons_of_mem _ h))

private theorem list_sum_ite_single {α : Type*} [DecidableEq α] (xs : List α)
    (hnd : xs.Nodup) {w : α} (hw : w ∈ xs) (c : Int) :
    (xs.map fun v => if v = w then c else 0).sum = c := by
  induction xs with
  | nil => cases hw
  | cons x xs ihx =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hw with rfl | hxm
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), list_sum_ite_zero xs hx c, Int.add_zero]
    · have hxw : x ≠ w := fun hx' => hx (hx' ▸ hxm)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hxw), Int.zero_add]
      exact ihx hxs hxm

private theorem sum_finRange_filter_eq_sum {Q Ans : Type*} {m : Nat}
    (lvs : List (List (Q × Ans) × Option (Fin (m + 1))))
    (f : List (Q × Ans) → Int)
    (u₀ : Fin (m + 1)) :
    ((List.finRange (m + 1)).map fun v =>
        if v = u₀ then 0 else ((lvs.filter fun lf => decide (lf.2 = some v)).map fun lf => f lf.1).sum).sum +
      ((lvs.filter fun lf => decide (lf.2 = none ∨ lf.2 = some u₀)).map fun lf => f lf.1).sum =
      (lvs.map fun lf => f lf.1).sum := by
  induction lvs with
  | nil =>
    simp only [List.filter_nil, List.map_nil, List.sum_nil, add_zero]
    have hz : ∀ ls : List (Fin (m + 1)),
        (ls.map fun v => if v = u₀ then (0 : Int) else 0).sum = 0 := by
      intro ls
      induction ls with
      | nil => rfl
      | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; split_ifs <;> omega
    exact hz (List.finRange (m + 1))
  | cons lf rest ih =>
    rcases lf with ⟨ρlf, opt⟩
    cases opt with
    | none =>
      have hz : ∀ v : Fin (m + 1),
          (((ρlf, (none : Option (Fin (m + 1)))) :: rest).filter fun x => decide (x.2 = some v)) =
            rest.filter fun x => decide (x.2 = some v) := fun _ => rfl
      have hfil : (((ρlf, (none : Option (Fin (m + 1)))) :: rest).filter
            fun x => decide (x.2 = none ∨ x.2 = some u₀)) =
          (ρlf, none) :: (rest.filter fun x => decide (x.2 = none ∨ x.2 = some u₀)) := by
        simp
      have hmap : ((List.finRange (m + 1)).map fun v =>
          if v = u₀ then 0 else
            ((((ρlf, (none : Option (Fin (m + 1)))) :: rest).filter
              fun x => decide (x.2 = some v)).map fun x => f x.1).sum) =
          ((List.finRange (m + 1)).map fun v =>
            if v = u₀ then 0 else
              ((rest.filter fun x => decide (x.2 = some v)).map fun x => f x.1).sum) := by
        congr 1
      rw [hmap, hfil]
      simp only [List.map_cons, List.sum_cons]
      omega
    | some w =>
      by_cases hwu : w = u₀
      · subst hwu
        have hmap : ((List.finRange (m + 1)).map fun v =>
            if v = w then 0 else
              ((((ρlf, some w) :: rest).filter fun x => decide (x.2 = some v)).map fun x => f x.1).sum) =
            ((List.finRange (m + 1)).map fun v =>
              if v = w then 0 else
                ((rest.filter fun x => decide (x.2 = some v)).map fun x => f x.1).sum) := by
          congr 1; funext v
          by_cases hvw : v = w
          · subst hvw; simp
          · have hneq : ¬ (some w = some v) := fun he => hvw (Option.some.inj he).symm
            simp [hvw, hneq]
        have hfil : (((ρlf, some w) :: rest).filter fun x => decide (x.2 = none ∨ x.2 = some w)) =
            (ρlf, some w) :: (rest.filter fun x => decide (x.2 = none ∨ x.2 = some w)) := by
          simp
        rw [hmap, hfil]
        simp only [List.map_cons, List.sum_cons]
        omega
      · have hfilt2 : (((ρlf, some w) :: rest).filter fun x => decide (x.2 = none ∨ x.2 = some u₀)) =
            rest.filter fun x => decide (x.2 = none ∨ x.2 = some u₀) := by
          simp [hwu]
        rw [hfilt2]
        have hstep : ((List.finRange (m + 1)).map fun v =>
            if v = u₀ then 0 else
              ((((ρlf, some w) :: rest).filter fun x => decide (x.2 = some v)).map fun x => f x.1).sum).sum =
            f ρlf + ((List.finRange (m + 1)).map fun v =>
              if v = u₀ then 0 else
                ((rest.filter fun x => decide (x.2 = some v)).map fun x => f x.1).sum).sum := by
          have hadd : ((List.finRange (m + 1)).map fun v =>
              if v = u₀ then 0 else
                ((((ρlf, some w) :: rest).filter fun x => decide (x.2 = some v)).map fun x => f x.1).sum).sum =
              ((List.finRange (m + 1)).map fun v =>
                (if v = w then f ρlf else 0) +
                (if v = u₀ then 0 else
                  ((rest.filter fun x => decide (x.2 = some v)).map fun x => f x.1).sum)).sum := by
            congr 1; apply List.map_congr_left; intro v _
            by_cases hvu : v = u₀
            · subst hvu
              have hvw : v ≠ w := Ne.symm hwu
              simp [hvw]
            · by_cases hvw : v = w
              · subst hvw
                simp [hvu]
              · have hneq : ¬ (some w = some v) := fun he => hvw (Option.some.inj he).symm
                simp [hvu, hvw, hneq]
          rw [hadd, list_map_add_sum_int]
          have hsingle : ((List.finRange (m + 1)).map fun v => if v = w then f ρlf else 0).sum = f ρlf :=
            list_sum_ite_single (List.finRange (m + 1)) (List.nodup_finRange _) (List.mem_finRange w) (f ρlf)
          omega
        rw [hstep, List.map_cons, List.sum_cons]
        dsimp only
        omega

private def killSolMapLvs {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] (dom : SAQueryDomain axioms P) :
    ∀ (solLvs : List (List (P.Q × P.Ans) × P.Sol)),
      (∀ lf ∈ solLvs, NodupKeys lf.1 ∧ ∀ f : P.Q → P.Ans, (∀ p ∈ lf.1, f p.1 = p.2) → P.Verify f lf.2) →
      Σ' c : SAAlgComb axioms,
        (∀ d : Nat, (∀ lf ∈ solLvs, lf.1.length + 2 ≤ d) → c.degBound d) ∧
        ∀ x : Assignment V,
          c.eval x = - (solLvs.map fun lf => (pathJunta dom lf.1).toMLPoly.eval x).sum
  | [], _ =>
    ⟨SAAlgComb.zero axioms, fun _ _ => SAAlgComb.degBound_zero axioms _, fun _ => by simp⟩
  | lf :: rest, h =>
    let k1 := dom.pathKills lf.1 lf.2 (h lf List.mem_cons_self).1 (h lf List.mem_cons_self).2
    let kt := killSolMapLvs dom rest (fun l hl => h l (List.mem_cons_of_mem _ hl))
    ⟨SAAlgComb.add k1.1 kt.1,
      fun d hd =>
        SAAlgComb.degBound_add (SAAlgComb.degBound_mono (hd lf List.mem_cons_self) k1.2.1)
          (kt.2.1 d fun l hl => hd l (List.mem_cons_of_mem _ hl)),
      fun x => by
        rw [SAAlgComb.eval_add, k1.2.2 x, foldr_litJunta_eq_pathJunta dom lf.1, kt.2.2 x]
        simp only [List.map_cons, List.sum_cons]
        omega⟩

/-- Evaluate a simulated oracle via `QueryDT.eval` on every query `q₂ : P'.Q`. -/
private def evalQueryMap {P P' : QueryTFNPProblem}
    (qmap : P'.Q → QueryDT P.Q P.Ans P'.Ans) (f : P.Q → P.Ans) : P'.Q → P'.Ans :=
  fun q' => (qmap q').eval f

private def killBySolMap {V qd sd : Nat} {axioms : List (MLPoly V)} {P P' : QueryTFNPProblem}
    [DecidableEq P.Q] (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P P') (s' : P'.Sol) :
    ∀ (lvs : List (List (P.Q × P.Ans))),
      (∀ ρ ∈ lvs, NodupKeys ρ ∧ ∀ f : P.Q → P.Ans, (∀ p ∈ ρ, f p.1 = p.2) →
        P'.Verify (evalQueryMap r.queryMap f) s') →
      Σ' c : SAAlgComb axioms,
        (∀ d : Nat, (∀ ρ ∈ lvs, ρ.length + sd + 2 ≤ d) → c.degBound d) ∧
        ∀ x : Assignment V, c.eval x = - pathJuntaSum dom lvs x
  | [], _ =>
    ⟨SAAlgComb.zero axioms, fun _ _ => SAAlgComb.degBound_zero axioms _,
      fun _ => by simp [pathJuntaSum]⟩
  | ρ :: rest, h =>
    let hρ := h ρ List.mem_cons_self
    let t := r.solMap s'
    let ht : t.DepthLe sd := r.solDepth s'
    let part := saDTPartition dom t ht ρ
    let solLvs := partialLeaves dom.ansList t ρ
    let killSol :=
      killSolMapLvs dom solLvs fun lf hlf => by
        have hndτ := saPartialLeaves_nodupKeys dom t hρ.1 lf hlf
        refine ⟨hndτ, fun f hf => ?_⟩
        have heval := partialLeaves_eval dom.ansList t f hlf hf
        have hsub := partialLeaves_subset dom.ansList t hlf
        have hverify := hρ.2 f fun p hp => hf p (hsub hp)
        have hsound := r.sound f s' hverify
        rw [heval] at hsound
        exact hsound
    let cur := SAAlgComb.add part.1.2 killSol.1
    let tail := killBySolMap dom r s' rest fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    ⟨SAAlgComb.add cur tail.1,
      fun d hd =>
        have hρd : ρ.length + sd + 2 ≤ d := hd ρ List.mem_cons_self
        have hpart : part.1.2.degBound d := SAAlgComb.degBound_mono (by omega) part.2.2.1
        have hkill : killSol.1.degBound d :=
          killSol.2.1 d fun lf hlf => by
            have hl := saPartialLeaves_length_le dom t ht hlf
            omega
        SAAlgComb.degBound_add (SAAlgComb.degBound_add hpart hkill)
          (tail.2.1 d fun r' hr' => hd r' (List.mem_cons_of_mem _ hr')),
      fun x => by
        rw [SAAlgComb.eval_add, SAAlgComb.eval_add, part.2.2.2.2 x, killSol.2.2 x, tail.2.2 x,
          pathJuntaSum_cons dom ρ rest x]
        dsimp only [solLvs]
        omega⟩

private theorem killSolMapLvs_juntaWeight {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} [DecidableEq P.Q] (dom : SAQueryDomain axioms P) (hnoj : dom.NoJunta) :
    ∀ (solLvs : List (List (P.Q × P.Ans) × P.Sol))
      (h : ∀ lf ∈ solLvs, NodupKeys lf.1 ∧ ∀ f : P.Q → P.Ans, (∀ p ∈ lf.1, f p.1 = p.2) → P.Verify f lf.2),
      (killSolMapLvs dom solLvs h).1.juntaWeight = 0
  | [], _ => rfl
  | lf :: rest, h => by
    dsimp only [killSolMapLvs]
    rw [SAAlgComb.juntaWeight_add, hnoj.pathKills_jw]
    exact Nat.zero_add _ |>.trans (killSolMapLvs_juntaWeight dom hnoj rest _)

private theorem killBySolMap_juntaWeight {V qd sd : Nat} {axioms : List (MLPoly V)}
    {P P' : QueryTFNPProblem} [DecidableEq P.Q] (dom : SAQueryDomain axioms P)
    (hnoj : dom.NoJunta) (r : QueryReduces qd sd P P') (s' : P'.Sol) :
    ∀ (lvs : List (List (P.Q × P.Ans)))
      (h : ∀ ρ ∈ lvs, NodupKeys ρ ∧ ∀ f : P.Q → P.Ans, (∀ p ∈ ρ, f p.1 = p.2) →
        P'.Verify (evalQueryMap r.queryMap f) s'),
      (killBySolMap dom r s' lvs h).1.juntaWeight = 0
  | [], _ => rfl
  | ρ :: rest, h => by
    dsimp only [killBySolMap]
    rw [SAAlgComb.juntaWeight_add, SAAlgComb.juntaWeight_add,
      (saDTPartition_juntaWeight dom hnoj (r.solMap s') (r.solDepth s') ρ).2,
      killSolMapLvs_juntaWeight dom hnoj,
      killBySolMap_juntaWeight dom hnoj r s' rest _]

private theorem sum_ofJunta_eval {V : Nat} (axioms : List (MLPoly V)) {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) (lvs : List (List (P.Q × P.Ans))) (d : Nat)
    (hlen : ∀ ρ ∈ lvs, ρ.length ≤ d) :
    let comb := SAAlgComb.sumList axioms (lvs.map fun ρ => SAAlgComb.ofJunta axioms (pathJunta dom ρ))
    comb.degBound d ∧ ∀ x : Assignment V, comb.eval x = pathJuntaSum dom lvs x := by
  refine ⟨SAAlgComb.degBound_sumList axioms fun c hc => ?_, fun x => ?_⟩
  · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hc
    exact SAAlgComb.degBound_ofJunta axioms (le_trans (pathJunta_deg_le dom ρ) (hlen ρ hρ))
  · rw [SAAlgComb.eval_sumList, List.map_map]
    dsimp only [pathJuntaSum]
    congr 1; apply List.map_congr_left; intro ρ _; simp

private theorem evalQueryMap_eq_of_mem {P P' : QueryTFNPProblem} [DecidableEq P.Q]
    (dom_ansList : List P.Ans)
    (qmap : P'.Q → QueryDT P.Q P.Ans P'.Ans) (q' : P'.Q)
    {ρ lf : List (P.Q × P.Ans)} {out : P'.Ans}
    (hlf : (lf, out) ∈ partialLeaves dom_ansList (qmap q') [])
    (hsub : lf ⊆ ρ) (f : P.Q → P.Ans) (hf : ∀ p ∈ ρ, f p.1 = p.2) :
    evalQueryMap qmap f q' = out := by
  exact partialLeaves_eval dom_ansList (qmap q') f hlf fun p hp => hf p (hsub hp)

private theorem sum_erase_zero_fin {m : Nat} (xs : List (Fin (m + 1))) (hnd : xs.Nodup)
    (hmem : (0 : Fin (m + 1)) ∈ xs) (f : Fin (m + 1) → Int) :
    (xs.map fun v => if v = 0 then 0 else f v).sum + f 0 = (xs.map f).sum := by
  induction xs with
  | nil => cases hmem
  | cons v vs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hv_nin, hvs_nd⟩
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | h0m
    · have hcongr : (vs.map fun w => if w = 0 then 0 else f w).sum = (vs.map f).sum := by
        congr 1; apply List.map_congr_left; intro w hw
        have hw0 : w ≠ 0 := fun he => hv_nin (he ▸ hw)
        exact ite_eq_right_iff.mpr fun h => absurd h hw0
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hcongr]
      omega
    · have hv0 : v ≠ 0 := fun he => hv_nin (he ▸ h0m)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hv0)]
      have := ih hvs_nd h0m
      omega

/-! ### Modular helpers for `queryRed_to_sinkOfLine_comb` -/

section QueryRedHelpers

variable {V qd sd m : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}

private def qrfMatch {Q Ans : Type*} {m : Nat}
    (lvs : List (List (Q × Ans) × Option (Fin (m + 1)))) (w : Fin (m + 1)) :
    List (List (Q × Ans)) :=
  (lvs.filter fun lf => decide (lf.2 = some w)).map Prod.fst

private def qrfMiss {Q Ans : Type*} {m : Nat}
    (lvs : List (List (Q × Ans) × Option (Fin (m + 1)))) (w : Fin (m + 1)) :
    List (List (Q × Ans)) :=
  (lvs.filter fun lf => !decide (lf.2 = some w)).map Prod.fst

private def qrfNotBase {Q Ans : Type*} {m : Nat}
    (lvs : List (List (Q × Ans) × Option (Fin (m + 1)))) (u : Fin (m + 1)) :
    List (List (Q × Ans)) :=
  (lvs.filter fun lf => decide (lf.2 = none ∨ lf.2 = some u)).map Prod.fst

private def qrfSideAll [DecidableEq P.Q] (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (side : Bool) (w : Fin (m + 1)) :
    List (List (P.Q × P.Ans) × Option (Fin (m + 1))) :=
  partialLeaves dom.ansList (r.queryMap (side, w)) []

section
variable [DecidableEq P.Q] [DecidableEq P.Ans]

private def qrfMergeIfNe (dom : SAQueryDomain axioms P) (u v : Fin (m + 1))
    (ls₁ ls₂ : List (List (P.Q × P.Ans))) :
    List (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms) :=
  if u = v then ([], SAAlgComb.zero axioms, SAAlgComb.zero axioms)
  else saMergeLeafListsData dom ls₁ ls₂

private def qrfEdgePair (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (u v : Fin (m + 1)) :=
  qrfMergeIfNe dom u v (qrfMatch (qrfSideAll dom r false u) v) (qrfMatch (qrfSideAll dom r true v) u)

private def qrfOutMissPair (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (u v : Fin (m + 1)) :=
  qrfMergeIfNe dom u v (qrfMatch (qrfSideAll dom r false u) v) (qrfMiss (qrfSideAll dom r true v) u)

private def qrfInMissPair (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (u v : Fin (m + 1)) :=
  qrfMergeIfNe dom u v (qrfMatch (qrfSideAll dom r true v) u) (qrfMiss (qrfSideAll dom r false u) v)

private def qrfOutLeaves (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (u : Fin (m + 1)) :
    List (List (P.Q × P.Ans)) :=
  (List.finRange (m + 1)).flatMap fun v => (qrfEdgePair dom r u v).1

private def qrfNotOutLeaves (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (u : Fin (m + 1)) :
    List (List (P.Q × P.Ans)) :=
  qrfNotBase (qrfSideAll dom r false u) u ++
    (List.finRange (m + 1)).flatMap fun v => (qrfOutMissPair dom r u v).1

private def qrfInLeaves (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (v : Fin (m + 1)) :
    List (List (P.Q × P.Ans)) :=
  (List.finRange (m + 1)).flatMap fun u => (qrfEdgePair dom r u v).1

private def qrfNotInLeaves (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (v : Fin (m + 1)) :
    List (List (P.Q × P.Ans)) :=
  qrfNotBase (qrfSideAll dom r true v) v ++
    (List.finRange (m + 1)).flatMap fun u => (qrfInMissPair dom r u v).1

end

private theorem qrfSideAll_nd [DecidableEq P.Q] (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (side : Bool) (w : Fin (m + 1)) :
    ∀ lf ∈ qrfSideAll dom r side w, NodupKeys lf.1 :=
  saPartialLeaves_nodupKeys dom (r.queryMap (side, w)) (by simp [NodupKeys])

private theorem qrfSideAll_len [DecidableEq P.Q] (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (side : Bool) (w : Fin (m + 1)) :
    ∀ lf ∈ qrfSideAll dom r side w, lf.1.length ≤ qd := fun lf hlf => by
  simpa using saPartialLeaves_length_le dom (r.queryMap (side, w)) (r.queryDepth (side, w)) hlf

private theorem qrfSideAll_card [DecidableEq P.Q] (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (side : Bool) (w : Fin (m + 1)) :
    (qrfSideAll dom r side w).length ≤ (max dom.ansList.length 2) ^ qd :=
  partialLeaves_length_le_pow dom.ansList (r.queryMap (side, w)) (r.queryDepth (side, w)) []

private theorem qrfFilterMap_nd {Q Ans : Type*} {m : Nat}
    (lvs : List (List (Q × Ans) × Option (Fin (m + 1))))
    (hnd : ∀ lf ∈ lvs, NodupKeys lf.1) (p : List (Q × Ans) × Option (Fin (m + 1)) → Bool) :
    ∀ ρ ∈ (lvs.filter p).map Prod.fst, NodupKeys ρ := fun ρ hρ => by
  obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ; exact hnd lf (List.mem_filter.mp hlf).1

private theorem qrfFilterMap_len {Q Ans : Type*} {m d : Nat}
    (lvs : List (List (Q × Ans) × Option (Fin (m + 1))))
    (hlen : ∀ lf ∈ lvs, lf.1.length ≤ d) (p : List (Q × Ans) × Option (Fin (m + 1)) → Bool) :
    ∀ ρ ∈ (lvs.filter p).map Prod.fst, ρ.length ≤ d := fun ρ hρ => by
  obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ; exact hlen lf (List.mem_filter.mp hlf).1

private theorem qrfFilterMap_card {α β : Type*} (l : List α) (p : α → Bool) (g : α → β)
    {B : Nat} (h : l.length ≤ B) : ((l.filter p).map g).length ≤ B := by
  rw [List.length_map]; exact le_trans (List.length_filter_le _ _) h

private theorem qrfListSum_le {α : Type*} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self; have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

private theorem qrfListFlatMap_len {α β : Type*} (xs : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self; have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

section
variable [DecidableEq P.Q] [DecidableEq P.Ans]

private theorem qrfMergeIfNe_mem (dom : SAQueryDomain axioms P)
    (u v : Fin (m + 1)) (ls₁ ls₂ : List (List (P.Q × P.Ans)))
    (hnd₁ : ∀ ρ ∈ ls₁, NodupKeys ρ) (hnd₂ : ∀ τ ∈ ls₂, NodupKeys τ)
    (hlen₁ : ∀ ρ ∈ ls₁, ρ.length ≤ qd) (hlen₂ : ∀ τ ∈ ls₂, τ.length ≤ qd) :
    ∀ σ ∈ (qrfMergeIfNe dom u v ls₁ ls₂).1,
      NodupKeys σ ∧ σ.length ≤ 2 * qd ∧
      ∃ ρ ∈ ls₁, ∃ τ ∈ ls₂, (∀ p ∈ ρ, p ∈ σ) ∧ (∀ p ∈ τ, p ∈ σ) := by
  intro σ hσ; dsimp only [qrfMergeIfNe] at hσ; split_ifs at hσ
  · cases hσ
  · obtain ⟨hndσ, a, ha, b, hb, _, hpa, hpb⟩ :=
      (saMergeLeafListsData_spec dom ls₁ ls₂ hnd₁ hnd₂).1 σ hσ
    have h1 := hlen₁ a ha; have h2 := hlen₂ b hb; exact ⟨hndσ, by omega, a, ha, b, hb, hpa, hpb⟩

private theorem qrfSideFilter_mem (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m))
    (u v : Fin (m + 1)) (s₁ s₂ : Bool) (w₁ w₂ : Fin (m + 1))
    (p₁ p₂ : List (P.Q × P.Ans) × Option (Fin (m + 1)) → Bool) :
    let ls₁ := ((qrfSideAll dom r s₁ w₁).filter p₁).map Prod.fst
    let ls₂ := ((qrfSideAll dom r s₂ w₂).filter p₂).map Prod.fst
    ∀ σ ∈ (qrfMergeIfNe dom u v ls₁ ls₂).1,
      NodupKeys σ ∧ σ.length ≤ 2 * qd ∧
      ∃ ρ ∈ ls₁, ∃ τ ∈ ls₂, (∀ p ∈ ρ, p ∈ σ) ∧ (∀ p ∈ τ, p ∈ σ) :=
  qrfMergeIfNe_mem dom u v _ _
    (qrfFilterMap_nd _ (qrfSideAll_nd dom r s₁ w₁) _)
    (qrfFilterMap_nd _ (qrfSideAll_nd dom r s₂ w₂) _)
    (qrfFilterMap_len _ (qrfSideAll_len dom r s₁ w₁) _)
    (qrfFilterMap_len _ (qrfSideAll_len dom r s₂ w₂) _)

private theorem qrfSideFilter_spec (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m))
    {u v : Fin (m + 1)} (huv : u ≠ v) (s₁ s₂ : Bool) (w₁ w₂ : Fin (m + 1))
    (p₁ p₂ : List (P.Q × P.Ans) × Option (Fin (m + 1)) → Bool) {d : Nat} (hd : 2 * qd ≤ d) :
    let ls₁ := ((qrfSideAll dom r s₁ w₁).filter p₁).map Prod.fst
    let ls₂ := ((qrfSideAll dom r s₂ w₂).filter p₂).map Prod.fst
    let out := qrfMergeIfNe dom u v ls₁ ls₂
    out.2.1.degBound d ∧ out.2.2.degBound d ∧
    (∀ x : Assignment V, out.2.1.eval x =
      pathJuntaSum dom ls₁ x * pathJuntaSum dom ls₂ x - pathJuntaSum dom out.1 x) ∧
    (∀ x : Assignment V, out.2.2.eval x =
      pathJuntaSum dom out.1 x - pathJuntaSum dom ls₁ x * pathJuntaSum dom ls₂ x) := by
  intro ls₁ ls₂
  have hsp := saMergeLeafListsData_spec dom ls₁ ls₂
    (qrfFilterMap_nd _ (qrfSideAll_nd dom r s₁ w₁) _)
    (qrfFilterMap_nd _ (qrfSideAll_nd dom r s₂ w₂) _)
  have hdeg := hsp.2.1 d fun a ha b hb => by
    have := qrfFilterMap_len _ (qrfSideAll_len dom r s₁ w₁) p₁ a ha
    have := qrfFilterMap_len _ (qrfSideAll_len dom r s₂ w₂) p₂ b hb; omega
  have heq : qrfMergeIfNe dom u v ls₁ ls₂ = saMergeLeafListsData dom ls₁ ls₂ := by
    dsimp only [qrfMergeIfNe]; exact ite_eq_right_iff.mpr fun h => absurd h huv
  rw [heq]; exact ⟨hdeg.1, hdeg.2, hsp.2.2.1, hsp.2.2.2⟩

private theorem qrfEdgePair_spec (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) {u v : Fin (m + 1)} (huv : u ≠ v)
    {d : Nat} (hd : 2 * qd ≤ d) :
    (qrfEdgePair dom r u v).2.1.degBound d ∧ (qrfEdgePair dom r u v).2.2.degBound d ∧
    (∀ x : Assignment V, (qrfEdgePair dom r u v).2.1.eval x =
      pathJuntaSum dom (qrfMatch (qrfSideAll dom r false u) v) x *
        pathJuntaSum dom (qrfMatch (qrfSideAll dom r true v) u) x -
        pathJuntaSum dom (qrfEdgePair dom r u v).1 x) ∧
    (∀ x : Assignment V, (qrfEdgePair dom r u v).2.2.eval x =
      pathJuntaSum dom (qrfEdgePair dom r u v).1 x -
        pathJuntaSum dom (qrfMatch (qrfSideAll dom r false u) v) x *
          pathJuntaSum dom (qrfMatch (qrfSideAll dom r true v) u) x) :=
  qrfSideFilter_spec dom r huv false true u v _ _ hd

private theorem qrfOutMissPair_spec (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m))
    {u v : Fin (m + 1)} (huv : u ≠ v) {d : Nat} (hd : 2 * qd ≤ d) :
    (qrfOutMissPair dom r u v).2.1.degBound d ∧ (qrfOutMissPair dom r u v).2.2.degBound d ∧
    (∀ x : Assignment V, (qrfOutMissPair dom r u v).2.1.eval x =
      pathJuntaSum dom (qrfMatch (qrfSideAll dom r false u) v) x *
        pathJuntaSum dom (qrfMiss (qrfSideAll dom r true v) u) x -
        pathJuntaSum dom (qrfOutMissPair dom r u v).1 x) ∧
    (∀ x : Assignment V, (qrfOutMissPair dom r u v).2.2.eval x =
      pathJuntaSum dom (qrfOutMissPair dom r u v).1 x -
        pathJuntaSum dom (qrfMatch (qrfSideAll dom r false u) v) x *
          pathJuntaSum dom (qrfMiss (qrfSideAll dom r true v) u) x) :=
  qrfSideFilter_spec dom r huv false true u v _ _ hd

private theorem qrfInMissPair_spec (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m))
    {u v : Fin (m + 1)} (huv : u ≠ v) {d : Nat} (hd : 2 * qd ≤ d) :
    (qrfInMissPair dom r u v).2.1.degBound d ∧ (qrfInMissPair dom r u v).2.2.degBound d ∧
    (∀ x : Assignment V, (qrfInMissPair dom r u v).2.1.eval x =
      pathJuntaSum dom (qrfMatch (qrfSideAll dom r true v) u) x *
        pathJuntaSum dom (qrfMiss (qrfSideAll dom r false u) v) x -
        pathJuntaSum dom (qrfInMissPair dom r u v).1 x) ∧
    (∀ x : Assignment V, (qrfInMissPair dom r u v).2.2.eval x =
      pathJuntaSum dom (qrfInMissPair dom r u v).1 x -
        pathJuntaSum dom (qrfMatch (qrfSideAll dom r true v) u) x *
          pathJuntaSum dom (qrfMiss (qrfSideAll dom r false u) v) x) :=
  qrfSideFilter_spec dom r huv true false v u _ _ hd

private theorem qrfSideFilter_jw (dom : SAQueryDomain axioms P) (hnoj : dom.NoJunta)
    (r : QueryReduces qd sd P (sinkOfLineProblem m))
    (u v : Fin (m + 1)) (s₁ s₂ : Bool) (w₁ w₂ : Fin (m + 1))
    (p₁ p₂ : List (P.Q × P.Ans) × Option (Fin (m + 1)) → Bool) :
    let ls₁ := ((qrfSideAll dom r s₁ w₁).filter p₁).map Prod.fst
    let ls₂ := ((qrfSideAll dom r s₂ w₂).filter p₂).map Prod.fst
    let A := max dom.ansList.length 2
    (qrfMergeIfNe dom u v ls₁ ls₂).1.length ≤ A ^ (2 * qd) ∧
    (qrfMergeIfNe dom u v ls₁ ls₂).2.1.juntaWeight ≤ A ^ (2 * qd) ∧
    (qrfMergeIfNe dom u v ls₁ ls₂).2.2.juntaWeight = 0 := by
  intro ls₁ ls₂ A; dsimp only [qrfMergeIfNe]; split_ifs
  · exact ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
  · have hm := saMergeLeafListsData_juntaWeight dom hnoj ls₁ ls₂
    have h1 := qrfFilterMap_card _ p₁ Prod.fst (qrfSideAll_card dom r s₁ w₁)
    have h2 := qrfFilterMap_card _ p₂ Prod.fst (qrfSideAll_card dom r s₂ w₂)
    have hmul : ls₁.length * ls₂.length ≤ A ^ (2 * qd) := by
      rw [show A ^ (2 * qd) = A ^ qd * A ^ qd by rw [← Nat.pow_add, two_mul]]
      exact Nat.mul_le_mul h1 h2
    exact ⟨le_trans hm.1 hmul, le_trans hm.2.1 hmul, hm.2.2⟩

private theorem qrfOutSound (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m))
    {u v : Fin (m + 1)} {ρ : List (P.Q × P.Ans)} (huv : u ≠ v)
    (hρ : ρ ∈ (qrfEdgePair dom r u v).1) (f : P.Q → P.Ans) (hf : ∀ p ∈ ρ, f p.1 = p.2) :
    lineEdge (evalQueryMap r.queryMap f) u v = true := by
  obtain ⟨_, _, a, ha, b, hb, hpa, hpb⟩ :=
    qrfSideFilter_mem dom r u v false true u v _ _ ρ hρ
  obtain ⟨⟨lf1, ans1⟩, hlf1, rfl⟩ := List.mem_map.mp ha
  obtain ⟨⟨lf2, ans2⟩, hlf2, rfl⟩ := List.mem_map.mp hb
  have h1 := List.mem_filter.mp hlf1; have h2 := List.mem_filter.mp hlf2
  obtain rfl : ans1 = some v := of_decide_eq_true h1.2
  obtain rfl : ans2 = some u := of_decide_eq_true h2.2
  have hev1 := evalQueryMap_eq_of_mem dom.ansList r.queryMap (false, u) h1.1 hpa f hf
  have hev2 := evalQueryMap_eq_of_mem dom.ansList r.queryMap (true, v) h2.1 hpb f hf
  dsimp only [lineEdge]; simp only [decide_eq_true_eq]; exact ⟨huv, hev1, hev2⟩

private theorem qrfNotOutSound (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) {u : Fin (m + 1)} {ρ : List (P.Q × P.Ans)}
    (hρ : ρ ∈ qrfNotOutLeaves dom r u) (f : P.Q → P.Ans) (hf : ∀ p ∈ ρ, f p.1 = p.2) :
    lineHasOut (evalQueryMap r.queryMap f) u = false := by
  rcases List.mem_append.mp hρ with h1 | h2
  · obtain ⟨⟨lf, ans⟩, hlf, rfl⟩ := List.mem_map.mp h1
    have hm := List.mem_filter.mp hlf
    have hev := evalQueryMap_eq_of_mem dom.ansList r.queryMap (false, u) hm.1 (fun _ h => h) f hf
    have hor : ans = none ∨ ans = some u := of_decide_eq_true hm.2
    simp only [lineHasOut, lineNext, hev]; rcases hor with rfl | rfl <;> simp
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h2
    have huv : u ≠ v := by intro he; subst he; simp [qrfOutMissPair, qrfMergeIfNe] at hv
    obtain ⟨_, _, a, ha, b, hb, hpa, hpb⟩ :=
      qrfSideFilter_mem dom r u v false true u v _ _ ρ hv
    obtain ⟨⟨lf1, ans1⟩, hlf1, rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨lf2, ans2⟩, hlf2, rfl⟩ := List.mem_map.mp hb
    have h1f := List.mem_filter.mp hlf1; have h2f := List.mem_filter.mp hlf2
    obtain rfl : ans1 = some v := of_decide_eq_true h1f.2
    have hne : ans2 ≠ some u := by intro h; simp [h] at h2f
    have hev1 := evalQueryMap_eq_of_mem dom.ansList r.queryMap (false, u) h1f.1 hpa f hf
    have hev2 := evalQueryMap_eq_of_mem dom.ansList r.queryMap (true, v) h2f.1 hpb f hf
    simp only [lineHasOut, lineNext, hev1, hev2, hne]; simp

end

private def qrfSidePerI (dom : SAQueryDomain axioms P) (idx₀ : Fin (m + 1))
    (mainAll : List (List (P.Q × P.Ans) × Option (Fin (m + 1))))
    (pOther : Fin (m + 1) → SAAlgComb axioms × SAAlgComb axioms)
    (edgePairFn missPairFn : Fin (m + 1) →
      List (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms))
    (sign : Bool) (i : Fin (m + 1)) : SAAlgComb axioms :=
  if idx₀ = i then SAAlgComb.zero axioms
  else
    match sign with
    | true => SAAlgComb.add (pathJuntaSumMulComb dom (pOther i).1 (qrfMatch mainAll i))
        (SAAlgComb.add (edgePairFn i).2.1 (missPairFn i).2.1)
    | false => SAAlgComb.add (pathJuntaSumMulComb dom (pOther i).2 (qrfMatch mainAll i))
        (SAAlgComb.add (edgePairFn i).2.2 (missPairFn i).2.2)

private def qrfSidePartData (dom : SAQueryDomain axioms P) (idx₀ : Fin (m + 1))
    (mainAll : List (List (P.Q × P.Ans) × Option (Fin (m + 1))))
    (pMain : SAAlgComb axioms × SAAlgComb axioms)
    (pOther : Fin (m + 1) → SAAlgComb axioms × SAAlgComb axioms)
    (edgePairFn missPairFn : Fin (m + 1) →
      List (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms)) :
    SAAlgComb axioms × SAAlgComb axioms :=
  let sumPos := SAAlgComb.sumList axioms
    ((List.finRange (m + 1)).map (qrfSidePerI dom idx₀ mainAll pOther edgePairFn missPairFn true))
  let sumNeg := SAAlgComb.sumList axioms
    ((List.finRange (m + 1)).map (qrfSidePerI dom idx₀ mainAll pOther edgePairFn missPairFn false))
  (SAAlgComb.add pMain.1 sumPos, SAAlgComb.add pMain.2 sumNeg)

private theorem qrfSidePartData_deg (dom : SAQueryDomain axioms P) (idx₀ : Fin (m + 1))
    (mainAll : List (List (P.Q × P.Ans) × Option (Fin (m + 1))))
    (hmain_len : ∀ lf ∈ mainAll, lf.1.length ≤ qd)
    (pMain : SAAlgComb axioms × SAAlgComb axioms)
    (hpMain : pMain.1.degBound (qd + 1) ∧ pMain.2.degBound (qd + 1))
    (pOther : Fin (m + 1) → SAAlgComb axioms × SAAlgComb axioms)
    (hpOther : ∀ i, (pOther i).1.degBound (qd + 1) ∧ (pOther i).2.degBound (qd + 1))
    (edgePairFn missPairFn : Fin (m + 1) →
      List (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms))
    (hedge : ∀ i, idx₀ ≠ i →
      (edgePairFn i).2.1.degBound (2 * qd + 1) ∧ (edgePairFn i).2.2.degBound (2 * qd + 1))
    (hmiss : ∀ i, idx₀ ≠ i →
      (missPairFn i).2.1.degBound (2 * qd + 1) ∧ (missPairFn i).2.2.degBound (2 * qd + 1)) :
    (qrfSidePartData dom idx₀ mainAll pMain pOther edgePairFn missPairFn).1.degBound (2 * qd + 1) ∧
    (qrfSidePartData dom idx₀ mainAll pMain pOther edgePairFn missPairFn).2.degBound (2 * qd + 1) := by
  have hper : ∀ (sign : Bool) (i : Fin (m + 1)),
      (qrfSidePerI dom idx₀ mainAll pOther edgePairFn missPairFn sign i).degBound (2 * qd + 1) := by
    intro sign i; dsimp only [qrfSidePerI]; split_ifs with hidx
    · exact SAAlgComb.degBound_zero axioms _
    · cases sign
      · have hm : (pathJuntaSumMulComb dom (pOther i).2 (qrfMatch mainAll i)).degBound
            (2 * qd + 1) :=
          SAAlgComb.degBound_mono (by omega)
            (pathJuntaSumMulComb_deg dom (qrfMatch mainAll i) (pOther i).2
              (qrfFilterMap_len mainAll hmain_len _) (hpOther i).2)
        exact SAAlgComb.degBound_add hm (SAAlgComb.degBound_add (hedge i hidx).2 (hmiss i hidx).2)
      · have hm : (pathJuntaSumMulComb dom (pOther i).1 (qrfMatch mainAll i)).degBound
            (2 * qd + 1) :=
          SAAlgComb.degBound_mono (by omega)
            (pathJuntaSumMulComb_deg dom (qrfMatch mainAll i) (pOther i).1
              (qrfFilterMap_len mainAll hmain_len _) (hpOther i).1)
        exact SAAlgComb.degBound_add hm (SAAlgComb.degBound_add (hedge i hidx).1 (hmiss i hidx).1)
  refine ⟨SAAlgComb.degBound_add (SAAlgComb.degBound_mono (by omega) hpMain.1)
      (SAAlgComb.degBound_sumList axioms fun c hc => ?_),
    SAAlgComb.degBound_add (SAAlgComb.degBound_mono (by omega) hpMain.2)
      (SAAlgComb.degBound_sumList axioms fun c hc => ?_)⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; exact hper true i
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; exact hper false i

private theorem qrfMainAll_sum_split (dom : SAQueryDomain axioms P)
    (mainAll : List (List (P.Q × P.Ans) × Option (Fin (m + 1))))
    (idx₀ : Fin (m + 1)) (x : Assignment V) :
    (mainAll.map fun lf => (pathJunta dom lf.1).toMLPoly.eval x).sum =
      ((List.finRange (m + 1)).map fun i =>
        if i = idx₀ then 0 else pathJuntaSum dom (qrfMatch mainAll i) x).sum +
        pathJuntaSum dom (qrfNotBase mainAll idx₀) x := by
  have htot := sum_finRange_filter_eq_sum mainAll (fun ρ => (pathJunta dom ρ).toMLPoly.eval x) idx₀
  dsimp only [qrfMatch, qrfNotBase, pathJuntaSum]; rw [List.map_map]
  have hm : ∀ i : Fin (m + 1),
      (List.map (fun ρ => (pathJunta dom ρ).toMLPoly.eval x)
        (List.map Prod.fst (List.filter (fun lf => decide (lf.2 = some i)) mainAll))).sum =
      (List.map (fun lf => (pathJunta dom lf.1).toMLPoly.eval x)
        (List.filter (fun lf => decide (lf.2 = some i)) mainAll)).sum :=
    fun i => by rw [List.map_map]; rfl
  simp_rw [hm]; exact htot.symm

private theorem qrfSidePartData_eval (dom : SAQueryDomain axioms P) (idx₀ : Fin (m + 1))
    (mainAll : List (List (P.Q × P.Ans) × Option (Fin (m + 1))))
    (otherMatch otherMiss : Fin (m + 1) → List (List (P.Q × P.Ans)))
    (pMain : SAAlgComb axioms × SAAlgComb axioms)
    (hpMain : ∀ x : Assignment V,
      pMain.1.eval x = 1 - (mainAll.map fun lf => (pathJunta dom lf.1).toMLPoly.eval x).sum ∧
      pMain.2.eval x = (mainAll.map fun lf => (pathJunta dom lf.1).toMLPoly.eval x).sum - 1)
    (pOther : Fin (m + 1) → SAAlgComb axioms × SAAlgComb axioms)
    (hpOther : ∀ i (x : Assignment V),
      (pOther i).1.eval x = 1 - (pathJuntaSum dom (otherMatch i) x + pathJuntaSum dom (otherMiss i) x) ∧
      (pOther i).2.eval x = (pathJuntaSum dom (otherMatch i) x + pathJuntaSum dom (otherMiss i) x) - 1)
    (edgePairFn missPairFn : Fin (m + 1) →
      List (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms))
    (hedge_zero : (edgePairFn idx₀).1 = []) (hmiss_zero : (missPairFn idx₀).1 = [])
    (hedge : ∀ i, idx₀ ≠ i → ∀ x : Assignment V,
      (edgePairFn i).2.1.eval x =
        pathJuntaSum dom (qrfMatch mainAll i) x * pathJuntaSum dom (otherMatch i) x -
          pathJuntaSum dom (edgePairFn i).1 x ∧
      (edgePairFn i).2.2.eval x =
        pathJuntaSum dom (edgePairFn i).1 x -
          pathJuntaSum dom (qrfMatch mainAll i) x * pathJuntaSum dom (otherMatch i) x)
    (hmiss : ∀ i, idx₀ ≠ i → ∀ x : Assignment V,
      (missPairFn i).2.1.eval x =
        pathJuntaSum dom (qrfMatch mainAll i) x * pathJuntaSum dom (otherMiss i) x -
          pathJuntaSum dom (missPairFn i).1 x ∧
      (missPairFn i).2.2.eval x =
        pathJuntaSum dom (missPairFn i).1 x -
          pathJuntaSum dom (qrfMatch mainAll i) x * pathJuntaSum dom (otherMiss i) x)
    (x : Assignment V) :
    let edgeLvs := (List.finRange (m + 1)).flatMap fun i => (edgePairFn i).1
    let notLvs := qrfNotBase mainAll idx₀ ++ (List.finRange (m + 1)).flatMap fun i => (missPairFn i).1
    (qrfSidePartData dom idx₀ mainAll pMain pOther edgePairFn missPairFn).1.eval x =
      1 - (pathJuntaSum dom edgeLvs x + pathJuntaSum dom notLvs x) ∧
    (qrfSidePartData dom idx₀ mainAll pMain pOther edgePairFn missPairFn).2.eval x =
      (pathJuntaSum dom edgeLvs x + pathJuntaSum dom notLvs x) - 1 := by
  let lhsT i := if i = idx₀ then (0 : Int) else pathJuntaSum dom (qrfMatch mainAll i) x
  let rhsT i := pathJuntaSum dom (edgePairFn i).1 x + pathJuntaSum dom (missPairFn i).1 x
  have hper (b : Bool) (i : Fin (m + 1)) :
      (qrfSidePerI dom idx₀ mainAll pOther edgePairFn missPairFn b i).eval x =
        if b then lhsT i - rhsT i else rhsT i - lhsT i := by
    dsimp only [qrfSidePerI, lhsT, rhsT]; by_cases hidx : idx₀ = i
    · subst hidx; cases b <;> simp [hedge_zero, hmiss_zero, pathJuntaSum]
    · have hi : i ≠ idx₀ := fun h => hidx h.symm
      rw [ite_eq_right_iff.mpr (fun h => absurd h hidx), ite_eq_right_iff.mpr (fun h => absurd h hi)]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, SAAlgComb.eval_add,
        pathJuntaSumMulComb_eval, (hpOther i x).1, (hpOther i x).2, (hedge i hidx x).1,
        (hedge i hidx x).2, (hmiss i hidx x).1, (hmiss i hidx x).2] <;> ring
  have hsum (b : Bool) : (SAAlgComb.sumList axioms ((List.finRange (m + 1)).map
      (qrfSidePerI dom idx₀ mainAll pOther edgePairFn missPairFn b))).eval x =
      if b then ((List.finRange (m + 1)).map lhsT).sum -
        (pathJuntaSum dom ((List.finRange (m + 1)).flatMap fun i => (edgePairFn i).1) x +
          pathJuntaSum dom ((List.finRange (m + 1)).flatMap fun i => (missPairFn i).1) x)
      else (pathJuntaSum dom ((List.finRange (m + 1)).flatMap fun i => (edgePairFn i).1) x +
        pathJuntaSum dom ((List.finRange (m + 1)).flatMap fun i => (missPairFn i).1) x) -
          ((List.finRange (m + 1)).map lhsT).sum := by
    rw [SAAlgComb.eval_sumList, List.map_map]; dsimp only [Function.comp_def]
    rw [List.map_congr_left fun i _ => hper b i]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, rhsT,
      list_map_sub_sum_int, list_map_add_sum_int,
      ← pathJuntaSum_flatMap dom (List.finRange (m + 1)) (fun i => (edgePairFn i).1) x,
      ← pathJuntaSum_flatMap dom (List.finRange (m + 1)) (fun i => (missPairFn i).1) x]
  have hsplit := qrfMainAll_sum_split dom mainAll idx₀ x
  refine ⟨?_, ?_⟩ <;> dsimp only [qrfSidePartData] <;> rw [SAAlgComb.eval_add, pathJuntaSum_append]
  · rw [(hpMain x).1, hsum true]; simp only [↓reduceIte, lhsT] at *; omega
  · rw [(hpMain x).2, hsum false]; simp only [Bool.false_eq_true, ↓reduceIte, lhsT] at *; omega

private theorem qrfSidePartData_neg_jw (dom : SAQueryDomain axioms P) (idx₀ : Fin (m + 1))
    (mainAll : List (List (P.Q × P.Ans) × Option (Fin (m + 1))))
    (pMain : SAAlgComb axioms × SAAlgComb axioms) (hpM : pMain.2.juntaWeight = 0)
    (pOther : Fin (m + 1) → SAAlgComb axioms × SAAlgComb axioms)
    (hpO : ∀ i, (pOther i).2.juntaWeight = 0)
    (edgePairFn missPairFn : Fin (m + 1) →
      List (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms))
    (hejw : ∀ i, (edgePairFn i).2.2.juntaWeight = 0)
    (hmjw : ∀ i, (missPairFn i).2.2.juntaWeight = 0) :
    (qrfSidePartData dom idx₀ mainAll pMain pOther edgePairFn missPairFn).2.juntaWeight = 0 := by
  dsimp only [qrfSidePartData]
  rw [SAAlgComb.juntaWeight_add, hpM, SAAlgComb.juntaWeight_sumList, List.map_map, Nat.zero_add]
  apply List.sum_eq_zero; intro w hw; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  dsimp only [Function.comp_def, qrfSidePerI]; split_ifs
  · rfl
  · simp only [SAAlgComb.juntaWeight_add]
    have hm := pathJuntaSumMulComb_juntaWeight dom (qrfMatch mainAll i) (pOther i).2
    rw [hpO i, Nat.mul_zero] at hm; rw [hejw i, hmjw i]; omega

private theorem qrfSidePartData_pos_jw {B : Nat} (dom : SAQueryDomain axioms P) (idx₀ : Fin (m + 1))
    (mainAll : List (List (P.Q × P.Ans) × Option (Fin (m + 1))))
    (pMain : SAAlgComb axioms × SAAlgComb axioms) (hpM : pMain.1.juntaWeight = 0)
    (pOther : Fin (m + 1) → SAAlgComb axioms × SAAlgComb axioms)
    (hpO : ∀ i, (pOther i).1.juntaWeight = 0)
    (edgePairFn missPairFn : Fin (m + 1) →
      List (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms))
    (hejw : ∀ i, (edgePairFn i).2.1.juntaWeight ≤ B)
    (hmjw : ∀ i, (missPairFn i).2.1.juntaWeight ≤ B) :
    (qrfSidePartData dom idx₀ mainAll pMain pOther edgePairFn missPairFn).1.juntaWeight ≤
      2 * (m + 1) * B := by
  dsimp only [qrfSidePartData]
  rw [SAAlgComb.juntaWeight_add, hpM, SAAlgComb.juntaWeight_sumList, List.map_map, Nat.zero_add]
  have hsm := qrfListSum_le (List.finRange (m + 1))
    (fun i => (qrfSidePerI dom idx₀ mainAll pOther edgePairFn missPairFn true i).juntaWeight)
    (2 * B) fun i _ => by
      dsimp only [qrfSidePerI]; split_ifs
      · exact Nat.zero_le _
      · simp only [SAAlgComb.juntaWeight_add]
        have hm := pathJuntaSumMulComb_juntaWeight dom (qrfMatch mainAll i) (pOther i).1
        rw [hpO i, Nat.mul_zero] at hm; have h1 := hejw i; have h2 := hmjw i; omega
  rw [List.length_finRange] at hsm; exact le_trans hsm (le_of_eq (by ring))

private def qrfDTPart [DecidableEq P.Q] (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (side : Bool) (w : Fin (m + 1)) :
    SAAlgComb axioms × SAAlgComb axioms :=
  saDTPartitionData dom qd (r.queryMap (side, w)) []

private theorem qrfDTPart_eval_split [DecidableEq P.Q] (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (side : Bool) (w target : Fin (m + 1))
    (x : Assignment V) :
    (qrfDTPart dom r side w).1.eval x =
      1 - (pathJuntaSum dom (qrfMatch (qrfSideAll dom r side w) target) x +
        pathJuntaSum dom (qrfMiss (qrfSideAll dom r side w) target) x) ∧
    (qrfDTPart dom r side w).2.eval x =
      (pathJuntaSum dom (qrfMatch (qrfSideAll dom r side w) target) x +
        pathJuntaSum dom (qrfMiss (qrfSideAll dom r side w) target) x) - 1 := by
  have hp := saDTPartitionData_eval dom (r.queryMap (side, w)) (r.queryDepth (side, w)) [] x
  have hpart := (sum_filter_partition_int (qrfSideAll dom r side w)
    (fun lf => decide (lf.2 = some target))
    (fun lf => (pathJunta dom lf.1).toMLPoly.eval x)).symm
  dsimp only [qrfDTPart, qrfMatch, qrfMiss, pathJuntaSum]
  rw [eval_pathJunta_nil dom x] at hp
  rw [List.map_map, List.map_map]; dsimp only [Function.comp_def]
  change (saDTPartitionData dom qd (r.queryMap (side, w)) []).1.eval x = 1 - (_ + _) ∧
    (saDTPartitionData dom qd (r.queryMap (side, w)) []).2.eval x = (_ + _) - 1
  rw [← hpart]; exact hp

section
variable [DecidableEq P.Q] [DecidableEq P.Ans]

private def qrfOutPart (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (u : Fin (m + 1)) :
    SAAlgComb axioms × SAAlgComb axioms :=
  qrfSidePartData dom u (qrfSideAll dom r false u) (qrfDTPart dom r false u)
    (qrfDTPart dom r true) (qrfEdgePair dom r u) (qrfOutMissPair dom r u)

private def qrfInPart (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (v : Fin (m + 1)) :
    SAAlgComb axioms × SAAlgComb axioms :=
  qrfSidePartData dom v (qrfSideAll dom r true v) (qrfDTPart dom r true v)
    (qrfDTPart dom r false) (fun u => qrfEdgePair dom r u v) (fun u => qrfInMissPair dom r u v)

private theorem qrfOutPart_spec (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (u : Fin (m + 1)) :
    (qrfOutPart dom r u).1.degBound (2 * qd + 1) ∧
    (qrfOutPart dom r u).2.degBound (2 * qd + 1) ∧
    (∀ x : Assignment V, (qrfOutPart dom r u).1.eval x =
        1 - (pathJuntaSum dom (qrfOutLeaves dom r u) x +
          pathJuntaSum dom (qrfNotOutLeaves dom r u) x) ∧
      (qrfOutPart dom r u).2.eval x =
        (pathJuntaSum dom (qrfOutLeaves dom r u) x +
          pathJuntaSum dom (qrfNotOutLeaves dom r u) x) - 1) := by
  have hdt := fun side w =>
    saDTPartitionData_deg dom (r.queryMap (side, w)) (r.queryDepth (side, w)) []
  simp only [List.length_nil, Nat.zero_add] at hdt
  have hdeg := qrfSidePartData_deg dom u (qrfSideAll dom r false u)
    (qrfSideAll_len dom r false u) (qrfDTPart dom r false u) (hdt false u)
    (qrfDTPart dom r true) (fun v => hdt true v) (qrfEdgePair dom r u) (qrfOutMissPair dom r u)
    (fun v huv =>
      let hm := qrfEdgePair_spec dom r huv (by omega : 2 * qd ≤ 2 * qd + 1)
      ⟨hm.1, hm.2.1⟩)
    (fun v huv =>
      let hm := qrfOutMissPair_spec dom r huv (by omega : 2 * qd ≤ 2 * qd + 1)
      ⟨hm.1, hm.2.1⟩)
  refine ⟨hdeg.1, hdeg.2, fun x => ?_⟩
  have hpM := fun x => by
    have h := saDTPartitionData_eval dom (r.queryMap (false, u)) (r.queryDepth (false, u)) [] x
    rw [eval_pathJunta_nil dom x] at h; exact h
  exact qrfSidePartData_eval dom u (qrfSideAll dom r false u)
    (fun v => qrfMatch (qrfSideAll dom r true v) u) (fun v => qrfMiss (qrfSideAll dom r true v) u)
    (qrfDTPart dom r false u) hpM (qrfDTPart dom r true)
    (fun v y => qrfDTPart_eval_split dom r true v u y)
    (qrfEdgePair dom r u) (qrfOutMissPair dom r u)
    (by simp [qrfEdgePair, qrfMergeIfNe]) (by simp [qrfOutMissPair, qrfMergeIfNe])
    (fun v huv y =>
      let hm := qrfEdgePair_spec dom r huv (le_refl _)
      ⟨hm.2.2.1 y, hm.2.2.2 y⟩)
    (fun v huv y =>
      let hm := qrfOutMissPair_spec dom r huv (le_refl _)
      ⟨hm.2.2.1 y, hm.2.2.2 y⟩) x

private theorem qrfInPart_spec (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (v : Fin (m + 1)) :
    (qrfInPart dom r v).1.degBound (2 * qd + 1) ∧
    (qrfInPart dom r v).2.degBound (2 * qd + 1) ∧
    (∀ x : Assignment V, (qrfInPart dom r v).1.eval x =
        1 - (pathJuntaSum dom (qrfInLeaves dom r v) x +
          pathJuntaSum dom (qrfNotInLeaves dom r v) x) ∧
      (qrfInPart dom r v).2.eval x =
        (pathJuntaSum dom (qrfInLeaves dom r v) x +
          pathJuntaSum dom (qrfNotInLeaves dom r v) x) - 1) := by
  have hdt := fun side w =>
    saDTPartitionData_deg dom (r.queryMap (side, w)) (r.queryDepth (side, w)) []
  simp only [List.length_nil, Nat.zero_add] at hdt
  have hdeg := qrfSidePartData_deg dom v (qrfSideAll dom r true v)
    (qrfSideAll_len dom r true v) (qrfDTPart dom r true v) (hdt true v)
    (qrfDTPart dom r false) (fun u => hdt false u)
    (fun u => qrfEdgePair dom r u v) (fun u => qrfInMissPair dom r u v)
    (fun u hvu =>
      let hm := qrfEdgePair_spec dom r (fun h => hvu h.symm) (by omega : 2 * qd ≤ 2 * qd + 1)
      ⟨hm.1, hm.2.1⟩)
    (fun u hvu =>
      let hm := qrfInMissPair_spec dom r (fun h => hvu h.symm) (by omega : 2 * qd ≤ 2 * qd + 1)
      ⟨hm.1, hm.2.1⟩)
  refine ⟨hdeg.1, hdeg.2, fun x => ?_⟩
  have hpM := fun x => by
    have h := saDTPartitionData_eval dom (r.queryMap (true, v)) (r.queryDepth (true, v)) [] x
    rw [eval_pathJunta_nil dom x] at h; exact h
  exact qrfSidePartData_eval dom v (qrfSideAll dom r true v)
    (fun u => qrfMatch (qrfSideAll dom r false u) v) (fun u => qrfMiss (qrfSideAll dom r false u) v)
    (qrfDTPart dom r true v) hpM (qrfDTPart dom r false)
    (fun u y => qrfDTPart_eval_split dom r false u v y)
    (fun u => qrfEdgePair dom r u v) (fun u => qrfInMissPair dom r u v)
    (by simp [qrfEdgePair, qrfMergeIfNe]) (by simp [qrfInMissPair, qrfMergeIfNe])
    (fun u hvu y => by
      have hm := qrfEdgePair_spec dom r (fun h => hvu h.symm) (le_refl _)
      have he1 := hm.2.2.1 y; have he2 := hm.2.2.2 y; rw [Int.mul_comm] at he1 he2; exact ⟨he1, he2⟩)
    (fun u hvu y =>
      let hm := qrfInMissPair_spec dom r (fun h => hvu h.symm) (le_refl _)
      ⟨hm.2.2.1 y, hm.2.2.2 y⟩) x

private def qrfOutNotInPair (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (v : Fin (m + 1)) :=
  saMergeLeafListsData dom (qrfOutLeaves dom r v) (qrfNotInLeaves dom r v)

private def qrfInNotOutPair (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (v : Fin (m + 1)) :=
  saMergeLeafListsData dom (qrfInLeaves dom r v) (qrfNotOutLeaves dom r v)

private def qrfOutInPair (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (v : Fin (m + 1)) :=
  saMergeLeafListsData dom (qrfOutLeaves dom r v) (qrfInLeaves dom r v)

private theorem qrfOutLeaves_inv (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (u : Fin (m + 1)) :
    ∀ ρ ∈ qrfOutLeaves dom r u, NodupKeys ρ ∧ ρ.length ≤ 2 * qd := by
  intro ρ hρ; obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hρ
  have hm := qrfSideFilter_mem dom r u v false true u v _ _ ρ hv; exact ⟨hm.1, hm.2.1⟩

private theorem qrfInLeaves_inv (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (v : Fin (m + 1)) :
    ∀ ρ ∈ qrfInLeaves dom r v, NodupKeys ρ ∧ ρ.length ≤ 2 * qd := by
  intro ρ hρ; obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hρ
  have hm := qrfSideFilter_mem dom r u v false true u v _ _ ρ hu; exact ⟨hm.1, hm.2.1⟩

private theorem qrfNotOutLeaves_inv (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (u : Fin (m + 1)) :
    ∀ ρ ∈ qrfNotOutLeaves dom r u, NodupKeys ρ ∧ ρ.length ≤ 2 * qd := by
  intro ρ hρ; rcases List.mem_append.mp hρ with h1 | h2
  · exact ⟨qrfFilterMap_nd _ (qrfSideAll_nd dom r false u) _ ρ h1,
      le_trans (qrfFilterMap_len _ (qrfSideAll_len dom r false u) _ ρ h1) (show qd ≤ 2 * qd by omega)⟩
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h2
    have hm := qrfSideFilter_mem dom r u v false true u v _ _ ρ hv; exact ⟨hm.1, hm.2.1⟩

private theorem qrfNotInLeaves_inv (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (v : Fin (m + 1)) :
    ∀ ρ ∈ qrfNotInLeaves dom r v, NodupKeys ρ ∧ ρ.length ≤ 2 * qd := by
  intro ρ hρ; rcases List.mem_append.mp hρ with h1 | h2
  · exact ⟨qrfFilterMap_nd _ (qrfSideAll_nd dom r true v) _ ρ h1,
      le_trans (qrfFilterMap_len _ (qrfSideAll_len dom r true v) _ ρ h1) (show qd ≤ 2 * qd by omega)⟩
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h2
    have hm := qrfSideFilter_mem dom r u v true false v u _ _ ρ hu; exact ⟨hm.1, hm.2.1⟩

private theorem qrfMergePair_spec (dom : SAQueryDomain axioms P)
    (ls₁ ls₂ : List (List (P.Q × P.Ans)))
    (h₁ : ∀ ρ ∈ ls₁, NodupKeys ρ ∧ ρ.length ≤ 2 * qd)
    (h₂ : ∀ τ ∈ ls₂, NodupKeys τ ∧ τ.length ≤ 2 * qd) {d : Nat} (hd : 4 * qd ≤ d) :
    let out := saMergeLeafListsData dom ls₁ ls₂
    (∀ σ ∈ out.1, NodupKeys σ ∧ σ.length ≤ d ∧
      ∃ ρ ∈ ls₁, ∃ τ ∈ ls₂, (∀ p ∈ ρ, p ∈ σ) ∧ (∀ p ∈ τ, p ∈ σ)) ∧
    out.2.1.degBound d ∧ out.2.2.degBound d ∧
    (∀ x : Assignment V,
      out.2.1.eval x = pathJuntaSum dom ls₁ x * pathJuntaSum dom ls₂ x - pathJuntaSum dom out.1 x) ∧
    (∀ x : Assignment V,
      out.2.2.eval x = pathJuntaSum dom out.1 x - pathJuntaSum dom ls₁ x * pathJuntaSum dom ls₂ x) := by
  have hsp := saMergeLeafListsData_spec dom ls₁ ls₂ (fun ρ h => (h₁ ρ h).1) (fun τ h => (h₂ τ h).1)
  have hdeg := hsp.2.1 d fun a ha b hb => by have := (h₁ a ha).2; have := (h₂ b hb).2; omega
  refine ⟨fun σ hσ => ?_, hdeg.1, hdeg.2, hsp.2.2.1, hsp.2.2.2⟩
  obtain ⟨hnd, a, ha, b, hb, _, hpa, hpb⟩ := hsp.1 σ hσ
  have := (h₁ a ha).2; have := (h₂ b hb).2; exact ⟨hnd, by omega, a, ha, b, hb, hpa, hpb⟩

private def qrfE3 (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (v : Fin (m + 1)) : SAAlgComb axioms :=
  if v = 0 then SAAlgComb.zero axioms
  else
    let m1 := pathJuntaSumMulComb dom (qrfInPart dom r v).1 (qrfOutLeaves dom r v)
    let m2 := pathJuntaSumMulComb dom (qrfOutPart dom r v).2 (qrfInLeaves dom r v)
    SAAlgComb.add
      (SAAlgComb.add m1 (SAAlgComb.add (qrfOutInPair dom r v).2.1 (qrfOutNotInPair dom r v).2.1))
      (SAAlgComb.add m2 (SAAlgComb.add (qrfOutInPair dom r v).2.2 (qrfInNotOutPair dom r v).2.2))

private def qrfLhsOutNotIn (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (v : Fin (m + 1)) : SAAlgComb axioms :=
  if v = 0 then SAAlgComb.zero axioms
  else SAAlgComb.sumList axioms
    ((qrfOutNotInPair dom r v).1.map fun ρ => SAAlgComb.ofJunta axioms (pathJunta dom ρ))

private theorem qrfLhsOutNotIn_spec (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (v : Fin (m + 1)) :
    (qrfLhsOutNotIn dom r v).degBound (4 * qd + sd + 2) ∧
    ∀ x : Assignment V, (qrfLhsOutNotIn dom r v).eval x =
      if v = 0 then 0 else pathJuntaSum dom (qrfOutNotInPair dom r v).1 x := by
  dsimp only [qrfLhsOutNotIn]; split_ifs
  · exact ⟨SAAlgComb.degBound_zero axioms _, fun _ => rfl⟩
  · exact sum_ofJunta_eval axioms dom (qrfOutNotInPair dom r v).1 (4 * qd + sd + 2) fun σ hσ =>
      (qrfMergePair_spec dom _ _ (qrfOutLeaves_inv dom r v) (qrfNotInLeaves_inv dom r v)
        (by omega : 4 * qd ≤ 4 * qd + sd + 2)).1 σ hσ |>.2.1

private theorem qrfInNotOutSound (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) {v : Fin (m + 1)} (hv0 : v ≠ 0) :
    ∀ σ ∈ (qrfInNotOutPair dom r v).1,
      NodupKeys σ ∧ ∀ f : P.Q → P.Ans, (∀ p ∈ σ, f p.1 = p.2) →
        (sinkOfLineProblem m).Verify (evalQueryMap r.queryMap f) v := by
  intro σ hσ
  obtain ⟨hndσ, _, a, ha, b, hb, hpa, hpb⟩ := (qrfMergePair_spec dom _ _
    (qrfInLeaves_inv dom r v) (qrfNotOutLeaves_inv dom r v) (le_refl (4 * qd))).1 σ hσ
  refine ⟨hndσ, fun f hf => ?_⟩
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp ha
  have huv : u ≠ v := by intro he; subst he; simp [qrfEdgePair, qrfMergeIfNe] at hu
  have he := qrfOutSound dom r huv hu f fun p hp => hf p (hpa p hp)
  have hin_v : lineHasIn (evalQueryMap r.queryMap f) v = true := (lineHasIn_iff _ v).mpr ⟨u, he⟩
  have hno_v := qrfNotOutSound dom r hb f fun p hp => hf p (hpb p hp)
  change sinkOfLineVerify (evalQueryMap r.queryMap f) v = true
  simp only [sinkOfLineVerify, hv0, ↓reduceIte, hin_v, hno_v, Bool.not_false, Bool.and_true]

private theorem qrfZeroNotOutSound (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) :
    ∀ ρ ∈ qrfNotOutLeaves dom r 0,
      NodupKeys ρ ∧ ∀ f : P.Q → P.Ans, (∀ p ∈ ρ, f p.1 = p.2) →
        (sinkOfLineProblem m).Verify (evalQueryMap r.queryMap f) (0 : Fin (m + 1)) := by
  intro ρ hρ; refine ⟨(qrfNotOutLeaves_inv dom r 0 ρ hρ).1, fun f hf => ?_⟩
  have hno := qrfNotOutSound dom r hρ f hf
  change sinkOfLineVerify (evalQueryMap r.queryMap f) 0 = true
  simp only [sinkOfLineVerify, ↓reduceIte, hno, Bool.not_false, Bool.or_true]

private theorem qrfZeroInSound (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) :
    ∀ ρ ∈ qrfInLeaves dom r 0,
      NodupKeys ρ ∧ ∀ f : P.Q → P.Ans, (∀ p ∈ ρ, f p.1 = p.2) →
        (sinkOfLineProblem m).Verify (evalQueryMap r.queryMap f) (0 : Fin (m + 1)) := by
  intro ρ hρ; refine ⟨(qrfInLeaves_inv dom r 0 ρ hρ).1, fun f hf => ?_⟩
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hρ
  have hu0 : u ≠ 0 := by intro he; subst he; simp [qrfEdgePair, qrfMergeIfNe] at hu
  have he := qrfOutSound dom r hu0 hu f hf
  have hin0 : lineHasIn (evalQueryMap r.queryMap f) 0 = true := (lineHasIn_iff _ 0).mpr ⟨u, he⟩
  change sinkOfLineVerify (evalQueryMap r.queryMap f) 0 = true
  simp only [sinkOfLineVerify, ↓reduceIte, hin0, Bool.true_or]

private theorem qrfE3_spec (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (v : Fin (m + 1)) :
    (qrfE3 dom r v).degBound (4 * qd + sd + 2) ∧
    ∀ x : Assignment V, (qrfE3 dom r v).eval x =
      if v = 0 then 0 else
        (pathJuntaSum dom (qrfOutLeaves dom r v) x - pathJuntaSum dom (qrfInLeaves dom r v) x) -
          (pathJuntaSum dom (qrfOutNotInPair dom r v).1 x -
            pathJuntaSum dom (qrfInNotOutPair dom r v).1 x) := by
  dsimp only [qrfE3]; split_ifs with hv0
  · exact ⟨SAAlgComb.degBound_zero axioms _, fun _ => rfl⟩
  · have ho := qrfOutPart_spec dom r v; have hi := qrfInPart_spec dom r v
    have hd : 4 * qd ≤ 4 * qd + sd + 2 := by omega
    have hoi := qrfMergePair_spec dom _ _ (qrfOutLeaves_inv dom r v) (qrfInLeaves_inv dom r v) hd
    have honi := qrfMergePair_spec dom _ _ (qrfOutLeaves_inv dom r v) (qrfNotInLeaves_inv dom r v) hd
    have hino := qrfMergePair_spec dom _ _ (qrfInLeaves_inv dom r v) (qrfNotOutLeaves_inv dom r v) hd
    have hm1_d := pathJuntaSumMulComb_deg dom (qrfOutLeaves dom r v) (qrfInPart dom r v).1
      (fun ρ h => (qrfOutLeaves_inv dom r v ρ h).2) hi.1
    have hm2_d := pathJuntaSumMulComb_deg dom (qrfInLeaves dom r v) (qrfOutPart dom r v).2
      (fun ρ h => (qrfInLeaves_inv dom r v ρ h).2) ho.2.1
    refine ⟨SAAlgComb.degBound_add
        (SAAlgComb.degBound_add (SAAlgComb.degBound_mono (by omega) hm1_d)
          (SAAlgComb.degBound_add hoi.2.1 honi.2.1))
        (SAAlgComb.degBound_add (SAAlgComb.degBound_mono (by omega) hm2_d)
          (SAAlgComb.degBound_add hoi.2.2.1 hino.2.2.1)), fun x => ?_⟩
    dsimp only [qrfOutInPair, qrfOutNotInPair, qrfInNotOutPair]
    rw [SAAlgComb.eval_add, SAAlgComb.eval_add, SAAlgComb.eval_add, SAAlgComb.eval_add,
      SAAlgComb.eval_add, pathJuntaSumMulComb_eval, pathJuntaSumMulComb_eval,
      (hi.2.2 x).1, (ho.2.2 x).2, hoi.2.2.2.1 x, honi.2.2.2.1 x, hoi.2.2.2.2 x, hino.2.2.2.2 x]
    ring

private theorem qrfSumOutEqIn (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) (x : Assignment V) :
    ((List.finRange (m + 1)).map fun u => pathJuntaSum dom (qrfOutLeaves dom r u) x).sum =
      ((List.finRange (m + 1)).map fun v => pathJuntaSum dom (qrfInLeaves dom r v) x).sum := by
  have h1 : ((List.finRange (m + 1)).map fun u => pathJuntaSum dom (qrfOutLeaves dom r u) x).sum =
      ((List.finRange (m + 1)).map fun u =>
        ((List.finRange (m + 1)).map fun v => pathJuntaSum dom (qrfEdgePair dom r u v).1 x).sum).sum := by
    congr 1; apply List.map_congr_left; intro u _
    exact pathJuntaSum_flatMap dom (List.finRange (m + 1)) (fun v => (qrfEdgePair dom r u v).1) x
  have h2 : ((List.finRange (m + 1)).map fun v => pathJuntaSum dom (qrfInLeaves dom r v) x).sum =
      ((List.finRange (m + 1)).map fun v =>
        ((List.finRange (m + 1)).map fun u => pathJuntaSum dom (qrfEdgePair dom r u v).1 x).sum).sum := by
    congr 1; apply List.map_congr_left; intro v _
    exact pathJuntaSum_flatMap dom (List.finRange (m + 1)) (fun u => (qrfEdgePair dom r u v).1) x
  rw [h1, h2, list_sum_sum_swap_int]

private theorem qrfJuntaWeight_bound (dom : SAQueryDomain axioms P) (hnoj : dom.NoJunta)
    (r : QueryReduces qd sd P (sinkOfLineProblem m))
    (lhsNotOut0 lhsIn0 : SAAlgComb axioms)
    (hno0_jw : lhsNotOut0.juntaWeight = 0) (hi0_jw : lhsIn0.juntaWeight = 0)
    (lhsInNotOut : Fin (m + 1) → SAAlgComb axioms)
    (hlhsIn_jw : ∀ v, (lhsInNotOut v).juntaWeight = 0) :
    let vList := List.finRange (m + 1)
    let totalComb := SAAlgComb.add (SAAlgComb.add lhsNotOut0 lhsIn0)
      (SAAlgComb.add (qrfOutPart dom r 0).2
        (SAAlgComb.add (SAAlgComb.sumList axioms (vList.map (qrfLhsOutNotIn dom r)))
          (SAAlgComb.add (SAAlgComb.sumList axioms (vList.map lhsInNotOut))
            (SAAlgComb.sumList axioms (vList.map (qrfE3 dom r))))))
    totalComb.juntaWeight ≤ 5 * (m + 2) ^ 3 * (max dom.ansList.length 2) ^ (4 * qd) := by
  let A := max dom.ansList.length 2
  have hA_pow4 : A ^ (2 * qd) * A ^ (2 * qd) = A ^ (4 * qd) := by rw [← Nat.pow_add]; congr 1; omega
  have hA_le : A ^ qd ≤ A ^ (2 * qd) := Nat.pow_le_pow_right (by omega) (by omega)
  have hdt := fun side w => saDTPartitionData_juntaWeight dom hnoj qd (r.queryMap (side, w)) []
  have hep : ∀ u v, (qrfEdgePair dom r u v).1.length ≤ A ^ (2 * qd) ∧
      (qrfEdgePair dom r u v).2.1.juntaWeight ≤ A ^ (2 * qd) ∧
      (qrfEdgePair dom r u v).2.2.juntaWeight = 0 :=
    fun u v => qrfSideFilter_jw dom hnoj r u v false true u v _ _
  have himp : ∀ u v, (qrfInMissPair dom r u v).1.length ≤ A ^ (2 * qd) ∧
      (qrfInMissPair dom r u v).2.1.juntaWeight ≤ A ^ (2 * qd) ∧
      (qrfInMissPair dom r u v).2.2.juntaWeight = 0 :=
    fun u v => qrfSideFilter_jw dom hnoj r u v true false v u _ _
  have homp : ∀ u v, (qrfOutMissPair dom r u v).1.length ≤ A ^ (2 * qd) ∧
      (qrfOutMissPair dom r u v).2.1.juntaWeight ≤ A ^ (2 * qd) ∧
      (qrfOutMissPair dom r u v).2.2.juntaWeight = 0 :=
    fun u v => qrfSideFilter_jw dom hnoj r u v false true u v _ _
  have houtL : ∀ u, (qrfOutLeaves dom r u).length ≤ (m + 1) * A ^ (2 * qd) := fun u => by
    have hf := qrfListFlatMap_len (List.finRange (m + 1)) (fun v => (qrfEdgePair dom r u v).1)
      (A ^ (2 * qd)) fun v _ => (hep u v).1
    rw [List.length_finRange] at hf; exact hf
  have hinL : ∀ v, (qrfInLeaves dom r v).length ≤ (m + 1) * A ^ (2 * qd) := fun v => by
    have hf := qrfListFlatMap_len (List.finRange (m + 1)) (fun u => (qrfEdgePair dom r u v).1)
      (A ^ (2 * qd)) fun u _ => (hep u v).1
    rw [List.length_finRange] at hf; exact hf
  have hnotInL : ∀ v, (qrfNotInLeaves dom r v).length ≤ (m + 2) * A ^ (2 * qd) := fun v => by
    have hb : (qrfNotBase (qrfSideAll dom r true v) v).length ≤ A ^ qd :=
      qrfFilterMap_card _ _ _ (qrfSideAll_card dom r true v)
    have hf := qrfListFlatMap_len (List.finRange (m + 1)) (fun u => (qrfInMissPair dom r u v).1)
      (A ^ (2 * qd)) fun u _ => (himp u v).1
    rw [List.length_finRange] at hf; dsimp only [qrfNotInLeaves]; rw [List.length_append]
    exact (Nat.add_le_add hb hf).trans ((Nat.add_le_add_right hA_le _).trans_eq (by ring))
  have houtP : ∀ u, (qrfOutPart dom r u).2.juntaWeight = 0 := fun u =>
    qrfSidePartData_neg_jw dom u _ _ (hdt false u).2 _
      (fun v => (hdt true v).2) _ _ (fun v => (hep u v).2.2) (fun v => (homp u v).2.2)
  have hinP : ∀ v, (qrfInPart dom r v).1.juntaWeight ≤ 2 * (m + 1) * A ^ (2 * qd) := fun v =>
    qrfSidePartData_pos_jw dom v _ _ (hdt true v).1 _
      (fun u => (hdt false u).1) _ _ (fun u => (hep u v).2.1) (fun u => (himp u v).2.1)
  have hsum_ofJ : ∀ ls : List (List (P.Q × P.Ans)),
      (SAAlgComb.sumList axioms
        (ls.map fun ρ => SAAlgComb.ofJunta axioms (pathJunta dom ρ))).juntaWeight = ls.length := by
    intro ls; induction ls with | nil => rfl | cons _ _ ih => simp [SAAlgComb.sumList, ih]; omega
  have hmul1 : ∀ {x₁ x₂}, x₁ ≤ (m + 1) * A ^ (2 * qd) → x₂ ≤ (m + 2) * A ^ (2 * qd) →
      x₁ * x₂ ≤ (m + 2) ^ 2 * A ^ (4 * qd) := fun h1 h2 =>
    le_trans (Nat.mul_le_mul h1 h2)
      (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)))
        (le_of_eq (by rw [Nat.pow_two, ← hA_pow4]; ring)))
  have hlhsOut : ∀ v, (qrfLhsOutNotIn dom r v).juntaWeight ≤ (m + 2) ^ 2 * A ^ (4 * qd) := fun v => by
    dsimp only [qrfLhsOutNotIn]; split_ifs
    · exact Nat.zero_le _
    · rw [hsum_ofJ]; exact (saMergeLeafListsData_juntaWeight dom hnoj _ _).1.trans
        (hmul1 (houtL v) (hnotInL v))
  have he3 : ∀ v, (qrfE3 dom r v).juntaWeight ≤ 4 * (m + 2) ^ 2 * A ^ (4 * qd) := fun v => by
    dsimp only [qrfE3]; split_ifs
    · exact Nat.zero_le _
    · have hm1 : (pathJuntaSumMulComb dom (qrfInPart dom r v).1 (qrfOutLeaves dom r v)).juntaWeight ≤
          2 * (m + 2) ^ 2 * A ^ (4 * qd) :=
        le_trans (pathJuntaSumMulComb_juntaWeight dom _ _)
          (le_trans (Nat.mul_le_mul (houtL v) (hinP v))
            (le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right _ 1))
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_add_right _ 1))))
              (le_of_eq (by rw [Nat.pow_two, ← hA_pow4]; ring))))
      have hm2 : (pathJuntaSumMulComb dom (qrfOutPart dom r v).2 (qrfInLeaves dom r v)).juntaWeight = 0 :=
        Nat.eq_zero_of_le_zero (by simpa [houtP v] using
          pathJuntaSumMulComb_juntaWeight dom (qrfInLeaves dom r v) (qrfOutPart dom r v).2)
      have hoi := saMergeLeafListsData_juntaWeight dom hnoj (qrfOutLeaves dom r v) (qrfInLeaves dom r v)
      have honi := saMergeLeafListsData_juntaWeight dom hnoj (qrfOutLeaves dom r v) (qrfNotInLeaves dom r v)
      have hino := saMergeLeafListsData_juntaWeight dom hnoj (qrfInLeaves dom r v) (qrfNotOutLeaves dom r v)
      have hoi1 := hoi.2.1.trans (hmul1 (houtL v)
        ((hinL v).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ 1))))
      have honi1 := honi.2.1.trans (hmul1 (houtL v) (hnotInL v))
      simp only [qrfOutInPair, qrfInNotOutPair, SAAlgComb.juntaWeight_add, hm2, hoi.2.2,
        hino.2.2, Nat.add_zero]
      exact (Nat.add_le_add hm1 (Nat.add_le_add hoi1 honi1)).trans_eq (by ring)
  simp only [SAAlgComb.juntaWeight_add, hno0_jw, hi0_jw, houtP 0, Nat.zero_add,
    SAAlgComb.juntaWeight_sumList, List.map_map]
  have hs1 := qrfListSum_le (List.finRange (m + 1)) (fun v => (qrfLhsOutNotIn dom r v).juntaWeight)
    ((m + 2) ^ 2 * A ^ (4 * qd)) fun v _ => hlhsOut v
  have hs2 : ((List.finRange (m + 1)).map (SAAlgComb.juntaWeight ∘ lhsInNotOut)).sum = 0 := by
    apply List.sum_eq_zero; intro w hw; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw; exact hlhsIn_jw v
  have hs3 := qrfListSum_le (List.finRange (m + 1)) (fun v => (qrfE3 dom r v).juntaWeight)
    (4 * (m + 2) ^ 2 * A ^ (4 * qd)) fun v _ => he3 v
  rw [List.length_finRange] at hs1 hs3
  simp only [Function.comp_def] at hs1 hs2 hs3 ⊢; rw [hs2, Nat.zero_add]
  exact le_trans (Nat.add_le_add hs1 hs3)
    (le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ 1))
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)))
      (le_of_eq (by dsimp only [A]; rw [Nat.pow_succ]; ring)))

private def queryRed_to_sinkOfLine_comb (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) :
    Σ' c : SAAlgComb axioms,
      c.degBound (4 * qd + sd + 2) ∧ (∀ x : Assignment V, c.eval x = -1) ∧
      (dom.NoJunta → c.juntaWeight ≤ 5 * (m + 2) ^ 3 * (max dom.ansList.length 2) ^ (4 * qd)) := by
  let degTotal := 4 * qd + sd + 2
  let lhsInNotOutPair (v : Fin (m + 1)) (hv0 : v ≠ 0) :=
    killBySolMap dom r (v : (sinkOfLineProblem m).Sol)
      (qrfInNotOutPair dom r v).1 (qrfInNotOutSound dom r hv0)
  let lhsInNotOut (v : Fin (m + 1)) : SAAlgComb axioms :=
    if hv0 : v = 0 then SAAlgComb.zero axioms else (lhsInNotOutPair v hv0).1
  let lhsNotOut0Pair := killBySolMap dom r ((0 : Fin (m + 1)) : (sinkOfLineProblem m).Sol)
    (qrfNotOutLeaves dom r 0) (qrfZeroNotOutSound dom r)
  let lhsIn0Pair := killBySolMap dom r ((0 : Fin (m + 1)) : (sinkOfLineProblem m).Sol)
    (qrfInLeaves dom r 0) (qrfZeroInSound dom r)
  let vList := List.finRange (m + 1)
  let totalComb : SAAlgComb axioms :=
    SAAlgComb.add (SAAlgComb.add lhsNotOut0Pair.1 lhsIn0Pair.1)
      (SAAlgComb.add (qrfOutPart dom r 0).2
        (SAAlgComb.add (SAAlgComb.sumList axioms (vList.map (qrfLhsOutNotIn dom r)))
          (SAAlgComb.add (SAAlgComb.sumList axioms (vList.map lhsInNotOut))
            (SAAlgComb.sumList axioms (vList.map (qrfE3 dom r))))))
  have hdeg_total : totalComb.degBound degTotal := by
    refine SAAlgComb.degBound_add (SAAlgComb.degBound_add ?_ ?_)
      (SAAlgComb.degBound_add ?_ (SAAlgComb.degBound_add ?_ (SAAlgComb.degBound_add ?_ ?_)))
    · exact lhsNotOut0Pair.2.1 degTotal fun ρ hρ => by
        have := (qrfNotOutLeaves_inv dom r 0 ρ hρ).2; omega
    · exact lhsIn0Pair.2.1 degTotal fun ρ hρ => by
        have := (qrfInLeaves_inv dom r 0 ρ hρ).2; omega
    · exact SAAlgComb.degBound_mono (by omega) (qrfOutPart_spec dom r 0).2.1
    · refine SAAlgComb.degBound_sumList axioms fun c hc => ?_
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc; exact (qrfLhsOutNotIn_spec dom r v).1
    · refine SAAlgComb.degBound_sumList axioms fun c hc => ?_
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc; dsimp only [lhsInNotOut]; split_ifs with hv0
      · exact SAAlgComb.degBound_zero axioms _
      · exact (lhsInNotOutPair v hv0).2.1 degTotal fun σ hσ =>
          have hm := (qrfMergePair_spec dom _ _ (qrfInLeaves_inv dom r v)
            (qrfNotOutLeaves_inv dom r v) (le_refl (4 * qd))).1 σ hσ
          by have := hm.2.1; omega
    · refine SAAlgComb.degBound_sumList axioms fun c hc => ?_
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc; exact (qrfE3_spec dom r v).1
  refine ⟨totalComb, hdeg_total, ?_, ?_⟩
  · intro x
    have hlhsInNotOut_ev : ∀ v : Fin (m + 1), (lhsInNotOut v).eval x =
        if v = 0 then 0 else - pathJuntaSum dom (qrfInNotOutPair dom r v).1 x := by
      intro v; dsimp only [lhsInNotOut]; split_ifs with hv0
      · rfl
      · exact (lhsInNotOutPair v hv0).2.2 x
    have hsum_combine :
        ((vList.map fun v => (qrfLhsOutNotIn dom r v).eval x).sum +
          ((vList.map fun v => (lhsInNotOut v).eval x).sum +
            (vList.map fun v => (qrfE3 dom r v).eval x).sum)) =
        (vList.map fun v => if v = 0 then 0 else
          pathJuntaSum dom (qrfOutLeaves dom r v) x -
            pathJuntaSum dom (qrfInLeaves dom r v) x).sum := by
      rw [← list_map_add_sum_int, ← list_map_add_sum_int]
      congr 1; apply List.map_congr_left; intro v _
      rw [(qrfLhsOutNotIn_spec dom r v).2 x, hlhsInNotOut_ev v, (qrfE3_spec dom r v).2 x]
      split_ifs <;> omega
    have hsplit_diff :=
      sum_erase_zero_fin vList (List.nodup_finRange _) (List.mem_finRange 0)
        (fun v => pathJuntaSum dom (qrfOutLeaves dom r v) x -
          pathJuntaSum dom (qrfInLeaves dom r v) x)
    rw [list_map_sub_sum_int, qrfSumOutEqIn dom r x, Int.sub_self] at hsplit_diff
    dsimp only [totalComb]
    rw [SAAlgComb.eval_add, SAAlgComb.eval_add, SAAlgComb.eval_add, SAAlgComb.eval_add,
      SAAlgComb.eval_add, SAAlgComb.eval_sumList, SAAlgComb.eval_sumList, SAAlgComb.eval_sumList,
      List.map_map, List.map_map, List.map_map]
    have hno0 := lhsNotOut0Pair.2.2 x; have hi0 := lhsIn0Pair.2.2 x
    have he1 := ((qrfOutPart_spec dom r 0).2.2 x).2
    change lhsNotOut0Pair.1.eval x + lhsIn0Pair.1.eval x +
        ((qrfOutPart dom r 0).2.eval x + ((vList.map fun v => (qrfLhsOutNotIn dom r v).eval x).sum +
          ((vList.map fun v => (lhsInNotOut v).eval x).sum +
            (vList.map fun v => (qrfE3 dom r v).eval x).sum))) = -1
    rw [hsum_combine, hno0, hi0, he1]; omega
  · intro hnoj
    exact qrfJuntaWeight_bound dom hnoj r lhsNotOut0Pair.1 lhsIn0Pair.1
      (killBySolMap_juntaWeight dom hnoj _ _ _ _) (killBySolMap_juntaWeight dom hnoj _ _ _ _)
      lhsInNotOut (fun v => by
        dsimp only [lhsInNotOut]; split_ifs
        · rfl
        · exact killBySolMap_juntaWeight dom hnoj _ _ _ _)

end

end QueryRedHelpers

/-- **BCEIP Generic Static Sherali–Adams Compiler (`PPADS` → `SAPolyProof`):**
Any `QueryReduces qd sd P (sinkOfLineProblem m)` over `dom : SAQueryDomain axioms P` yields
an explicit static `SAPolyProof axioms` of degree at most `4 * qd + sd + 2`. -/
def queryRed_to_sinkOfLine_yields_saPoly {V qd sd m : Nat}
    {axioms : List (MLPoly V)} {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) :
    { π : SAPolyProof axioms // π.degree ≤ 4 * qd + sd + 2 } :=
  let res := queryRed_to_sinkOfLine_comb dom r
  (res.1.toSAPolyProof res.2.1 res.2.2.1)

/-- **Bounded-Weight Generic `PPADS` → `SAPolyProof` Compiler (`denom = 1`):**
When `dom.NoJunta`, the compiled `SAPolyProof axioms` also obeys an explicit polynomial-exponential
upper bound on its total conical junta coefficient sum. -/
def queryRed_to_sinkOfLine_yields_bounded_saPoly {V qd sd m : Nat}
    {axioms : List (MLPoly V)} {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : SAQueryDomain axioms P) (hnoj : dom.NoJunta)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) :
    { π : SAPolyProof axioms // π.degree ≤ 4 * qd + sd + 2 ∧ π.denom = 1 ∧
      (π.juntaTerms.map SAJuntaTerm.coeff).sum ≤
        5 * (m + 2) ^ 3 * (max dom.ansList.length 2) ^ (4 * qd) } :=
  let res := queryRed_to_sinkOfLine_comb dom r
  let πs := res.1.toSAPolyProof res.2.1 res.2.2.1
  ⟨πs.1, πs.2, rfl, by rw [SAAlgComb.toSAPolyProof_juntaWeight]; exact res.2.2.2 hnoj⟩


end PNP.QueryTFNPBridge
