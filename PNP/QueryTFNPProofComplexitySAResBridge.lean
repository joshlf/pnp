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

set_option maxHeartbeats 1600000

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
def saDTPartition {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem} [DecidableEq P.Q]
    (dom : SAQueryDomain axioms P) {Out : Type*} :
    ∀ {d : Nat} (t : QueryDT P.Q P.Ans Out), t.DepthLe d →
      ∀ ρ₀ : List (P.Q × P.Ans),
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
              (pathJunta dom ρ₀).toMLPoly.eval x)
  | 0, .leaf _, _, _ =>
    ⟨(SAAlgComb.zero axioms, SAAlgComb.zero axioms),
      SAAlgComb.degBound_zero axioms _, SAAlgComb.degBound_zero axioms _,
      fun x => by simp [partialLeaves], fun x => by simp [partialLeaves]⟩
  | 0, .branch _ _, ht, _ => False.elim ht
  | _ + 1, .leaf _, _, _ =>
    ⟨(SAAlgComb.zero axioms, SAAlgComb.zero axioms),
      SAAlgComb.degBound_zero axioms _, SAAlgComb.degBound_zero axioms _,
      fun x => by simp [partialLeaves], fun x => by simp [partialLeaves]⟩
  | d + 1, .branch q k, ht, ρ₀ =>
    match hlu : ρ₀.lookup q with
    | some a =>
      let res := saDTPartition dom (k a) (ht a) ρ₀
      ⟨res.1,
        SAAlgComb.degBound_mono (by omega) res.2.1,
        SAAlgComb.degBound_mono (by omega) res.2.2.1,
        fun x => by unfold partialLeaves; rw [hlu]; exact res.2.2.2.1 x,
        fun x => by unfold partialLeaves; rw [hlu]; exact res.2.2.2.2 x⟩
    | none =>
      let stepPos := SAAlgComb.mulJunta (pathJunta dom ρ₀) (dom.partNeg q)
      let stepNeg := SAAlgComb.mulJunta (pathJunta dom ρ₀) (dom.partPos q)
      have hstepPosDeg : stepPos.degBound (ρ₀.length + (d + 1) + 1) := by
        have hj0 := pathJunta_deg_le dom ρ₀
        exact SAAlgComb.degBound_mono (by omega)
          (SAAlgComb.degBound_mulJunta (pathJunta dom ρ₀) (dom.partNegDeg q))
      have hstepNegDeg : stepNeg.degBound (ρ₀.length + (d + 1) + 1) := by
        have hj0 := pathJunta_deg_le dom ρ₀
        exact SAAlgComb.degBound_mono (by omega)
          (SAAlgComb.degBound_mulJunta (pathJunta dom ρ₀) (dom.partPosDeg q))
      let ch := dom.ansList.map fun a => (saDTPartition dom (k a) (ht a) ((q, a) :: ρ₀)).1
      let posComb := SAAlgComb.add stepPos (SAAlgComb.sumList axioms (ch.map Prod.fst))
      let negComb := SAAlgComb.add stepNeg (SAAlgComb.sumList axioms (ch.map Prod.snd))
      have hposDeg : posComb.degBound (ρ₀.length + (d + 1) + 1) := by
        refine SAAlgComb.degBound_add hstepPosDeg (SAAlgComb.degBound_sumList axioms fun c hc => ?_)
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
        have hd := (saDTPartition dom (k a) (ht a) ((q, a) :: ρ₀)).2.1
        simp only [List.length_cons] at hd
        exact SAAlgComb.degBound_mono (by omega) hd
      have hnegDeg : negComb.degBound (ρ₀.length + (d + 1) + 1) := by
        refine SAAlgComb.degBound_add hstepNegDeg (SAAlgComb.degBound_sumList axioms fun c hc => ?_)
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
        have hd := (saDTPartition dom (k a) (ht a) ((q, a) :: ρ₀)).2.2.1
        simp only [List.length_cons] at hd
        exact SAAlgComb.degBound_mono (by omega) hd
      ⟨(posComb, negComb), hposDeg, hnegDeg,
        fun x => by
          unfold partialLeaves
          rw [hlu]
          have hstep : stepPos.eval x =
              (pathJunta dom ρ₀).toMLPoly.eval x -
                (dom.ansList.map fun a => (pathJunta dom ((q, a) :: ρ₀)).toMLPoly.eval x).sum := by
            dsimp only [stepPos]
            rw [SAAlgComb.eval_mulJunta, dom.partNeg_eq q x, Int.mul_sub, Int.mul_one,
              ← list_map_mul_left_sum_int]
            congr 1; congr 1
            apply List.map_congr_left
            intro a _
            rw [eval_pathJunta_cons, Int.mul_comm]
          have hbr : (SAAlgComb.sumList axioms (ch.map Prod.fst)).eval x =
              (dom.ansList.map fun a => (pathJunta dom ((q, a) :: ρ₀)).toMLPoly.eval x).sum -
                ((dom.ansList.flatMap fun a =>
                  partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun lf =>
                  (pathJunta dom lf.1).toMLPoly.eval x).sum := by
            dsimp only [ch]
            rw [SAAlgComb.eval_sumList, List.map_map, List.map_map]
            have hcongr : (dom.ansList.map fun a =>
                ((saDTPartition dom (k a) (ht a) ((q, a) :: ρ₀)).1.1).eval x).sum =
                (dom.ansList.map fun a =>
                  (pathJunta dom ((q, a) :: ρ₀)).toMLPoly.eval x -
                    ((partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun lf =>
                      (pathJunta dom lf.1).toMLPoly.eval x).sum).sum := by
              congr 1; apply List.map_congr_left; intro a _
              exact (saDTPartition dom (k a) (ht a) ((q, a) :: ρ₀)).2.2.2.1 x
            change (dom.ansList.map fun a =>
                ((saDTPartition dom (k a) (ht a) ((q, a) :: ρ₀)).1.1).eval x).sum = _
            rw [hcongr, list_map_sub_sum_int]
            have hflt : ((dom.ansList.flatMap fun a =>
                partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun lf =>
                  (pathJunta dom lf.1).toMLPoly.eval x).sum =
                (dom.ansList.map fun a =>
                  ((partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun lf =>
                    (pathJunta dom lf.1).toMLPoly.eval x).sum).sum :=
              list_sum_flatMap_int dom.ansList _ _
            rw [hflt]
          dsimp only [posComb]
          rw [SAAlgComb.eval_add, hstep, hbr]
          omega,
        fun x => by
          unfold partialLeaves
          rw [hlu]
          have hstep : stepNeg.eval x =
              (dom.ansList.map fun a => (pathJunta dom ((q, a) :: ρ₀)).toMLPoly.eval x).sum -
                (pathJunta dom ρ₀).toMLPoly.eval x := by
            dsimp only [stepNeg]
            rw [SAAlgComb.eval_mulJunta, dom.partPos_eq q x, Int.mul_sub, Int.mul_one,
              ← list_map_mul_left_sum_int]
            congr 1; congr 1
            apply List.map_congr_left
            intro a _
            rw [eval_pathJunta_cons, Int.mul_comm]
          have hbr : (SAAlgComb.sumList axioms (ch.map Prod.snd)).eval x =
              ((dom.ansList.flatMap fun a =>
                partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun lf =>
                (pathJunta dom lf.1).toMLPoly.eval x).sum -
              (dom.ansList.map fun a => (pathJunta dom ((q, a) :: ρ₀)).toMLPoly.eval x).sum := by
            dsimp only [ch]
            rw [SAAlgComb.eval_sumList, List.map_map, List.map_map]
            have hcongr : (dom.ansList.map fun a =>
                ((saDTPartition dom (k a) (ht a) ((q, a) :: ρ₀)).1.2).eval x).sum =
                (dom.ansList.map fun a =>
                  ((partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun lf =>
                    (pathJunta dom lf.1).toMLPoly.eval x).sum -
                    (pathJunta dom ((q, a) :: ρ₀)).toMLPoly.eval x).sum := by
              congr 1; apply List.map_congr_left; intro a _
              exact (saDTPartition dom (k a) (ht a) ((q, a) :: ρ₀)).2.2.2.2 x
            change (dom.ansList.map fun a =>
                ((saDTPartition dom (k a) (ht a) ((q, a) :: ρ₀)).1.2).eval x).sum = _
            rw [hcongr, list_map_sub_sum_int]
            have hflt : ((dom.ansList.flatMap fun a =>
                partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun lf =>
                  (pathJunta dom lf.1).toMLPoly.eval x).sum =
                (dom.ansList.map fun a =>
                  ((partialLeaves dom.ansList (k a) ((q, a) :: ρ₀)).map fun lf =>
                    (pathJunta dom lf.1).toMLPoly.eval x).sum).sum :=
              list_sum_flatMap_int dom.ansList _ _
            rw [hflt]
          dsimp only [negComb]
          rw [SAAlgComb.eval_add, hstep, hbr]
          omega⟩

private theorem saDTPartition_juntaWeight {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} [DecidableEq P.Q] (dom : SAQueryDomain axioms P)
    (hnoj : dom.NoJunta) {Out : Type*} :
    ∀ {d : Nat} (t : QueryDT P.Q P.Ans Out) (ht : t.DepthLe d) (ρ₀ : List (P.Q × P.Ans)),
      (saDTPartition dom t ht ρ₀).1.1.juntaWeight = 0 ∧
      (saDTPartition dom t ht ρ₀).1.2.juntaWeight = 0
  | 0, .leaf _, _, _ => ⟨rfl, rfl⟩
  | 0, .branch _ _, ht, _ => False.elim ht
  | _ + 1, .leaf _, _, _ => ⟨rfl, rfl⟩
  | d + 1, .branch q k, ht, ρ₀ => by
    unfold saDTPartition
    split
    · exact saDTPartition_juntaWeight dom hnoj (k _) (ht _) ρ₀
    · simp only [SAAlgComb.juntaWeight_add, SAAlgComb.juntaWeight_mulJunta,
        SAAlgComb.juntaWeight_sumList, hnoj.partNeg_jw q, hnoj.partPos_jw q, Nat.zero_add,
        List.map_map]
      refine ⟨?_, ?_⟩ <;> apply List.sum_eq_zero <;>
        · intro w hw; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw
          first
          | exact (saDTPartition_juntaWeight dom hnoj (k a) (ht a) ((q, a) :: ρ₀)).1
          | exact (saDTPartition_juntaWeight dom hnoj (k a) (ht a) ((q, a) :: ρ₀)).2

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
private def saMergeRaw {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans] (dom : SAQueryDomain axioms P) :
    List (P.Q × P.Ans) → List (P.Q × P.Ans) →
      Option (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms)
  | [], ρ₂ => (some ρ₂, SAAlgComb.zero axioms, SAAlgComb.zero axioms)
  | (q, a) :: rest, ρ₂ =>
    match eraseQueryRaw q ρ₂ with
    | none =>
      let recRes := saMergeRaw dom rest ρ₂
      match recRes.1 with
      | none =>
        (none, SAAlgComb.mulJunta (dom.litJunta q a) recRes.2.1,
               SAAlgComb.mulJunta (dom.litJunta q a) recRes.2.2)
      | some σ =>
        (some ((q, a) :: σ), SAAlgComb.zero axioms, SAAlgComb.zero axioms)
    | some (a₂, rem) =>
      if haeq : a = a₂ then
        let recRes := saMergeRaw dom rest rem
        match recRes.1 with
        | none =>
          (none, SAAlgComb.mulJunta (dom.litJunta q a) recRes.2.1,
                 SAAlgComb.mulJunta (dom.litJunta q a) recRes.2.2)
        | some σ =>
          (some ((q, a) :: σ), SAAlgComb.zero axioms, SAAlgComb.zero axioms)
      else
        let J := (pathJunta dom rest).mul (pathJunta dom rem)
        (none, SAAlgComb.ofJunta axioms ((J.mul (dom.litJunta q a)).mul (dom.litJunta q a₂)),
               dom.conflictNeg J q a a₂ haeq)

private theorem saMergeRaw_cons_none {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans] (dom : SAQueryDomain axioms P)
    {q : P.Q} {a : P.Ans} {rest ρ₂ : List (P.Q × P.Ans)}
    (her : eraseQueryRaw q ρ₂ = none) :
    saMergeRaw dom ((q, a) :: rest) ρ₂ =
      match (saMergeRaw dom rest ρ₂).1 with
      | none =>
        (none, SAAlgComb.mulJunta (dom.litJunta q a) (saMergeRaw dom rest ρ₂).2.1,
               SAAlgComb.mulJunta (dom.litJunta q a) (saMergeRaw dom rest ρ₂).2.2)
      | some σ =>
        (some ((q, a) :: σ), SAAlgComb.zero axioms, SAAlgComb.zero axioms) := by
  dsimp only [saMergeRaw]
  rw [her]

private theorem saMergeRaw_cons_eq {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans] (dom : SAQueryDomain axioms P)
    {q : P.Q} {a a₂ : P.Ans} {rest ρ₂ rem : List (P.Q × P.Ans)}
    (her : eraseQueryRaw q ρ₂ = some (a₂, rem)) (haeq : a = a₂) :
    saMergeRaw dom ((q, a) :: rest) ρ₂ =
      match (saMergeRaw dom rest rem).1 with
      | none =>
        (none, SAAlgComb.mulJunta (dom.litJunta q a) (saMergeRaw dom rest rem).2.1,
               SAAlgComb.mulJunta (dom.litJunta q a) (saMergeRaw dom rest rem).2.2)
      | some σ =>
        (some ((q, a) :: σ), SAAlgComb.zero axioms, SAAlgComb.zero axioms) := by
  dsimp only [saMergeRaw]
  rw [her]
  dsimp only
  split_ifs
  rfl

private theorem saMergeRaw_cons_ne {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans] (dom : SAQueryDomain axioms P)
    {q : P.Q} {a a₂ : P.Ans} {rest ρ₂ rem : List (P.Q × P.Ans)}
    (her : eraseQueryRaw q ρ₂ = some (a₂, rem)) (hne : a ≠ a₂) :
    saMergeRaw dom ((q, a) :: rest) ρ₂ =
      (none, SAAlgComb.ofJunta axioms
               ((((pathJunta dom rest).mul (pathJunta dom rem)).mul (dom.litJunta q a)).mul
                 (dom.litJunta q a₂)),
             dom.conflictNeg ((pathJunta dom rest).mul (pathJunta dom rem)) q a a₂ hne) := by
  dsimp only [saMergeRaw]
  rw [her]
  dsimp only
  split_ifs
  · contradiction
  · rfl

private theorem saMergeRaw_spec {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans] (dom : SAQueryDomain axioms P) :
    ∀ (ρ₁ ρ₂ : List (P.Q × P.Ans)), NodupKeys ρ₁ → NodupKeys ρ₂ →
      let out := saMergeRaw dom ρ₁ ρ₂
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
  | [], ρ₂, _, hnd₂ => by
    refine ⟨SAAlgComb.degBound_zero axioms _, SAAlgComb.degBound_zero axioms _,
      ⟨hnd₂, by omega, fun _ h => False.elim (List.not_mem_nil h), fun _ h => h,
        fun _ h => Or.inr h, fun _ => rfl, fun _ => rfl, fun x => ?_⟩⟩
    change (pathJunta dom ρ₂).toMLPoly.eval x = (JuntaTerm.one V).toMLPoly.eval x * _
    rw [eval_pathJunta_one, Int.one_mul]
  | (q, a) :: rest, ρ₂, hnd₁, hnd₂ => by
    have hndRest : NodupKeys rest := (List.nodup_cons.mp hnd₁).2
    have hq_not_rest : q ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd₁).1
    cases her : eraseQueryRaw q ρ₂ with
    | none =>
      rw [saMergeRaw_cons_none dom her]
      have hq_not_ρ₂ : q ∉ ρ₂.map Prod.fst := eraseQueryRaw_none her
      have ih := saMergeRaw_spec dom rest ρ₂ hndRest hnd₂
      dsimp only at ih
      cases hrec : (saMergeRaw dom rest ρ₂).1 with
      | none =>
        rw [hrec] at ih
        rcases ih with ⟨hd1, hd2, hev1, hev2⟩
        have hl₁ := dom.litDeg q a
        refine ⟨SAAlgComb.degBound_mono (by simp; omega)
            (SAAlgComb.degBound_mulJunta (dom.litJunta q a) hd1),
          SAAlgComb.degBound_mono (by simp; omega)
            (SAAlgComb.degBound_mulJunta (dom.litJunta q a) hd2),
          ⟨fun x => by
            rw [SAAlgComb.eval_mulJunta, hev1 x, eval_pathJunta_cons, Int.mul_assoc],
          fun x => by
            rw [SAAlgComb.eval_mulJunta, hev2 x, eval_pathJunta_cons, Int.mul_neg, Int.mul_assoc]⟩⟩
      | some σ =>
        rw [hrec] at ih
        rcases ih with ⟨_, _, hndσ, hlenσ, hs1, hs2, hs_mem, _, _, hevσ⟩
        have hq_not_σ : q ∉ σ.map Prod.fst := by
          intro hm
          obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hm
          rcases hs_mem p hp with h1 | h2
          · exact hq_not_rest (List.mem_map.mpr ⟨p, h1, hpf⟩)
          · exact hq_not_ρ₂ (List.mem_map.mpr ⟨p, h2, hpf⟩)
        refine ⟨SAAlgComb.degBound_zero axioms _, SAAlgComb.degBound_zero axioms _,
          ⟨List.nodup_cons.mpr ⟨hq_not_σ, hndσ⟩, by simp; omega,
            fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hr
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hs1 p hr),
            fun p hp => List.mem_cons_of_mem _ (hs2 p hp),
            fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hσ
              · exact Or.inl List.mem_cons_self
              · rcases hs_mem p hσ with h1 | h2
                · exact Or.inl (List.mem_cons_of_mem _ h1)
                · exact Or.inr h2,
            fun _ => rfl, fun _ => rfl,
            fun x => by
              rw [eval_pathJunta_cons, hevσ x, eval_pathJunta_cons, Int.mul_assoc]⟩⟩
    | some pr =>
      rcases pr with ⟨a₂, rem⟩
      rcases eraseQueryRaw_some dom hnd₂ her with
        ⟨hndRem, hq_not_rem, _hmem_a2, hlenRem, hsubRem, horRem, hevRem⟩
      by_cases haeq : a = a₂
      · rw [saMergeRaw_cons_eq dom her haeq]
        have hsq : ∀ x : Assignment V,
            (dom.litJunta q a).toMLPoly.eval x * (dom.litJunta q a₂).toMLPoly.eval x =
              (dom.litJunta q a).toMLPoly.eval x := fun x => by
          subst haeq
          rw [JuntaTerm.toMLPoly_eval]
          cases (dom.litJunta q a).evalBool x <;> simp
        have ih := saMergeRaw_spec dom rest rem hndRest hndRem
        dsimp only at ih
        cases hrec : (saMergeRaw dom rest rem).1 with
        | none =>
          rw [hrec] at ih
          rcases ih with ⟨hd1, hd2, hev1, hev2⟩
          have hl₁ := dom.litDeg q a
          refine ⟨SAAlgComb.degBound_mono (by simp only [List.length_cons]; omega)
              (SAAlgComb.degBound_mulJunta (dom.litJunta q a) hd1),
            SAAlgComb.degBound_mono (by simp only [List.length_cons]; omega)
              (SAAlgComb.degBound_mulJunta (dom.litJunta q a) hd2),
            ⟨fun x => by
              rw [SAAlgComb.eval_mulJunta, hev1 x, eval_pathJunta_cons, hevRem x]
              calc (dom.litJunta q a).toMLPoly.eval x *
                    ((pathJunta dom rest).toMLPoly.eval x * (pathJunta dom rem).toMLPoly.eval x)
                  = ((dom.litJunta q a).toMLPoly.eval x * (pathJunta dom rest).toMLPoly.eval x) *
                      (pathJunta dom rem).toMLPoly.eval x := by ring
                _ = (((dom.litJunta q a).toMLPoly.eval x * (dom.litJunta q a₂).toMLPoly.eval x) *
                      (pathJunta dom rest).toMLPoly.eval x) *
                      (pathJunta dom rem).toMLPoly.eval x := by rw [hsq x]
                _ = _ := by ring,
            fun x => by
              rw [SAAlgComb.eval_mulJunta, hev2 x, eval_pathJunta_cons, hevRem x]
              have hl := hsq x
              calc (dom.litJunta q a).toMLPoly.eval x *
                    (- ((pathJunta dom rest).toMLPoly.eval x * (pathJunta dom rem).toMLPoly.eval x))
                  = - (((dom.litJunta q a).toMLPoly.eval x * (pathJunta dom rest).toMLPoly.eval x) *
                      (pathJunta dom rem).toMLPoly.eval x) := by ring
                _ = - ((((dom.litJunta q a).toMLPoly.eval x * (dom.litJunta q a₂).toMLPoly.eval x) *
                      (pathJunta dom rest).toMLPoly.eval x) *
                      (pathJunta dom rem).toMLPoly.eval x) := by rw [hl]
                _ = _ := by ring⟩⟩
        | some σ =>
          rw [hrec] at ih
          rcases ih with ⟨_, _, hndσ, hlenσ, hs1, hs2, hs_mem, _, _, hevσ⟩
          have hq_not_σ : q ∉ σ.map Prod.fst := by
            intro hm
            obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hm
            rcases hs_mem p hp with h1 | h2
            · exact hq_not_rest (List.mem_map.mpr ⟨p, h1, hpf⟩)
            · exact hq_not_rem (List.mem_map.mpr ⟨p, h2, hpf⟩)
          refine ⟨SAAlgComb.degBound_zero axioms _, SAAlgComb.degBound_zero axioms _,
            ⟨List.nodup_cons.mpr ⟨hq_not_σ, hndσ⟩, by simp; omega,
              fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hr
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hs1 p hr),
              fun p hp => by
                rcases horRem p hp with rfl | hp_rem
                · subst haeq; exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hs2 p hp_rem),
              fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hσ
                · exact Or.inl List.mem_cons_self
                · rcases hs_mem p hσ with h1 | h2
                  · exact Or.inl (List.mem_cons_of_mem _ h1)
                  · exact Or.inr (hsubRem p h2),
              fun _ => rfl, fun _ => rfl,
              fun x => by
                rw [eval_pathJunta_cons, hevσ x, eval_pathJunta_cons, hevRem x]
                calc (dom.litJunta q a).toMLPoly.eval x *
                      ((pathJunta dom rest).toMLPoly.eval x * (pathJunta dom rem).toMLPoly.eval x)
                    = ((dom.litJunta q a).toMLPoly.eval x * (pathJunta dom rest).toMLPoly.eval x) *
                        (pathJunta dom rem).toMLPoly.eval x := by ring
                  _ = (((dom.litJunta q a).toMLPoly.eval x * (dom.litJunta q a₂).toMLPoly.eval x) *
                        (pathJunta dom rest).toMLPoly.eval x) *
                        (pathJunta dom rem).toMLPoly.eval x := by rw [hsq x]
                  _ = _ := by ring⟩⟩
      · rw [saMergeRaw_cons_ne dom her haeq]
        have hJdeg : ((pathJunta dom rest).mul (pathJunta dom rem)).deg ≤ rest.length + rem.length := by
          have hm := JuntaTerm.deg_mul_le (pathJunta dom rest) (pathJunta dom rem)
          have h1 := pathJunta_deg_le dom rest
          have h2 := pathJunta_deg_le dom rem
          omega
        refine ⟨?_, ?_, ⟨fun x => ?_, fun x => ?_⟩⟩
        · apply SAAlgComb.degBound_ofJunta
          have hm1 := JuntaTerm.deg_mul_le
            (((pathJunta dom rest).mul (pathJunta dom rem)).mul (dom.litJunta q a)) (dom.litJunta q a₂)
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

/-- Merge a single `NodupKeys` transcript `ρ` with a list `ls` of `NodupKeys` transcripts,
returning the compatible merges alongside exact `SAAlgComb` difference certificates. -/
private def saMergeOneWithList {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans] (dom : SAQueryDomain axioms P)
    (ρ : List (P.Q × P.Ans)) (hndρ : NodupKeys ρ) :
    ∀ (ls : List (List (P.Q × P.Ans))),
      (∀ τ ∈ ls, NodupKeys τ) →
      Σ' out : List (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms),
        (∀ σ ∈ out.1, NodupKeys σ ∧ (∃ τ ∈ ls, σ.length ≤ ρ.length + τ.length ∧
          (∀ p ∈ ρ, p ∈ σ) ∧ (∀ p ∈ τ, p ∈ σ))) ∧
        (∀ d : Nat, (∀ τ ∈ ls, ρ.length + τ.length ≤ d) →
          out.2.1.degBound d ∧ out.2.2.degBound d) ∧
        (∀ x : Assignment V,
          out.2.1.eval x =
            (pathJunta dom ρ).toMLPoly.eval x * pathJuntaSum dom ls x - pathJuntaSum dom out.1 x) ∧
        (∀ x : Assignment V,
          out.2.2.eval x =
            pathJuntaSum dom out.1 x - (pathJunta dom ρ).toMLPoly.eval x * pathJuntaSum dom ls x)
  | [], _ =>
    ⟨([], SAAlgComb.zero axioms, SAAlgComb.zero axioms),
      fun _ h => False.elim (List.not_mem_nil h),
      fun _ _ => ⟨SAAlgComb.degBound_zero axioms _, SAAlgComb.degBound_zero axioms _⟩,
      fun _ => by simp [pathJuntaSum], fun _ => by simp [pathJuntaSum]⟩
  | τ :: rest, hndLs =>
    let hndτ : NodupKeys τ := hndLs τ List.mem_cons_self
    let hndRest : ∀ τ' ∈ rest, NodupKeys τ' := fun τ' h => hndLs τ' (List.mem_cons_of_mem _ h)
    let m := saMergeRaw dom ρ τ
    let hm := saMergeRaw_spec dom ρ τ hndρ hndτ
    let recRes := saMergeOneWithList dom ρ hndρ rest hndRest
    match hm_opt : m.1 with
    | none =>
      ⟨(recRes.1.1, SAAlgComb.add m.2.1 recRes.1.2.1, SAAlgComb.add m.2.2 recRes.1.2.2),
        fun σ' hσ' => by
          obtain ⟨hndσ, τ', hτ', hlen, hp1, hp2⟩ := recRes.2.1 σ' hσ'
          exact ⟨hndσ, τ', List.mem_cons_of_mem _ hτ', hlen, hp1, hp2⟩,
        fun d hd =>
          have hd_τ : ρ.length + τ.length ≤ d := hd τ List.mem_cons_self
          have hd_r := recRes.2.2.1 d fun τ' h => hd τ' (List.mem_cons_of_mem _ h)
          have hma : m.2.1.degBound (ρ.length + τ.length) ∧ m.2.2.degBound (ρ.length + τ.length) :=
            ⟨hm.1, hm.2.1⟩
          ⟨SAAlgComb.degBound_add (SAAlgComb.degBound_mono hd_τ hma.1) hd_r.1,
           SAAlgComb.degBound_add (SAAlgComb.degBound_mono hd_τ hma.2) hd_r.2⟩,
        fun x => by
          dsimp only
          have hs := hm.2.2; rw [hm_opt] at hs
          rw [SAAlgComb.eval_add, hs.1 x, recRes.2.2.2.1 x, pathJuntaSum_cons dom τ rest x,
            Int.mul_add]
          omega,
        fun x => by
          dsimp only
          have hs := hm.2.2; rw [hm_opt] at hs
          rw [SAAlgComb.eval_add, hs.2 x, recRes.2.2.2.2 x, pathJuntaSum_cons dom τ rest x,
            Int.mul_add]
          omega⟩
    | some σ =>
      ⟨(σ :: recRes.1.1, SAAlgComb.add m.2.1 recRes.1.2.1, SAAlgComb.add m.2.2 recRes.1.2.2),
        fun σ' hσ' => by
          have hs := hm.2.2; rw [hm_opt] at hs
          rcases List.mem_cons.mp hσ' with rfl | hr
          · exact ⟨hs.1, τ, List.mem_cons_self, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
          · obtain ⟨hndσ, τ', hτ', hlen, hp1, hp2⟩ := recRes.2.1 σ' hr
            exact ⟨hndσ, τ', List.mem_cons_of_mem _ hτ', hlen, hp1, hp2⟩,
        fun d hd =>
          have hd_τ : ρ.length + τ.length ≤ d := hd τ List.mem_cons_self
          have hd_r := recRes.2.2.1 d fun τ' h => hd τ' (List.mem_cons_of_mem _ h)
          have hma : m.2.1.degBound (ρ.length + τ.length) ∧ m.2.2.degBound (ρ.length + τ.length) :=
            ⟨hm.1, hm.2.1⟩
          ⟨SAAlgComb.degBound_add (SAAlgComb.degBound_mono hd_τ hma.1) hd_r.1,
           SAAlgComb.degBound_add (SAAlgComb.degBound_mono hd_τ hma.2) hd_r.2⟩,
        fun x => by
          have hs := hm.2.2; rw [hm_opt] at hs
          rw [SAAlgComb.eval_add, hs.2.2.2.2.2.1 x, recRes.2.2.2.1 x,
            pathJuntaSum_cons dom τ rest x, pathJuntaSum_cons dom σ recRes.1.1 x, Int.mul_add]
          have hσ_ev := hs.2.2.2.2.2.2.2 x
          rw [hσ_ev]; omega,
        fun x => by
          have hs := hm.2.2; rw [hm_opt] at hs
          rw [SAAlgComb.eval_add, hs.2.2.2.2.2.2.1 x, recRes.2.2.2.2 x,
            pathJuntaSum_cons dom τ rest x, pathJuntaSum_cons dom σ recRes.1.1 x, Int.mul_add]
          have hσ_ev := hs.2.2.2.2.2.2.2 x
          rw [hσ_ev]; omega⟩

/-- Pairwise compatible merge of two lists of `NodupKeys` transcripts with `SAAlgComb` difference
certificates for `pathJuntaSum ls₁ * pathJuntaSum ls₂ - pathJuntaSum merged` in both signs. -/
def saMergeLeafLists {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans] (dom : SAQueryDomain axioms P) :
    ∀ (ls₁ ls₂ : List (List (P.Q × P.Ans))),
      (∀ ρ ∈ ls₁, NodupKeys ρ) → (∀ τ ∈ ls₂, NodupKeys τ) →
      Σ' out : List (List (P.Q × P.Ans)) × (SAAlgComb axioms × SAAlgComb axioms),
        (∀ σ ∈ out.1, NodupKeys σ ∧ ∃ ρ ∈ ls₁, ∃ τ ∈ ls₂,
          σ.length ≤ ρ.length + τ.length ∧ (∀ p ∈ ρ, p ∈ σ) ∧ (∀ p ∈ τ, p ∈ σ)) ∧
        (∀ d : Nat, (∀ ρ ∈ ls₁, ∀ τ ∈ ls₂, ρ.length + τ.length ≤ d) →
          out.2.1.degBound d ∧ out.2.2.degBound d) ∧
        (∀ x : Assignment V,
          out.2.1.eval x = pathJuntaSum dom ls₁ x * pathJuntaSum dom ls₂ x - pathJuntaSum dom out.1 x) ∧
        (∀ x : Assignment V,
          out.2.2.eval x = pathJuntaSum dom out.1 x - pathJuntaSum dom ls₁ x * pathJuntaSum dom ls₂ x)
  | [], _, _, _ =>
    ⟨([], SAAlgComb.zero axioms, SAAlgComb.zero axioms),
      fun _ h => False.elim (List.not_mem_nil h),
      fun _ _ => ⟨SAAlgComb.degBound_zero axioms _, SAAlgComb.degBound_zero axioms _⟩,
      fun _ => by simp [pathJuntaSum], fun _ => by simp [pathJuntaSum]⟩
  | ρ :: rest, ls₂, hnd₁, hnd₂ =>
    let hndρ : NodupKeys ρ := hnd₁ ρ List.mem_cons_self
    let hndRest : ∀ ρ' ∈ rest, NodupKeys ρ' := fun ρ' h => hnd₁ ρ' (List.mem_cons_of_mem _ h)
    let cur := saMergeOneWithList dom ρ hndρ ls₂ hnd₂
    let tail := saMergeLeafLists dom rest ls₂ hndRest hnd₂
    ⟨(cur.1.1 ++ tail.1.1,
        SAAlgComb.add cur.1.2.1 tail.1.2.1,
        SAAlgComb.add cur.1.2.2 tail.1.2.2),
      fun σ hσ => by
        rcases List.mem_append.mp hσ with hc | ht
        · obtain ⟨hndσ, τ, hτ, hlen, hp1, hp2⟩ := cur.2.1 σ hc
          exact ⟨hndσ, ρ, List.mem_cons_self, τ, hτ, hlen, hp1, hp2⟩
        · obtain ⟨hndσ, ρ', hρ', τ, hτ, hlen, hp1, hp2⟩ := tail.2.1 σ ht
          exact ⟨hndσ, ρ', List.mem_cons_of_mem _ hρ', τ, hτ, hlen, hp1, hp2⟩,
      fun d hd =>
        have hc := cur.2.2.1 d fun τ hτ => hd ρ List.mem_cons_self τ hτ
        have ht := tail.2.2.1 d fun ρ' hρ' τ hτ => hd ρ' (List.mem_cons_of_mem _ hρ') τ hτ
        ⟨SAAlgComb.degBound_add hc.1 ht.1, SAAlgComb.degBound_add hc.2 ht.2⟩,
      fun x => by
        rw [SAAlgComb.eval_add, cur.2.2.2.1 x, tail.2.2.2.1 x, pathJuntaSum_append,
          pathJuntaSum_cons dom ρ rest x, Int.add_mul]
        omega,
      fun x => by
        rw [SAAlgComb.eval_add, cur.2.2.2.2 x, tail.2.2.2.2 x, pathJuntaSum_append,
          pathJuntaSum_cons dom ρ rest x, Int.add_mul]
        omega⟩

private theorem saMergeRaw_juntaWeight {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : SAQueryDomain axioms P) (hnoj : dom.NoJunta) :
    ∀ ρ₁ ρ₂ : List (P.Q × P.Ans),
      (saMergeRaw dom ρ₁ ρ₂).2.1.juntaWeight ≤ 1 ∧ (saMergeRaw dom ρ₁ ρ₂).2.2.juntaWeight = 0
  | [], _ => ⟨by simp [saMergeRaw], by simp [saMergeRaw]⟩
  | (q, a) :: rest, ρ₂ => by
    dsimp only [saMergeRaw]
    cases eraseQueryRaw q ρ₂ with
    | none =>
      have ih := saMergeRaw_juntaWeight dom hnoj rest ρ₂
      cases (saMergeRaw dom rest ρ₂).1 <;> simp [ih.1, ih.2]
    | some pr =>
      by_cases haeq : a = pr.1
      · simp only [haeq, ↓reduceDIte]
        have ih := saMergeRaw_juntaWeight dom hnoj rest pr.2
        cases (saMergeRaw dom rest pr.2).1 <;> simp [ih.1, ih.2]
      · simp [haeq, hnoj.conflictNeg_jw]

private theorem saMergeOneWithList_juntaWeight {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : SAQueryDomain axioms P) (hnoj : dom.NoJunta)
    (ρ : List (P.Q × P.Ans)) (hndρ : NodupKeys ρ) :
    ∀ (ls : List (List (P.Q × P.Ans))) (hndLs : ∀ τ ∈ ls, NodupKeys τ),
      (saMergeOneWithList dom ρ hndρ ls hndLs).1.1.length ≤ ls.length ∧
      (saMergeOneWithList dom ρ hndρ ls hndLs).1.2.1.juntaWeight ≤ ls.length ∧
      (saMergeOneWithList dom ρ hndρ ls hndLs).1.2.2.juntaWeight = 0
  | [], _ => by simp [saMergeOneWithList]
  | τ :: rest, hndLs => by
    dsimp only [saMergeOneWithList]
    have hm := saMergeRaw_juntaWeight dom hnoj ρ τ
    have ih := saMergeOneWithList_juntaWeight dom hnoj ρ hndρ rest
      (fun τ' h => hndLs τ' (List.mem_cons_of_mem _ h))
    split <;> simp only [List.length_cons, SAAlgComb.juntaWeight_add] <;> omega

private theorem saMergeLeafLists_juntaWeight {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : SAQueryDomain axioms P) (hnoj : dom.NoJunta) :
    ∀ (ls₁ ls₂ : List (List (P.Q × P.Ans)))
      (h₁ : ∀ ρ ∈ ls₁, NodupKeys ρ) (h₂ : ∀ τ ∈ ls₂, NodupKeys τ),
      (saMergeLeafLists dom ls₁ ls₂ h₁ h₂).1.1.length ≤ ls₁.length * ls₂.length ∧
      (saMergeLeafLists dom ls₁ ls₂ h₁ h₂).1.2.1.juntaWeight ≤ ls₁.length * ls₂.length ∧
      (saMergeLeafLists dom ls₁ ls₂ h₁ h₂).1.2.2.juntaWeight = 0
  | [], _, _, _ => by simp [saMergeLeafLists]
  | ρ :: rest, ls₂, h₁, h₂ => by
    dsimp only [saMergeLeafLists]
    have hc := saMergeOneWithList_juntaWeight dom hnoj ρ (h₁ ρ List.mem_cons_self) ls₂ h₂
    have ht := saMergeLeafLists_juntaWeight dom hnoj rest ls₂
      (fun r hr => h₁ r (List.mem_cons_of_mem _ hr)) h₂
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

private def pathJuntaSum_mul_comb_pos {V : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
    (dom : SAQueryDomain axioms P) :
    ∀ (ls : List (List (P.Q × P.Ans))) (c : SAAlgComb axioms),
      Σ' res : SAAlgComb axioms,
        (∀ d₁ d₂ : Nat, (∀ ρ ∈ ls, ρ.length ≤ d₁) → c.degBound d₂ → res.degBound (d₁ + d₂)) ∧
        ∀ x : Assignment V, res.eval x = pathJuntaSum dom ls x * c.eval x
  | [], _ =>
    ⟨SAAlgComb.zero axioms, fun _ _ _ _ => SAAlgComb.degBound_zero axioms _,
      fun _ => by simp [pathJuntaSum]⟩
  | ρ :: rest, c =>
    let cur := SAAlgComb.mulJunta (pathJunta dom ρ) c
    let tail := pathJuntaSum_mul_comb_pos dom rest c
    ⟨SAAlgComb.add cur tail.1,
      fun d₁ d₂ hlen hc =>
        have hdρ : (pathJunta dom ρ).deg ≤ d₁ :=
          le_trans (pathJunta_deg_le dom ρ) (hlen ρ List.mem_cons_self)
        have hcur : cur.degBound (d₁ + d₂) :=
          SAAlgComb.degBound_mono (by omega) (SAAlgComb.degBound_mulJunta (pathJunta dom ρ) hc)
        SAAlgComb.degBound_add hcur (tail.2.1 d₁ d₂ (fun r hr => hlen r (List.mem_cons_of_mem _ hr)) hc),
      fun x => by
        rw [SAAlgComb.eval_add, SAAlgComb.eval_mulJunta, tail.2.2 x,
          pathJuntaSum_cons dom ρ rest x, Int.add_mul]⟩

private theorem pathJuntaSum_mul_comb_pos_juntaWeight {V : Nat} {axioms : List (MLPoly V)}
    {P : QueryTFNPProblem} (dom : SAQueryDomain axioms P) :
    ∀ (ls : List (List (P.Q × P.Ans))) (c : SAAlgComb axioms),
      (pathJuntaSum_mul_comb_pos dom ls c).1.juntaWeight ≤ ls.length * c.juntaWeight
  | [], _ => by simp [pathJuntaSum_mul_comb_pos]
  | ρ :: rest, c => by
    dsimp only [pathJuntaSum_mul_comb_pos]
    have ih := pathJuntaSum_mul_comb_pos_juntaWeight dom rest c
    simp only [SAAlgComb.juntaWeight_add, SAAlgComb.juntaWeight_mulJunta, List.length_cons,
      Nat.succ_mul]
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
      (saDTPartition_juntaWeight dom hnoj _ _ ρ).2, killSolMapLvs_juntaWeight dom hnoj,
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

private def queryRed_to_sinkOfLine_comb {V qd sd m : Nat}
    {axioms : List (MLPoly V)} {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : SAQueryDomain axioms P)
    (r : QueryReduces qd sd P (sinkOfLineProblem m)) :
    Σ' c : SAAlgComb axioms,
      c.degBound (4 * qd + sd + 2) ∧ (∀ x : Assignment V, c.eval x = -1) ∧
      (dom.NoJunta → c.juntaWeight ≤ 5 * (m + 2) ^ 3 * (max dom.ansList.length 2) ^ (4 * qd)) := by
  let outTree (u : Fin (m + 1)) : QueryDT P.Q P.Ans (Option (Fin (m + 1))) :=
    r.queryMap (false, u)
  let inTree (v : Fin (m + 1)) : QueryDT P.Q P.Ans (Option (Fin (m + 1))) :=
    r.queryMap (true, v)
  let outAll (u : Fin (m + 1)) : List (List (P.Q × P.Ans) × Option (Fin (m + 1))) :=
    partialLeaves dom.ansList (outTree u) []
  let inAll (v : Fin (m + 1)) : List (List (P.Q × P.Ans) × Option (Fin (m + 1))) :=
    partialLeaves dom.ansList (inTree v) []
  have hndNil : NodupKeys ([] : List (P.Q × P.Ans)) := by simp [NodupKeys]
  have houtAll_nd : ∀ u lf, lf ∈ outAll u → NodupKeys lf.1 :=
    fun u lf hlf => saPartialLeaves_nodupKeys dom (outTree u) hndNil lf hlf
  have hinAll_nd : ∀ v lf, lf ∈ inAll v → NodupKeys lf.1 :=
    fun v lf hlf => saPartialLeaves_nodupKeys dom (inTree v) hndNil lf hlf
  have houtAll_len : ∀ u lf, lf ∈ outAll u → lf.1.length ≤ qd := fun u lf hlf => by
    simpa using saPartialLeaves_length_le dom (outTree u) (r.queryDepth (false, u)) hlf
  have hinAll_len : ∀ v lf, lf ∈ inAll v → lf.1.length ≤ qd := fun v lf hlf => by
    simpa using saPartialLeaves_length_le dom (inTree v) (r.queryDepth (true, v)) hlf
  let outMatch (u v : Fin (m + 1)) : List (List (P.Q × P.Ans)) :=
    ((outAll u).filter fun lf => decide (lf.2 = some v)).map Prod.fst
  let outMiss (u v : Fin (m + 1)) : List (List (P.Q × P.Ans)) :=
    ((outAll u).filter fun lf => !decide (lf.2 = some v)).map Prod.fst
  let notOutBase (u : Fin (m + 1)) : List (List (P.Q × P.Ans)) :=
    ((outAll u).filter fun lf => decide (lf.2 = none ∨ lf.2 = some u)).map Prod.fst
  let inMatch (v u : Fin (m + 1)) : List (List (P.Q × P.Ans)) :=
    ((inAll v).filter fun lf => decide (lf.2 = some u)).map Prod.fst
  let inMiss (v u : Fin (m + 1)) : List (List (P.Q × P.Ans)) :=
    ((inAll v).filter fun lf => !decide (lf.2 = some u)).map Prod.fst
  let notInBase (v : Fin (m + 1)) : List (List (P.Q × P.Ans)) :=
    ((inAll v).filter fun lf => decide (lf.2 = none ∨ lf.2 = some v)).map Prod.fst
  have houtMatch_nd : ∀ u v ρ, ρ ∈ outMatch u v → NodupKeys ρ := fun u v ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ
    exact houtAll_nd u lf (List.mem_filter.mp hlf).1
  have hinMatch_nd : ∀ v u ρ, ρ ∈ inMatch v u → NodupKeys ρ := fun v u ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ
    exact hinAll_nd v lf (List.mem_filter.mp hlf).1
  have hinMiss_nd : ∀ v u ρ, ρ ∈ inMiss v u → NodupKeys ρ := fun v u ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ
    exact hinAll_nd v lf (List.mem_filter.mp hlf).1
  have houtMiss_nd : ∀ u v ρ, ρ ∈ outMiss u v → NodupKeys ρ := fun u v ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ
    exact houtAll_nd u lf (List.mem_filter.mp hlf).1
  have houtMatch_len : ∀ u v ρ, ρ ∈ outMatch u v → ρ.length ≤ qd := fun u v ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ
    exact houtAll_len u lf (List.mem_filter.mp hlf).1
  have hinMatch_len : ∀ v u ρ, ρ ∈ inMatch v u → ρ.length ≤ qd := fun v u ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ
    exact hinAll_len v lf (List.mem_filter.mp hlf).1
  have hinMiss_len : ∀ v u ρ, ρ ∈ inMiss v u → ρ.length ≤ qd := fun v u ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ
    exact hinAll_len v lf (List.mem_filter.mp hlf).1
  have houtMiss_len : ∀ u v ρ, ρ ∈ outMiss u v → ρ.length ≤ qd := fun u v ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ
    exact houtAll_len u lf (List.mem_filter.mp hlf).1
  let edgePair (u v : Fin (m + 1)) :=
    if u = v then
      (([] : List (List (P.Q × P.Ans))), SAAlgComb.zero axioms, SAAlgComb.zero axioms)
    else
      (saMergeLeafLists dom (outMatch u v) (inMatch v u) (houtMatch_nd u v) (hinMatch_nd v u)).1
  let outMissPair (u v : Fin (m + 1)) :=
    if u = v then
      (([] : List (List (P.Q × P.Ans))), SAAlgComb.zero axioms, SAAlgComb.zero axioms)
    else
      (saMergeLeafLists dom (outMatch u v) (inMiss v u) (houtMatch_nd u v) (hinMiss_nd v u)).1
  let inMissPair (u v : Fin (m + 1)) :=
    if u = v then
      (([] : List (List (P.Q × P.Ans))), SAAlgComb.zero axioms, SAAlgComb.zero axioms)
    else
      (saMergeLeafLists dom (inMatch v u) (outMiss u v) (hinMatch_nd v u) (houtMiss_nd u v)).1
  let outLeaves (u : Fin (m + 1)) : List (List (P.Q × P.Ans)) :=
    (List.finRange (m + 1)).flatMap fun v => (edgePair u v).1
  let notOutLeaves (u : Fin (m + 1)) : List (List (P.Q × P.Ans)) :=
    notOutBase u ++ (List.finRange (m + 1)).flatMap fun v => (outMissPair u v).1
  let inLeaves (v : Fin (m + 1)) : List (List (P.Q × P.Ans)) :=
    (List.finRange (m + 1)).flatMap fun u => (edgePair u v).1
  let notInLeaves (v : Fin (m + 1)) : List (List (P.Q × P.Ans)) :=
    notInBase v ++ (List.finRange (m + 1)).flatMap fun u => (inMissPair u v).1
  have hedge_nd : ∀ u v ρ, ρ ∈ (edgePair u v).1 → NodupKeys ρ := fun u v ρ hρ => by
    dsimp only [edgePair] at hρ
    split_ifs at hρ
    · cases hρ
    · exact ((saMergeLeafLists dom (outMatch u v) (inMatch v u)
        (houtMatch_nd u v) (hinMatch_nd v u)).2.1 ρ hρ).1
  have hedge_len : ∀ u v ρ, ρ ∈ (edgePair u v).1 → ρ.length ≤ 2 * qd := fun u v ρ hρ => by
    dsimp only [edgePair] at hρ
    split_ifs at hρ
    · cases hρ
    · obtain ⟨_, a, ha, b, hb, hlen, _, _⟩ := (saMergeLeafLists dom (outMatch u v) (inMatch v u)
        (houtMatch_nd u v) (hinMatch_nd v u)).2.1 ρ hρ
      have h1 := houtMatch_len u v a ha
      have h2 := hinMatch_len v u b hb
      omega
  have houtLeaves_nd : ∀ u ρ, ρ ∈ outLeaves u → NodupKeys ρ := fun u ρ hρ => by
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hρ
    exact hedge_nd u v ρ hv
  have hinLeaves_nd : ∀ v ρ, ρ ∈ inLeaves v → NodupKeys ρ := fun v ρ hρ => by
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hρ
    exact hedge_nd u v ρ hu
  have houtLeaves_len : ∀ u ρ, ρ ∈ outLeaves u → ρ.length ≤ 2 * qd := fun u ρ hρ => by
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hρ
    exact hedge_len u v ρ hv
  have hinLeaves_len : ∀ v ρ, ρ ∈ inLeaves v → ρ.length ≤ 2 * qd := fun v ρ hρ => by
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hρ
    exact hedge_len u v ρ hu
  have hnotOutLeaves_nd : ∀ u ρ, ρ ∈ notOutLeaves u → NodupKeys ρ := fun u ρ hρ => by
    rcases List.mem_append.mp hρ with h1 | h2
    · obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp h1
      exact houtAll_nd u lf (List.mem_filter.mp hlf).1
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h2
      dsimp only [outMissPair] at hv
      split_ifs at hv
      · cases hv
      · exact ((saMergeLeafLists dom (outMatch u v) (inMiss v u)
          (houtMatch_nd u v) (hinMiss_nd v u)).2.1 ρ hv).1
  have hnotOutLeaves_len : ∀ u ρ, ρ ∈ notOutLeaves u → ρ.length ≤ 2 * qd := fun u ρ hρ => by
    rcases List.mem_append.mp hρ with h1 | h2
    · obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp h1
      have hl := houtAll_len u lf (List.mem_filter.mp hlf).1
      omega
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h2
      dsimp only [outMissPair] at hv
      split_ifs at hv
      · cases hv
      · obtain ⟨_, a, ha, b, hb, hlen, _, _⟩ := (saMergeLeafLists dom (outMatch u v) (inMiss v u)
          (houtMatch_nd u v) (hinMiss_nd v u)).2.1 ρ hv
        have h1 := houtMatch_len u v a ha
        have h2 := hinMiss_len v u b hb
        omega
  have hnotInLeaves_nd : ∀ v ρ, ρ ∈ notInLeaves v → NodupKeys ρ := fun v ρ hρ => by
    rcases List.mem_append.mp hρ with h1 | h2
    · obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp h1
      exact hinAll_nd v lf (List.mem_filter.mp hlf).1
    · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h2
      dsimp only [inMissPair] at hu
      split_ifs at hu
      · cases hu
      · exact ((saMergeLeafLists dom (inMatch v u) (outMiss u v)
          (hinMatch_nd v u) (houtMiss_nd u v)).2.1 ρ hu).1
  have hnotInLeaves_len : ∀ v ρ, ρ ∈ notInLeaves v → ρ.length ≤ 2 * qd := fun v ρ hρ => by
    rcases List.mem_append.mp hρ with h1 | h2
    · obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp h1
      have hl := hinAll_len v lf (List.mem_filter.mp hlf).1
      omega
    · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h2
      dsimp only [inMissPair] at hu
      split_ifs at hu
      · cases hu
      · obtain ⟨_, a, ha, b, hb, hlen, _, _⟩ := (saMergeLeafLists dom (inMatch v u) (outMiss u v)
          (hinMatch_nd v u) (houtMiss_nd u v)).2.1 ρ hu
        have h1 := hinMatch_len v u a ha
        have h2 := houtMiss_len u v b hb
        omega
  let outNotInPair (v : Fin (m + 1)) :=
    saMergeLeafLists dom (outLeaves v) (notInLeaves v) (houtLeaves_nd v) (hnotInLeaves_nd v)
  let inNotOutPair (v : Fin (m + 1)) :=
    saMergeLeafLists dom (inLeaves v) (notOutLeaves v) (hinLeaves_nd v) (hnotOutLeaves_nd v)
  let outInPair (v : Fin (m + 1)) :=
    saMergeLeafLists dom (outLeaves v) (inLeaves v) (houtLeaves_nd v) (hinLeaves_nd v)
  -- Soundness of vertex predicates on leaves:
  have houtSound : ∀ {u v ρ}, u ≠ v → ρ ∈ (edgePair u v).1 →
      ∀ f : P.Q → P.Ans, (∀ p ∈ ρ, f p.1 = p.2) →
        lineEdge (evalQueryMap r.queryMap f) u v = true := by
    intro u v ρ huv hρ f hf
    dsimp only [edgePair] at hρ
    rw [ite_eq_right_iff.mpr fun h => absurd h huv] at hρ
    obtain ⟨_, a, ha, b, hb, _, hpa, hpb⟩ := (saMergeLeafLists dom (outMatch u v) (inMatch v u)
      (houtMatch_nd u v) (hinMatch_nd v u)).2.1 ρ hρ
    obtain ⟨⟨lf1, ans1⟩, hlf1, rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨lf2, ans2⟩, hlf2, rfl⟩ := List.mem_map.mp hb
    have h1 := List.mem_filter.mp hlf1
    have h2 := List.mem_filter.mp hlf2
    obtain rfl : ans1 = some v := of_decide_eq_true h1.2
    obtain rfl : ans2 = some u := of_decide_eq_true h2.2
    have hev1 := evalQueryMap_eq_of_mem dom.ansList r.queryMap (false, u) h1.1 hpa f hf
    have hev2 := evalQueryMap_eq_of_mem dom.ansList r.queryMap (true, v) h2.1 hpb f hf
    dsimp only [lineEdge]
    simp only [decide_eq_true_eq]
    exact ⟨huv, hev1, hev2⟩
  have hnotOutSound : ∀ {u ρ}, ρ ∈ notOutLeaves u →
      ∀ f : P.Q → P.Ans, (∀ p ∈ ρ, f p.1 = p.2) →
        lineHasOut (evalQueryMap r.queryMap f) u = false := by
    intro u ρ hρ f hf
    rcases List.mem_append.mp hρ with h1 | h2
    · obtain ⟨⟨lf, ans⟩, hlf, rfl⟩ := List.mem_map.mp h1
      have hm := List.mem_filter.mp hlf
      have hev := evalQueryMap_eq_of_mem dom.ansList r.queryMap (false, u) hm.1 (fun _ h => h) f hf
      have hor : ans = none ∨ ans = some u := of_decide_eq_true hm.2
      simp only [lineHasOut, lineNext, hev]
      rcases hor with rfl | rfl <;> simp
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h2
      dsimp only [outMissPair] at hv
      split_ifs at hv with huv
      · cases hv
      · obtain ⟨_, a, ha, b, hb, _, hpa, hpb⟩ := (saMergeLeafLists dom (outMatch u v) (inMiss v u)
          (houtMatch_nd u v) (hinMiss_nd v u)).2.1 ρ hv
        obtain ⟨⟨lf1, ans1⟩, hlf1, rfl⟩ := List.mem_map.mp ha
        obtain ⟨⟨lf2, ans2⟩, hlf2, rfl⟩ := List.mem_map.mp hb
        have h1f := List.mem_filter.mp hlf1
        have h2f := List.mem_filter.mp hlf2
        obtain rfl : ans1 = some v := of_decide_eq_true h1f.2
        have hne : ans2 ≠ some u := by intro h; simp [h] at h2f
        have hev1 := evalQueryMap_eq_of_mem dom.ansList r.queryMap (false, u) h1f.1 hpa f hf
        have hev2 := evalQueryMap_eq_of_mem dom.ansList r.queryMap (true, v) h2f.1 hpb f hf
        simp only [lineHasOut, lineNext, hev1, hev2]
        simp [huv, hne]
  -- Helper junta-weight bounds before `houtPart` / `hinPart`:
  let A := max dom.ansList.length 2
  have hsum_le : ∀ (xs : List (Fin (m + 1))) (f : Fin (m + 1) → Nat) (B : Nat),
      (∀ x ∈ xs, f x ≤ B) → (xs.map f).sum ≤ xs.length * B := fun xs f B h => by
    induction xs with
    | nil => simp
    | cons x rest ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hx := h x List.mem_cons_self
      have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      omega
  have hflat_le : ∀ {β : Type} (xs : List (Fin (m + 1))) (f : Fin (m + 1) → List β) (B : Nat),
      (∀ x ∈ xs, (f x).length ≤ B) → (xs.flatMap f).length ≤ xs.length * B := fun xs f B h => by
    induction xs with
    | nil => simp
    | cons x rest ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hx := h x List.mem_cons_self
      have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      omega
  have hA_pow2 : A ^ qd * A ^ qd = A ^ (2 * qd) := by rw [← Nat.pow_add, two_mul]
  have hA_pow4 : A ^ (2 * qd) * A ^ (2 * qd) = A ^ (4 * qd) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hA_le : A ^ qd ≤ A ^ (2 * qd) := Nat.pow_le_pow_right (by omega) (by omega)
  have houtAll_len_b : ∀ u, (outAll u).length ≤ A ^ qd := fun u =>
    partialLeaves_length_le_pow dom.ansList (outTree u) (r.queryDepth (false, u)) []
  have hinAll_len_b : ∀ v, (inAll v).length ≤ A ^ qd := fun v =>
    partialLeaves_length_le_pow dom.ansList (inTree v) (r.queryDepth (true, v)) []
  have hfilt_le : ∀ {α β : Type} (l : List α) (p : α → Bool) (g : α → β) (B : Nat),
      l.length ≤ B → ((l.filter p).map g).length ≤ B := fun l p g B h => by
    rw [List.length_map]; exact le_trans (List.length_filter_le _ _) h
  have hep_jw : dom.NoJunta → ∀ u v, (edgePair u v).1.length ≤ A ^ (2 * qd) ∧
      (edgePair u v).2.1.juntaWeight ≤ A ^ (2 * qd) ∧ (edgePair u v).2.2.juntaWeight = 0 := by
    intro hnoj u v; dsimp only [edgePair]; split_ifs
    · exact ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
    · have hm := saMergeLeafLists_juntaWeight dom hnoj (outMatch u v) (inMatch v u)
        (houtMatch_nd u v) (hinMatch_nd v u)
      have hm1 : (outMatch u v).length * (inMatch v u).length ≤ A ^ (2 * qd) := by
        rw [← hA_pow2]
        exact Nat.mul_le_mul (hfilt_le _ _ _ _ (houtAll_len_b u)) (hfilt_le _ _ _ _ (hinAll_len_b v))
      exact ⟨le_trans hm.1 hm1, le_trans hm.2.1 hm1, hm.2.2⟩
  have homp_jw : dom.NoJunta → ∀ u v, (outMissPair u v).1.length ≤ A ^ (2 * qd) ∧
      (outMissPair u v).2.1.juntaWeight ≤ A ^ (2 * qd) ∧ (outMissPair u v).2.2.juntaWeight = 0 := by
    intro hnoj u v; dsimp only [outMissPair]; split_ifs
    · exact ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
    · have hm := saMergeLeafLists_juntaWeight dom hnoj (outMatch u v) (inMiss v u)
        (houtMatch_nd u v) (hinMiss_nd v u)
      have hm1 : (outMatch u v).length * (inMiss v u).length ≤ A ^ (2 * qd) := by
        rw [← hA_pow2]
        exact Nat.mul_le_mul (hfilt_le _ _ _ _ (houtAll_len_b u)) (hfilt_le _ _ _ _ (hinAll_len_b v))
      exact ⟨le_trans hm.1 hm1, le_trans hm.2.1 hm1, hm.2.2⟩
  have himp_jw : dom.NoJunta → ∀ u v, (inMissPair u v).1.length ≤ A ^ (2 * qd) ∧
      (inMissPair u v).2.1.juntaWeight ≤ A ^ (2 * qd) ∧ (inMissPair u v).2.2.juntaWeight = 0 := by
    intro hnoj u v; dsimp only [inMissPair]; split_ifs
    · exact ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
    · have hm := saMergeLeafLists_juntaWeight dom hnoj (inMatch v u) (outMiss u v)
        (hinMatch_nd v u) (houtMiss_nd u v)
      have hm1 : (inMatch v u).length * (outMiss u v).length ≤ A ^ (2 * qd) := by
        rw [← hA_pow2]
        exact Nat.mul_le_mul (hfilt_le _ _ _ _ (hinAll_len_b v)) (hfilt_le _ _ _ _ (houtAll_len_b u))
      exact ⟨le_trans hm.1 hm1, le_trans hm.2.1 hm1, hm.2.2⟩
  -- Partition of unity certificates `1 - (Out + NotOut)` and `1 - (In + NotIn)`:
  have houtPart : ∀ u : Fin (m + 1),
      Σ' p : SAAlgComb axioms × SAAlgComb axioms,
        p.1.degBound (2 * qd + 1) ∧ p.2.degBound (2 * qd + 1) ∧
        (∀ x : Assignment V, p.1.eval x = 1 - (pathJuntaSum dom (outLeaves u) x +
          pathJuntaSum dom (notOutLeaves u) x)) ∧
        (∀ x : Assignment V, p.2.eval x = (pathJuntaSum dom (outLeaves u) x +
          pathJuntaSum dom (notOutLeaves u) x) - 1) ∧
        (dom.NoJunta → p.2.juntaWeight = 0) := fun u =>
    let pOut := saDTPartition dom (outTree u) (r.queryDepth (false, u)) []
    let perV_pos (v : Fin (m + 1)) : SAAlgComb axioms :=
      if _huv : u = v then SAAlgComb.zero axioms
      else
        let pIn := saDTPartition dom (inTree v) (r.queryDepth (true, v)) []
        let mul1 := pathJuntaSum_mul_comb_pos dom (outMatch u v) pIn.1.1
        let ep := edgePair u v
        let mp := outMissPair u v
        SAAlgComb.add mul1.1 (SAAlgComb.add ep.2.1 mp.2.1)
    let perV_neg (v : Fin (m + 1)) : SAAlgComb axioms :=
      if _huv : u = v then SAAlgComb.zero axioms
      else
        let pIn := saDTPartition dom (inTree v) (r.queryDepth (true, v)) []
        let mul2 := pathJuntaSum_mul_comb_pos dom (outMatch u v) pIn.1.2
        let ep := edgePair u v
        let mp := outMissPair u v
        SAAlgComb.add mul2.1 (SAAlgComb.add ep.2.2 mp.2.2)
    let sumPos := SAAlgComb.sumList axioms ((List.finRange (m + 1)).map perV_pos)
    let sumNeg := SAAlgComb.sumList axioms ((List.finRange (m + 1)).map perV_neg)
    ⟨(SAAlgComb.add pOut.1.1 sumPos, SAAlgComb.add pOut.1.2 sumNeg),
      by
        refine SAAlgComb.degBound_add
          (SAAlgComb.degBound_mono (by simp only [List.length_nil, Nat.zero_add]; omega) pOut.2.1) ?_
        refine SAAlgComb.degBound_sumList axioms fun c hc => ?_
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [perV_pos]
        split_ifs with huv
        · exact SAAlgComb.degBound_zero axioms _
        · refine SAAlgComb.degBound_add ?_ (SAAlgComb.degBound_add ?_ ?_)
          · exact SAAlgComb.degBound_mono (by omega)
              ((pathJuntaSum_mul_comb_pos dom _ _).2.1 qd (qd + 1)
                (houtMatch_len u v)
                (SAAlgComb.degBound_mono (by simp only [List.length_nil, Nat.zero_add]; omega)
                  (saDTPartition dom (inTree v) (r.queryDepth (true, v)) []).2.1))
          · have hml := (saMergeLeafLists dom (outMatch u v) (inMatch v u)
              (houtMatch_nd u v) (hinMatch_nd v u)).2.2.1 (2 * qd + 1)
              fun a ha b hb => by have := houtMatch_len u v a ha; have := hinMatch_len v u b hb; omega
            have hep_ite : edgePair u v = (saMergeLeafLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).1 := by
              dsimp only [edgePair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            rw [congrArg (fun p => p.2.1) hep_ite]; exact hml.1
          · have hml := (saMergeLeafLists dom (outMatch u v) (inMiss v u)
              (houtMatch_nd u v) (hinMiss_nd v u)).2.2.1 (2 * qd + 1)
              fun a ha b hb => by have := houtMatch_len u v a ha; have := hinMiss_len v u b hb; omega
            have hmp_ite : outMissPair u v = (saMergeLeafLists dom (outMatch u v) (inMiss v u)
                (houtMatch_nd u v) (hinMiss_nd v u)).1 := by
              dsimp only [outMissPair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            rw [congrArg (fun p => p.2.1) hmp_ite]; exact hml.1,
      by
        refine SAAlgComb.degBound_add
          (SAAlgComb.degBound_mono (by simp only [List.length_nil, Nat.zero_add]; omega) pOut.2.2.1) ?_
        refine SAAlgComb.degBound_sumList axioms fun c hc => ?_
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [perV_neg]
        split_ifs with huv
        · exact SAAlgComb.degBound_zero axioms _
        · refine SAAlgComb.degBound_add ?_ (SAAlgComb.degBound_add ?_ ?_)
          · exact SAAlgComb.degBound_mono (by omega)
              ((pathJuntaSum_mul_comb_pos dom _ _).2.1 qd (qd + 1)
                (houtMatch_len u v)
                (SAAlgComb.degBound_mono (by simp only [List.length_nil, Nat.zero_add]; omega)
                  (saDTPartition dom (inTree v) (r.queryDepth (true, v)) []).2.2.1))
          · have hml := (saMergeLeafLists dom (outMatch u v) (inMatch v u)
              (houtMatch_nd u v) (hinMatch_nd v u)).2.2.1 (2 * qd + 1)
              fun a ha b hb => by have := houtMatch_len u v a ha; have := hinMatch_len v u b hb; omega
            have hep_ite : edgePair u v = (saMergeLeafLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).1 := by
              dsimp only [edgePair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            rw [congrArg (fun p => p.2.2) hep_ite]; exact hml.2
          · have hml := (saMergeLeafLists dom (outMatch u v) (inMiss v u)
              (houtMatch_nd u v) (hinMiss_nd v u)).2.2.1 (2 * qd + 1)
              fun a ha b hb => by have := houtMatch_len u v a ha; have := hinMiss_len v u b hb; omega
            have hmp_ite : outMissPair u v = (saMergeLeafLists dom (outMatch u v) (inMiss v u)
                (houtMatch_nd u v) (hinMiss_nd v u)).1 := by
              dsimp only [outMissPair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            rw [congrArg (fun p => p.2.2) hmp_ite]; exact hml.2,
      fun x => by
        rw [SAAlgComb.eval_add, pOut.2.2.2.1 x, eval_pathJunta_nil dom x]
        have hpartIn : ∀ v : Fin (m + 1),
            ((partialLeaves dom.ansList (inTree v) []).map fun lf =>
                (pathJunta dom lf.1).toMLPoly.eval x).sum =
              pathJuntaSum dom (inMatch v u) x + pathJuntaSum dom (inMiss v u) x := by
          intro v
          have hp := (sum_filter_partition_int (inAll v) (fun lf => decide (lf.2 = some u))
            (fun lf => (pathJunta dom lf.1).toMLPoly.eval x)).symm
          dsimp only [inAll] at hp
          dsimp only [inMatch, inMiss, pathJuntaSum, inAll]
          rw [List.map_map, List.map_map]
          exact hp
        have hperV : ∀ v ∈ List.finRange (m + 1), (perV_pos v).eval x =
            (if v = u then 0 else pathJuntaSum dom (outMatch u v) x) -
              (pathJuntaSum dom (edgePair u v).1 x + pathJuntaSum dom (outMissPair u v).1 x) := by
          intro v _
          dsimp only [perV_pos]
          by_cases huv : u = v
          · have hvu : v = u := huv.symm
            subst huv
            simp [edgePair, outMissPair, pathJuntaSum]
          · have hvu : ¬ (v = u) := fun h => huv h.symm
            have hite_vu : (if v = u then (0 : Int) else pathJuntaSum dom (outMatch u v) x) =
                pathJuntaSum dom (outMatch u v) x := ite_eq_right_iff.mpr fun h => absurd h hvu
            have hep_ite : edgePair u v = (saMergeLeafLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).1 := by
              dsimp only [edgePair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            have hmp_ite : outMissPair u v = (saMergeLeafLists dom (outMatch u v) (inMiss v u)
                (houtMatch_nd u v) (hinMiss_nd v u)).1 := by
              dsimp only [outMissPair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            rw [dite_eq_right_iff.mpr fun h => absurd h huv,
              SAAlgComb.eval_add, SAAlgComb.eval_add,
              (pathJuntaSum_mul_comb_pos dom _ _).2.2 x,
              (saDTPartition dom (inTree v) (r.queryDepth (true, v)) []).2.2.2.1 x,
              eval_pathJunta_nil dom x, hpartIn v,
              congrArg (fun p => p.2.1) hep_ite, congrArg (fun p => p.2.1) hmp_ite,
              congrArg Prod.fst hep_ite, congrArg Prod.fst hmp_ite,
              (saMergeLeafLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).2.2.2.1 x,
              (saMergeLeafLists dom (outMatch u v) (inMiss v u)
                (houtMatch_nd u v) (hinMiss_nd v u)).2.2.2.1 x,
              hite_vu]
            ring
        have hsumPos : sumPos.eval x =
            ((List.finRange (m + 1)).map fun v =>
              if v = u then 0 else pathJuntaSum dom (outMatch u v) x).sum -
              (pathJuntaSum dom (outLeaves u) x +
                pathJuntaSum dom ((List.finRange (m + 1)).flatMap fun v => (outMissPair u v).1) x) := by
          dsimp only [sumPos]
          rw [SAAlgComb.eval_sumList, List.map_map]
          have hcg : ((List.finRange (m + 1)).map (fun v => (perV_pos v).eval x)).sum =
              ((List.finRange (m + 1)).map fun v =>
                (if v = u then 0 else pathJuntaSum dom (outMatch u v) x) -
                  (pathJuntaSum dom (edgePair u v).1 x +
                    pathJuntaSum dom (outMissPair u v).1 x)).sum := by
            congr 1; apply List.map_congr_left; intro v hv; exact hperV v hv
          change ((List.finRange (m + 1)).map fun v => (perV_pos v).eval x).sum = _
          rw [hcg, list_map_sub_sum_int, list_map_add_sum_int,
            ← pathJuntaSum_flatMap dom (List.finRange (m + 1)) (fun v => (edgePair u v).1) x,
            ← pathJuntaSum_flatMap dom (List.finRange (m + 1)) (fun v => (outMissPair u v).1) x]
        rw [hsumPos, pathJuntaSum_append]
        have htot := sum_finRange_filter_eq_sum (outAll u) (fun ρ => (pathJunta dom ρ).toMLPoly.eval x) u
        have hout_eq : ((outAll u).map fun lf => (pathJunta dom lf.1).toMLPoly.eval x).sum =
            ((List.finRange (m + 1)).map fun v =>
              if v = u then 0 else pathJuntaSum dom (outMatch u v) x).sum +
              pathJuntaSum dom (notOutBase u) x := by
          dsimp only [outMatch, notOutBase, pathJuntaSum]
          rw [List.map_map]
          have hm : ∀ v : Fin (m + 1),
              (List.map (fun ρ => (pathJunta dom ρ).toMLPoly.eval x)
                (List.map Prod.fst (List.filter (fun lf => decide (lf.2 = some v)) (outAll u)))).sum =
              (List.map (fun lf => (pathJunta dom lf.1).toMLPoly.eval x)
                (List.filter (fun lf => decide (lf.2 = some v)) (outAll u))).sum :=
            fun v => by rw [List.map_map]; rfl
          simp_rw [hm]
          exact htot.symm
        change 1 - ((outAll u).map fun lf => (pathJunta dom lf.1).toMLPoly.eval x).sum + _ = _
        rw [hout_eq]
        omega,
      fun x => by
        rw [SAAlgComb.eval_add, pOut.2.2.2.2 x, eval_pathJunta_nil dom x]
        have hpartIn : ∀ v : Fin (m + 1),
            ((partialLeaves dom.ansList (inTree v) []).map fun lf =>
                (pathJunta dom lf.1).toMLPoly.eval x).sum =
              pathJuntaSum dom (inMatch v u) x + pathJuntaSum dom (inMiss v u) x := by
          intro v
          have hp := (sum_filter_partition_int (inAll v) (fun lf => decide (lf.2 = some u))
            (fun lf => (pathJunta dom lf.1).toMLPoly.eval x)).symm
          dsimp only [inAll] at hp
          dsimp only [inMatch, inMiss, pathJuntaSum, inAll]
          rw [List.map_map, List.map_map]
          exact hp
        have hperV : ∀ v ∈ List.finRange (m + 1), (perV_neg v).eval x =
            (pathJuntaSum dom (edgePair u v).1 x + pathJuntaSum dom (outMissPair u v).1 x) -
              (if v = u then 0 else pathJuntaSum dom (outMatch u v) x) := by
          intro v _
          dsimp only [perV_neg]
          by_cases huv : u = v
          · have hvu : v = u := huv.symm
            subst huv
            simp [edgePair, outMissPair, pathJuntaSum]
          · have hvu : ¬ (v = u) := fun h => huv h.symm
            have hite_vu : (if v = u then (0 : Int) else pathJuntaSum dom (outMatch u v) x) =
                pathJuntaSum dom (outMatch u v) x := ite_eq_right_iff.mpr fun h => absurd h hvu
            have hep_ite : edgePair u v = (saMergeLeafLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).1 := by
              dsimp only [edgePair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            have hmp_ite : outMissPair u v = (saMergeLeafLists dom (outMatch u v) (inMiss v u)
                (houtMatch_nd u v) (hinMiss_nd v u)).1 := by
              dsimp only [outMissPair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            rw [dite_eq_right_iff.mpr fun h => absurd h huv,
              SAAlgComb.eval_add, SAAlgComb.eval_add,
              (pathJuntaSum_mul_comb_pos dom _ _).2.2 x,
              (saDTPartition dom (inTree v) (r.queryDepth (true, v)) []).2.2.2.2 x,
              eval_pathJunta_nil dom x, hpartIn v,
              congrArg (fun p => p.2.2) hep_ite, congrArg (fun p => p.2.2) hmp_ite,
              congrArg Prod.fst hep_ite, congrArg Prod.fst hmp_ite,
              (saMergeLeafLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).2.2.2.2 x,
              (saMergeLeafLists dom (outMatch u v) (inMiss v u)
                (houtMatch_nd u v) (hinMiss_nd v u)).2.2.2.2 x,
              hite_vu]
            ring
        have hsumNeg : sumNeg.eval x =
            (pathJuntaSum dom (outLeaves u) x +
              pathJuntaSum dom ((List.finRange (m + 1)).flatMap fun v => (outMissPair u v).1) x) -
            ((List.finRange (m + 1)).map fun v =>
              if v = u then 0 else pathJuntaSum dom (outMatch u v) x).sum := by
          dsimp only [sumNeg]
          rw [SAAlgComb.eval_sumList, List.map_map]
          have hcg : ((List.finRange (m + 1)).map (fun v => (perV_neg v).eval x)).sum =
              ((List.finRange (m + 1)).map fun v =>
                (pathJuntaSum dom (edgePair u v).1 x + pathJuntaSum dom (outMissPair u v).1 x) -
                  (if v = u then 0 else pathJuntaSum dom (outMatch u v) x)).sum := by
            congr 1; apply List.map_congr_left; intro v hv; exact hperV v hv
          change ((List.finRange (m + 1)).map fun v => (perV_neg v).eval x).sum = _
          rw [hcg, list_map_sub_sum_int, list_map_add_sum_int,
            ← pathJuntaSum_flatMap dom (List.finRange (m + 1)) (fun v => (edgePair u v).1) x,
            ← pathJuntaSum_flatMap dom (List.finRange (m + 1)) (fun v => (outMissPair u v).1) x]
        rw [hsumNeg, pathJuntaSum_append]
        have htot := sum_finRange_filter_eq_sum (outAll u) (fun ρ => (pathJunta dom ρ).toMLPoly.eval x) u
        have hout_eq : ((outAll u).map fun lf => (pathJunta dom lf.1).toMLPoly.eval x).sum =
            ((List.finRange (m + 1)).map fun v =>
              if v = u then 0 else pathJuntaSum dom (outMatch u v) x).sum +
              pathJuntaSum dom (notOutBase u) x := by
          dsimp only [outMatch, notOutBase, pathJuntaSum]
          rw [List.map_map]
          have hm : ∀ v : Fin (m + 1),
              (List.map (fun ρ => (pathJunta dom ρ).toMLPoly.eval x)
                (List.map Prod.fst (List.filter (fun lf => decide (lf.2 = some v)) (outAll u)))).sum =
              (List.map (fun lf => (pathJunta dom lf.1).toMLPoly.eval x)
                (List.filter (fun lf => decide (lf.2 = some v)) (outAll u))).sum :=
            fun v => by rw [List.map_map]; rfl
          simp_rw [hm]
          exact htot.symm
        change ((outAll u).map fun lf => (pathJunta dom lf.1).toMLPoly.eval x).sum - 1 + _ = _
        rw [hout_eq]
        omega,
      fun hnoj => by
        have hpOut_jw : pOut.1.2.juntaWeight = 0 :=
          (saDTPartition_juntaWeight dom hnoj (outTree u)
            (r.queryDepth ((false, u) : (sinkOfLineProblem m).Q)) []).2
        dsimp only [sumNeg]
        rw [SAAlgComb.juntaWeight_add, hpOut_jw,
          SAAlgComb.juntaWeight_sumList, List.map_map, Nat.zero_add]
        apply List.sum_eq_zero; intro w hw; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
        dsimp only [Function.comp_def, perV_neg]; split_ifs
        · rfl
        · simp only [SAAlgComb.juntaWeight_add]
          have hm := pathJuntaSum_mul_comb_pos_juntaWeight dom (outMatch u v)
            (saDTPartition dom (inTree v)
              (r.queryDepth ((true, v) : (sinkOfLineProblem m).Q)) []).1.2
          have hpIn_jw : (saDTPartition dom (inTree v)
              (r.queryDepth ((true, v) : (sinkOfLineProblem m).Q)) []).1.2.juntaWeight = 0 :=
            (saDTPartition_juntaWeight dom hnoj (inTree v)
              (r.queryDepth ((true, v) : (sinkOfLineProblem m).Q)) []).2
          rw [hpIn_jw, Nat.mul_zero] at hm
          rw [(hep_jw hnoj u v).2.2, (homp_jw hnoj u v).2.2]; omega⟩
  have hinPart : ∀ v : Fin (m + 1),
      Σ' p : SAAlgComb axioms × SAAlgComb axioms,
        p.1.degBound (2 * qd + 1) ∧ p.2.degBound (2 * qd + 1) ∧
        (∀ x : Assignment V, p.1.eval x = 1 - (pathJuntaSum dom (inLeaves v) x +
          pathJuntaSum dom (notInLeaves v) x)) ∧
        (∀ x : Assignment V, p.2.eval x = (pathJuntaSum dom (inLeaves v) x +
          pathJuntaSum dom (notInLeaves v) x) - 1) ∧
        (dom.NoJunta → p.1.juntaWeight ≤ 2 * (m + 1) * A ^ (2 * qd)) := fun v =>
    let pIn := saDTPartition dom (inTree v) (r.queryDepth (true, v)) []
    let perU_pos (u : Fin (m + 1)) : SAAlgComb axioms :=
      if _huv : u = v then SAAlgComb.zero axioms
      else
        let pOut := saDTPartition dom (outTree u) (r.queryDepth (false, u)) []
        let mul1 := pathJuntaSum_mul_comb_pos dom (inMatch v u) pOut.1.1
        let ep := edgePair u v
        let mp := inMissPair u v
        SAAlgComb.add mul1.1 (SAAlgComb.add ep.2.1 mp.2.1)
    let perU_neg (u : Fin (m + 1)) : SAAlgComb axioms :=
      if _huv : u = v then SAAlgComb.zero axioms
      else
        let pOut := saDTPartition dom (outTree u) (r.queryDepth (false, u)) []
        let mul2 := pathJuntaSum_mul_comb_pos dom (inMatch v u) pOut.1.2
        let ep := edgePair u v
        let mp := inMissPair u v
        SAAlgComb.add mul2.1 (SAAlgComb.add ep.2.2 mp.2.2)
    let sumPos := SAAlgComb.sumList axioms ((List.finRange (m + 1)).map perU_pos)
    let sumNeg := SAAlgComb.sumList axioms ((List.finRange (m + 1)).map perU_neg)
    ⟨(SAAlgComb.add pIn.1.1 sumPos, SAAlgComb.add pIn.1.2 sumNeg),
      by
        refine SAAlgComb.degBound_add
          (SAAlgComb.degBound_mono (by simp only [List.length_nil, Nat.zero_add]; omega) pIn.2.1) ?_
        refine SAAlgComb.degBound_sumList axioms fun c hc => ?_
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [perU_pos]
        split_ifs with huv
        · exact SAAlgComb.degBound_zero axioms _
        · refine SAAlgComb.degBound_add ?_ (SAAlgComb.degBound_add ?_ ?_)
          · exact SAAlgComb.degBound_mono (by omega)
              ((pathJuntaSum_mul_comb_pos dom _ _).2.1 qd (qd + 1)
                (hinMatch_len v u)
                (SAAlgComb.degBound_mono (by simp only [List.length_nil, Nat.zero_add]; omega)
                  (saDTPartition dom (outTree u) (r.queryDepth (false, u)) []).2.1))
          · have hml := (saMergeLeafLists dom (outMatch u v) (inMatch v u)
              (houtMatch_nd u v) (hinMatch_nd v u)).2.2.1 (2 * qd + 1)
              fun a ha b hb => by have := houtMatch_len u v a ha; have := hinMatch_len v u b hb; omega
            have hep_ite : edgePair u v = (saMergeLeafLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).1 := by
              dsimp only [edgePair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            rw [congrArg (fun p => p.2.1) hep_ite]; exact hml.1
          · have hml := (saMergeLeafLists dom (inMatch v u) (outMiss u v)
              (hinMatch_nd v u) (houtMiss_nd u v)).2.2.1 (2 * qd + 1)
              fun a ha b hb => by have := hinMatch_len v u a ha; have := houtMiss_len u v b hb; omega
            have hmp_ite : inMissPair u v = (saMergeLeafLists dom (inMatch v u) (outMiss u v)
                (hinMatch_nd v u) (houtMiss_nd u v)).1 := by
              dsimp only [inMissPair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            rw [congrArg (fun p => p.2.1) hmp_ite]; exact hml.1,
      by
        refine SAAlgComb.degBound_add
          (SAAlgComb.degBound_mono (by simp only [List.length_nil, Nat.zero_add]; omega) pIn.2.2.1) ?_
        refine SAAlgComb.degBound_sumList axioms fun c hc => ?_
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [perU_neg]
        split_ifs with huv
        · exact SAAlgComb.degBound_zero axioms _
        · refine SAAlgComb.degBound_add ?_ (SAAlgComb.degBound_add ?_ ?_)
          · exact SAAlgComb.degBound_mono (by omega)
              ((pathJuntaSum_mul_comb_pos dom _ _).2.1 qd (qd + 1)
                (hinMatch_len v u)
                (SAAlgComb.degBound_mono (by simp only [List.length_nil, Nat.zero_add]; omega)
                  (saDTPartition dom (outTree u) (r.queryDepth (false, u)) []).2.2.1))
          · have hml := (saMergeLeafLists dom (outMatch u v) (inMatch v u)
              (houtMatch_nd u v) (hinMatch_nd v u)).2.2.1 (2 * qd + 1)
              fun a ha b hb => by have := houtMatch_len u v a ha; have := hinMatch_len v u b hb; omega
            have hep_ite : edgePair u v = (saMergeLeafLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).1 := by
              dsimp only [edgePair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            rw [congrArg (fun p => p.2.2) hep_ite]; exact hml.2
          · have hml := (saMergeLeafLists dom (inMatch v u) (outMiss u v)
              (hinMatch_nd v u) (houtMiss_nd u v)).2.2.1 (2 * qd + 1)
              fun a ha b hb => by have := hinMatch_len v u a ha; have := houtMiss_len u v b hb; omega
            have hmp_ite : inMissPair u v = (saMergeLeafLists dom (inMatch v u) (outMiss u v)
                (hinMatch_nd v u) (houtMiss_nd u v)).1 := by
              dsimp only [inMissPair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            rw [congrArg (fun p => p.2.2) hmp_ite]; exact hml.2,
      fun x => by
        rw [SAAlgComb.eval_add, pIn.2.2.2.1 x, eval_pathJunta_nil dom x]
        have hpartOut : ∀ u : Fin (m + 1),
            ((partialLeaves dom.ansList (outTree u) []).map fun lf =>
                (pathJunta dom lf.1).toMLPoly.eval x).sum =
              pathJuntaSum dom (outMatch u v) x + pathJuntaSum dom (outMiss u v) x := by
          intro u
          have hp := (sum_filter_partition_int (outAll u) (fun lf => decide (lf.2 = some v))
            (fun lf => (pathJunta dom lf.1).toMLPoly.eval x)).symm
          dsimp only [outAll] at hp
          dsimp only [outMatch, outMiss, pathJuntaSum, outAll]
          rw [List.map_map, List.map_map]
          exact hp
        have hperU : ∀ u ∈ List.finRange (m + 1), (perU_pos u).eval x =
            (if u = v then 0 else pathJuntaSum dom (inMatch v u) x) -
              (pathJuntaSum dom (edgePair u v).1 x + pathJuntaSum dom (inMissPair u v).1 x) := by
          intro u _
          dsimp only [perU_pos]
          by_cases huv : u = v
          · subst huv; simp [edgePair, inMissPair, pathJuntaSum]
          · have hep_ite : edgePair u v = (saMergeLeafLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).1 := by
              dsimp only [edgePair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            have hmp_ite : inMissPair u v = (saMergeLeafLists dom (inMatch v u) (outMiss u v)
                (hinMatch_nd v u) (houtMiss_nd u v)).1 := by
              dsimp only [inMissPair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            have hite_uv : (if u = v then (0 : Int) else pathJuntaSum dom (inMatch v u) x) =
                pathJuntaSum dom (inMatch v u) x := ite_eq_right_iff.mpr fun h => absurd h huv
            rw [dite_eq_right_iff.mpr fun h => absurd h huv,
              SAAlgComb.eval_add, SAAlgComb.eval_add,
              (pathJuntaSum_mul_comb_pos dom _ _).2.2 x,
              (saDTPartition dom (outTree u) (r.queryDepth (false, u)) []).2.2.2.1 x,
              eval_pathJunta_nil dom x, hpartOut u,
              congrArg (fun p => p.2.1) hep_ite, congrArg (fun p => p.2.1) hmp_ite,
              congrArg Prod.fst hep_ite, congrArg Prod.fst hmp_ite,
              (saMergeLeafLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).2.2.2.1 x,
              (saMergeLeafLists dom (inMatch v u) (outMiss u v)
                (hinMatch_nd v u) (houtMiss_nd u v)).2.2.2.1 x,
              hite_uv]
            ring
        have hsumPos : sumPos.eval x =
            ((List.finRange (m + 1)).map fun u =>
              if u = v then 0 else pathJuntaSum dom (inMatch v u) x).sum -
              (pathJuntaSum dom (inLeaves v) x +
                pathJuntaSum dom ((List.finRange (m + 1)).flatMap fun u => (inMissPair u v).1) x) := by
          dsimp only [sumPos]
          rw [SAAlgComb.eval_sumList, List.map_map]
          have hcg : ((List.finRange (m + 1)).map (fun u => (perU_pos u).eval x)).sum =
              ((List.finRange (m + 1)).map fun u =>
                (if u = v then 0 else pathJuntaSum dom (inMatch v u) x) -
                  (pathJuntaSum dom (edgePair u v).1 x +
                    pathJuntaSum dom (inMissPair u v).1 x)).sum := by
            congr 1; apply List.map_congr_left; intro u hu; exact hperU u hu
          change ((List.finRange (m + 1)).map fun u => (perU_pos u).eval x).sum = _
          rw [hcg, list_map_sub_sum_int, list_map_add_sum_int,
            ← pathJuntaSum_flatMap dom (List.finRange (m + 1)) (fun u => (edgePair u v).1) x,
            ← pathJuntaSum_flatMap dom (List.finRange (m + 1)) (fun u => (inMissPair u v).1) x]
        rw [hsumPos, pathJuntaSum_append]
        have htot := sum_finRange_filter_eq_sum (inAll v) (fun ρ => (pathJunta dom ρ).toMLPoly.eval x) v
        have hin_eq : ((inAll v).map fun lf => (pathJunta dom lf.1).toMLPoly.eval x).sum =
            ((List.finRange (m + 1)).map fun u =>
              if u = v then 0 else pathJuntaSum dom (inMatch v u) x).sum +
              pathJuntaSum dom (notInBase v) x := by
          dsimp only [inMatch, notInBase, pathJuntaSum]
          rw [List.map_map]
          have hm : ∀ u : Fin (m + 1),
              (List.map (fun ρ => (pathJunta dom ρ).toMLPoly.eval x)
                (List.map Prod.fst (List.filter (fun lf => decide (lf.2 = some u)) (inAll v)))).sum =
              (List.map (fun lf => (pathJunta dom lf.1).toMLPoly.eval x)
                (List.filter (fun lf => decide (lf.2 = some u)) (inAll v))).sum :=
            fun u => by rw [List.map_map]; rfl
          simp_rw [hm]
          exact htot.symm
        change 1 - ((inAll v).map fun lf => (pathJunta dom lf.1).toMLPoly.eval x).sum + _ = _
        rw [hin_eq]
        omega,
      fun x => by
        rw [SAAlgComb.eval_add, pIn.2.2.2.2 x, eval_pathJunta_nil dom x]
        have hpartOut : ∀ u : Fin (m + 1),
            ((partialLeaves dom.ansList (outTree u) []).map fun lf =>
                (pathJunta dom lf.1).toMLPoly.eval x).sum =
              pathJuntaSum dom (outMatch u v) x + pathJuntaSum dom (outMiss u v) x := by
          intro u
          have hp := (sum_filter_partition_int (outAll u) (fun lf => decide (lf.2 = some v))
            (fun lf => (pathJunta dom lf.1).toMLPoly.eval x)).symm
          dsimp only [outAll] at hp
          dsimp only [outMatch, outMiss, pathJuntaSum, outAll]
          rw [List.map_map, List.map_map]
          exact hp
        have hperU : ∀ u ∈ List.finRange (m + 1), (perU_neg u).eval x =
            (pathJuntaSum dom (edgePair u v).1 x + pathJuntaSum dom (inMissPair u v).1 x) -
              (if u = v then 0 else pathJuntaSum dom (inMatch v u) x) := by
          intro u _
          dsimp only [perU_neg]
          by_cases huv : u = v
          · subst huv; simp [edgePair, inMissPair, pathJuntaSum]
          · have hep_ite : edgePair u v = (saMergeLeafLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).1 := by
              dsimp only [edgePair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            have hmp_ite : inMissPair u v = (saMergeLeafLists dom (inMatch v u) (outMiss u v)
                (hinMatch_nd v u) (houtMiss_nd u v)).1 := by
              dsimp only [inMissPair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            have hite_uv : (if u = v then (0 : Int) else pathJuntaSum dom (inMatch v u) x) =
                pathJuntaSum dom (inMatch v u) x := ite_eq_right_iff.mpr fun h => absurd h huv
            rw [dite_eq_right_iff.mpr fun h => absurd h huv,
              SAAlgComb.eval_add, SAAlgComb.eval_add,
              (pathJuntaSum_mul_comb_pos dom _ _).2.2 x,
              (saDTPartition dom (outTree u) (r.queryDepth (false, u)) []).2.2.2.2 x,
              eval_pathJunta_nil dom x, hpartOut u,
              congrArg (fun p => p.2.2) hep_ite, congrArg (fun p => p.2.2) hmp_ite,
              congrArg Prod.fst hep_ite, congrArg Prod.fst hmp_ite,
              (saMergeLeafLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).2.2.2.2 x,
              (saMergeLeafLists dom (inMatch v u) (outMiss u v)
                (hinMatch_nd v u) (houtMiss_nd u v)).2.2.2.2 x,
              hite_uv]
            ring
        have hsumNeg : sumNeg.eval x =
            (pathJuntaSum dom (inLeaves v) x +
              pathJuntaSum dom ((List.finRange (m + 1)).flatMap fun u => (inMissPair u v).1) x) -
            ((List.finRange (m + 1)).map fun u =>
              if u = v then 0 else pathJuntaSum dom (inMatch v u) x).sum := by
          dsimp only [sumNeg]
          rw [SAAlgComb.eval_sumList, List.map_map]
          have hcg : ((List.finRange (m + 1)).map (fun u => (perU_neg u).eval x)).sum =
              ((List.finRange (m + 1)).map fun u =>
                (pathJuntaSum dom (edgePair u v).1 x + pathJuntaSum dom (inMissPair u v).1 x) -
                  (if u = v then 0 else pathJuntaSum dom (inMatch v u) x)).sum := by
            congr 1; apply List.map_congr_left; intro u hu; exact hperU u hu
          change ((List.finRange (m + 1)).map fun u => (perU_neg u).eval x).sum = _
          rw [hcg, list_map_sub_sum_int, list_map_add_sum_int,
            ← pathJuntaSum_flatMap dom (List.finRange (m + 1)) (fun u => (edgePair u v).1) x,
            ← pathJuntaSum_flatMap dom (List.finRange (m + 1)) (fun u => (inMissPair u v).1) x]
        rw [hsumNeg, pathJuntaSum_append]
        have htot := sum_finRange_filter_eq_sum (inAll v) (fun ρ => (pathJunta dom ρ).toMLPoly.eval x) v
        have hin_eq : ((inAll v).map fun lf => (pathJunta dom lf.1).toMLPoly.eval x).sum =
            ((List.finRange (m + 1)).map fun u =>
              if u = v then 0 else pathJuntaSum dom (inMatch v u) x).sum +
              pathJuntaSum dom (notInBase v) x := by
          dsimp only [inMatch, notInBase, pathJuntaSum]
          rw [List.map_map]
          have hm : ∀ u : Fin (m + 1),
              (List.map (fun ρ => (pathJunta dom ρ).toMLPoly.eval x)
                (List.map Prod.fst (List.filter (fun lf => decide (lf.2 = some u)) (inAll v)))).sum =
              (List.map (fun lf => (pathJunta dom lf.1).toMLPoly.eval x)
                (List.filter (fun lf => decide (lf.2 = some u)) (inAll v))).sum :=
            fun u => by rw [List.map_map]; rfl
          simp_rw [hm]
          exact htot.symm
        change ((inAll v).map fun lf => (pathJunta dom lf.1).toMLPoly.eval x).sum - 1 + _ = _
        rw [hin_eq]
        omega,
      fun hnoj => by
        have hpIn_jw : pIn.1.1.juntaWeight = 0 :=
          (saDTPartition_juntaWeight dom hnoj (inTree v)
            (r.queryDepth ((true, v) : (sinkOfLineProblem m).Q)) []).1
        dsimp only [sumPos]
        rw [SAAlgComb.juntaWeight_add, hpIn_jw,
          SAAlgComb.juntaWeight_sumList, List.map_map, Nat.zero_add]
        have hsm := hsum_le (List.finRange (m + 1)) (fun u => (perU_pos u).juntaWeight)
          (2 * A ^ (2 * qd)) fun u _ => by
          dsimp only [perU_pos]; split_ifs
          · exact Nat.zero_le _
          · simp only [SAAlgComb.juntaWeight_add]
            have hm := pathJuntaSum_mul_comb_pos_juntaWeight dom (inMatch v u)
              (saDTPartition dom (outTree u)
                (r.queryDepth ((false, u) : (sinkOfLineProblem m).Q)) []).1.1
            have hpOut_jw : (saDTPartition dom (outTree u)
                (r.queryDepth ((false, u) : (sinkOfLineProblem m).Q)) []).1.1.juntaWeight = 0 :=
              (saDTPartition_juntaWeight dom hnoj (outTree u)
                (r.queryDepth ((false, u) : (sinkOfLineProblem m).Q)) []).1
            rw [hpOut_jw, Nat.mul_zero] at hm
            have h1 := (hep_jw hnoj u v).2.1; have h2 := (himp_jw hnoj u v).2.1; omega
        rw [List.length_finRange] at hsm
        exact le_trans hsm (le_of_eq (by ring))⟩
  -- Build LHS and E3 terms:
  let degTotal := 4 * qd + sd + 2
  let lhsOutNotIn (v : Fin (m + 1)) : SAAlgComb axioms :=
    if v = 0 then SAAlgComb.zero axioms
    else SAAlgComb.sumList axioms
      ((outNotInPair v).1.1.map fun ρ => SAAlgComb.ofJunta axioms (pathJunta dom ρ))
  let lhsInNotOutPair (v : Fin (m + 1)) (hv0 : v ≠ 0) :=
    killBySolMap dom r (v : (sinkOfLineProblem m).Sol) (inNotOutPair v).1.1 fun σ hσ => by
      obtain ⟨hndσ, a, ha, b, hb, _, hpa, hpb⟩ := (inNotOutPair v).2.1 σ hσ
      refine ⟨hndσ, fun f hf => ?_⟩
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp ha
      have huv : u ≠ v := by
        intro he; subst he; simp [edgePair] at hu
      have he := houtSound huv hu f fun p hp => hf p (hpa p hp)
      have hin_v : lineHasIn (evalQueryMap r.queryMap f) v = true :=
        (lineHasIn_iff _ v).mpr ⟨u, he⟩
      have hno_v := hnotOutSound hb f fun p hp => hf p (hpb p hp)
      change sinkOfLineVerify (evalQueryMap r.queryMap f) v = true
      simp only [sinkOfLineVerify, hv0, ↓reduceIte, hin_v, hno_v, Bool.not_false, Bool.and_true]
  let lhsInNotOut (v : Fin (m + 1)) : SAAlgComb axioms :=
    if hv0 : v = 0 then SAAlgComb.zero axioms else (lhsInNotOutPair v hv0).1
  let lhsNotOut0Pair :=
    killBySolMap dom r ((0 : Fin (m + 1)) : (sinkOfLineProblem m).Sol) (notOutLeaves 0) fun ρ hρ => by
      refine ⟨hnotOutLeaves_nd 0 ρ hρ, fun f hf => ?_⟩
      have hno := hnotOutSound hρ f hf
      change sinkOfLineVerify (evalQueryMap r.queryMap f) 0 = true
      simp only [sinkOfLineVerify, ↓reduceIte, hno, Bool.not_false, Bool.or_true]
  let lhsIn0Pair :=
    killBySolMap dom r ((0 : Fin (m + 1)) : (sinkOfLineProblem m).Sol) (inLeaves 0) fun ρ hρ => by
      refine ⟨hinLeaves_nd 0 ρ hρ, fun f hf => ?_⟩
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hρ
      have hu0 : u ≠ 0 := by
        intro he; subst he; simp [edgePair] at hu
      have he := houtSound hu0 hu f hf
      have hin0 : lineHasIn (evalQueryMap r.queryMap f) 0 = true :=
        (lineHasIn_iff _ 0).mpr ⟨u, he⟩
      change sinkOfLineVerify (evalQueryMap r.queryMap f) 0 = true
      simp only [sinkOfLineVerify, ↓reduceIte, hin0, Bool.true_or]
  let lhsNotOut0 : SAAlgComb axioms := lhsNotOut0Pair.1
  let lhsIn0 : SAAlgComb axioms := lhsIn0Pair.1
  let e1 : SAAlgComb axioms := (houtPart 0).1.2
  let e3 (v : Fin (m + 1)) : SAAlgComb axioms :=
    if v = 0 then SAAlgComb.zero axioms
    else
      let m1 := pathJuntaSum_mul_comb_pos dom (outLeaves v) (hinPart v).1.1
      let m2 := pathJuntaSum_mul_comb_pos dom (inLeaves v) (houtPart v).1.2
      SAAlgComb.add
        (SAAlgComb.add m1.1 (SAAlgComb.add (outInPair v).1.2.1 (outNotInPair v).1.2.1))
        (SAAlgComb.add m2.1 (SAAlgComb.add (outInPair v).1.2.2 (inNotOutPair v).1.2.2))
  let vList := List.finRange (m + 1)
  let totalComb : SAAlgComb axioms :=
    SAAlgComb.add
      (SAAlgComb.add lhsNotOut0 lhsIn0)
      (SAAlgComb.add e1
        (SAAlgComb.add
          (SAAlgComb.sumList axioms (vList.map lhsOutNotIn))
          (SAAlgComb.add
            (SAAlgComb.sumList axioms (vList.map lhsInNotOut))
            (SAAlgComb.sumList axioms (vList.map e3)))))
  have hdeg_total : totalComb.degBound degTotal := by
    refine SAAlgComb.degBound_add (SAAlgComb.degBound_add ?_ ?_)
      (SAAlgComb.degBound_add ?_ (SAAlgComb.degBound_add ?_ (SAAlgComb.degBound_add ?_ ?_)))
    · exact lhsNotOut0Pair.2.1 degTotal fun ρ hρ => by
        have := hnotOutLeaves_len 0 ρ hρ; omega
    · exact lhsIn0Pair.2.1 degTotal fun ρ hρ => by
        have := hinLeaves_len 0 ρ hρ; omega
    · exact SAAlgComb.degBound_mono (by omega) (houtPart 0).2.2.1
    · refine SAAlgComb.degBound_sumList axioms fun c hc => ?_
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [lhsOutNotIn]
      split_ifs
      · exact SAAlgComb.degBound_zero axioms _
      · exact (sum_ofJunta_eval axioms dom (outNotInPair v).1.1 degTotal fun σ hσ => by
          obtain ⟨_, a, ha, b, hb, hlen, _, _⟩ := (outNotInPair v).2.1 σ hσ
          have h1 := houtLeaves_len v a ha; have h2 := hnotInLeaves_len v b hb; omega).1
    · refine SAAlgComb.degBound_sumList axioms fun c hc => ?_
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [lhsInNotOut]
      split_ifs with hv0
      · exact SAAlgComb.degBound_zero axioms _
      · exact (lhsInNotOutPair v hv0).2.1 degTotal fun σ hσ => by
          obtain ⟨_, a, ha, b, hb, hlen, _, _⟩ := (inNotOutPair v).2.1 σ hσ
          have h1 := hinLeaves_len v a ha; have h2 := hnotOutLeaves_len v b hb; omega
    · refine SAAlgComb.degBound_sumList axioms fun c hc => ?_
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [e3]
      split_ifs
      · exact SAAlgComb.degBound_zero axioms _
      · refine SAAlgComb.degBound_add
          (SAAlgComb.degBound_add
            ((pathJuntaSum_mul_comb_pos dom _ _).2.1 (2 * qd) (2 * qd + 1)
              (houtLeaves_len v) (hinPart v).2.1 |>
              SAAlgComb.degBound_mono (by omega))
            (SAAlgComb.degBound_add
              ((outInPair v).2.2.1 degTotal fun a ha b hb => by
                have := houtLeaves_len v a ha; have := hinLeaves_len v b hb; omega).1
              ((outNotInPair v).2.2.1 degTotal fun a ha b hb => by
                have := houtLeaves_len v a ha; have := hnotInLeaves_len v b hb; omega).1))
          (SAAlgComb.degBound_add
            ((pathJuntaSum_mul_comb_pos dom _ _).2.1 (2 * qd) (2 * qd + 1)
              (hinLeaves_len v) (houtPart v).2.2.1 |>
              SAAlgComb.degBound_mono (by omega))
            (SAAlgComb.degBound_add
              ((outInPair v).2.2.1 degTotal fun a ha b hb => by
                have := houtLeaves_len v a ha; have := hinLeaves_len v b hb; omega).2
              ((inNotOutPair v).2.2.1 degTotal fun a ha b hb => by
                have := hinLeaves_len v a ha; have := hnotOutLeaves_len v b hb; omega).2))
  refine ⟨totalComb, hdeg_total, ?_, ?_⟩
  · intro x
    have hlhsOutNotIn_ev : ∀ v : Fin (m + 1), (lhsOutNotIn v).eval x =
        if v = 0 then 0 else pathJuntaSum dom (outNotInPair v).1.1 x := by
      intro v; dsimp only [lhsOutNotIn]; split_ifs
      · rfl
      · exact (sum_ofJunta_eval axioms dom (outNotInPair v).1.1 degTotal fun σ hσ => by
          obtain ⟨_, a, ha, b, hb, hlen, _, _⟩ := (outNotInPair v).2.1 σ hσ
          have h1 := houtLeaves_len v a ha; have h2 := hnotInLeaves_len v b hb; omega).2 x
    have hlhsInNotOut_ev : ∀ v : Fin (m + 1), (lhsInNotOut v).eval x =
        if v = 0 then 0 else - pathJuntaSum dom (inNotOutPair v).1.1 x := by
      intro v; dsimp only [lhsInNotOut]; split_ifs with hv0
      · rfl
      · exact (lhsInNotOutPair v hv0).2.2 x
    have he3_ev : ∀ v : Fin (m + 1), (e3 v).eval x =
        if v = 0 then 0 else
          (pathJuntaSum dom (outLeaves v) x - pathJuntaSum dom (inLeaves v) x) -
            (pathJuntaSum dom (outNotInPair v).1.1 x - pathJuntaSum dom (inNotOutPair v).1.1 x) := by
      intro v; dsimp only [e3]; split_ifs
      · rfl
      · rw [SAAlgComb.eval_add, SAAlgComb.eval_add, SAAlgComb.eval_add, SAAlgComb.eval_add,
          SAAlgComb.eval_add,
          (pathJuntaSum_mul_comb_pos dom _ _).2.2 x,
          (pathJuntaSum_mul_comb_pos dom _ _).2.2 x,
          (hinPart v).2.2.2.1 x, (houtPart v).2.2.2.2.1 x,
          (outInPair v).2.2.2.1 x, (outNotInPair v).2.2.2.1 x,
          (outInPair v).2.2.2.2 x, (inNotOutPair v).2.2.2.2 x]
        ring
    have hsum_out_in :
        (vList.map fun u => pathJuntaSum dom (outLeaves u) x).sum =
          (vList.map fun v => pathJuntaSum dom (inLeaves v) x).sum := by
      have h1 : (vList.map fun u => pathJuntaSum dom (outLeaves u) x).sum =
          (vList.map fun u => (vList.map fun v => pathJuntaSum dom (edgePair u v).1 x).sum).sum := by
        congr 1; apply List.map_congr_left; intro u _
        exact pathJuntaSum_flatMap dom vList (fun v => (edgePair u v).1) x
      have h2 : (vList.map fun v => pathJuntaSum dom (inLeaves v) x).sum =
          (vList.map fun v => (vList.map fun u => pathJuntaSum dom (edgePair u v).1 x).sum).sum := by
        congr 1; apply List.map_congr_left; intro v _
        exact pathJuntaSum_flatMap dom vList (fun u => (edgePair u v).1) x
      rw [h1, h2, list_sum_sum_swap_int]
    have hsum_combine :
        ((vList.map fun v => (lhsOutNotIn v).eval x).sum +
          ((vList.map fun v => (lhsInNotOut v).eval x).sum +
            (vList.map fun v => (e3 v).eval x).sum)) =
        (vList.map fun v =>
          if v = 0 then 0 else pathJuntaSum dom (outLeaves v) x - pathJuntaSum dom (inLeaves v) x).sum := by
      rw [← list_map_add_sum_int, ← list_map_add_sum_int]
      congr 1; apply List.map_congr_left; intro v _
      rw [hlhsOutNotIn_ev v, hlhsInNotOut_ev v, he3_ev v]
      split_ifs <;> omega
    have hsplit_diff :=
      sum_erase_zero_fin vList (List.nodup_finRange _) (List.mem_finRange 0)
        (fun v => pathJuntaSum dom (outLeaves v) x - pathJuntaSum dom (inLeaves v) x)
    rw [list_map_sub_sum_int, hsum_out_in, Int.sub_self] at hsplit_diff
    dsimp only [totalComb]
    rw [SAAlgComb.eval_add, SAAlgComb.eval_add, SAAlgComb.eval_add, SAAlgComb.eval_add,
      SAAlgComb.eval_add, SAAlgComb.eval_sumList, SAAlgComb.eval_sumList, SAAlgComb.eval_sumList,
      List.map_map, List.map_map, List.map_map]
    have hno0 := lhsNotOut0Pair.2.2 x
    have hi0 := lhsIn0Pair.2.2 x
    have he1 := (houtPart 0).2.2.2.2.1 x
    change lhsNotOut0.eval x + lhsIn0.eval x +
        (e1.eval x + ((vList.map fun v => (lhsOutNotIn v).eval x).sum +
          ((vList.map fun v => (lhsInNotOut v).eval x).sum +
            (vList.map fun v => (e3 v).eval x).sum))) = -1
    rw [hsum_combine, hno0, hi0, he1]
    omega
  · intro hnoj
    have houtL_len : ∀ u, (outLeaves u).length ≤ (m + 1) * A ^ (2 * qd) := fun u => by
      have hf := hflat_le (List.finRange (m + 1)) (fun v => (edgePair u v).1) (A ^ (2 * qd))
        fun v _ => (hep_jw hnoj u v).1
      rw [List.length_finRange] at hf; exact hf
    have hinL_len : ∀ v, (inLeaves v).length ≤ (m + 1) * A ^ (2 * qd) := fun v => by
      have hf := hflat_le (List.finRange (m + 1)) (fun u => (edgePair u v).1) (A ^ (2 * qd))
        fun u _ => (hep_jw hnoj u v).1
      rw [List.length_finRange] at hf; exact hf
    have hnotIn_len : ∀ v, (notInLeaves v).length ≤ (m + 2) * A ^ (2 * qd) := fun v => by
      have hb : (notInBase v).length ≤ A ^ qd := hfilt_le (inAll v) _ Prod.fst (A ^ qd) (hinAll_len_b v)
      have hf := hflat_le (List.finRange (m + 1)) (fun u => (inMissPair u v).1) (A ^ (2 * qd))
        fun u _ => (himp_jw hnoj u v).1
      rw [List.length_finRange] at hf
      have hadd : (notInLeaves v).length ≤ A ^ qd + (m + 1) * A ^ (2 * qd) := by
        dsimp only [notInLeaves]; rw [List.length_append]; exact Nat.add_le_add hb hf
      calc (notInLeaves v).length ≤ A ^ qd + (m + 1) * A ^ (2 * qd) := hadd
        _ ≤ A ^ (2 * qd) + (m + 1) * A ^ (2 * qd) := Nat.add_le_add_right hA_le _
        _ = (m + 2) * A ^ (2 * qd) := by ring
    have houtPart_jw : ∀ u, (houtPart u).1.2.juntaWeight = 0 := fun u => (houtPart u).2.2.2.2.2 hnoj
    have hinPart_jw : ∀ v, (hinPart v).1.1.juntaWeight ≤ 2 * (m + 1) * A ^ (2 * qd) :=
      fun v => (hinPart v).2.2.2.2.2 hnoj
    have hsum_ofJunta_jw : ∀ ls : List (List (P.Q × P.Ans)),
        (SAAlgComb.sumList axioms
          (ls.map fun ρ => SAAlgComb.ofJunta axioms (pathJunta dom ρ))).juntaWeight = ls.length := by
      intro ls; induction ls with | nil => rfl | cons ρ rest ih => simp [SAAlgComb.sumList, ih]; omega
    have hno0_jw : lhsNotOut0.juntaWeight = 0 := killBySolMap_juntaWeight dom hnoj _ _ _ _
    have hi0_jw : lhsIn0.juntaWeight = 0 := killBySolMap_juntaWeight dom hnoj _ _ _ _
    have hlhsOut_jw : ∀ v, (lhsOutNotIn v).juntaWeight ≤ (m + 2) ^ 2 * A ^ (4 * qd) := fun v => by
      dsimp only [lhsOutNotIn]; split_ifs
      · exact Nat.zero_le _
      · rw [hsum_ofJunta_jw]
        have hm := (saMergeLeafLists_juntaWeight dom hnoj (outLeaves v) (notInLeaves v)
          (houtLeaves_nd v) (hnotInLeaves_nd v)).1
        refine le_trans hm ?_
        calc (outLeaves v).length * (notInLeaves v).length
            ≤ ((m + 1) * A ^ (2 * qd)) * ((m + 2) * A ^ (2 * qd)) :=
              Nat.mul_le_mul (houtL_len v) (hnotIn_len v)
          _ ≤ ((m + 2) * A ^ (2 * qd)) * ((m + 2) * A ^ (2 * qd)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
          _ = (m + 2) ^ 2 * A ^ (4 * qd) := by
              rw [Nat.pow_two, ← hA_pow4]; ring
    have hlhsIn_jw : ∀ v, (lhsInNotOut v).juntaWeight = 0 := fun v => by
      dsimp only [lhsInNotOut]; split_ifs
      · rfl
      · exact killBySolMap_juntaWeight dom hnoj _ _ _ _
    have he3_jw : ∀ v, (e3 v).juntaWeight ≤ 4 * (m + 2) ^ 2 * A ^ (4 * qd) := fun v => by
      dsimp only [e3]; split_ifs
      · exact Nat.zero_le _
      · have hm1 : (pathJuntaSum_mul_comb_pos dom (outLeaves v) (hinPart v).1.1).1.juntaWeight ≤
            2 * (m + 2) ^ 2 * A ^ (4 * qd) := by
          refine le_trans (pathJuntaSum_mul_comb_pos_juntaWeight dom _ _) ?_
          calc (outLeaves v).length * (hinPart v).1.1.juntaWeight
              ≤ ((m + 1) * A ^ (2 * qd)) * (2 * (m + 1) * A ^ (2 * qd)) :=
                Nat.mul_le_mul (houtL_len v) (hinPart_jw v)
            _ ≤ ((m + 2) * A ^ (2 * qd)) * (2 * (m + 2) * A ^ (2 * qd)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ _))
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_succ _)))
            _ = 2 * (m + 2) ^ 2 * A ^ (4 * qd) := by rw [Nat.pow_two, ← hA_pow4]; ring
        have hm2 : (pathJuntaSum_mul_comb_pos dom (inLeaves v) (houtPart v).1.2).1.juntaWeight = 0 :=
          Nat.eq_zero_of_le_zero (by simpa [houtPart_jw v] using
            pathJuntaSum_mul_comb_pos_juntaWeight dom (inLeaves v) (houtPart v).1.2)
        have hoi := saMergeLeafLists_juntaWeight dom hnoj (outLeaves v) (inLeaves v)
          (houtLeaves_nd v) (hinLeaves_nd v)
        have honi := saMergeLeafLists_juntaWeight dom hnoj (outLeaves v) (notInLeaves v)
          (houtLeaves_nd v) (hnotInLeaves_nd v)
        have hino := saMergeLeafLists_juntaWeight dom hnoj (inLeaves v) (notOutLeaves v)
          (hinLeaves_nd v) (hnotOutLeaves_nd v)
        have hoi1 : (outInPair v).1.2.1.juntaWeight ≤ (m + 2) ^ 2 * A ^ (4 * qd) := by
          refine le_trans hoi.2.1 ?_
          calc (outLeaves v).length * (inLeaves v).length
              ≤ ((m + 1) * A ^ (2 * qd)) * ((m + 1) * A ^ (2 * qd)) :=
                Nat.mul_le_mul (houtL_len v) (hinL_len v)
            _ ≤ ((m + 2) * A ^ (2 * qd)) * ((m + 2) * A ^ (2 * qd)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ _))
                  (Nat.mul_le_mul_right _ (Nat.le_succ _))
            _ = (m + 2) ^ 2 * A ^ (4 * qd) := by rw [Nat.pow_two, ← hA_pow4]; ring
        have honi1 : (outNotInPair v).1.2.1.juntaWeight ≤ (m + 2) ^ 2 * A ^ (4 * qd) := by
          refine le_trans honi.2.1 ?_
          calc (outLeaves v).length * (notInLeaves v).length
              ≤ ((m + 1) * A ^ (2 * qd)) * ((m + 2) * A ^ (2 * qd)) :=
                Nat.mul_le_mul (houtL_len v) (hnotIn_len v)
            _ ≤ ((m + 2) * A ^ (2 * qd)) * ((m + 2) * A ^ (2 * qd)) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
            _ = (m + 2) ^ 2 * A ^ (4 * qd) := by rw [Nat.pow_two, ← hA_pow4]; ring
        have hoi2 : (outInPair v).1.2.2.juntaWeight = 0 := hoi.2.2
        have hino2 : (inNotOutPair v).1.2.2.juntaWeight = 0 := hino.2.2
        simp only [SAAlgComb.juntaWeight_add, hm2, hoi2, hino2, Nat.add_zero]
        exact le_trans (Nat.add_le_add hm1 (Nat.add_le_add hoi1 honi1)) (le_of_eq (by ring))
    dsimp only [totalComb, vList]
    simp only [SAAlgComb.juntaWeight_add, hno0_jw, hi0_jw, e1, houtPart_jw 0, Nat.zero_add,
      SAAlgComb.juntaWeight_sumList, List.map_map]
    have hs1 := hsum_le (List.finRange (m + 1)) (fun v => (lhsOutNotIn v).juntaWeight) ((m + 2) ^ 2 * A ^ (4 * qd))
      fun v _ => hlhsOut_jw v
    have hs2 : (((List.finRange (m + 1)).map (SAAlgComb.juntaWeight ∘ lhsInNotOut)).sum) = 0 := by
      apply List.sum_eq_zero; intro w hw; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
      exact hlhsIn_jw v
    have hs3 := hsum_le (List.finRange (m + 1)) (fun v => (e3 v).juntaWeight) (4 * (m + 2) ^ 2 * A ^ (4 * qd))
      fun v _ => he3_jw v
    rw [List.length_finRange] at hs1 hs3
    simp only [Function.comp_def] at hs1 hs2 hs3 ⊢
    rw [hs2, Nat.zero_add]
    have hmul_le1 : (m + 1) * ((m + 2) ^ 2 * A ^ (4 * qd)) ≤ (m + 2) ^ 3 * A ^ (4 * qd) := by
      calc (m + 1) * ((m + 2) ^ 2 * A ^ (4 * qd))
          ≤ (m + 2) * ((m + 2) ^ 2 * A ^ (4 * qd)) := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ = (m + 2) ^ 3 * A ^ (4 * qd) := by rw [Nat.pow_succ]; ring
    have hmul_le3 : (m + 1) * (4 * (m + 2) ^ 2 * A ^ (4 * qd)) ≤ 4 * (m + 2) ^ 3 * A ^ (4 * qd) := by
      calc (m + 1) * (4 * (m + 2) ^ 2 * A ^ (4 * qd))
          ≤ (m + 2) * (4 * (m + 2) ^ 2 * A ^ (4 * qd)) := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ = 4 * (m + 2) ^ 3 * A ^ (4 * qd) := by rw [Nat.pow_succ]; ring
    change _ ≤ 5 * (m + 2) ^ 3 * A ^ (4 * qd)
    exact le_trans (Nat.add_le_add hs1 hs3) (le_trans (Nat.add_le_add hmul_le1 hmul_le3) (le_of_eq (by ring)))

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
