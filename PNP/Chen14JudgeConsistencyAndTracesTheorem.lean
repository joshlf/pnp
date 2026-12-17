/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Chen14QCSPJudgementProofCore
import PNP.Chen14ClauseJudgementAndQResCore

set_option autoImplicit false

/-!
# Coherent Trace Correspondence, `k`-Judge-Consistency, and Quantifier-Pushing (Chen 2014, §4.3, §5, App. B & C)

Formalizes coherent located variable sets, `Detect_Falsity` recursion traces (`Theorems B.1, B.2`,
and `Theorem 4.5` with repaired non-vacuous `(∀-removal)` exact node-count equality), algebraic
`k`-constraint systems (`Lemmas C.1, C.3`, and `Theorem 5.3` with repaired `(λ)` intersection guard,
sound `(trivial)` base existence, and `F₁ ∩ F₂` fix), the polynomial-time fixed-point consistency
decider with exact iteration bound (`Theorem 5.4`), and syntactic quantifier-pushing invariance plus
bounded Q-width completeness (`Lemma 5.6` and `Theorem 5.5` with inline elimination width).
-/

namespace PNP.Chen14JudgeConsistencyAndTracesTheorem

open PNP.Chen14QCSPJudgementProofCore
open PNP.Chen14ClauseJudgementAndQResCore

/-! ## Section 1: `Detect_Falsity` Trace Bijection (§4.3 & App. B) -/

private theorem mem_of_getElem?_eq_some {α : Type} :
    ∀ {l : List α} {k : Nat} {x : α}, l[k]? = some x → x ∈ l
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by simp at h; subst h; exact List.mem_cons_self
  | _ :: ys, k + 1, x, h => List.mem_cons_of_mem _ (mem_of_getElem?_eq_some (by simpa using h))

private theorem eq_take_of_prefix {α : Type} : ∀ {a b : List α}, a <+: b → a = b.take a.length
  | _, _, ⟨_, rfl⟩ => by simp

private theorem take_prefix_take_of_le {α : Type} :
    ∀ (m n : Nat) (l : List α), m ≤ n → l.take m <+: l.take n
  | 0, n, l, _ => ⟨l.take n, by simp⟩
  | _ + 1, 0, _, h => by omega
  | _ + 1, _ + 1, [], _ => ⟨[], by simp⟩
  | m + 1, n + 1, x :: xs, h => by
    have hr := take_prefix_take_of_le m n xs (Nat.le_of_succ_le_succ h)
    exact hr.elim fun s hs => ⟨s, by simp [hs]⟩

private def findFirstTrue (p : Nat → Bool) (lo : Nat) : Nat → Option Nat
  | 0 => none
  | b + 1 => if p lo then some lo else findFirstTrue p (lo + 1) b

private theorem findFirstTrue_spec (p : Nat → Bool) :
    ∀ (b lo hi : Nat), lo ≤ hi → hi < lo + b → p hi = true →
      ∃ s, findFirstTrue p lo b = some s ∧ lo ≤ s ∧ s ≤ hi ∧ p s = true ∧
        ∀ t, lo ≤ t → t < s → p t = false
  | 0, lo, hi, h1, h2, _ => by omega
  | b + 1, lo, hi, hlo, hhi, hphi => by
    unfold findFirstTrue
    by_cases hplo : p lo = true
    · refine ⟨lo, by rw [hplo]; rfl, Nat.le_refl _, hlo, hplo, fun t hlt1 hlt2 => by omega⟩
    · have hpf : p lo = false := Bool.eq_false_iff.mpr hplo
      have hne : lo ≠ hi := fun he => hplo (he ▸ hphi)
      obtain ⟨s, hfind, hs1, hs2, hps, hmin⟩ :=
        findFirstTrue_spec p b (lo + 1) hi (by omega) (by omega) hphi
      refine ⟨s, by rw [hpf]; exact hfind, by omega, hs2, hps, fun t ht1 ht2 => ?_⟩
      by_cases hteq : t = lo
      · exact hteq ▸ hpf
      · exact hmin t (by omega) ht2

/-- `Detect_Falsity` search trace tree. -/
inductive DetectFalsityTrace : Type where
  -- `(falsify)` leaf node with coherent set `S`, assignment `a`, and falsified leaf index `loc`.
  | leaf (S : LocatedVarSet) (a : SortedMap Bool) (loc : LocIdx)
  -- `(∀-branch)` node with 1 child trace.
  | univ (S : LocatedVarSet) (a : SortedMap Bool) (child : DetectFalsityTrace)
  -- `(Q-branch)` node with 2 child traces.
  | qbranch (S : LocatedVarSet) (a : SortedMap Bool) (left right : DetectFalsityTrace)
  deriving Repr

namespace DetectFalsityTrace

/-- Root label `(S, a)` of a `DetectFalsityTrace`. -/
def rootLabel : DetectFalsityTrace → (LocatedVarSet × SortedMap Bool)
  | .leaf S a _ => (S, a)
  | .univ S a _ => (S, a)
  | .qbranch S a _ _ => (S, a)

/-- Total number of nodes in a trace tree (`≥ 1`). -/
def nodeCount : DetectFalsityTrace → Nat
  | .leaf _ _ _ => 1
  | .univ _ _ c => 1 + c.nodeCount
  | .qbranch _ _ l r => 1 + l.nodeCount + r.nodeCount

/-- Every trace has at least 1 node. -/
theorem nodeCount_pos (t : DetectFalsityTrace) : 0 < t.nodeCount := by
  cases t <;> simp [nodeCount] <;> omega

/-- Validity predicate for a `DetectFalsityTrace` on a QCBF `ψ`. -/
def IsValid (ψ : QCBFFormula) : DetectFalsityTrace → Prop
  | .leaf S a loc =>
    CoherentSet ψ S ∧ a.dom = S.vars ∧
    ψ.ValidLoc loc ∧ (∀ lv ∈ S, followsLoc ψ lv loc) ∧
    ∃ c, ψ.subformulaAt loc = .clause c ∧ c.dom = S.vars ∧
      c.satFn (BoolAssign.eval a) = false
  | .univ S a child =>
    CoherentSet ψ S ∧ a.dom = S.vars ∧ IsValid ψ child ∧
    let (S', a') := child.rootLabel
    ∃ lv_y : LocatedVar, IsUnivLocatedVar ψ lv_y ∧ ¬ (lv_y ∈ S) ∧
      (∀ lv ∈ S, followsLoc ψ lv lv_y.loc) ∧ S' = S.insert lv_y ∧
      ∃ b : Bool, a' = a.insert lv_y.var b
  | .qbranch S a left right =>
    CoherentSet ψ S ∧ a.dom = S.vars ∧ IsValid ψ left ∧ IsValid ψ right ∧
    let (S₀', a₀') := left.rootLabel
    let (S₁', a₁') := right.rootLabel
    ∃ (lv_u : LocatedVar) (S₀ S₁ : LocatedVarSet),
      IsLocatedVar ψ lv_u ∧ ¬ (lv_u ∈ S) ∧ CoherentSet ψ (S.insert lv_u) ∧
      S₀.union S₁ = S ∧ S₀' = S₀.insert lv_u ∧ S₁' = S₁.insert lv_u ∧
      a₀' = (a.restrict S₀.vars).insert lv_u.var false ∧
      a₁' = (a.restrict S₁.vars).insert lv_u.var true

end DetectFalsityTrace

/-- Tree-like clause judgement proof, indexed by its root clause judgement `(i, α)`. -/
inductive TreeClauseProof (ψ : QCBFFormula) : ClauseJudgement → Type where
  -- `(clause)` rule (`1` non-flow judgement).
  | leaf (i : LocIdx) (c : Clause)
      (hi : ψ.ValidLoc i) (hsub : ψ.subformulaAt i = .clause c) :
      TreeClauseProof ψ ⟨i, c⟩
  -- `(resolve)` rule (`1` non-flow judgement plus subtrees).
  | resolve (i : LocIdx) (α β γ : Clause) (v : Nat)
      (hres : Clause.resolveOn? α β v = some γ)
      (t₁ : TreeClauseProof ψ ⟨i, α⟩) (t₂ : TreeClauseProof ψ ⟨i, β⟩) :
      TreeClauseProof ψ ⟨i, γ⟩
  -- `(upward flow)` rule (`0` new non-flow judgements).
  | upwardFlow (i j : LocIdx) (α : Clause)
      (hpar : ψ.isParent i j = true)
      (hsub : α.dom.subset (ψ.subformulaAt i).freeVars)
      (t : TreeClauseProof ψ ⟨j, α⟩) :
      TreeClauseProof ψ ⟨i, α⟩
  -- `(∀-removal)` rule (`1` non-flow judgement plus subtree).
  | univElim (i j y : Nat) (body : QCBFFormula) (α : Clause)
      (hpar : ψ.isParent i j = true)
      (hall : ψ.subformulaAt i = .all y body)
      (t : TreeClauseProof ψ ⟨j, α⟩) :
      TreeClauseProof ψ ⟨i, α.erase y⟩
  -- `(downward flow)` rule (`0` new non-flow judgements).
  | downwardFlow (i j : LocIdx) (α : Clause)
      (hpar : ψ.isParent j i = true)
      (hsub : α.dom.subset (ψ.subformulaAt i).freeVars)
      (t : TreeClauseProof ψ ⟨j, α⟩) :
      TreeClauseProof ψ ⟨i, α⟩

namespace TreeClauseProof

/-- Linearizes a `TreeClauseProof` into a `List ClauseJudgement` proof. -/
def toProof {ψ : QCBFFormula} : ∀ {j : ClauseJudgement}, TreeClauseProof ψ j → List ClauseJudgement
  | _, .leaf i c _ _ => [⟨i, c⟩]
  | _, .resolve i _ _ γ _ _ t₁ t₂ => (t₁.toProof ++ t₂.toProof) ++ [⟨i, γ⟩]
  | _, .upwardFlow i _ α _ _ t => t.toProof ++ [⟨i, α⟩]
  | _, .univElim i _ y _ α _ _ t => t.toProof ++ [⟨i, α.erase y⟩]
  | _, .downwardFlow i _ α _ _ t => t.toProof ++ [⟨i, α⟩]

/-- Root judgement belongs to `t.toProof`. -/
theorem root_mem_toProof {ψ : QCBFFormula} :
    ∀ {j : ClauseJudgement} (t : TreeClauseProof ψ j), j ∈ t.toProof
  | _, .leaf _ _ _ _ => List.mem_singleton_self _
  | _, .resolve _ _ _ _ _ _ _ _ => List.mem_append_right _ (List.mem_singleton_self _)
  | _, .upwardFlow _ _ _ _ _ _ => List.mem_append_right _ (List.mem_singleton_self _)
  | _, .univElim _ _ _ _ _ _ _ _ => List.mem_append_right _ (List.mem_singleton_self _)
  | _, .downwardFlow _ _ _ _ _ _ => List.mem_append_right _ (List.mem_singleton_self _)

/-- Every `TreeClauseProof` linearizes to a valid `IsClauseJudgementProof`. -/
theorem isClauseJudgementProof_toProof {ψ : QCBFFormula} :
    ∀ {j : ClauseJudgement} (t : TreeClauseProof ψ j), IsClauseJudgementProof ψ t.toProof
  | _, .leaf i c hi hsub =>
    isClauseJudgementProof_snoc (isClauseJudgementProof_nil ψ) (.clause i c hi hsub)
  | _, .resolve i α β γ v hres t₁ t₂ =>
    isClauseJudgementProof_snoc
      (isClauseJudgementProof_append t₁.isClauseJudgementProof_toProof t₂.isClauseJudgementProof_toProof)
      (.resolve i ⟨i, α⟩ ⟨i, β⟩ v γ
        (List.mem_append_left _ t₁.root_mem_toProof)
        (List.mem_append_right _ t₂.root_mem_toProof) rfl rfl hres)
  | _, .upwardFlow i _ α hpar hsub t =>
    isClauseJudgementProof_snoc t.isClauseJudgementProof_toProof
      (.upwardFlow i ⟨_, α⟩ t.root_mem_toProof hpar hsub)
  | _, .univElim i _ y body α hpar hall t =>
    isClauseJudgementProof_snoc t.isClauseJudgementProof_toProof
      (.univElim i y body ⟨_, α⟩ t.root_mem_toProof hpar hall)
  | _, .downwardFlow i _ α hpar hsub t =>
    isClauseJudgementProof_snoc t.isClauseJudgementProof_toProof
      (.downwardFlow i ⟨_, α⟩ t.root_mem_toProof hpar hsub)

/-- Counts non-flow judgements in `t` (`(clause)`, `(resolve)`, `(∀-removal)`). -/
def nonFlowCount {ψ : QCBFFormula} : ∀ {j : ClauseJudgement}, TreeClauseProof ψ j → Nat
  | _, .leaf _ _ _ _ => 1
  | _, .resolve _ _ _ _ _ _ t₁ t₂ => 1 + t₁.nonFlowCount + t₂.nonFlowCount
  | _, .upwardFlow _ _ _ _ _ t => t.nonFlowCount
  | _, .univElim _ _ _ _ _ _ _ t => 1 + t.nonFlowCount
  | _, .downwardFlow _ _ _ _ _ t => t.nonFlowCount

/-- Every tree-like proof has at least 1 non-flow judgement. -/
theorem nonFlowCount_pos {ψ : QCBFFormula} :
    ∀ {j : ClauseJudgement} (t : TreeClauseProof ψ j), 0 < t.nonFlowCount
  | _, .leaf _ _ _ _ => Nat.zero_lt_one
  | _, .resolve _ _ _ _ _ _ t₁ t₂ => by simp only [nonFlowCount]; omega
  | _, .upwardFlow _ _ _ _ _ t => nonFlowCount_pos t
  | _, .univElim _ _ _ _ _ _ _ t => by simp only [nonFlowCount]; omega
  | _, .downwardFlow _ _ _ _ _ t => nonFlowCount_pos t

/-- Non-vacuous `(∀-removal)` invariant: every `.univElim` step removes an actually present literal
`y ∈ α.dom`, giving exact node-count equality in `Theorem B.1` / `Theorem 4.5`. -/
def IsNonVacuousUnivElim {ψ : QCBFFormula} : ∀ {j : ClauseJudgement}, TreeClauseProof ψ j → Prop
  | _, .leaf _ _ _ _ => True
  | _, .resolve _ _ _ _ _ _ t₁ t₂ => t₁.IsNonVacuousUnivElim ∧ t₂.IsNonVacuousUnivElim
  | _, .upwardFlow _ _ _ _ _ t => t.IsNonVacuousUnivElim
  | _, .univElim _ _ y _ α _ _ t => y ∈ α.dom ∧ t.IsNonVacuousUnivElim
  | _, .downwardFlow _ _ _ _ _ t => t.IsNonVacuousUnivElim

/-- Transports a `TreeClauseProof` across a judgement equality preserving `nonFlowCount` and non-vacuity. -/
def cast {ψ : QCBFFormula} {j₁ j₂ : ClauseJudgement} (h : j₁ = j₂)
    (P : TreeClauseProof ψ j₁) :
    { Q : TreeClauseProof ψ j₂ // Q.nonFlowCount = P.nonFlowCount ∧
      (P.IsNonVacuousUnivElim → Q.IsNonVacuousUnivElim) } := by
  subst h; exact ⟨P, rfl, id⟩

end TreeClauseProof

/-! ### Path, Subformula, and First-Quantifier Infrastructure -/

private theorem qcValidPath_take :
    ∀ (m : Nat) (φ : QCFormula) (p : TreePath), φ.validPath p = true → φ.validPath (p.take m) = true
  | 0, φ, _ => fun _ => by cases φ <;> rfl
  | _ + 1, _, [] => id
  | _ + 1, .atom _ _, _ :: _ => fun hp => by simp [QCFormula.validPath] at hp
  | m + 1, .conj cs, k :: rest => fun hp => by
    simp only [List.take_succ_cons, QCFormula.validPath] at hp ⊢
    cases hck : cs[k]? <;> rw [hck] at hp; exact False.elim (Bool.false_ne_true hp)
    exact qcValidPath_take m _ rest hp
  | m + 1, .ex _ b, k :: rest | m + 1, .all _ b, k :: rest => fun hp => by
    cases k with
    | zero => simp only [List.take_succ_cons, QCFormula.validPath] at hp ⊢; exact qcValidPath_take m b rest hp
    | succ _ => simp [QCFormula.validPath] at hp

private theorem qcValidPath_append_of_subformula :
    ∀ (p : TreePath) (φ : QCFormula) (q : TreePath),
      φ.validPath p = true → (φ.subformulaAtPath p).validPath q = true → φ.validPath (p ++ q) = true
  | [], _, _, _, hq => by simpa [QCFormula.subformulaAtPath] using hq
  | _ :: _, .atom _ _, _, hp, _ => by simp [QCFormula.validPath] at hp
  | a :: rest, .conj cs, q, hp, hq => by
    simp only [List.cons_append, QCFormula.validPath] at hp ⊢
    cases hca : cs[a]?
    · rw [hca] at hp; contradiction
    · simp only [QCFormula.subformulaAtPath, hca] at hq
      exact qcValidPath_append_of_subformula rest _ q (by simpa [hca] using hp) hq
  | 0 :: rest, .ex _ b, q, hp, hq | 0 :: rest, .all _ b, q, hp, hq => by
    simp only [List.cons_append, QCFormula.validPath] at hp ⊢
    exact qcValidPath_append_of_subformula rest b q hp hq
  | (_ + 1) :: _, .ex _ _, _, hp, _ | (_ + 1) :: _, .all _ _, _, hp, _ => by simp [QCFormula.validPath] at hp

private theorem toShapeList_eq_map :
    ∀ cs : List QCBFFormula, QCBFFormula.toShapeList cs = cs.map QCBFFormula.toShape
  | [] => rfl
  | c :: cs => by
    change c.toShape :: QCBFFormula.toShapeList cs = c.toShape :: cs.map QCBFFormula.toShape
    rw [toShapeList_eq_map cs]

private theorem qcbf_toShape_subformulaAtPath :
    ∀ (p : TreePath) (ψ : QCBFFormula),
      (ψ.subformulaAtPath p).toShape = ψ.toShape.subformulaAtPath p
  | [], _ => rfl
  | _ :: _, .clause _ => rfl
  | a :: rest, .conj cs => by
    simp only [QCBFFormula.subformulaAtPath, QCBFFormula.toShape, QCFormula.subformulaAtPath,
      toShapeList_eq_map, List.getElem?_map]
    cases cs[a]? with
    | none => rfl
    | some c => exact qcbf_toShape_subformulaAtPath rest c
  | 0 :: rest, .ex _ body => by
    simpa [QCBFFormula.subformulaAtPath, QCBFFormula.toShape, QCFormula.subformulaAtPath] using
      qcbf_toShape_subformulaAtPath rest body
  | (_ + 1) :: _, .ex _ _ => rfl
  | 0 :: rest, .all _ body => by
    simpa [QCBFFormula.subformulaAtPath, QCBFFormula.toShape, QCFormula.subformulaAtPath] using
      qcbf_toShape_subformulaAtPath rest body
  | (_ + 1) :: _, .all _ _ => rfl

private theorem qcbfSubformulaAtPath_append_single :
    ∀ (p : TreePath) (ψ : QCBFFormula) (k : Nat),
      ψ.toShape.validPath (p ++ [k]) = true →
        (ψ.subformulaAtPath p).toShape.validPath [k] = true ∧
        ψ.subformulaAtPath (p ++ [k]) = (ψ.subformulaAtPath p).subformulaAtPath [k]
  | [], _, _, hv => ⟨hv, rfl⟩
  | _ :: _, .clause _, _, hv => by simp [QCBFFormula.toShape, QCFormula.validPath] at hv
  | a :: rest, .conj cs, k, hv => by
    simp only [List.cons_append, QCBFFormula.toShape, QCFormula.validPath, toShapeList_eq_map] at hv
    simp only [QCBFFormula.subformulaAtPath, List.cons_append]
    cases hca : cs[a]? with
    | none =>
      have hnone : (cs.map QCBFFormula.toShape)[a]? = none := by simp [List.getElem?_map, hca]
      rw [hnone] at hv; contradiction
    | some c =>
      have hsome : (cs.map QCBFFormula.toShape)[a]? = some c.toShape := by simp [List.getElem?_map, hca]
      rw [hsome] at hv
      simpa [hca] using qcbfSubformulaAtPath_append_single rest c k hv
  | 0 :: rest, .ex _ body, k, hv => by
    simp only [List.cons_append, QCBFFormula.toShape, QCFormula.validPath] at hv
    simpa [QCBFFormula.subformulaAtPath] using qcbfSubformulaAtPath_append_single rest body k hv
  | (_ + 1) :: _, .ex _ _, _, hv => by simp [QCBFFormula.toShape, QCFormula.validPath] at hv
  | 0 :: rest, .all _ body, k, hv => by
    simp only [List.cons_append, QCBFFormula.toShape, QCFormula.validPath] at hv
    simpa [QCBFFormula.subformulaAtPath] using qcbfSubformulaAtPath_append_single rest body k hv
  | (_ + 1) :: _, .all _ _, _, hv => by simp [QCBFFormula.toShape, QCFormula.validPath] at hv

private theorem qcbf_subformulaAt_parent_step {ψ : QCBFFormula} {p c : LocIdx}
    (hpar : ψ.isParent p c = true) :
    ∃ k, (ψ.subformulaAt p).toShape.validPath [k] = true ∧
      ψ.subformulaAt c = (ψ.subformulaAt p).subformulaAtPath [k] := by
  obtain ⟨pp, pc, k, hpp, hpc, hcat⟩ := QCFormula.isParent_eq_true_iff.mp hpar
  obtain ⟨pc', hpc', hvpc⟩ := QCFormula.locToPath?_eq_some_of_valid (validLoc_of_locToPath?_eq_some hpc)
  rw [hpc] at hpc'; injection hpc' with e; subst e
  have hvc : ψ.toShape.validPath (pp ++ [k]) = true := by rw [← hcat]; exact hvpc
  have hstep := qcbfSubformulaAtPath_append_single pp ψ k hvc
  have hsp : ψ.subformulaAt p = ψ.subformulaAtPath pp := by
    simp [QCBFFormula.subformulaAt, QCBFFormula.locToPath?, hpp]
  have hsc : ψ.subformulaAt c = ψ.subformulaAtPath (pp ++ [k]) := by
    simp [QCBFFormula.subformulaAt, QCBFFormula.locToPath?, hpc, hcat]
  exact ⟨k, hsp ▸ hstep.1, by rw [hsp, hsc]; exact hstep.2⟩

private theorem freeVars_child_diff_of_parent {ψ : QCBFFormula} {p c : LocIdx} {v : Nat}
    (hpar : ψ.isParent p c = true) (hvc : v ∈ (ψ.subformulaAt c).freeVars)
    (hvp : ¬ (v ∈ (ψ.subformulaAt p).freeVars)) :
    ∃ body, ψ.subformulaAt p = .ex v body ∨ ψ.subformulaAt p = .all v body := by
  obtain ⟨k, hv, hsub⟩ := qcbf_subformulaAt_parent_step hpar
  rw [hsub] at hvc
  cases hsp : ψ.subformulaAt p with
  | clause _ => rw [hsp] at hv; simp [QCBFFormula.toShape, QCFormula.validPath] at hv
  | conj cs =>
    rw [hsp] at hv hvc hvp
    cases hck : cs[k]? with
    | none =>
      have hn : (cs.map QCBFFormula.toShape)[k]? = none := by simp [List.getElem?_map, hck]
      simp [QCBFFormula.toShape, QCFormula.validPath, toShapeList_eq_map, hn] at hv
    | some child =>
      have hsc : (QCBFFormula.conj cs).subformulaAtPath [k] = child := by simp [QCBFFormula.subformulaAtPath, hck]
      rw [hsc] at hvc
      exact False.elim (hvp (QCBFFormula.subset_freeVars_conj_of_mem (mem_of_getElem?_eq_some hck) _ hvc))
  | ex x body =>
    rw [hsp] at hv hvc hvp; cases k with
    | zero =>
      have hx : v = x := Classical.byContradiction fun hne => hvp (by
        rw [QCBFFormula.freeVars_ex, SortedSet.mem_erase]
        exact ⟨hne, by simpa [QCBFFormula.subformulaAtPath] using hvc⟩)
      subst hx; exact ⟨body, Or.inl rfl⟩
    | succ _ => simp [QCBFFormula.toShape, QCFormula.validPath] at hv
  | all y body =>
    rw [hsp] at hv hvc hvp; cases k with
    | zero =>
      have hy : v = y := Classical.byContradiction fun hne => hvp (by
        rw [QCBFFormula.freeVars_all, SortedSet.mem_erase]
        exact ⟨hne, by simpa [QCBFFormula.subformulaAtPath] using hvc⟩)
      subst hy; exact ⟨body, Or.inr rfl⟩
    | succ _ => simp [QCBFFormula.toShape, QCFormula.validPath] at hv

private theorem freeVars_subset_child_of_quant {ψ : QCBFFormula} {p c x : LocIdx} {body : QCBFFormula}
    (hpar : ψ.isParent p c = true) (hquant : ψ.subformulaAt p = .ex x body ∨ ψ.subformulaAt p = .all x body) :
    ψ.subformulaAt c = body ∧ (ψ.subformulaAt p).freeVars.subset (ψ.subformulaAt c).freeVars := by
  obtain ⟨k, hv, hsub⟩ := qcbf_subformulaAt_parent_step hpar
  rcases hquant with hq | hq <;> rw [hq] at hv hsub
  · cases k with
    | zero =>
      have hsc : ψ.subformulaAt c = body := by simpa [QCBFFormula.subformulaAtPath] using hsub
      exact ⟨hsc, fun u hu => by rw [hsc]; rw [hq, QCBFFormula.freeVars_ex, SortedSet.mem_erase] at hu; exact hu.2⟩
    | succ _ => simp [QCBFFormula.toShape, QCFormula.validPath] at hv
  · cases k with
    | zero =>
      have hsc : ψ.subformulaAt c = body := by simpa [QCBFFormula.subformulaAtPath] using hsub
      exact ⟨hsc, fun u hu => by rw [hsc]; rw [hq, QCBFFormula.freeVars_all, SortedSet.mem_erase] at hu; exact hu.2⟩
    | succ _ => simp [QCBFFormula.toShape, QCFormula.validPath] at hv

/-- Canonical child index of a unary quantifier at `i` in `ψ`. -/
def quantChildLoc (ψ : QCBFFormula) (i : LocIdx) : LocIdx :=
  (ψ.toShape.pathToLoc? ((ψ.locToPath? i).getD [] ++ [0])).getD 1

private theorem quantChildLoc_spec {ψ : QCBFFormula} {lv : LocatedVar} (hlv : IsLocatedVar ψ lv) :
    ψ.isParent lv.loc (quantChildLoc ψ lv.loc) = true ∧
    ∃ body, ψ.subformulaAt (quantChildLoc ψ lv.loc) = body ∧
      (ψ.subformulaAt lv.loc = .ex lv.var body ∨ ψ.subformulaAt lv.loc = .all lv.var body) := by
  obtain ⟨pl, hpl, hvpl⟩ := QCFormula.locToPath?_eq_some_of_valid hlv.1
  have hvp0 : (ψ.subformulaAt lv.loc).toShape.validPath [0] = true := by
    rcases hlv.2 with ⟨b, h | h⟩ <;> rw [h] <;> simp [QCBFFormula.toShape, QCFormula.validPath]
  have hsp : ψ.toShape.subformulaAtPath pl = (ψ.subformulaAt lv.loc).toShape := by
    rw [← qcbf_toShape_subformulaAtPath pl ψ]
    simp [QCBFFormula.subformulaAt, QCBFFormula.locToPath?, hpl]
  have hvalid0 : ψ.toShape.validPath (pl ++ [0]) = true :=
    qcValidPath_append_of_subformula pl ψ.toShape [0] hvpl (hsp ▸ hvp0)
  obtain ⟨c, _, hplc, hcpl⟩ := QCFormula.pathToLoc?_eq_some_of_valid hvalid0
  have hchild : quantChildLoc ψ lv.loc = c := by simp [quantChildLoc, QCBFFormula.locToPath?, hpl, hplc]
  rw [hchild]
  have hpar : ψ.isParent lv.loc c = true :=
    QCFormula.isParent_eq_true_iff.mpr ⟨pl, pl ++ [0], 0, hpl, hcpl, rfl⟩
  refine ⟨hpar, ?_⟩
  rcases hlv.2 with ⟨b, h | h⟩
  · exact ⟨b, (freeVars_subset_child_of_quant hpar (Or.inl h)).1, Or.inl h⟩
  · exact ⟨b, (freeVars_subset_child_of_quant hpar (Or.inr h)).1, Or.inr h⟩

private def firstQuantPred (ψ : QCBFFormula) (i v idx : Nat) : Option Nat :=
  let q := idx + 1
  if ψ.toShape.isStrictAncestor q i &&
      decide (¬ (v ∈ (ψ.subformulaAt q).freeVars)) &&
      ((List.range ψ.nodeCount).all fun idx2 =>
        let k := idx2 + 1
        !(ψ.toShape.isStrictAncestor q k && ψ.toShape.isAncestor k i) ||
          decide (v ∈ (ψ.subformulaAt k).freeVars)) then
    some q
  else none

/-- Constructively computes the first quantifier `(j, v)` above `i` in `ψ` for variable `v`. -/
def firstQuantAbove? (ψ : QCBFFormula) (i : LocIdx) (v : Nat) : Option LocatedVar :=
  match ((List.range ψ.nodeCount).filterMap (firstQuantPred ψ i v)).head? with
  | some q => some ⟨q, v⟩
  | none => none

private theorem allAncs_head_spec {ψ : QCBFFormula} {i : LocIdx} {v q : Nat}
    (hhead : firstQuantAbove? ψ i v = some ⟨q, v⟩) :
    ψ.toShape.isStrictAncestor q i = true ∧ ¬ (v ∈ (ψ.subformulaAt q).freeVars) ∧
    (∀ k, ψ.toShape.isStrictAncestor q k = true → ψ.toShape.isAncestor k i = true →
      v ∈ (ψ.subformulaAt k).freeVars) := by
  unfold firstQuantAbove? at hhead
  cases hhd : ((List.range ψ.nodeCount).filterMap (firstQuantPred ψ i v)).head? with
  | none => rw [hhd] at hhead; simp at hhead
  | some q₀ =>
    rw [hhd] at hhead; simp only [Option.some.injEq] at hhead
    have hqeq : q₀ = q := congrArg LocatedVar.loc hhead; subst hqeq
    obtain ⟨idx, _, hsome⟩ := List.mem_filterMap.mp (List.mem_of_head? hhd)
    unfold firstQuantPred at hsome; dsimp only at hsome
    split at hsome
    · rename_i hcond; injection hsome with hq; subst hq
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true'] at hcond
      refine ⟨hcond.1.1, hcond.1.2, fun k hk1 hk2 => ?_⟩
      have hvk : ψ.ValidLoc k := by
        simp only [QCFormula.isStrictAncestor, Bool.and_eq_true] at hk1
        rw [isAncestor_eq_true_iff] at hk1
        obtain ⟨_, pk, _, hpk, _⟩ := hk1.1; exact validLoc_of_locToPath?_eq_some hpk
      have h1 : 1 ≤ k := hvk.1
      have h2 : k ≤ ψ.toShape.nodeCount := hvk.2
      have hk_range : k - 1 < ψ.nodeCount :=
        show k - 1 < ψ.toShape.nodeCount from Nat.lt_of_lt_of_le (Nat.sub_lt h1 Nat.zero_lt_one) h2
      have hspec := hcond.2 (k - 1) hk_range
      rw [Nat.sub_add_cancel h1] at hspec
      rcases hspec with hbad | hgood
      · exfalso; simp [hk1, hk2] at hbad
      · exact hgood
    · contradiction

private theorem firstQuantAbove?_unique {ψ : QCBFFormula} {i v q₁ q₂ : Nat}
    (h1 : ψ.toShape.isStrictAncestor q₁ i = true ∧ ¬ (v ∈ (ψ.subformulaAt q₁).freeVars) ∧
      ∀ k, ψ.toShape.isStrictAncestor q₁ k = true → ψ.toShape.isAncestor k i = true →
        v ∈ (ψ.subformulaAt k).freeVars)
    (h2 : ψ.toShape.isStrictAncestor q₂ i = true ∧ ¬ (v ∈ (ψ.subformulaAt q₂).freeVars) ∧
      ∀ k, ψ.toShape.isStrictAncestor q₂ k = true → ψ.toShape.isAncestor k i = true →
        v ∈ (ψ.subformulaAt k).freeVars) : q₁ = q₂ := by
  have hs1 := h1.1; have hs2 := h2.1
  simp only [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne] at hs1 hs2
  rw [isAncestor_eq_true_iff] at hs1 hs2
  obtain ⟨⟨p1, pi, hp1, hpi, hpr1⟩, _⟩ := hs1; obtain ⟨⟨p2, pi', hp2, hpi', hpr2⟩, _⟩ := hs2
  rw [hpi] at hpi'; injection hpi' with e; subst e; rw [List.isPrefixOf_iff_prefix] at hpr1 hpr2
  have hasym : ∀ {a b : Nat} (pa pb : TreePath), ψ.toShape.locToPath? a = some pa →
      ψ.toShape.locToPath? b = some pb → pa <+: pi → pb <+: pi → pa.length < pb.length →
      ψ.toShape.isStrictAncestor a b = true := fun pa pb hpa hpb h1p h2p hlt => by
    simp only [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne]
    exact ⟨isAncestor_eq_true_iff.mpr ⟨pa, pb, hpa, hpb, by
        rw [List.isPrefixOf_iff_prefix, eq_take_of_prefix h1p, eq_take_of_prefix h2p]
        exact take_prefix_take_of_le pa.length pb.length pi (Nat.le_of_lt hlt)⟩,
      fun he => by subst he; rw [hpa] at hpb; injection hpb with ep; subst ep; omega⟩
  by_cases hlen : p1.length = p2.length
  · have hp_eq : p1 = p2 := (eq_take_of_prefix hpr1).trans (by rw [hlen]; exact (eq_take_of_prefix hpr2).symm)
    subst hp_eq
    have k1 := QCFormula.pathToLoc?_of_locToPath? hp1; have k2 := QCFormula.pathToLoc?_of_locToPath? hp2
    rw [k1] at k2; injection k2
  · cases Nat.lt_or_gt_of_ne hlen with
    | inl hlt => exact False.elim (h2.2.1 (h1.2.2 q₂ (hasym p1 p2 hp1 hp2 hpr1 hpr2 hlt)
        (isAncestor_eq_true_iff.mpr ⟨p2, pi, hp2, hpi, List.isPrefixOf_iff_prefix.mpr hpr2⟩)))
    | inr hgt => exact False.elim (h1.2.1 (h2.2.2 q₁ (hasym p2 p1 hp2 hp1 hpr2 hpr1 hgt)
        (isAncestor_eq_true_iff.mpr ⟨p1, pi, hp1, hpi, List.isPrefixOf_iff_prefix.mpr hpr1⟩)))

private theorem firstQuantAbove?_eq_some_of_spec {ψ : QCBFFormula} {i v q : Nat}
    (hq : ψ.toShape.isStrictAncestor q i = true ∧ ¬ (v ∈ (ψ.subformulaAt q).freeVars) ∧
      ∀ k, ψ.toShape.isStrictAncestor q k = true → ψ.toShape.isAncestor k i = true →
        v ∈ (ψ.subformulaAt k).freeVars) : firstQuantAbove? ψ i v = some ⟨q, v⟩ := by
  have hvq : ψ.ValidLoc q := by
    have ha := hq.1; simp only [QCFormula.isStrictAncestor, Bool.and_eq_true] at ha
    rw [isAncestor_eq_true_iff] at ha; obtain ⟨_, _, hpk, _, _⟩ := ha.1; exact validLoc_of_locToPath?_eq_some hpk
  have hpred : firstQuantPred ψ i v (q - 1) = some q := by
    unfold firstQuantPred; rw [Nat.sub_add_cancel hvq.1]
    have hc : (ψ.toShape.isStrictAncestor q i && decide (¬ (v ∈ (ψ.subformulaAt q).freeVars)) &&
        ((List.range ψ.nodeCount).all fun idx2 =>
          !(ψ.toShape.isStrictAncestor q (idx2 + 1) && ψ.toShape.isAncestor (idx2 + 1) i) ||
            decide (v ∈ (ψ.subformulaAt (idx2 + 1)).freeVars))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true']; refine ⟨⟨hq.1, hq.2.1⟩, fun idx2 _ => ?_⟩
      by_cases h1 : ψ.toShape.isStrictAncestor q (idx2 + 1) = true ∧ ψ.toShape.isAncestor (idx2 + 1) i = true
      · exact Or.inr (hq.2.2 (idx2 + 1) h1.1 h1.2)
      · exact Or.inl (Classical.byContradiction fun hba => h1 (by simpa [Bool.and_eq_true] using hba))
    exact ite_eq_left hc
  have hne_nil : (List.range ψ.nodeCount).filterMap (firstQuantPred ψ i v) ≠ [] := fun hemp =>
    List.not_mem_nil (hemp ▸ List.mem_filterMap.mpr ⟨q - 1, List.mem_range.mpr (by
      have h1 : 1 ≤ q := hvq.1; have h2 : q ≤ ψ.toShape.nodeCount := hvq.2
      change q - 1 < ψ.toShape.nodeCount; omega), hpred⟩)
  unfold firstQuantAbove?
  cases hhd : ((List.range ψ.nodeCount).filterMap (firstQuantPred ψ i v)).head? with
  | none => exact False.elim (hne_nil (List.head?_eq_none_iff.mp hhd))
  | some q₀ =>
    have hfq : firstQuantAbove? ψ i v = some ⟨q₀, v⟩ := by unfold firstQuantAbove?; rw [hhd]
    rw [firstQuantAbove?_unique (allAncs_head_spec hfq) hq]

/-- If `IsLocatedVar ψ lv` and `followsLoc ψ lv i`, then `firstQuantAbove? ψ i lv.var = some lv`. -/
theorem firstQuantAbove?_eq_of_followsLoc {ψ : QCBFFormula} {lv : LocatedVar} {i : LocIdx}
    (hlv : IsLocatedVar ψ lv) (hfl : followsLoc ψ lv i) :
    firstQuantAbove? ψ i lv.var = some lv := by
  simpa using firstQuantAbove?_eq_some_of_spec ⟨hfl.1, not_mem_freeVars_of_locatedVar hlv, hfl.2⟩

/-- Collects the canonical `LocatedVarSet` for variables `V` relative to location `i` in `ψ`. -/
def traceSetFor (ψ : QCBFFormula) (i : LocIdx) (V : VarSet) : LocatedVarSet :=
  SortedSet.ofList (V.elems.filterMap (firstQuantAbove? ψ i))

/-- Existence of a unique first quantifier above `i` for any variable free at `i` in a closed
QCBF instance `ψ` (`ψ.freeVars = SortedSet.empty`). -/
private theorem exists_firstQuantAbove_of_closed {ψ : QCBFFormula} (hclosed : ψ.freeVars = SortedSet.empty)
    {i : LocIdx} {v : Nat} (hi : ψ.ValidLoc i) (hvi : v ∈ (ψ.subformulaAt i).freeVars) :
    ∃ q : Nat, firstQuantAbove? ψ i v = some ⟨q, v⟩ ∧ IsLocatedVar ψ ⟨q, v⟩ ∧ followsLoc ψ ⟨q, v⟩ i := by
  obtain ⟨pi, hpi, hvpi⟩ := QCFormula.locToPath?_eq_some_of_valid hi
  let locOf : Nat → LocIdx := fun m => (ψ.toShape.pathToLoc? (pi.take m)).getD 1
  have hlocOf : ∀ m, ψ.toShape.locToPath? (locOf m) = some (pi.take m) ∧ ψ.ValidLoc (locOf m) := fun m => by
    obtain ⟨qm, hqmv, hpm, hqm⟩ := QCFormula.pathToLoc?_eq_some_of_valid (qcValidPath_take m ψ.toShape pi hvpi)
    have hle : locOf m = qm := by simp [locOf, hpm]
    exact hle ▸ ⟨hqm, hqmv⟩
  have hsub_nil : ∀ l, ψ.toShape.locToPath? l = some [] → ψ.subformulaAt l = ψ := fun l hl => by
    simp [QCBFFormula.subformulaAt, QCBFFormula.locToPath?, hl, QCBFFormula.subformulaAtPath]
  have hloc_inj : ∀ {l p}, ψ.toShape.locToPath? l = some p → (ψ.toShape.pathToLoc? p).getD 1 = l := fun hl => by
    rw [QCFormula.pathToLoc?_of_locToPath? hl]; rfl
  have hpi_pos : 0 < pi.length := by
    cases hpi_nil : pi with
    | cons _ _ => exact Nat.zero_lt_succ _
    | nil => rw [hsub_nil i (hpi_nil ▸ hpi), hclosed] at hvi; exact False.elim (SortedSet.mem_empty v hvi)
  have h0_not : ¬ (v ∈ (ψ.subformulaAt (locOf 0)).freeVars) := fun hv => by
    have h0 := (hlocOf 0).1; rw [List.take_zero] at h0
    exact SortedSet.mem_empty v (hclosed ▸ hsub_nil _ h0 ▸ hv)
  let pBool : Nat → Bool := fun s => decide (¬ (v ∈ (ψ.subformulaAt (locOf (pi.length - s))).freeVars))
  obtain ⟨s, _, hs_ge1, _, hps_true, hs_min⟩ := findFirstTrue_spec pBool pi.length 1 pi.length (by omega) (by omega)
    (by simp only [pBool, Nat.sub_self]; exact decide_eq_true_iff.mpr h0_not)
  have hs_not : ¬ (v ∈ (ψ.subformulaAt (locOf (pi.length - s))).freeVars) := of_decide_eq_true hps_true
  let d := pi.length - s; have hd_lt : d < pi.length := Nat.sub_lt hpi_pos hs_ge1
  let q := locOf d; have hq_spec := hlocOf d
  have hvq_free : ∀ m, d < m → m ≤ pi.length → v ∈ (ψ.subformulaAt (locOf m)).freeVars := fun m hdm hmpi => by
    by_cases hmeq : m = pi.length
    · subst hmeq; have : locOf pi.length = i := by simpa [locOf, List.take_length] using hloc_inj hpi
      exact this ▸ hvi
    · have hpf := hs_min (pi.length - m) (by omega) (by omega)
      simp only [pBool, decide_eq_false_iff_not] at hpf
      rw [show pi.length - (pi.length - m) = m by omega] at hpf; exact Classical.byContradiction hpf
  have hpar_d : ψ.isParent q (locOf (d + 1)) = true := QCFormula.isParent_eq_true_iff.mpr
    ⟨pi.take d, pi.take (d + 1), pi[d], hq_spec.1, (hlocOf (d + 1)).1, List.take_succ_eq_append_getElem hd_lt⟩
  have hlv : IsLocatedVar ψ ⟨q, v⟩ :=
    ⟨hq_spec.2, freeVars_child_diff_of_parent hpar_d (hvq_free (d + 1) (Nat.lt_succ_self d) hd_lt) hs_not⟩
  have hq_strict : ψ.toShape.isStrictAncestor q i = true := by
    simp only [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne]
    exact ⟨isAncestor_eq_true_iff.mpr
        ⟨pi.take d, pi, hq_spec.1, hpi, List.isPrefixOf_iff_prefix.mpr (List.take_prefix d pi)⟩,
      fun he => by
        have h1 := hq_spec.1; rw [show locOf d = i from he, hpi, Option.some.injEq] at h1
        have hlen := congrArg List.length h1; rw [List.length_take_of_le (Nat.le_of_lt hd_lt)] at hlen; omega⟩
  have hfl_cond : ∀ k, ψ.toShape.isStrictAncestor q k = true → ψ.toShape.isAncestor k i = true →
      v ∈ (ψ.subformulaAt k).freeVars := fun k hqk hki => by
    simp only [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne] at hqk
    rw [isAncestor_eq_true_iff] at hqk hki
    obtain ⟨⟨pq, pk, hpq, hpk, hpr1⟩, hqne⟩ := hqk; obtain ⟨pk', pi', hpk', hpi', hpr2⟩ := hki
    rw [hpi] at hpi'; injection hpi' with ei; subst ei; rw [hpk] at hpk'; injection hpk' with ek; subst ek
    rw [hq_spec.1] at hpq; injection hpq with eq; subst eq; rw [List.isPrefixOf_iff_prefix] at hpr1 hpr2
    have hk_le := hpr2.length_le; have hk_gt : d < pk.length := by
      have hlen1 := hpr1.length_le; rw [List.length_take_of_le (Nat.le_of_lt hd_lt)] at hlen1
      by_cases hdeq : d = pk.length
      · exfalso
        have hpk' : ψ.toShape.locToPath? k = some (pi.take d) := by rw [hdeq, ← eq_take_of_prefix hpr2]; exact hpk
        exact hqne ((hloc_inj hq_spec.1).symm.trans (hloc_inj hpk'))
      · omega
    have hloc_k : locOf pk.length = k := by simpa [locOf, ← eq_take_of_prefix hpr2] using hloc_inj hpk
    exact hloc_k ▸ hvq_free pk.length hk_gt hk_le
  exact ⟨q, firstQuantAbove?_eq_some_of_spec ⟨hq_strict, hs_not, hfl_cond⟩, hlv, ⟨hq_strict, hfl_cond⟩⟩

/-- Membership characterization for `traceSetFor`. -/
theorem mem_traceSetFor_iff {ψ : QCBFFormula} {i : LocIdx} {V : VarSet} {lv : LocatedVar} :
    lv ∈ traceSetFor ψ i V ↔ ∃ v ∈ V, firstQuantAbove? ψ i v = some lv := by
  unfold traceSetFor
  rw [SortedSet.mem_ofList, List.mem_filterMap]
  exact ⟨fun ⟨v, h, e⟩ => ⟨v, h, e⟩, fun ⟨v, h, e⟩ => ⟨v, h, e⟩⟩

/-- If `firstQuantAbove? ψ i v = some lv` then `lv.var = v`. -/
theorem var_eq_of_firstQuantAbove? {ψ : QCBFFormula} {i v : Nat} {lv : LocatedVar}
    (h : firstQuantAbove? ψ i v = some lv) : lv.var = v := by
  unfold firstQuantAbove? at h
  cases hhd : ((List.range ψ.nodeCount).filterMap (firstQuantPred ψ i v)).head? with
  | none => rw [hhd] at h; simp at h
  | some q => rw [hhd] at h; simp only [Option.some.injEq] at h; rw [← h]

/-- For closed `ψ` and `V ⊆ free(i)`, `(traceSetFor ψ i V).vars = V`. -/
theorem vars_traceSetFor {ψ : QCBFFormula} (hclosed : ψ.freeVars = SortedSet.empty)
    {i : LocIdx} {V : VarSet} (hi : ψ.ValidLoc i) (hV : V.subset (ψ.subformulaAt i).freeVars) :
    (traceSetFor ψ i V).vars = V := by
  apply SortedSet.ext; intro v; rw [LocatedVarSet.mem_vars]
  constructor
  · rintro ⟨lv, hmem, rfl⟩; rw [mem_traceSetFor_iff] at hmem
    obtain ⟨u, hu, hfq⟩ := hmem; rw [var_eq_of_firstQuantAbove? hfq]; exact hu
  · intro hv; obtain ⟨q, hfq, _, _⟩ := exists_firstQuantAbove_of_closed hclosed hi (hV v hv)
    exact ⟨⟨q, v⟩, mem_traceSetFor_iff.mpr ⟨v, hv, hfq⟩, rfl⟩

private theorem followsLoc_linear_above {ψ : QCBFFormula} {i : LocIdx} {lv₁ lv₂ : LocatedVar}
    (hi : ψ.ValidLoc i) (h1 : followsLoc ψ lv₁ i) (h2 : followsLoc ψ lv₂ i)
    (hne : lv₁.loc ≠ lv₂.loc) :
    followsLoc ψ lv₁ lv₂.loc ∨ followsLoc ψ lv₂ lv₁.loc := by
  obtain ⟨pi, hpi, _⟩ := QCFormula.locToPath?_eq_some_of_valid hi
  have hs1 := h1.1; have hs2 := h2.1
  simp only [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne] at hs1 hs2
  rw [isAncestor_eq_true_iff] at hs1 hs2
  obtain ⟨⟨p1, pi1, hp1, hpi1, hpr1⟩, _⟩ := hs1
  obtain ⟨⟨p2, pi2, hp2, hpi2, hpr2⟩, _⟩ := hs2
  rw [hpi] at hpi1 hpi2; injection hpi1 with e1; subst e1; injection hpi2 with e2; subst e2
  rw [List.isPrefixOf_iff_prefix] at hpr1 hpr2
  have hlen_ne : p1.length ≠ p2.length := by
    intro hlen
    have hp_eq : p1 = p2 := (eq_take_of_prefix hpr1).trans (by rw [hlen]; exact (eq_take_of_prefix hpr2).symm)
    subst hp_eq
    have k1 := QCFormula.pathToLoc?_of_locToPath? hp1; have k2 := QCFormula.pathToLoc?_of_locToPath? hp2
    rw [k1] at k2; injection k2 with eq; exact hne eq
  cases Nat.lt_or_gt_of_ne hlen_ne with
  | inl hlt =>
    have h12 : ψ.toShape.isStrictAncestor lv₁.loc lv₂.loc = true := by
      simp only [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne]
      refine ⟨isAncestor_eq_true_iff.mpr ⟨p1, p2, hp1, hp2, ?_⟩, hne⟩
      rw [List.isPrefixOf_iff_prefix, eq_take_of_prefix hpr1, eq_take_of_prefix hpr2]
      exact take_prefix_take_of_le p1.length p2.length pi (Nat.le_of_lt hlt)
    exact Or.inl (followsLoc_of_between h1 h12
      (isAncestor_eq_true_iff.mpr ⟨p2, pi, hp2, hpi, List.isPrefixOf_iff_prefix.mpr hpr2⟩))
  | inr hgt =>
    have h21 : ψ.toShape.isStrictAncestor lv₂.loc lv₁.loc = true := by
      simp only [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne]
      refine ⟨isAncestor_eq_true_iff.mpr ⟨p2, p1, hp2, hp1, ?_⟩, hne.symm⟩
      rw [List.isPrefixOf_iff_prefix, eq_take_of_prefix hpr1, eq_take_of_prefix hpr2]
      exact take_prefix_take_of_le p2.length p1.length pi (Nat.le_of_lt hgt)
    exact Or.inr (followsLoc_of_between h2 h21
      (isAncestor_eq_true_iff.mpr ⟨p1, pi, hp1, hpi, List.isPrefixOf_iff_prefix.mpr hpr1⟩))

/-- For closed `ψ` and `V ⊆ free(i)`, `traceSetFor ψ i V` is coherent and every element follows to `i`. -/
theorem traceSetFor_coherent {ψ : QCBFFormula} (hclosed : ψ.freeVars = SortedSet.empty)
    {i : LocIdx} {V : VarSet} (hi : ψ.ValidLoc i) (hV : V.subset (ψ.subformulaAt i).freeVars) :
    CoherentSet ψ (traceSetFor ψ i V) ∧ ∀ lv ∈ traceSetFor ψ i V, followsLoc ψ lv i := by
  have hmem_prop : ∀ lv ∈ traceSetFor ψ i V, IsLocatedVar ψ lv ∧ followsLoc ψ lv i := by
    intro lv hlv; rw [mem_traceSetFor_iff] at hlv; obtain ⟨v, hv, hfq⟩ := hlv
    obtain ⟨q, hfq', hqlv, hqfl⟩ := exists_firstQuantAbove_of_closed hclosed hi (hV v hv)
    rw [hfq] at hfq'; injection hfq' with eq; subst eq; exact ⟨hqlv, hqfl⟩
  refine ⟨⟨fun lv h => (hmem_prop lv h).1, fun lv₁ h₁ lv₂ h₂ hne => ?_⟩, fun lv h => (hmem_prop lv h).2⟩
  have hl1 := hmem_prop lv₁ h₁; have hl2 := hmem_prop lv₂ h₂
  by_cases hloc : lv₁.loc = lv₂.loc
  · exfalso
    rcases hl1.1.2 with ⟨b1, hs1 | hs1⟩ <;> rcases hl2.1.2 with ⟨b2, hs2 | hs2⟩
    · rw [← hloc, hs1] at hs2; injection hs2 with ev _
      exact hne (by cases lv₁; cases lv₂; simp only at hloc ev; subst hloc; subst ev; rfl)
    · rw [← hloc, hs1] at hs2; contradiction
    · rw [← hloc, hs1] at hs2; contradiction
    · rw [← hloc, hs1] at hs2; injection hs2 with ev _
      exact hne (by cases lv₁; cases lv₂; simp only at hloc ev; subst hloc; subst ev; rfl)
  · exact followsLoc_linear_above hi hl1.2 hl2.2 hloc

private theorem firstQuantAbove?_isParent_eq {ψ : QCBFFormula} (hclosed : ψ.freeVars = SortedSet.empty)
    {p c : LocIdx} {v : Nat} (hpar : ψ.isParent p c = true)
    (hvp : v ∈ (ψ.subformulaAt p).freeVars) (hvc : v ∈ (ψ.subformulaAt c).freeVars) :
    firstQuantAbove? ψ p v = firstQuantAbove? ψ c v := by
  obtain ⟨hp_v, _⟩ := QCBFFormula.validLoc_of_isParent hpar
  obtain ⟨qp, hfq_p, _, hfl_p⟩ := exists_firstQuantAbove_of_closed hclosed hp_v hvp
  have hfl_c := followsLoc_child_of_parent hpar hfl_p hvc
  rw [hfq_p, firstQuantAbove?_eq_some_of_spec ⟨hfl_c.1, (allAncs_head_spec hfq_p).2.1, hfl_c.2⟩]

private theorem traceSetFor_eq_of_parent_left {ψ : QCBFFormula} (hclosed : ψ.freeVars = SortedSet.empty)
    {p c : LocIdx} {V : VarSet} (hpar : ψ.isParent p c = true)
    (hVp : V.subset (ψ.subformulaAt p).freeVars) (hVc : V.subset (ψ.subformulaAt c).freeVars) :
    traceSetFor ψ p V = traceSetFor ψ c V := by
  apply SortedSet.ext; intro lv; rw [mem_traceSetFor_iff, mem_traceSetFor_iff]
  constructor
  · rintro ⟨v, hv, hfq⟩; exact ⟨v, hv, (firstQuantAbove?_isParent_eq hclosed hpar (hVp v hv) (hVc v hv)) ▸ hfq⟩
  · rintro ⟨v, hv, hfq⟩; exact ⟨v, hv, (firstQuantAbove?_isParent_eq hclosed hpar (hVp v hv) (hVc v hv)).symm ▸ hfq⟩

private theorem traceSetFor_univElim {ψ : QCBFFormula} (hclosed : ψ.freeVars = SortedSet.empty)
    {i j y : Nat} {body : QCBFFormula} {V : VarSet}
    (hpar : ψ.isParent i j = true) (hall : ψ.subformulaAt i = .all y body)
    (hVj : V.subset (ψ.subformulaAt j).freeVars) (hy : y ∈ V) :
    traceSetFor ψ j V = (traceSetFor ψ i (V.erase y)).insert ⟨i, y⟩ := by
  obtain ⟨pi, pj, k, hpi, hpj, hcat⟩ := QCFormula.isParent_eq_true_iff.mp hpar
  have hij_strict : ψ.toShape.isStrictAncestor i j = true := by
    simp only [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne]
    refine ⟨isAncestor_eq_true_iff.mpr ⟨pi, pj, hpi, hpj,
      List.isPrefixOf_iff_prefix.mpr ⟨[k], hcat.symm⟩⟩, fun he => ?_⟩
    rw [he] at hpi; rw [hpi] at hpj; injection hpj with ep; rw [hcat] at ep
    have := congrArg List.length ep; simp at this
  have hnot_i : ¬ (y ∈ (ψ.subformulaAt i).freeVars) := by
    rw [hall, QCBFFormula.freeVars_all, SortedSet.mem_erase]; exact fun hn => hn.1 rfl
  have hmid_y : ∀ m, ψ.toShape.isStrictAncestor i m = true → ψ.toShape.isAncestor m j = true →
      y ∈ (ψ.subformulaAt m).freeVars := fun m him hmj => by
    by_cases hmj_eq : m = j
    · exact hmj_eq ▸ hVj y hy
    · simp only [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne] at him
      exact False.elim (him.2 (isAncestor_antisymm him.1 (isAncestor_parent_of_ne_child hpar hmj hmj_eq)))
  have hfq_y := firstQuantAbove?_eq_some_of_spec ⟨hij_strict, hnot_i, hmid_y⟩
  have hVi : (V.erase y).subset (ψ.subformulaAt i).freeVars := fun u hu => by
    rw [SortedSet.mem_erase] at hu; rw [QCBFFormula.freeVars_all_child hpar hall, SortedSet.mem_erase]
    exact ⟨hu.1, hVj u hu.2⟩
  refine SortedSet.ext fun lv => by rw [SortedSet.mem_insert, mem_traceSetFor_iff, mem_traceSetFor_iff]; exact
    ⟨fun ⟨v, hv, hfq⟩ => if hvy : v = y then Or.inl (by injection (hvy ▸ hfq).symm.trans hfq_y)
      else Or.inr ⟨v, (SortedSet.mem_erase y v V).mpr ⟨hvy, hv⟩,
        (firstQuantAbove?_isParent_eq hclosed hpar (hVi v ((SortedSet.mem_erase y v V).mpr ⟨hvy, hv⟩))
          (hVj v hv)).trans hfq⟩,
     fun h => h.elim (· ▸ ⟨y, hy, hfq_y⟩) fun ⟨v, hv', hfq⟩ => ⟨v, ((SortedSet.mem_erase y v V).mp hv').2,
      (firstQuantAbove?_isParent_eq hclosed hpar (hVi v hv')
        (hVj v ((SortedSet.mem_erase y v V).mp hv').2)).symm.trans hfq⟩⟩

private theorem traceSetFor_union {ψ : QCBFFormula} {i : LocIdx} {U V : VarSet} :
    traceSetFor ψ i (U.union V) = (traceSetFor ψ i U).union (traceSetFor ψ i V) := by
  apply SortedSet.ext; intro lv
  rw [SortedSet.mem_union, mem_traceSetFor_iff, mem_traceSetFor_iff, mem_traceSetFor_iff]
  constructor
  · rintro ⟨v, hv, hfq⟩; rw [SortedSet.mem_union] at hv
    exact hv.elim (fun h => Or.inl ⟨v, h, hfq⟩) (fun h => Or.inr ⟨v, h, hfq⟩)
  · rintro (⟨v, h, hfq⟩ | ⟨v, h, hfq⟩)
    · exact ⟨v, (SortedSet.mem_union U V v).mpr (Or.inl h), hfq⟩
    · exact ⟨v, (SortedSet.mem_union U V v).mpr (Or.inr h), hfq⟩

private theorem traceSetFor_insert {ψ : QCBFFormula} {i v q : Nat} {V : VarSet}
    (hfq_v : firstQuantAbove? ψ i v = some ⟨q, v⟩) :
    traceSetFor ψ i (V.insert v) = (traceSetFor ψ i V).insert ⟨q, v⟩ := by
  apply SortedSet.ext; intro lv
  rw [SortedSet.mem_insert, mem_traceSetFor_iff, mem_traceSetFor_iff]
  constructor
  · rintro ⟨w, hw, hfq⟩; rw [SortedSet.mem_insert] at hw
    rcases hw with hweq | hw'
    · subst hweq; rw [hfq] at hfq_v; injection hfq_v with e; exact Or.inl e
    · exact Or.inr ⟨w, hw', hfq⟩
  · rintro (rfl | ⟨w, hw, hfq⟩)
    · exact ⟨v, (SortedSet.mem_insert v v V).mpr (Or.inl rfl), hfq_v⟩
    · exact ⟨w, (SortedSet.mem_insert v w V).mpr (Or.inr hw), hfq⟩

private theorem TreeClauseProof.validLoc_and_dom_subset {ψ : QCBFFormula} :
    ∀ {j : ClauseJudgement} (_ : TreeClauseProof ψ j),
      ψ.ValidLoc j.loc ∧ j.clause.dom.subset (ψ.subformulaAt j.loc).freeVars
  | _, .leaf i c hi hsub => ⟨hi, fun v hv => by rw [hsub, QCBFFormula.freeVars_clause]; exact hv⟩
  | _, .resolve _ _ _ γ _ hres t₁ t₂ => by
    have ih1 := t₁.validLoc_and_dom_subset; have ih2 := t₂.validLoc_and_dom_subset
    have hdom := Clause.dom_of_resolveOn? hres
    refine ⟨ih1.1, fun w hw => ?_⟩
    change w ∈ γ.dom at hw; rw [hdom, SortedSet.mem_union, SortedSet.mem_erase, SortedSet.mem_erase] at hw
    exact hw.elim (fun h => ih1.2 w h.2) (fun h => ih2.2 w h.2)
  | _, .upwardFlow _ _ _ hpar hsub _ => ⟨(QCBFFormula.validLoc_of_isParent hpar).1, hsub⟩
  | _, .univElim _ _ y _ α hpar hall t => by
    have ih := t.validLoc_and_dom_subset
    refine ⟨(QCBFFormula.validLoc_of_isParent hpar).1, fun v hv => ?_⟩
    change v ∈ (α.erase y).dom at hv; rw [SortedMap.dom_erase, SortedSet.mem_erase] at hv
    rw [QCBFFormula.freeVars_all_child hpar hall, SortedSet.mem_erase]; exact ⟨hv.1, ih.2 v hv.2⟩
  | _, .downwardFlow _ _ _ hpar hsub _ => ⟨(QCBFFormula.validLoc_of_isParent hpar).2, hsub⟩

private theorem resolveOn?_branches {α β γ : Clause} {v : Nat}
    (hres : Clause.resolveOn? α β v = some γ) :
    ∃ (b₁ : Bool), α.lookup? v = some b₁ ∧ β.lookup? v = some (!b₁) ∧
      (∀ w, w ∈ α.dom → w ≠ v → w ∈ γ.dom ∧ γ.lookup? w = α.lookup? w) ∧
      (∀ w, w ∈ β.dom → w ≠ v → w ∈ γ.dom ∧ γ.lookup? w = β.lookup? w) ∧ ¬ (v ∈ γ.dom) := by
  unfold Clause.resolveOn? at hres
  cases ha : α.lookup? v with
  | none => simp [ha] at hres
  | some b₁ => cases hb : β.lookup? v with
    | none => simp [ha, hb] at hres
    | some b₂ =>
      simp only [ha, hb] at hres
      by_cases hopp : (b₁ == !b₂) = true
      · simp only [hopp, ↓reduceIte] at hres
        by_cases hcomp :
            ((α.dom.inter β.dom).elems.all fun u => u == v || α.lookup? u == β.lookup? u) = true
        · simp only [hcomp, ↓reduceIte, Option.some.injEq] at hres
          have hb₂ : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
          subst hb₂; refine ⟨b₁, rfl, rfl, ?_, ?_, ?_⟩
          · intro w hwa hne
            have hmem_e : w ∈ (α.erase v).dom := by rw [SortedMap.dom_erase, SortedSet.mem_erase]; exact ⟨hne, hwa⟩
            exact ⟨by rw [← hres, Clause.dom_merge, SortedSet.mem_union]; exact Or.inl hmem_e,
              by rw [← hres, Clause.lookup_merge, ite_eq_left hmem_e, SortedMap.lookup_erase_of_ne hne]⟩
          · intro w hwb hne
            have hmem_eb : w ∈ (β.erase v).dom := by rw [SortedMap.dom_erase, SortedSet.mem_erase]; exact ⟨hne, hwb⟩
            refine ⟨by rw [← hres, Clause.dom_merge, SortedSet.mem_union]; exact Or.inr hmem_eb, ?_⟩
            rw [← hres, Clause.lookup_merge]; by_cases hmem_ea : w ∈ (α.erase v).dom
            · rw [ite_eq_left hmem_ea, SortedMap.lookup_erase_of_ne hne]
              rw [SortedMap.dom_erase, SortedSet.mem_erase] at hmem_ea
              have hcomp_w := List.all_eq_true.mp hcomp w ((SortedSet.mem_inter α.dom β.dom w).mpr ⟨hmem_ea.2, hwb⟩)
              simp only [beq_false_of_ne hne, Bool.false_or, beq_iff_eq] at hcomp_w; exact hcomp_w
            · rw [ite_eq_right hmem_ea, SortedMap.lookup_erase_of_ne hne]
          · rw [← hres, Clause.dom_merge, SortedSet.mem_union, SortedMap.dom_erase, SortedMap.dom_erase,
              SortedSet.mem_erase, SortedSet.mem_erase]
            exact fun h => h.elim (fun h1 => h1.1 rfl) (fun h2 => h2.1 rfl)
        · simp [hcomp] at hres
      · simp [hopp] at hres

private theorem boolAssign_eval_insert_self (a : SortedMap Bool) (v : Nat) (b : Bool) :
    BoolAssign.eval (a.insert v b) v = b := by
  unfold BoolAssign.eval; rw [SortedMap.lookup_insert, ite_eq_left rfl]; rfl

private theorem boolAssign_eval_insert_ne (a : SortedMap Bool) {v w : Nat} (b : Bool) (hne : w ≠ v) :
    BoolAssign.eval (a.insert v b) w = BoolAssign.eval a w := by
  unfold BoolAssign.eval; rw [SortedMap.lookup_insert, ite_eq_right hne]

private theorem boolAssign_eval_restrict_of_mem (a : SortedMap Bool) {U : VarSet} {w : Nat} (hw : w ∈ U) :
    BoolAssign.eval (a.restrict U) w = BoolAssign.eval a w := by
  unfold BoolAssign.eval; rw [SortedMap.lookup_restrict_of_mem hw]

private theorem thmB1_aux {ψ : QCBFFormula} (hclosed : ψ.freeVars = SortedSet.empty) :
    ∀ {j : ClauseJudgement} (P : TreeClauseProof ψ j) (a : SortedMap Bool),
      a.dom = j.clause.dom → j.clause.satFn (BoolAssign.eval a) = false →
      ∃ T : DetectFalsityTrace,
        T.IsValid ψ ∧
        T.rootLabel = (traceSetFor ψ j.loc j.clause.dom, a) ∧
        T.nodeCount ≤ P.nonFlowCount ∧
        (P.IsNonVacuousUnivElim → T.nodeCount = P.nonFlowCount)
  | _, .leaf i c hi hsub, a, hadom, hafals => by
    have hV : c.dom.subset (ψ.subformulaAt i).freeVars := by
      intro v hv; rw [hsub, QCBFFormula.freeVars_clause]; exact hv
    obtain ⟨hcoh, hfl⟩ := traceSetFor_coherent hclosed hi hV
    have hvars := vars_traceSetFor hclosed hi hV
    exact ⟨.leaf (traceSetFor ψ i c.dom) a i,
      ⟨hcoh, hadom.trans hvars.symm, hi, hfl, c, hsub, hvars.symm, hafals⟩, rfl, Nat.le_refl _, fun _ => rfl⟩
  | _, .resolve i α β γ v hres t₁ t₂, a, hadom, hafals => by
    have hspec := t₁.validLoc_and_dom_subset; have hspec2 := t₂.validLoc_and_dom_subset
    have hV_γ : γ.dom.subset (ψ.subformulaAt i).freeVars := fun w hw => by
      change w ∈ γ.dom at hw; rw [Clause.dom_of_resolveOn? hres, SortedSet.mem_union,
        SortedSet.mem_erase, SortedSet.mem_erase] at hw
      exact hw.elim (fun h => hspec.2 w h.2) (fun h => hspec2.2 w h.2)
    obtain ⟨b₁, hluα, hluβ, hsubα, hsubβ, hvγ⟩ := resolveOn?_branches hres
    have hbranch_spec : ∀ (δ : Clause) (b : Bool), δ.lookup? v = some b →
        (∀ w ∈ δ.dom, w ≠ v → w ∈ γ.dom ∧ γ.lookup? w = δ.lookup? w) →
        let aδ := (a.restrict (δ.dom.erase v)).insert v (!b)
        aδ.dom = δ.dom ∧ δ.satFn (BoolAssign.eval aδ) = false := fun δ b hlu hsub => by
      have hvδ : v ∈ δ.dom := (SortedMap.isSome_lookup_iff_mem_dom δ v).mp (by simp [hlu])
      have hS_sub : (δ.dom.erase v).subset a.dom := fun w hw => by
        rw [SortedSet.mem_erase] at hw; exact hadom ▸ (hsub w hw.2 hw.1).1
      refine ⟨SortedSet.ext fun w => ?_, (Clause.satFn_eq_false_iff _ _).mpr fun w bw hbw => ?_⟩
      · rw [SortedMap.dom_insert, SortedMap.dom_restrict, SortedSet.mem_insert, SortedSet.mem_inter,
          SortedSet.mem_erase]
        by_cases hwv : w = v
        · subst hwv; simp [hvδ]
        · exact ⟨fun h => (h.resolve_left hwv).2.2,
            fun hw => Or.inr ⟨hS_sub w ((SortedSet.mem_erase v w δ.dom).mpr ⟨hwv, hw⟩), hwv, hw⟩⟩
      · by_cases hwv : w = v
        · subst hwv; rw [hlu] at hbw; injection hbw with e; subst e; rw [boolAssign_eval_insert_self]
        · have hw_d : w ∈ δ.dom := (SortedMap.isSome_lookup_iff_mem_dom δ w).mp (by simp [hbw])
          rw [boolAssign_eval_insert_ne _ _ hwv,
            boolAssign_eval_restrict_of_mem _ ((SortedSet.mem_erase v w δ.dom).mpr ⟨hwv, hw_d⟩)]
          exact (Clause.satFn_eq_false_iff γ (BoolAssign.eval a)).mp hafals w bw ((hsub w hw_d hwv).2 ▸ hbw)
    have hvα : v ∈ α.dom := (SortedMap.isSome_lookup_iff_mem_dom α v).mp (by simp [hluα])
    have hvβ : v ∈ β.dom := (SortedMap.isSome_lookup_iff_mem_dom β v).mp (by simp [hluβ])
    let aα := (a.restrict (α.dom.erase v)).insert v (!b₁); let aβ := (a.restrict (β.dom.erase v)).insert v b₁
    have ha_s := hbranch_spec α b₁ hluα hsubα; have hb_s := hbranch_spec β (!b₁) (by cases b₁ <;> exact hluβ) hsubβ
    have haβ_eq : (a.restrict (β.dom.erase v)).insert v (!(!b₁)) = aβ := by simp [aβ, Bool.not_not]
    obtain ⟨T₁, hT₁_val, hT₁_root, hT₁_le, hT₁_eq⟩ := thmB1_aux hclosed t₁ aα ha_s.1 ha_s.2
    obtain ⟨T₂, hT₂_val, hT₂_root, hT₂_le, hT₂_eq⟩ :=
      thmB1_aux hclosed t₂ aβ (haβ_eq ▸ hb_s.1) (haβ_eq ▸ hb_s.2)
    let S := traceSetFor ψ i γ.dom; let S₀ := traceSetFor ψ i (α.dom.erase v)
    let S₁ := traceSetFor ψ i (β.dom.erase v)
    obtain ⟨hcoh_S, _⟩ := traceSetFor_coherent hclosed hspec.1 hV_γ
    have hvars_S := vars_traceSetFor hclosed hspec.1 hV_γ
    have hS_union : S₀.union S₁ = S := by
      dsimp only [S₀, S₁, S]; rw [← traceSetFor_union, Clause.dom_of_resolveOn? hres]
    obtain ⟨q, hfq_v, hlv_q, _⟩ := exists_firstQuantAbove_of_closed hclosed hspec.1 (hspec.2 v hvα)
    let lv_v : LocatedVar := ⟨q, v⟩
    have hcoh_ins : CoherentSet ψ (S.insert lv_v) := by
      rw [← traceSetFor_insert hfq_v]
      exact (traceSetFor_coherent hclosed hspec.1
        (fun w hw => ((SortedSet.mem_insert v w γ.dom).mp hw).elim (· ▸ hspec.2 v hvα) (hV_γ w))).1
    have hnot_lv : ¬ (lv_v ∈ S) := fun hm => hvγ (hvars_S ▸ (LocatedVarSet.mem_vars S v).mpr ⟨lv_v, hm, rfl⟩)
    have hS₀_ins : traceSetFor ψ i α.dom = S₀.insert lv_v := by
      rw [← traceSetFor_insert hfq_v, SortedSet.insert_erase_of_mem hvα]
    have hS₁_ins : traceSetFor ψ i β.dom = S₁.insert lv_v := by
      rw [← traceSetFor_insert hfq_v, SortedSet.insert_erase_of_mem hvβ]
    have hS₀_vars : S₀.vars = α.dom.erase v := vars_traceSetFor hclosed hspec.1
      (fun w hw => hspec.2 w ((SortedSet.mem_erase v w α.dom).mp hw).2)
    have hS₁_vars : S₁.vars = β.dom.erase v := vars_traceSetFor hclosed hspec2.1
      (fun w hw => hspec2.2 w ((SortedSet.mem_erase v w β.dom).mp hw).2)
    cases hb₁ : b₁
    · subst hb₁; exact ⟨.qbranch S a T₂ T₁, ⟨hcoh_S, hadom.trans hvars_S.symm, hT₂_val, hT₁_val, by
          rw [hT₂_root, hT₁_root]; exact ⟨lv_v, S₁, S₀, hlv_q, hnot_lv, hcoh_ins,
            by rw [SortedSet.union_comm]; exact hS_union, hS₁_ins, hS₀_ins,
            by simp [aβ, hS₁_vars, lv_v], by simp [aα, hS₀_vars, lv_v]⟩⟩,
        rfl, by simp only [DetectFalsityTrace.nodeCount, TreeClauseProof.nonFlowCount]; omega, fun hnv => by
          simp only [TreeClauseProof.IsNonVacuousUnivElim, DetectFalsityTrace.nodeCount,
            TreeClauseProof.nonFlowCount] at hnv ⊢; rw [hT₂_eq hnv.2, hT₁_eq hnv.1]; omega⟩
    · subst hb₁; exact ⟨.qbranch S a T₁ T₂, ⟨hcoh_S, hadom.trans hvars_S.symm, hT₁_val, hT₂_val, by
          rw [hT₁_root, hT₂_root]; exact ⟨lv_v, S₀, S₁, hlv_q, hnot_lv, hcoh_ins, hS_union, hS₀_ins, hS₁_ins,
            by simp [aα, hS₀_vars, lv_v], by simp [aβ, hS₁_vars, lv_v]⟩⟩,
        rfl, by simp only [DetectFalsityTrace.nodeCount, TreeClauseProof.nonFlowCount]; omega, fun hnv => by
          simp only [TreeClauseProof.IsNonVacuousUnivElim, DetectFalsityTrace.nodeCount,
            TreeClauseProof.nonFlowCount] at hnv ⊢; rw [hT₁_eq hnv.1, hT₂_eq hnv.2]⟩
  | _, .upwardFlow i j α hpar hsub t, a, hadom, hafals => by
    obtain ⟨T, hTval, hTroot, hTle, hTeq⟩ := thmB1_aux hclosed t a hadom hafals
    exact ⟨T, hTval, by simpa [TreeClauseProof.nonFlowCount,
      traceSetFor_eq_of_parent_left hclosed hpar hsub t.validLoc_and_dom_subset.2] using hTroot, hTle, hTeq⟩
  | _, .downwardFlow i j α hpar hsub t, a, hadom, hafals => by
    obtain ⟨T, hTval, hTroot, hTle, hTeq⟩ := thmB1_aux hclosed t a hadom hafals
    exact ⟨T, hTval, by simpa [TreeClauseProof.nonFlowCount,
      traceSetFor_eq_of_parent_left hclosed hpar t.validLoc_and_dom_subset.2 hsub] using hTroot, hTle, hTeq⟩
  | _, .univElim i j y body α hpar hall t, a, hadom, hafals => by
    have htj := t.validLoc_and_dom_subset; by_cases hy : y ∈ α.dom
    · obtain ⟨by_val, hby⟩ := Option.isSome_iff_exists.mp ((SortedMap.isSome_lookup_iff_mem_dom α y).mpr hy)
      let a' := a.insert y (!by_val)
      have hdom_a' : a'.dom = α.dom := SortedSet.ext fun u => by
        rw [SortedMap.dom_insert, SortedSet.mem_insert]; by_cases huy : u = y
        · subst huy; simp [hy]
        · rw [hadom, show u ∈ (α.erase y).dom ↔ u ∈ α.dom by
            rw [SortedMap.dom_erase, SortedSet.mem_erase]; exact ⟨(·.2), fun h => ⟨huy, h⟩⟩]; simp [huy]
      have hfals_a' : α.satFn (BoolAssign.eval a') = false := (Clause.satFn_eq_false_iff _ _).mpr fun w bw hbw => by
        by_cases hwy : w = y
        · subst hwy; rw [hby] at hbw; injection hbw with e; subst e; rw [boolAssign_eval_insert_self]
        · rw [boolAssign_eval_insert_ne a (!by_val) hwy]
          exact (Clause.satFn_eq_false_iff (α.erase y) (BoolAssign.eval a)).mp hafals w bw
            (by rw [SortedMap.lookup_erase_of_ne hwy]; exact hbw)
      obtain ⟨T', hT'val, hT'root, hT'le, hT'eq⟩ := thmB1_aux hclosed t a' hdom_a' hfals_a'
      obtain ⟨hi_v, _⟩ := QCBFFormula.validLoc_of_isParent hpar
      have hsub_er : (α.erase y).dom.subset (ψ.subformulaAt i).freeVars := fun u hu => by
        rw [SortedMap.dom_erase, SortedSet.mem_erase] at hu
        rw [QCBFFormula.freeVars_all_child hpar hall, SortedSet.mem_erase]; exact ⟨hu.1, htj.2 u hu.2⟩
      let S := traceSetFor ψ i (α.erase y).dom; obtain ⟨hcoh_S, hfl_S⟩ := traceSetFor_coherent hclosed hi_v hsub_er
      have hvars_S := vars_traceSetFor hclosed hi_v hsub_er; let lv_y : LocatedVar := ⟨i, y⟩
      have hnot_lv : ¬ (lv_y ∈ S) := fun hm => ((SortedSet.mem_erase y y α.dom).mp
        (SortedMap.dom_erase α y ▸ hvars_S ▸ (LocatedVarSet.mem_vars S y).mpr ⟨lv_y, hm, rfl⟩)).1 rfl
      have hS_ins : traceSetFor ψ j α.dom = S.insert lv_y := by
        dsimp only [S]; rw [SortedMap.dom_erase]; exact traceSetFor_univElim hclosed hpar hall htj.2 hy
      exact ⟨.univ S a T', ⟨hcoh_S, hadom.trans hvars_S.symm, hT'val, hT'root ▸
          ⟨lv_y, ⟨hi_v, body, hall⟩, hnot_lv, hfl_S, hS_ins, !by_val, rfl⟩⟩,
        rfl, by simp only [DetectFalsityTrace.nodeCount, TreeClauseProof.nonFlowCount]; omega, fun hnv => by
          simp only [TreeClauseProof.IsNonVacuousUnivElim, DetectFalsityTrace.nodeCount,
            TreeClauseProof.nonFlowCount] at hnv ⊢; rw [hT'eq hnv.2]⟩
    · have heq_er : α.erase y = α := SortedMap.ext (SortedSet.ext fun u => by
          rw [SortedMap.dom_erase, SortedSet.mem_erase]; exact ⟨(·.2), fun hu => ⟨fun he => hy (he ▸ hu), hu⟩⟩)
        (fun u hu => SortedMap.lookup_erase_of_ne ((SortedMap.dom_erase α y ▸ SortedSet.mem_erase y u α.dom).mp hu).1)
      obtain ⟨T', hT'val, hT'root, hT'le, _⟩ :=
        thmB1_aux hclosed t a (hadom.trans (congrArg SortedMap.dom heq_er)) (by rw [← heq_er]; exact hafals)
      have hsub_i : α.dom.subset (ψ.subformulaAt i).freeVars := fun u hu => by
        rw [QCBFFormula.freeVars_all_child hpar hall, SortedSet.mem_erase]; exact ⟨fun he => hy (he ▸ hu), htj.2 u hu⟩
      have htr_eq : traceSetFor ψ i (α.erase y).dom = traceSetFor ψ j α.dom := by
        rw [heq_er]; exact traceSetFor_eq_of_parent_left hclosed hpar hsub_i htj.2
      exact ⟨T', hT'val, htr_eq ▸ hT'root, by simp only [TreeClauseProof.nonFlowCount]; omega,
        fun hnv => False.elim (hy hnv.1)⟩

private theorem thmB1_root_setup (ψ : QCBFFormula) :
    (SortedMap.empty : SortedMap Bool).dom = Clause.empty.dom ∧
      traceSetFor ψ 1 Clause.empty.dom = SortedSet.empty := by
  refine ⟨SortedSet.ext fun v => ⟨fun hv => False.elim (SortedSet.mem_empty v (SortedMap.dom_empty ▸ hv)),
      fun hv => False.elim (SortedSet.mem_empty v hv)⟩, SortedSet.ext fun lv => ?_⟩
  rw [mem_traceSetFor_iff]
  exact ⟨fun ⟨_, hv, _⟩ => False.elim (SortedSet.mem_empty _ hv), fun h => False.elim (SortedSet.mem_empty _ h)⟩

/-- **Theorem B.1 (General `TreeClauseProof` → `DetectFalsityTrace` with `≤`)**. -/
theorem thmB1_proof_to_trace_le {ψ : QCBFFormula} (hclosed : ψ.freeVars = SortedSet.empty)
    (P : TreeClauseProof ψ ⟨1, Clause.empty⟩) :
    ∃ T : DetectFalsityTrace,
      T.IsValid ψ ∧ T.rootLabel = (SortedSet.empty, SortedMap.empty) ∧ T.nodeCount ≤ P.nonFlowCount := by
  have ⟨he, htr⟩ := thmB1_root_setup ψ
  obtain ⟨T, hval, hroot, hle, _⟩ := thmB1_aux hclosed P (SortedMap.empty : SortedMap Bool) he (Clause.satFn_empty _)
  exact ⟨T, hval, htr ▸ hroot, hle⟩

/-- **Theorem B.1 (`[Chen14-E6]` Non-vacuous `TreeClauseProof` → `DetectFalsityTrace` with exact `=`)**. -/
theorem thmB1_proof_to_trace {ψ : QCBFFormula} (hclosed : ψ.freeVars = SortedSet.empty)
    (P : TreeClauseProof ψ ⟨1, Clause.empty⟩) (hnv : P.IsNonVacuousUnivElim) :
    ∃ T : DetectFalsityTrace,
      T.IsValid ψ ∧ T.rootLabel = (SortedSet.empty, SortedMap.empty) ∧ T.nodeCount = P.nonFlowCount := by
  have ⟨he, htr⟩ := thmB1_root_setup ψ
  obtain ⟨T, hval, hroot, _, heq⟩ := thmB1_aux hclosed P (SortedMap.empty : SortedMap Bool) he (Clause.satFn_empty _)
  exact ⟨T, hval, htr ▸ hroot, heq hnv⟩

/-! ### `Theorem B.2` & `Theorem 4.5` (`DetectFalsityTrace` → Non-Vacuous `TreeClauseProof`) -/

private theorem anc_eq_of_len_le {ψ : QCBFFormula} {i j : LocIdx} {pi pj : TreePath}
    (hij : ψ.toShape.isAncestor i j = true) (hpi : ψ.toShape.locToPath? i = some pi)
    (hpj : ψ.toShape.locToPath? j = some pj) (hlen : pj.length ≤ pi.length) : i = j := by
  rw [isAncestor_eq_true_iff] at hij; obtain ⟨pi', pj', hpi', hpj', hpr⟩ := hij
  rw [hpi] at hpi'; injection hpi' with e1; subst e1
  rw [hpj] at hpj'; injection hpj' with e2; subst e2; rw [List.isPrefixOf_iff_prefix] at hpr
  have hpeq := hpr.eq_of_length (Nat.le_antisymm hlen hpr.length_le).symm; subst hpeq
  have k1 := QCFormula.pathToLoc?_of_locToPath? hpi; have k2 := QCFormula.pathToLoc?_of_locToPath? hpj
  rw [k1] at k2; exact Option.some.inj k2

private theorem anc_parent_step {ψ : QCBFFormula} {i j : LocIdx} {pi pj : TreePath} {d : Nat}
    (hj : ψ.ValidLoc j) (hij : ψ.toShape.isAncestor i j = true)
    (hpi : ψ.toShape.locToPath? i = some pi) (hpj : ψ.toShape.locToPath? j = some pj)
    (hlen : pj.length - pi.length = d + 1) :
    ∃ (p : LocIdx) (p_path : TreePath), ψ.ValidLoc p ∧ ψ.toShape.locToPath? p = some p_path ∧
      ψ.isParent p j = true ∧ ψ.toShape.isAncestor i p = true ∧
      ψ.toShape.isAncestor p j = true ∧ p_path.length - pi.length = d := by
  have hj_pos : 0 < pj.length := by omega
  obtain ⟨pj', hpj', hv_j⟩ := QCFormula.locToPath?_eq_some_of_valid hj
  rw [hpj] at hpj'; injection hpj' with epj; subst epj
  let p_path := pj.take (pj.length - 1)
  obtain ⟨p, hvp, _, hloc_to_p⟩ :=
    QCFormula.pathToLoc?_eq_some_of_valid (qcValidPath_take (pj.length - 1) ψ.toShape pj hv_j)
  have hcat : pj = p_path ++ [pj[pj.length - 1]] := by
    have h := List.take_succ_eq_append_getElem (i := pj.length - 1) (l := pj) (by omega)
    rw [Nat.sub_add_cancel hj_pos, List.take_length] at h; exact h
  have hpar : ψ.isParent p j = true :=
    QCFormula.isParent_eq_true_iff.mpr ⟨p_path, pj, pj[pj.length - 1], hloc_to_p, hpj, hcat⟩
  rw [isAncestor_eq_true_iff] at hij; obtain ⟨pi', pj2, hpi', hpj2, hpr⟩ := hij
  rw [hpi] at hpi'; injection hpi' with e1; subst e1
  rw [hpj] at hpj2; injection hpj2 with e2; subst e2; rw [List.isPrefixOf_iff_prefix] at hpr
  have hip : ψ.toShape.isAncestor i p = true := isAncestor_eq_true_iff.mpr ⟨pi, p_path, hpi, hloc_to_p,
    List.isPrefixOf_iff_prefix.mpr (by rw [eq_take_of_prefix hpr]; exact take_prefix_take_of_le _ _ pj (by omega))⟩
  have hpj_anc : ψ.toShape.isAncestor p j = true :=
    isAncestor_eq_true_iff.mpr ⟨p_path, pj, hloc_to_p, hpj, List.isPrefixOf_iff_prefix.mpr (List.take_prefix _ _)⟩
  have hlen_p : p_path.length = pj.length - 1 := List.length_take_of_le (Nat.sub_le _ _)
  exact ⟨p, p_path, hvp, hloc_to_p, hpar, hip, hpj_anc, by omega⟩

private theorem chainUpwardFlow (ψ : QCBFFormula) (α : Clause) :
    ∀ (d : Nat) (i j : LocIdx) (pi pj : TreePath),
      ψ.ValidLoc j → ψ.toShape.isAncestor i j = true →
      (∀ k, ψ.toShape.isAncestor i k = true → ψ.toShape.isAncestor k j = true →
        α.dom.subset (ψ.subformulaAt k).freeVars) →
      ψ.toShape.locToPath? i = some pi → ψ.toShape.locToPath? j = some pj →
      pj.length - pi.length = d → (P : TreeClauseProof ψ ⟨j, α⟩) →
      ∃ Q : TreeClauseProof ψ ⟨i, α⟩,
        Q.nonFlowCount = P.nonFlowCount ∧ (P.IsNonVacuousUnivElim → Q.IsNonVacuousUnivElim)
  | 0, i, j, pi, pj, _, hij, _, hpi, hpj, hlen0, P => by
    have heq := anc_eq_of_len_le hij hpi hpj (by omega); subst heq; exact ⟨P, rfl, id⟩
  | d + 1, i, j, pi, pj, hj, hij, hfree, hpi, hpj, hlen_succ, P => by
    obtain ⟨p, p_path, hvp, hloc_to_p, hpar, hip, hpj_anc, hlen_p⟩ := anc_parent_step hj hij hpi hpj hlen_succ
    exact chainUpwardFlow ψ α d i p pi p_path hvp hip
      (fun k hik hkp => hfree k hik (isAncestor_trans hkp hpj_anc))
      hpi hloc_to_p hlen_p (.upwardFlow p j α hpar (hfree p hip hpj_anc) P)

private theorem chainDownwardFlow (ψ : QCBFFormula) (α : Clause) :
    ∀ (d : Nat) (i j : LocIdx) (pi pj : TreePath),
      ψ.ValidLoc j → ψ.toShape.isAncestor i j = true →
      (∀ k, ψ.toShape.isAncestor i k = true → ψ.toShape.isAncestor k j = true →
        α.dom.subset (ψ.subformulaAt k).freeVars) →
      ψ.toShape.locToPath? i = some pi → ψ.toShape.locToPath? j = some pj →
      pj.length - pi.length = d → (P : TreeClauseProof ψ ⟨i, α⟩) →
      ∃ Q : TreeClauseProof ψ ⟨j, α⟩,
        Q.nonFlowCount = P.nonFlowCount ∧ (P.IsNonVacuousUnivElim → Q.IsNonVacuousUnivElim)
  | 0, i, j, pi, pj, _, hij, _, hpi, hpj, hlen0, P => by
    have heq := anc_eq_of_len_le hij hpi hpj (by omega); subst heq; exact ⟨P, rfl, id⟩
  | d + 1, i, j, pi, pj, hj, hij, hfree, hpi, hpj, hlen_succ, P => by
    obtain ⟨p, p_path, hvp, hloc_to_p, hpar, hip, hpj_anc, hlen_p⟩ := anc_parent_step hj hij hpi hpj hlen_succ
    obtain ⟨Q, hcnt, hnv⟩ := chainDownwardFlow ψ α d i p pi p_path hvp hip
      (fun k hik hkp => hfree k hik (isAncestor_trans hkp hpj_anc)) hpi hloc_to_p hlen_p P
    exact ⟨.downwardFlow j p α hpar (hfree j hij (isAncestor_refl hj)) Q, hcnt, hnv⟩

private def pathLen (ψ : QCBFFormula) (i : LocIdx) : Nat :=
  (ψ.locToPath? i).getD [] |>.length

private def deepestLoc? (ψ : QCBFFormula) (S : LocatedVarSet) : Option LocatedVar :=
  S.elems.foldl (fun acc lv => match acc with
    | none => some lv
    | some best => if pathLen ψ best.loc ≤ pathLen ψ lv.loc then some lv else some best) none

private theorem deepestLoc?_spec {ψ : QCBFFormula} {S : LocatedVarSet} (hcoh : CoherentSet ψ S) :
    (S = SortedSet.empty → deepestLoc? ψ S = none) ∧
    (S ≠ SortedSet.empty → ∃ lv_m, deepestLoc? ψ S = some lv_m ∧ lv_m ∈ S ∧
      ∀ lv ∈ S, lv ≠ lv_m → followsLoc ψ lv lv_m.loc) := by
  let step : Option LocatedVar → LocatedVar → Option LocatedVar := fun acc lv => match acc with
    | none => some lv | some b => if pathLen ψ b.loc ≤ pathLen ψ lv.loc then some lv else some b
  let step' (b lv : LocatedVar) : LocatedVar := if pathLen ψ b.loc ≤ pathLen ψ lv.loc then lv else b
  have hfold_opt : ∀ (l : List LocatedVar) (b : LocatedVar), l.foldl step (some b) = some (l.foldl step' b) :=
    fun l => by induction l with
      | nil => intro b; rfl
      | cons x xs ih => intro b; simp only [List.foldl_cons, step, step']; split <;> exact ih _
  have hfold_le : ∀ (l : List LocatedVar) (b : LocatedVar), (∀ x ∈ l, x ∈ S) → b ∈ S →
      l.foldl step' b ∈ S ∧ pathLen ψ b.loc ≤ pathLen ψ (l.foldl step' b).loc ∧
        ∀ x ∈ l, pathLen ψ x.loc ≤ pathLen ψ (l.foldl step' b).loc := fun l => by
    induction l with
    | nil => intro b _ hb; exact ⟨hb, Nat.le_refl _, fun _ hx => False.elim (List.not_mem_nil hx)⟩
    | cons x xs ih =>
      intro b hl hb; have hxS := hl x List.mem_cons_self
      have hst : step' b x ∈ S := by dsimp only [step']; split; exact hxS; exact hb
      obtain ⟨hmS, hge_st, hge_xs⟩ := ih (step' b x) (fun y hy => hl y (List.mem_cons_of_mem x hy)) hst
      have hb_le : pathLen ψ b.loc ≤ pathLen ψ (step' b x).loc := by
        by_cases hle : pathLen ψ b.loc ≤ pathLen ψ x.loc <;> simp [step', hle]
      have hx_le : pathLen ψ x.loc ≤ pathLen ψ (step' b x).loc := by
        by_cases hle : pathLen ψ b.loc ≤ pathLen ψ x.loc <;> simp [step', hle]; omega
      rw [List.foldl_cons]; exact ⟨hmS, Nat.le_trans hb_le hge_st, fun y hy => (List.mem_cons.mp hy).elim
        (fun hxy => by subst hxy; exact Nat.le_trans hx_le hge_st) (hge_xs y)⟩
  refine ⟨fun hemp => by have h0 : S.elems = [] := (by rw [hemp]; rfl); simp [deepestLoc?, h0], fun hne => ?_⟩
  cases he : S.elems with
  | nil => exact False.elim (hne (SortedSet.ext fun lv =>
      show lv ∈ S.elems ↔ lv ∈ (SortedSet.empty : LocatedVarSet).elems by rw [he]; rfl))
  | cons x xs =>
    have hxS : x ∈ S := show x ∈ S.elems by rw [he]; exact List.mem_cons_self
    obtain ⟨hmS, hx_le, hxs_le⟩ :=
      hfold_le xs x (fun y hy => show y ∈ S.elems by rw [he]; exact List.mem_cons_of_mem x hy) hxS
    refine ⟨xs.foldl step' x, by unfold deepestLoc?; rw [he, List.foldl_cons]; exact hfold_opt xs x,
      hmS, fun lv hlv hne_lv => (hcoh.2 lv hlv (xs.foldl step' x) hmS hne_lv).elim id fun hrev => ?_⟩
    exfalso; have hstrict := hrev.1; simp only [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne] at hstrict
    rw [isAncestor_eq_true_iff] at hstrict; obtain ⟨⟨pm, pl, hpm, hpl, hpr⟩, hloc_ne⟩ := hstrict
    rw [List.isPrefixOf_iff_prefix] at hpr
    have hle1 : pathLen ψ lv.loc ≤ pathLen ψ (xs.foldl step' x).loc := by
      change lv ∈ S.elems at hlv; rw [he] at hlv; exact (List.mem_cons.mp hlv).elim (· ▸ hx_le) (hxs_le lv)
    have hplen : pathLen ψ (xs.foldl step' x).loc < pathLen ψ lv.loc := by
      simp only [pathLen, QCBFFormula.locToPath?, hpm, hpl, Option.getD_some]
      have hle_pr := hpr.length_le; by_cases heq : pm.length = pl.length
      · exfalso; have hpeq := hpr.eq_of_length heq; subst hpeq
        have k1 := QCFormula.pathToLoc?_of_locToPath? hpm; have k2 := QCFormula.pathToLoc?_of_locToPath? hpl
        rw [k1] at k2; injection k2 with eq; exact hloc_ne eq
      · omega
    omega

/-- Canonical target subformula location for a coherent set `S`: root `1` when `S = ∅`, otherwise the
single child of the deepest located variable in `S`. -/
def targetLoc (ψ : QCBFFormula) (S : LocatedVarSet) : LocIdx :=
  match deepestLoc? ψ S with
  | none => 1
  | some lv_m => quantChildLoc ψ lv_m.loc

private theorem followsLoc_child_target_of_mem {ψ : QCBFFormula} {lv_m : LocatedVar} {j : LocIdx}
    (hm : IsLocatedVar ψ lv_m) (hfl : followsLoc ψ lv_m j) :
    ψ.toShape.isAncestor (quantChildLoc ψ lv_m.loc) j = true := by
  obtain ⟨hpar, _, _, hquant⟩ := quantChildLoc_spec hm
  obtain ⟨pm, pc, k, hpm, hpc, hcat⟩ := QCFormula.isParent_eq_true_iff.mp hpar
  have ha0 : ∀ {a rest}, ψ.toShape.validPath (pm ++ a :: rest) = true → a = 0 := fun {a rest} hv_p => by
    have htk := qcValidPath_take (pm.length + 1) ψ.toShape (pm ++ a :: rest) hv_p
    rw [show pm ++ a :: rest = (pm ++ [a]) ++ rest by simp,
      List.take_left' (by simp : (pm ++ [a]).length = pm.length + 1)] at htk
    have hv0 := (qcbfSubformulaAtPath_append_single pm ψ a htk).1
    have hsp_pm : ψ.subformulaAtPath pm = ψ.subformulaAt lv_m.loc := by
      simp [QCBFFormula.subformulaAt, QCBFFormula.locToPath?, hpm]
    rw [hsp_pm] at hv0
    rcases hquant with hq | hq <;> rw [hq] at hv0 <;> cases a <;>
      first | rfl | simp [QCBFFormula.toShape, QCFormula.validPath] at hv0
  have hk0 : k = 0 := by
    obtain ⟨pc', hpc', hvc⟩ := QCFormula.locToPath?_eq_some_of_valid (QCBFFormula.validLoc_of_isParent hpar).2
    rw [hpc] at hpc'; injection hpc' with e; subst e; exact ha0 (hcat ▸ hvc)
  subst hk0
  have hs := hfl.1; simp only [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne] at hs
  rw [isAncestor_eq_true_iff] at hs; obtain ⟨⟨pm', pj, hpm', hpj, hpr⟩, hne⟩ := hs
  rw [hpm] at hpm'; injection hpm' with e; subst e; rw [List.isPrefixOf_iff_prefix] at hpr
  obtain ⟨suf, hsuf⟩ := hpr; cases suf with
  | nil =>
    have : pm = pj := by simp at hsuf; exact hsuf
    subst this; have k1 := QCFormula.pathToLoc?_of_locToPath? hpm; have k2 := QCFormula.pathToLoc?_of_locToPath? hpj
    rw [k1] at k2; injection k2 with eq; exact False.elim (hne eq)
  | cons a rest =>
    have ha : a = 0 := by
      obtain ⟨pj', hpj', hvj⟩ := QCFormula.locToPath?_eq_some_of_valid (validLoc_of_locToPath?_eq_some hpj)
      rw [hpj] at hpj'; injection hpj' with e; subst e; exact ha0 (hsuf ▸ hvj)
    subst ha
    exact isAncestor_eq_true_iff.mpr ⟨pc, pj, hpc, hpj,
      List.isPrefixOf_iff_prefix.mpr ⟨rest, by rw [hcat, List.append_assoc]; exact hsuf⟩⟩

private theorem isStrictAncestor_parent_of_ancestor_child {ψ : QCBFFormula} {lv_m : LocatedVar} {k : LocIdx}
    (hm : IsLocatedVar ψ lv_m) (hk : ψ.toShape.isAncestor (quantChildLoc ψ lv_m.loc) k = true) :
    ψ.toShape.isStrictAncestor lv_m.loc k = true := by
  obtain ⟨hpar, _, _, _⟩ := quantChildLoc_spec hm
  obtain ⟨pm, pc, c, hpm, hpc, hcat⟩ := QCFormula.isParent_eq_true_iff.mp hpar
  rw [isAncestor_eq_true_iff] at hk; obtain ⟨pc', pk, hpc', hpk, hpr⟩ := hk
  rw [hpc] at hpc'; injection hpc' with e; subst e; rw [List.isPrefixOf_iff_prefix] at hpr
  simp only [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne]
  have hpm_pc : pm <+: pc := ⟨[c], hcat.symm⟩
  refine ⟨isAncestor_eq_true_iff.mpr ⟨pm, pk, hpm, hpk,
    List.isPrefixOf_iff_prefix.mpr (hpm_pc.trans hpr)⟩, fun he => ?_⟩
  subst he; rw [hpm] at hpk; injection hpk with ep
  have hlen := hpr.length_le; rw [← ep, hcat] at hlen; simp at hlen; omega

private theorem liftToTargetLoc (ψ : QCBFFormula) (S : LocatedVarSet)
    (a : SortedMap Bool) (loc : LocIdx) (hcoh : CoherentSet ψ S) (hadom : a.dom = S.vars)
    (hloc_v : ψ.ValidLoc loc) (hfl_all : ∀ lv ∈ S, followsLoc ψ lv loc)
    (P : TreeClauseProof ψ ⟨loc, boolAssignToClause a⟩) :
    ∃ Q : TreeClauseProof ψ ⟨targetLoc ψ S, boolAssignToClause a⟩,
      Q.nonFlowCount = P.nonFlowCount ∧ (P.IsNonVacuousUnivElim → Q.IsNonVacuousUnivElim) := by
  classical
  obtain ⟨p_loc, hp_loc, _⟩ := QCFormula.locToPath?_eq_some_of_valid hloc_v
  have hdom_vars : (boolAssignToClause a).dom = S.vars := by rw [dom_boolAssignToClause, hadom]
  by_cases hS_empty : S = SortedSet.empty
  · have htgt : targetLoc ψ S = 1 := by simp [targetLoc, (deepestLoc?_spec hcoh).1 hS_empty]
    have h1_p : ψ.toShape.locToPath? 1 = some [] := QCFormula.locToPath?_one _
    have h1_anc : ψ.toShape.isAncestor 1 loc = true :=
      isAncestor_eq_true_iff.mpr ⟨[], p_loc, h1_p, hp_loc, List.isPrefixOf_iff_prefix.mpr List.nil_prefix⟩
    obtain ⟨Q, hcnt, hnv⟩ := chainUpwardFlow ψ (boolAssignToClause a) (p_loc.length - [].length)
      1 loc [] p_loc hloc_v h1_anc
      (fun _ _ _ v hv => by
        rw [hdom_vars, hS_empty, LocatedVarSet.mem_vars] at hv; obtain ⟨lv, hm, _⟩ := hv
        exact False.elim (SortedSet.mem_empty lv hm))
      h1_p hp_loc rfl P
    obtain ⟨Q', hcnt', hnv'⟩ :=
      TreeClauseProof.cast (congrArg (fun x => ClauseJudgement.mk x (boolAssignToClause a)) htgt.symm) Q
    exact ⟨Q', hcnt'.trans hcnt, fun h => hnv' (hnv h)⟩
  · obtain ⟨lv_m, hdeep, hm_mem, hm_prev⟩ := (deepestLoc?_spec hcoh).2 hS_empty
    have htgt : targetLoc ψ S = quantChildLoc ψ lv_m.loc := by simp [targetLoc, hdeep]
    have hlv_m := hcoh.1 lv_m hm_mem
    have hm_anc := followsLoc_child_target_of_mem hlv_m (hfl_all lv_m hm_mem)
    obtain ⟨pm, hpm, _⟩ :=
      QCFormula.locToPath?_eq_some_of_valid (QCBFFormula.validLoc_of_isParent (quantChildLoc_spec hlv_m).1).2
    obtain ⟨Q, hcnt, hnv⟩ := chainUpwardFlow ψ (boolAssignToClause a) (p_loc.length - pm.length)
      (quantChildLoc ψ lv_m.loc) loc pm p_loc hloc_v hm_anc
      (fun k hk_tgt hk_loc v hv => by
        rw [hdom_vars, LocatedVarSet.mem_vars] at hv; obtain ⟨lv, hlv_mem, rfl⟩ := hv
        have hstrict := isStrictAncestor_parent_of_ancestor_child hlv_m hk_tgt
        by_cases hlv_eq : lv = lv_m
        · exact (hfl_all lv hlv_mem).2 k (hlv_eq ▸ hstrict) hk_loc
        · have hfl_lm := hm_prev lv hlv_mem hlv_eq
          exact (hfl_all lv hlv_mem).2 k (isStrictAncestor_trans hfl_lm.1 hstrict) hk_loc)
      hpm hp_loc rfl P
    obtain ⟨Q', hcnt', hnv'⟩ :=
      TreeClauseProof.cast (congrArg (fun x => ClauseJudgement.mk x (boolAssignToClause a)) htgt.symm) Q
    exact ⟨Q', hcnt'.trans hcnt, fun h => hnv' (hnv h)⟩

private theorem thmB2_aux (ψ : QCBFFormula) :
    ∀ (T : DetectFalsityTrace), T.IsValid ψ →
      ∃ P : TreeClauseProof ψ ⟨targetLoc ψ T.rootLabel.1, boolAssignToClause T.rootLabel.2⟩,
        P.IsNonVacuousUnivElim ∧ P.nonFlowCount = T.nodeCount
  | .leaf S a loc, hval => by
    dsimp only [DetectFalsityTrace.rootLabel]
    obtain ⟨hcoh, hadom, hloc_v, hfl_all, c, hsub_c, hcdom, hcfals⟩ := hval
    have heq_c : c = boolAssignToClause a := eq_boolAssignToClause_of_satFn_false (hcdom.trans hadom.symm) hcfals
    obtain ⟨hleaf, hleaf_cnt, hleaf_nv⟩ :=
      TreeClauseProof.cast (congrArg (ClauseJudgement.mk loc) heq_c) (.leaf loc c hloc_v hsub_c)
    obtain ⟨Q, hcnt, hnv⟩ := liftToTargetLoc ψ S a loc hcoh hadom hloc_v hfl_all hleaf
    exact ⟨Q, hnv (hleaf_nv trivial), hcnt.trans (hleaf_cnt.trans rfl)⟩
  | .univ S a child, hval => by
    dsimp only [DetectFalsityTrace.rootLabel]
    obtain ⟨hcoh, hadom, hchild_val, lv_y, hlv_y_univ, hnot_y, hfl_S, hS'_eq, b, ha'_eq⟩ := hval
    obtain ⟨P_c0, hP_nv, hP_cnt⟩ := thmB2_aux ψ child hchild_val; have hlv_y := hlv_y_univ.toIsLocatedVar
    have hcoh' : CoherentSet ψ (S.insert lv_y) :=
      ⟨fun lv h => ((SortedSet.mem_insert lv_y lv S).mp h).elim (· ▸ hlv_y) (hcoh.1 lv),
       fun lv₁ h₁ lv₂ h₂ hne => by
         rw [SortedSet.mem_insert] at h₁ h₂; rcases h₁ with rfl | h1 <;> rcases h₂ with rfl | h2
         · exact False.elim (hne rfl)
         · exact Or.inr (hfl_S lv₂ h2)
         · exact Or.inl (hfl_S lv₁ h1)
         · exact hcoh.2 lv₁ h1 lv₂ h2 hne⟩
    have hm_deep : deepestLoc? ψ (S.insert lv_y) = some lv_y := by
      obtain ⟨lv_m, hdeep, hm_mem, hm_prev⟩ := (deepestLoc?_spec hcoh').2 (fun hemp =>
        SortedSet.mem_empty lv_y (hemp ▸ (SortedSet.mem_insert lv_y lv_y S).mpr (Or.inl rfl)))
      exact (if h : lv_m = lv_y then h ▸ hdeep else False.elim (isStrictAncestor_antisymm
        (hm_prev lv_y ((SortedSet.mem_insert lv_y lv_y S).mpr (Or.inl rfl)) (Ne.symm h)).1
        (hfl_S lv_m (((SortedSet.mem_insert lv_y lv_m S).mp hm_mem).resolve_left h)).1))
    have htgt' : targetLoc ψ (S.insert lv_y) = quantChildLoc ψ lv_y.loc := by simp [targetLoc, hm_deep]
    obtain ⟨P_c', hPc'_cnt, hPc'_nv⟩ := TreeClauseProof.cast (by
      rw [show child.rootLabel.1 = S.insert lv_y from hS'_eq, show child.rootLabel.2 = a.insert lv_y.var b from ha'_eq,
        htgt']) P_c0
    obtain ⟨hpar_y, _, _, _⟩ := quantChildLoc_spec hlv_y; rcases hlv_y_univ.2 with ⟨body_u, hall_u⟩
    have hy_not_a : ¬ (lv_y.var ∈ a.dom) := fun hmem => by
      rw [hadom, LocatedVarSet.mem_vars] at hmem; obtain ⟨lv_x, hx_S, hx_v⟩ := hmem
      exact hnot_y ((coherent_var_inj hcoh' ((SortedSet.mem_insert lv_y lv_x S).mpr (Or.inr hx_S))
        ((SortedSet.mem_insert lv_y lv_y S).mpr (Or.inl rfl)) hx_v) ▸ hx_S)
    have her_a' : (boolAssignToClause (a.insert lv_y.var b)).erase lv_y.var = boolAssignToClause a := by
      rw [erase_boolAssignToClause]; congr 1; apply SortedMap.ext
      · apply SortedSet.ext; intro u; rw [SortedMap.dom_erase, SortedMap.dom_insert, SortedSet.mem_erase,
          SortedSet.mem_insert]; by_cases hu : u = lv_y.var <;> simp [hu, hy_not_a]
      · intro u hu; rw [SortedMap.dom_erase, SortedMap.dom_insert, SortedSet.mem_erase, SortedSet.mem_insert] at hu
        rw [SortedMap.lookup_erase_of_ne hu.1, SortedMap.lookup_insert, ite_eq_right hu.1]
    obtain ⟨P_u, hPu_cnt, hPu_nv⟩ := TreeClauseProof.cast (congrArg (ClauseJudgement.mk lv_y.loc) her_a')
      (.univElim lv_y.loc (quantChildLoc ψ lv_y.loc) lv_y.var body_u
        (boolAssignToClause (a.insert lv_y.var b)) hpar_y hall_u P_c')
    have hy_in_a' : lv_y.var ∈ (boolAssignToClause (a.insert lv_y.var b)).dom := by
      rw [dom_boolAssignToClause, SortedMap.dom_insert, SortedSet.mem_insert]; exact Or.inl rfl
    obtain ⟨Q, hQ_cnt, hQ_nv⟩ := liftToTargetLoc ψ S a lv_y.loc hcoh hadom hlv_y.1 hfl_S P_u
    exact ⟨Q, hQ_nv (hPu_nv ⟨hy_in_a', hPc'_nv hP_nv⟩), by
      rw [hQ_cnt, hPu_cnt]; change 1 + P_c'.nonFlowCount = 1 + child.nodeCount; rw [hPc'_cnt, hP_cnt]⟩
  | .qbranch S a left right, hval => by
    dsimp only [DetectFalsityTrace.rootLabel]
    obtain ⟨hcoh, hadom, hl_val, hr_val, lv_u, S₀, S₁, _, hnot_u, hcoh_ins,
      hunion, hS₀'_eq, hS₁'_eq, ha₀'_eq, ha₁'_eq⟩ := hval
    obtain ⟨P_l0, hPl_nv, hPl_cnt⟩ := thmB2_aux ψ left hl_val
    obtain ⟨P_r0, hPr_nv, hPr_cnt⟩ := thmB2_aux ψ right hr_val
    let a₀' := (a.restrict S₀.vars).insert lv_u.var false; let a₁' := (a.restrict S₁.vars).insert lv_u.var true
    obtain ⟨P_l, hPl'_cnt, hPl'_nv⟩ := TreeClauseProof.cast
      (by rw [show left.rootLabel.1 = S₀.insert lv_u from hS₀'_eq, show left.rootLabel.2 = a₀' from ha₀'_eq]) P_l0
    obtain ⟨P_r, hPr'_cnt, hPr'_nv⟩ := TreeClauseProof.cast
      (by rw [show right.rootLabel.1 = S₁.insert lv_u from hS₁'_eq, show right.rootLabel.2 = a₁' from ha₁'_eq]) P_r0
    have hS₀_S : S₀.subset S := fun x hx => hunion ▸ (SortedSet.mem_union S₀ S₁ x).mpr (Or.inl hx)
    have hS₁_S : S₁.subset S := fun x hx => hunion ▸ (SortedSet.mem_union S₀ S₁ x).mpr (Or.inr hx)
    have hbranch_sub : ∀ (S_b : LocatedVarSet), S_b.subset S →
        (S_b.insert lv_u).subset (S.insert lv_u) ∧ CoherentSet ψ (S_b.insert lv_u) := fun S_b hsubS =>
      let hs : (S_b.insert lv_u).subset (S.insert lv_u) := fun x hx =>
        ((SortedSet.mem_insert lv_u x S_b).mp hx).elim (· ▸ (SortedSet.mem_insert lv_u lv_u S).mpr (Or.inl rfl))
          (fun hx' => (SortedSet.mem_insert lv_u x S).mpr (Or.inr (hsubS x hx')))
      ⟨hs, ⟨fun x hx => hcoh_ins.1 x (hs x hx), fun x hx y hy => hcoh_ins.2 x (hs x hx) y (hs y hy)⟩⟩
    obtain ⟨lv_max, _, hmax_mem, hmax_prev⟩ := (deepestLoc?_spec hcoh_ins).2 (fun hemp =>
      SortedSet.mem_empty lv_u (hemp ▸ (SortedSet.mem_insert lv_u lv_u S).mpr (Or.inl rfl)))
    let m := quantChildLoc ψ lv_max.loc; have hlv_max := hcoh_ins.1 lv_max hmax_mem
    obtain ⟨hpar_max, _, _, hquant_max⟩ := quantChildLoc_spec hlv_max
    have hm_v : ψ.ValidLoc m := (QCBFFormula.validLoc_of_isParent hpar_max).2
    obtain ⟨pm, hpm, _⟩ := QCFormula.locToPath?_eq_some_of_valid hm_v
    have hm_anc_self : ψ.toShape.isAncestor lv_max.loc m = true := by
      obtain ⟨p_max, p_m, c, hp1, hp2, hcat⟩ := QCFormula.isParent_eq_true_iff.mp hpar_max
      exact isAncestor_eq_true_iff.mpr ⟨p_max, p_m, hp1, hp2, List.isPrefixOf_iff_prefix.mpr ⟨[c], hcat.symm⟩⟩
    have hdom_branch : ∀ (S_b : LocatedVarSet) (bval : Bool), S_b.subset S →
        ((a.restrict S_b.vars).insert lv_u.var bval).dom = LocatedVarSet.vars (S_b.insert lv_u) := fun S_b _ hsubS =>
      SortedSet.ext fun w => by
        rw [SortedMap.dom_insert, SortedMap.dom_restrict, SortedSet.mem_insert, SortedSet.mem_inter,
          hadom, LocatedVarSet.mem_vars S w, LocatedVarSet.mem_vars S_b w, LocatedVarSet.mem_vars (S_b.insert lv_u) w]
        exact ⟨fun h => h.elim (· ▸ ⟨lv_u, (SortedSet.mem_insert lv_u lv_u S_b).mpr (Or.inl rfl), rfl⟩)
            (fun ⟨_, lv', hb, he⟩ => ⟨lv', (SortedSet.mem_insert lv_u lv' S_b).mpr (Or.inr hb), he⟩),
          fun ⟨lv, hb', he⟩ => ((SortedSet.mem_insert lv_u lv S_b).mp hb').elim
            (fun h => Or.inl (he ▸ congrArg LocatedVar.var h)) (fun hb => Or.inr ⟨⟨lv, hsubS lv hb, he⟩, ⟨lv, hb, he⟩⟩)⟩
    have hmove : ∀ (S_b : LocatedVarSet) (a_b : SortedMap Bool), CoherentSet ψ (S_b.insert lv_u) →
        (S_b.insert lv_u).subset (S.insert lv_u) → a_b.dom = LocatedVarSet.vars (S_b.insert lv_u) →
        ∀ Pb : TreeClauseProof ψ ⟨targetLoc ψ (S_b.insert lv_u), boolAssignToClause a_b⟩,
        ∃ Qb : TreeClauseProof ψ ⟨m, boolAssignToClause a_b⟩,
          Qb.nonFlowCount = Pb.nonFlowCount ∧ (Pb.IsNonVacuousUnivElim → Qb.IsNonVacuousUnivElim) :=
      fun S_b a_b hcoh_b hsub_b hadom_b Pb => by
      obtain ⟨lv_b, hdeep_b, hb_mem, hb_prev⟩ := (deepestLoc?_spec hcoh_b).2 (fun hemp =>
        SortedSet.mem_empty lv_u (hemp ▸ (SortedSet.mem_insert lv_u lv_u S_b).mpr (Or.inl rfl)))
      obtain ⟨Pb', hPb'_cnt, hPb'_nv⟩ := TreeClauseProof.cast (congrArg (fun x => ClauseJudgement.mk x
        (boolAssignToClause a_b)) (by simp [targetLoc, hdeep_b] :
          targetLoc ψ (S_b.insert lv_u) = quantChildLoc ψ lv_b.loc)) Pb
      by_cases hb_eq : lv_b = lv_max
      · obtain ⟨Qb, hQcnt, hQnv⟩ := TreeClauseProof.cast
          (congrArg (fun x => ClauseJudgement.mk (quantChildLoc ψ x.loc) (boolAssignToClause a_b)) hb_eq) Pb'
        exact ⟨Qb, hQcnt.trans hPb'_cnt, fun h => hQnv (hPb'_nv h)⟩
      · have hlv_b := hcoh_b.1 lv_b hb_mem; have hb_fl_max := hmax_prev lv_b (hsub_b lv_b hb_mem) hb_eq
        have hb_anc_m := isAncestor_trans (followsLoc_child_target_of_mem hlv_b hb_fl_max) hm_anc_self
        obtain ⟨pb, hpb, _⟩ :=
          QCFormula.locToPath?_eq_some_of_valid (QCBFFormula.validLoc_of_isParent (quantChildLoc_spec hlv_b).1).2
        have hnot_max_in_b : ¬ (lv_max ∈ S_b.insert lv_u) := fun hm_in =>
          isStrictAncestor_antisymm hb_fl_max.1 (hb_prev lv_max hm_in (Ne.symm hb_eq)).1
        obtain ⟨Qb, hcnt, hnv⟩ := chainDownwardFlow ψ (boolAssignToClause a_b) (pm.length - pb.length)
          (quantChildLoc ψ lv_b.loc) m pb pm hm_v hb_anc_m (fun w hw_b hw_m v hv => by
            rw [dom_boolAssignToClause, hadom_b, LocatedVarSet.mem_vars] at hv; obtain ⟨lv, hlv_mem, rfl⟩ := hv
            have hfl_lv_max := hmax_prev lv (hsub_b lv hlv_mem) (fun he => hnot_max_in_b (he ▸ hlv_mem))
            by_cases hwm : w = m
            · exact hwm ▸ (freeVars_subset_child_of_quant hpar_max hquant_max).2 lv.var
                (hfl_lv_max.2 lv_max.loc hfl_lv_max.1 (isAncestor_refl hlv_max.1))
            · have hstrict := isStrictAncestor_parent_of_ancestor_child hlv_b hw_b
              exact hfl_lv_max.2 w (if hlv_eq_b : lv = lv_b then hlv_eq_b ▸ hstrict else
                isStrictAncestor_trans (hb_prev lv hlv_mem hlv_eq_b).1 hstrict)
                (isAncestor_parent_of_ne_child hpar_max hw_m hwm)) hpb hpm rfl Pb'
        exact ⟨Qb, hcnt.trans hPb'_cnt, fun h => hnv (hPb'_nv h)⟩
    obtain ⟨Ql, hQl_cnt, hQl_nv⟩ :=
      hmove S₀ a₀' (hbranch_sub S₀ hS₀_S).2 (hbranch_sub S₀ hS₀_S).1 (hdom_branch S₀ false hS₀_S) P_l
    obtain ⟨Qr, hQr_cnt, hQr_nv⟩ :=
      hmove S₁ a₁' (hbranch_sub S₁ hS₁_S).2 (hbranch_sub S₁ hS₁_S).1 (hdom_branch S₁ true hS₁_S) P_r
    have hu_not_sub : ∀ {S_b : LocatedVarSet}, S_b.subset S → ¬ (lv_u.var ∈ S_b.vars) := fun hsubS hm => by
      rw [LocatedVarSet.mem_vars] at hm; obtain ⟨lv, hlv_b, hveq⟩ := hm
      exact hnot_u ((coherent_var_inj hcoh_ins ((SortedSet.mem_insert lv_u lv S).mpr (Or.inr (hsubS lv hlv_b)))
        ((SortedSet.mem_insert lv_u lv_u S).mpr (Or.inl rfl)) hveq) ▸ hsubS lv hlv_b)
    have hunion_vars : S₀.vars.union S₁.vars = a.dom := SortedSet.ext fun w => by
      rw [hadom, SortedSet.mem_union, LocatedVarSet.mem_vars, LocatedVarSet.mem_vars,
        LocatedVarSet.mem_vars, ← hunion]
      exact ⟨fun h => h.elim (fun ⟨lv, h0, e⟩ => ⟨lv, (SortedSet.mem_union S₀ S₁ lv).mpr (Or.inl h0), e⟩)
          (fun ⟨lv, h1, e⟩ => ⟨lv, (SortedSet.mem_union S₀ S₁ lv).mpr (Or.inr h1), e⟩),
        fun ⟨lv, h, e⟩ => ((SortedSet.mem_union S₀ S₁ lv).mp h).elim
          (fun h0 => Or.inl ⟨lv, h0, e⟩) (fun h1 => Or.inr ⟨lv, h1, e⟩)⟩
    let P_mid : TreeClauseProof ψ ⟨m, boolAssignToClause a⟩ := .resolve m (boolAssignToClause a₀')
      (boolAssignToClause a₁') (boolAssignToClause a) lv_u.var
      (resolve_boolAssignToClause (hu_not_sub hS₀_S) (hu_not_sub hS₁_S) hunion_vars) Ql Qr
    have hP_mid_nv : P_mid.IsNonVacuousUnivElim := ⟨hQl_nv (hPl'_nv hPl_nv), hQr_nv (hPr'_nv hPr_nv)⟩
    have hfin_eq : 1 + Ql.nonFlowCount + Qr.nonFlowCount = 1 + left.nodeCount + right.nodeCount := by
      rw [hQl_cnt, hQr_cnt, hPl'_cnt, hPr'_cnt, hPl_cnt, hPr_cnt]
    by_cases hmax_in_S : lv_max ∈ S
    · obtain ⟨lv_m, hdeep_S, hm_mem, hm_prev⟩ :=
        (deepestLoc?_spec hcoh).2 (fun hemp => SortedSet.mem_empty lv_max (hemp ▸ hmax_in_S))
      have hm_eq_S : lv_m = lv_max := if h : lv_m = lv_max then h else False.elim <| isStrictAncestor_antisymm
        (hmax_prev lv_m ((SortedSet.mem_insert lv_u lv_m S).mpr (Or.inr hm_mem)) h).1
        (hm_prev lv_max hmax_in_S (Ne.symm h)).1
      obtain ⟨Q, hQ_cnt, hQ_nv⟩ := TreeClauseProof.cast (congrArg (fun x => ClauseJudgement.mk x (boolAssignToClause a))
        (by simp [targetLoc, hdeep_S, hm_eq_S, m] : m = targetLoc ψ S)) P_mid
      exact ⟨Q, hQ_nv hP_mid_nv, hQ_cnt.trans hfin_eq⟩
    · obtain ⟨Q, hQ_cnt, hQ_nv⟩ := liftToTargetLoc ψ S a m hcoh hadom hm_v (fun lv hlv => by
        have hfl_max := hmax_prev lv ((SortedSet.mem_insert lv_u lv S).mpr (Or.inr hlv))
          (fun he => hmax_in_S (he ▸ hlv))
        exact followsLoc_child_of_parent hpar_max hfl_max ((freeVars_subset_child_of_quant hpar_max hquant_max).2 lv.var
          (hfl_max.2 lv_max.loc hfl_max.1 (isAncestor_refl hlv_max.1)))) P_mid
      exact ⟨Q, hQ_nv hP_mid_nv, hQ_cnt.trans hfin_eq⟩

/-- **Theorem B.2 (`DetectFalsityTrace` → Non-Vacuous `TreeClauseProof`)**. -/
theorem thmB2_trace_to_proof (ψ : QCBFFormula) (T : DetectFalsityTrace) (hval : T.IsValid ψ)
    (hroot : T.rootLabel = (SortedSet.empty, SortedMap.empty)) :
    ∃ P : TreeClauseProof ψ ⟨1, Clause.empty⟩, P.IsNonVacuousUnivElim ∧ P.nonFlowCount = T.nodeCount := by
  obtain ⟨P, hnv, hcnt⟩ := thmB2_aux ψ T hval
  have h1 : targetLoc ψ T.rootLabel.1 = 1 := by
    rw [hroot]; simp [targetLoc, deepestLoc?, show (SortedSet.empty : LocatedVarSet).elems = [] from rfl]
  have h2 : boolAssignToClause T.rootLabel.2 = Clause.empty := by
    rw [hroot]; exact SortedMap.ext (dom_boolAssignToClause _) fun v hv => by
      rw [dom_boolAssignToClause] at hv; exact False.elim (SortedSet.mem_empty v hv)
  obtain ⟨Q, hQcnt, hQnv⟩ := TreeClauseProof.cast (show (⟨targetLoc ψ T.rootLabel.1,
    boolAssignToClause T.rootLabel.2⟩ : ClauseJudgement) = ⟨1, Clause.empty⟩ by rw [h1, h2]) P
  exact ⟨Q, hQnv hnv, hQcnt.trans hcnt⟩

/-- **Theorem 4.5 (Exact Equivalence: `DetectFalsityTrace` ↔ Non-Vacuous `TreeClauseProof`)**. -/
theorem thm45_trace_iff_treeClauseProof {ψ : QCBFFormula} (hclosed : ψ.freeVars = SortedSet.empty)
    (s : Nat) :
    (∃ T : DetectFalsityTrace, T.IsValid ψ ∧
        T.rootLabel = (SortedSet.empty, SortedMap.empty) ∧ T.nodeCount = s) ↔
      (∃ P : TreeClauseProof ψ ⟨1, Clause.empty⟩,
        P.IsNonVacuousUnivElim ∧ P.nonFlowCount = s) := by
  constructor
  · rintro ⟨T, hval, hroot, rfl⟩; exact thmB2_trace_to_proof ψ T hval hroot
  · rintro ⟨P, hnv, rfl⟩; exact thmB1_proof_to_trace hclosed P hnv

/-! ## Section 2: `k`-Judgement Consistency, `k`-Constraint Systems, and Theorem 5.3 (`§5` / App. C) -/

/-- A pair `(φ, B)` is `k`-judgement consistent when `(1, ∅, ∅)` is not derivable in width `≤ k`. -/
def JudgeConsistent (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) (k : Nat) : Prop :=
  ¬ DerivableInWidth φ sig B k ⟨1, SortedSet.empty, SortedSet.empty⟩

/-- Valid `k`-constraint-system index `(i, V)`: `i` is valid in `φ`, `V ⊆ free(φ(i))`, and `|V| ≤ k`. -/
def QCIndex (φ : QCFormula) (k : Nat) (i : LocIdx) (V : VarSet) : Prop :=
  φ.ValidLoc i ∧ V.subset (φ.subformulaAt i).freeVars ∧ V.card ≤ k

private theorem qc_validLoc_one (φ : QCFormula) : φ.ValidLoc 1 := ⟨Nat.le_refl 1, φ.nodeCount_pos⟩

private theorem qc_validLoc_of_isParent {φ : QCFormula} {i j : LocIdx} (hpar : φ.isParent i j = true) :
    φ.ValidLoc i ∧ φ.ValidLoc j := by
  obtain ⟨pi, pj, _, hpi, hpj, _⟩ := QCFormula.isParent_eq_true_iff.mp hpar
  exact ⟨validLoc_of_locToPath?_eq_some hpi, validLoc_of_locToPath?_eq_some hpj⟩

private theorem qcIndex_root_empty (φ : QCFormula) (k : Nat) : QCIndex φ k 1 SortedSet.empty :=
  ⟨qc_validLoc_one φ, fun _ hv => False.elim (SortedSet.mem_empty _ hv), Nat.zero_le k⟩

private theorem qcIndex_subset {φ : QCFormula} {k : Nat} {i : LocIdx} {V U : VarSet}
    (h : QCIndex φ k i V) (hUV : U.subset V) : QCIndex φ k i U :=
  ⟨h.1, SortedSet.subset_trans hUV h.2.1, Nat.le_trans (SortedSet.card_le_of_subset hUV) h.2.2⟩

/-- Explicit `k`-constraint system `(F_{i,V})` matching Chen (2014) Definition 5.1 / Appendix C
with exact edge intersection domain `V ⊆ free(φ(i)) ∩ free(φ(j))`. -/
structure KConstraintSystem (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) (k : Nat) where
  -- Relation `F i V` stored at tree node `i` for variable subset `V`.
  F : LocIdx → VarSet → AssignSet
  -- Every tuple in `F i V` is a valid assignment over `V`.
  valid_mem : ∀ {i V f}, QCIndex φ k i V → f ∈ F i V → Assign.Valid sig B V f
  -- Every valid constraint `(i, V)` (`|V| ≤ k`) is nonempty.
  nonempty : ∀ {i V}, QCIndex φ k i V → F i V ≠ SortedSet.empty
  -- Atomic constraint satisfaction when relation arity fits within width `k`.
  atom_sat : ∀ {i r args}, φ.ValidLoc i → φ.subformulaAt i = .atom r args →
    (SortedSet.ofList args).card ≤ k → ∀ f ∈ F i (SortedSet.ofList args), B.relInterp r (args.map f.eval) = true
  -- Projection closure (`F i V|_{U} ⊆ F i U`).
  proj_closed : ∀ {i V U}, QCIndex φ k i V → U.subset V → ∀ f ∈ F i V, f.restrict U ∈ F i U
  -- Projection surjectivity (`F i U ⊆ F i V|_{U}`).
  proj_surj : ∀ {i V U}, QCIndex φ k i V → U.subset V → ∀ g ∈ F i U, ∃ f ∈ F i V, f.restrict U = g
  -- Edge agreement on shared free subsets `V ⊆ free(i) ∩ free(j)` of size `≤ k`.
  edge_eq : ∀ {i j V}, φ.isParent i j = true →
    V.subset (φ.subformulaAt i).freeVars → V.subset (φ.subformulaAt j).freeVars →
    V.card ≤ k → F i V = F j V
  -- Universal quantifier closure (`∀`-witnesses extend `F i (V \ {y})` into `F j V`).
  univ_closed : ∀ {i j y body V}, φ.isParent i j = true → φ.subformulaAt i = .all y body →
    y ∈ V → QCIndex φ k j V → ∀ g ∈ F i (V.erase y), ∀ b < B.domSize (sig.varSort y), g.insert y b ∈ F j V

private theorem lemmaC1_tuples_subset {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {k : Nat} (S : KConstraintSystem φ sig B k) {P : List Judgement}
    (hP : IsJudgementProof φ sig B P) (hw : proofWidth P ≤ k) :
    ∀ {n : Nat}, n ≤ P.length → ∀ j ∈ P.take n, ∀ f ∈ S.F j.loc j.vars, f ∈ j.tuples := by
  intro n; induction n with
  | zero => intro _ _ hj; simp at hj
  | succ n ih =>
    intro hn j hj f hf; have hlt : n < P.length := hn
    rw [List.take_succ_eq_append_getElem hlt, List.mem_append] at hj
    rcases hj with hj_prev | hj_eq
    · exact ih (Nat.le_of_lt hlt) j hj_prev f hf
    · rw [List.mem_singleton] at hj_eq
      have hstep : ValidStep φ sig B (P.take n) j := hj_eq ▸ hP n hlt
      have hmemP : j ∈ P := hj_eq ▸ List.getElem_mem hlt
      have hv := valid_of_isJudgementProof hP j hmemP
      have hidx_n : QCIndex φ k j.loc j.vars := ⟨hv.1, hv.2.1, Nat.le_trans (mem_proofWidth_ge hmemP) hw⟩
      cases hstep with
      | atom i r args hi hsub =>
        exact mem_atomConstraint.mpr ⟨S.valid_mem hidx_n hf, S.atom_sat hi hsub hidx_n.2.2 f hf⟩
      | trivial _ _ _ _ => exact mem_trivialConstraint.mpr (S.valid_mem hidx_n hf)
      | proj j₀ U hj₀ hUV =>
        have hj₀_P : j₀ ∈ P := List.mem_of_mem_take hj₀; have hj₀_v := valid_of_isJudgementProof hP j₀ hj₀_P
        obtain ⟨f₀, hf₀_S, hf₀_eq⟩ := S.proj_surj
          ⟨hj₀_v.1, hj₀_v.2.1, Nat.le_trans (mem_proofWidth_ge hj₀_P) hw⟩ hUV f hf
        exact mem_projConstraint.mpr ⟨S.valid_mem hidx_n hf, f₀, ih (Nat.le_of_lt hlt) j₀ hj₀ f₀ hf₀_S, hf₀_eq⟩
      | join j₁ j₂ hj₁ hj₂ hloc => exact mem_joinConstraint.mpr ⟨S.valid_mem hidx_n hf,
          ih (Nat.le_of_lt hlt) j₁ hj₁ _ (S.proj_closed hidx_n (SortedSet.subset_union_left j₁.vars j₂.vars) f hf),
          ih (Nat.le_of_lt hlt) j₂ hj₂ _
            (hloc ▸ S.proj_closed hidx_n (SortedSet.subset_union_right j₁.vars j₂.vars) f hf)⟩
      | upwardFlow i j₀ hj₀ hpar hsub =>
        have heq := S.edge_eq hpar hsub (valid_of_isJudgementProof hP j₀ (List.mem_of_mem_take hj₀)).2.1 hidx_n.2.2
        exact ih (Nat.le_of_lt hlt) j₀ hj₀ f (heq ▸ hf)
      | univElim i y body j₀ hj₀ hpar hall hy =>
        have hj₀_P : j₀ ∈ P := List.mem_of_mem_take hj₀; have hj₀_v := valid_of_isJudgementProof hP j₀ hj₀_P
        refine mem_univElimConstraint.mpr ⟨S.valid_mem hidx_n hf, fun b hb =>
          ih (Nat.le_of_lt hlt) j₀ hj₀ (f.insert y b)
            (S.univ_closed hpar hall hy ⟨hj₀_v.1, hj₀_v.2.1, Nat.le_trans (mem_proofWidth_ge hj₀_P) hw⟩ f hf b hb)⟩
      | downwardFlow jloc j₀ hj₀ hpar hsub =>
        have heq := S.edge_eq hpar (valid_of_isJudgementProof hP j₀ (List.mem_of_mem_take hj₀)).2.1 hsub hidx_n.2.2
        exact ih (Nat.le_of_lt hlt) j₀ hj₀ f (heq.symm ▸ hf)

/-- **Lemma C.1 (`KConstraintSystem → JudgeConsistent`)**: existence of a `k`-constraint system implies
`k`-judgement consistency. -/
theorem lemmaC1_kSystem_implies_kConsistent {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {k : Nat} (S : KConstraintSystem φ sig B k) : JudgeConsistent φ sig B k := by
  rintro ⟨P, hP, hw, hmem⟩
  have hsub := lemmaC1_tuples_subset S hP hw (Nat.le_refl P.length) ⟨1, SortedSet.empty, SortedSet.empty⟩
    (by simpa using hmem)
  exact S.nonempty (qcIndex_root_empty φ k) (SortedSet.ext fun f =>
    ⟨fun hf => False.elim (SortedSet.mem_empty f (hsub f hf)),
     fun hf => False.elim (SortedSet.mem_empty f hf)⟩)

private noncomputable def canonicalF (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig)
    (k : Nat) (i : LocIdx) (V : VarSet) : AssignSet := by
  classical
  exact (allAssigns sig B V).filter fun f =>
    ¬ ∃ G : AssignSet, DerivableInWidth φ sig B k ⟨i, V, G⟩ ∧ ¬ (f ∈ G)

private theorem mem_canonicalF {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {k : Nat} {i : LocIdx} {V : VarSet} {f : Assign} :
    f ∈ canonicalF φ sig B k i V ↔
      Assign.Valid sig B V f ∧ ∀ G : AssignSet, DerivableInWidth φ sig B k ⟨i, V, G⟩ → f ∈ G := by
  classical
  unfold canonicalF
  rw [SortedSet.mem_filter, decide_eq_true_eq, mem_allAssigns]
  constructor
  · rintro ⟨hv, hne⟩; exact ⟨hv, fun G hG => Classical.byContradiction fun hn => hne ⟨G, hG, hn⟩⟩
  · rintro ⟨hv, hall⟩; exact ⟨hv, fun ⟨G, hG, hn⟩ => hn (hall G hG)⟩

private theorem derivable_inter_same {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {k : Nat} {i : LocIdx} {V : VarSet} {G₁ G₂ : AssignSet}
    (h1 : DerivableInWidth φ sig B k ⟨i, V, G₁⟩)
    (h2 : DerivableInWidth φ sig B k ⟨i, V, G₂⟩) :
    DerivableInWidth φ sig B k ⟨i, V, G₁.inter G₂⟩ := by
  obtain ⟨P₁, hP₁, hw₁, hm₁⟩ := h1
  obtain ⟨P₂, hP₂, hw₂, hm₂⟩ := h2
  have hv₁ : ∀ f ∈ G₁, Assign.Valid sig B V f := (valid_of_isJudgementProof hP₁ ⟨i, V, G₁⟩ hm₁).2.2
  have hv₂ : ∀ f ∈ G₂, Assign.Valid sig B V f := (valid_of_isJudgementProof hP₂ ⟨i, V, G₂⟩ hm₂).2.2
  have hstep : ValidStep φ sig B (P₁ ++ P₂) _ := ValidStep.join ⟨i, V, G₁⟩ ⟨i, V, G₂⟩
    (List.mem_append_left P₂ hm₁) (List.mem_append_right P₁ hm₂) rfl
  rw [SortedSet.union_self, joinConstraint_self hv₁ hv₂] at hstep
  refine ⟨(P₁ ++ P₂) ++ [⟨i, V, G₁.inter G₂⟩],
    isJudgementProof_snoc (isJudgementProof_append hP₁ hP₂) hstep,
    ?_, List.mem_append_right _ (List.mem_singleton_self _)⟩
  rw [proofWidth_append, proofWidth_append]
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hw₁, hw₂⟩, by
    simpa [proofWidth] using Nat.le_trans (mem_proofWidth_ge hm₁) hw₁⟩

private theorem canonicalF_derivable {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {k : Nat} {i : LocIdx} {V : VarSet} (hidx : QCIndex φ k i V) :
    DerivableInWidth φ sig B k ⟨i, V, canonicalF φ sig B k i V⟩ := by
  classical
  have htriv : DerivableInWidth φ sig B k ⟨i, V, allAssigns sig B V⟩ :=
    ⟨[⟨i, V, trivialConstraint sig B V⟩],
     isJudgementProof_snoc (isJudgementProof_nil φ sig B) (ValidStep.trivial i V hidx.1 hidx.2.1),
     by simp [proofWidth, hidx.2.2], List.mem_singleton_self _⟩
  have hbad : ∀ (l : List Assign),
      (∀ f ∈ l, ∃ G : AssignSet, DerivableInWidth φ sig B k ⟨i, V, G⟩ ∧ ¬ (f ∈ G)) →
      ∃ G_all : AssignSet, DerivableInWidth φ sig B k ⟨i, V, G_all⟩ ∧
        (∀ f ∈ canonicalF φ sig B k i V, f ∈ G_all) ∧ (∀ f ∈ l, ¬ (f ∈ G_all)) := by
    intro l; induction l with
    | nil => intro _; exact ⟨allAssigns sig B V, htriv,
        fun f hf => mem_allAssigns.mpr (mem_canonicalF.mp hf).1, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons f₀ rest ih =>
      intro hl
      obtain ⟨G₁, hG₁_der, hG₁_can, hG₁_rest⟩ := ih (fun f hf => hl f (List.mem_cons_of_mem f₀ hf))
      obtain ⟨G₀, hG₀_der, hG₀_nmem⟩ := hl f₀ List.mem_cons_self
      refine ⟨G₁.inter G₀, derivable_inter_same hG₁_der hG₀_der,
        fun f hf => (SortedSet.mem_inter G₁ G₀ f).mpr ⟨hG₁_can f hf, (mem_canonicalF.mp hf).2 G₀ hG₀_der⟩,
        fun f hf hm => (List.mem_cons.mp hf).elim
          (fun e => by subst e; exact hG₀_nmem ((SortedSet.mem_inter G₁ G₀ f).mp hm).2)
          (fun hr => hG₁_rest f hr ((SortedSet.mem_inter G₁ G₀ f).mp hm).1)⟩
  let bad := (allAssigns sig B V).elems.filter fun f => decide (¬ (f ∈ canonicalF φ sig B k i V))
  obtain ⟨G_all, hG_der, hG_can, hG_bad⟩ := hbad bad fun f hf => by
    rw [List.mem_filter, decide_eq_true_eq] at hf; have hf_all : Assign.Valid sig B V f := mem_allAssigns.mp hf.1
    exact Classical.byContradiction fun hne => hf.2 (mem_canonicalF.mpr ⟨hf_all, fun G hG =>
      Classical.byContradiction fun hn => hne ⟨G, hG, hn⟩⟩)
  exact (SortedSet.ext fun f => ⟨fun hf => Classical.byContradiction fun hnot =>
    hG_bad f (List.mem_filter.mpr ⟨mem_allAssigns.mpr
      (let ⟨P, hP, _, hm⟩ := hG_der; (valid_of_isJudgementProof hP ⟨i, V, G_all⟩ hm).2.2 f hf),
      decide_eq_true hnot⟩) hf, hG_can f⟩) ▸ hG_der

private theorem upwardFlow_root_empty_aux {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig} {k : Nat} :
    ∀ (d : Nat) (j : LocIdx) (pj : TreePath), φ.ValidLoc j → φ.locToPath? j = some pj → pj.length = d →
      DerivableInWidth φ sig B k ⟨j, SortedSet.empty, SortedSet.empty⟩ →
      DerivableInWidth φ sig B k ⟨1, SortedSet.empty, SortedSet.empty⟩
  | 0, j, pj, _, hpj, hlen0, hder => by
    have hpeq : pj = [] := List.length_eq_zero_iff.mp hlen0; subst hpeq
    have k1 := QCFormula.pathToLoc?_of_locToPath? hpj; rw [QCFormula.pathToLoc?_nil] at k1
    injection k1 with heq; exact heq ▸ hder
  | d + 1, j, pj, hj, hpj, hlen_s, hder => by
    have hj_pos : 0 < pj.length := by omega
    have hv_j : φ.validPath pj = true := by
      obtain ⟨p', hp', hv'⟩ := QCFormula.locToPath?_eq_some_of_valid hj
      rw [hpj] at hp'; injection hp' with e; exact e ▸ hv'
    let p_path := pj.take (pj.length - 1)
    obtain ⟨p, hvp, _, hp_to⟩ := QCFormula.pathToLoc?_eq_some_of_valid (qcValidPath_take (pj.length - 1) φ pj hv_j)
    have hcat : pj = p_path ++ [pj[pj.length - 1]] := by
      have h := List.take_succ_eq_append_getElem (i := pj.length - 1) (l := pj) (by omega)
      rwa [Nat.sub_add_cancel hj_pos, List.take_length] at h
    obtain ⟨P, hP, hw, hm⟩ := hder
    exact ⟨P ++ [⟨p, SortedSet.empty, SortedSet.empty⟩], isJudgementProof_snoc hP
      (ValidStep.upwardFlow p ⟨j, SortedSet.empty, SortedSet.empty⟩ hm
        (QCFormula.isParent_eq_true_iff.mpr ⟨p_path, pj, pj[pj.length - 1], hp_to, hpj, hcat⟩)
        (fun _ hv => False.elim (SortedSet.mem_empty _ hv))),
      by rw [proofWidth_append]; exact Nat.max_le.mpr ⟨hw, by simp [proofWidth]⟩,
      List.mem_append_right _ (List.mem_singleton_self _)⟩ |> upwardFlow_root_empty_aux d p p_path hvp hp_to
      (by have : p_path.length = pj.length - 1 := List.length_take_of_le (Nat.sub_le _ _); omega)

private theorem derivable_snoc {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig} {k : Nat}
    {P : List Judgement} {j : Judgement} (hP : IsJudgementProof φ sig B P) (hw : proofWidth P ≤ k)
    (hs : ValidStep φ sig B P j) (hjk : j.vars.card ≤ k) : DerivableInWidth φ sig B k j :=
  ⟨P ++ [j], isJudgementProof_snoc hP hs,
   by rw [proofWidth_append]; exact Nat.max_le.mpr ⟨hw, by simp [proofWidth, hjk]⟩,
   List.mem_append_right _ (List.mem_singleton_self _)⟩

/-- **Lemma C.3 (`JudgeConsistent → Nonempty KConstraintSystem`)**: any `k`-judgement consistent
`(φ, B)` yields a canonical `k`-constraint system (`canonicalF`). -/
theorem lemmaC3_kConsistent_implies_kSystem {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {k : Nat} (hcon : JudgeConsistent φ sig B k) : Nonempty (KConstraintSystem φ sig B k) := by
  refine ⟨⟨canonicalF φ sig B k, fun {i V f} _ hf => (mem_canonicalF.mp hf).1, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i V hidx hemp; obtain ⟨P, hP, hw, hm⟩ := canonicalF_derivable hidx; rw [hemp] at hm
    have hproj_empty : projConstraint sig B SortedSet.empty SortedSet.empty = SortedSet.empty := SortedSet.ext fun g =>
      ⟨fun hg => False.elim (SortedSet.mem_empty _ (mem_projConstraint.mp hg).2.choose_spec.1),
       fun hg => False.elim (SortedSet.mem_empty _ hg)⟩
    have hstep : ValidStep φ sig B P _ :=
      ValidStep.proj ⟨i, V, SortedSet.empty⟩ SortedSet.empty hm (fun _ h => False.elim (SortedSet.mem_empty _ h))
    rw [hproj_empty] at hstep; obtain ⟨pi, hpi, _⟩ := QCFormula.locToPath?_eq_some_of_valid hidx.1
    exact hcon (upwardFlow_root_empty_aux pi.length i pi hidx.1 hpi rfl (derivable_snoc hP hw hstep (by simp)))
  · intro i r args hi hsub hcard f hf; exact (mem_atomConstraint.mp ((mem_canonicalF.mp hf).2 _
      (derivable_snoc (isJudgementProof_nil φ sig B) (by simp [proofWidth]) (ValidStep.atom i r args hi hsub) hcard))).2
  · intro i V U hidx hUV f hf; classical
    refine mem_canonicalF.mpr ⟨Assign.valid_restrict (mem_canonicalF.mp hf).1 hUV,
      fun G ⟨P₁, hP₁, hw₁, hm₁⟩ => Classical.byContradiction fun hnot => ?_⟩
    have hUV_eq : U.union V = V := SortedSet.ext fun w =>
      ⟨fun hw => ((SortedSet.mem_union U V w).mp hw).elim (hUV w) id,
       fun hw => (SortedSet.mem_union U V w).mpr (Or.inr hw)⟩
    have hjoin_der := derivable_snoc (isJudgementProof_snoc hP₁ (ValidStep.trivial i V hidx.1 hidx.2.1))
      (by rw [proofWidth_append]; exact Nat.max_le.mpr ⟨hw₁, by simp [proofWidth, hidx.2.2]⟩)
      (@ValidStep.join φ sig B (P₁ ++ [⟨i, V, trivialConstraint sig B V⟩])
        ⟨i, U, G⟩ ⟨i, V, trivialConstraint sig B V⟩ (List.mem_append_left _ hm₁)
        (List.mem_append_right _ (List.mem_singleton_self _)) rfl) (by simp only [hUV_eq]; exact hidx.2.2)
    rw [hUV_eq] at hjoin_der; exact hnot (mem_joinConstraint.mp ((mem_canonicalF.mp hf).2 _ hjoin_der)).2.1
  · intro i V U hidx hUV g hg; obtain ⟨P, hP, hw, hm⟩ := canonicalF_derivable hidx
    exact (mem_projConstraint.mp ((mem_canonicalF.mp hg).2 _ (derivable_snoc hP hw
      (@ValidStep.proj φ sig B P ⟨i, V, canonicalF φ sig B k i V⟩ U hm hUV)
      (Nat.le_trans (SortedSet.card_le_of_subset hUV) hidx.2.2)))).2
  · intro i j V hpar hVi hVj hcard; have hv := qc_validLoc_of_isParent hpar; apply SortedSet.ext; intro f
    exact ⟨fun hf => let ⟨P, hP, hw, hm⟩ := canonicalF_derivable ⟨hv.2, hVj, hcard⟩
        (mem_canonicalF.mp hf).2 _ (derivable_snoc hP hw
          (@ValidStep.upwardFlow φ sig B P i ⟨j, V, canonicalF φ sig B k j V⟩ hm hpar hVi) hcard),
      fun hf => let ⟨P, hP, hw, hm⟩ := canonicalF_derivable ⟨hv.1, hVi, hcard⟩
        (mem_canonicalF.mp hf).2 _ (derivable_snoc hP hw
          (@ValidStep.downwardFlow φ sig B P j ⟨i, V, canonicalF φ sig B k i V⟩ hm hpar hVj) hcard)⟩
  · intro i j y body V hpar hall hy hidx_j g hg b hb; obtain ⟨P, hP, hw, hm⟩ := canonicalF_derivable hidx_j
    exact (mem_univElimConstraint.mp ((mem_canonicalF.mp hg).2 _ (derivable_snoc hP hw
      (@ValidStep.univElim φ sig B P i y body ⟨j, V, canonicalF φ sig B k j V⟩ hm hpar hall hy)
      (Nat.le_trans (SortedSet.card_le_of_subset (SortedSet.erase_subset y V)) hidx_j.2.2)))).2 b hb

/-- **Theorem 5.3**: `(φ, B)` is `k`-judgement consistent if and only if there exists a
`k`-constraint system for `(φ, B)`. -/
theorem thm53_judgeConsistent_iff_kConstraintSystem (φ : QCFormula) (sig : QCSignature)
    (B : QCStructure sig) (k : Nat) :
    JudgeConsistent φ sig B k ↔ Nonempty (KConstraintSystem φ sig B k) :=
  ⟨lemmaC3_kConsistent_implies_kSystem, fun ⟨S⟩ => lemmaC1_kSystem_implies_kConsistent S⟩

/-! ## Section 3: Constructive Fixed-Point Decider and Binomial Iteration Bound (`Theorem 5.4`) -/

/-- Exact binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Exact polynomial-time exponent sum `∑_{j=0}^k C(n, j) · d^j` bounding the table size per node. -/
def binomPowSum (d n k : Nat) : Nat := ((List.range (k + 1)).map fun j => binom n j * d ^ j).sum

/-- All sublists of `vs` having length at most `k`. -/
def sublistsLE {α : Type} : Nat → List α → List (List α)
  | _, [] => [[]]
  | 0, _ :: _ => [[]]
  | k + 1, x :: xs => sublistsLE (k + 1) xs ++ (sublistsLE k xs).map (x :: ·)

private theorem length_mem_sublistsLE {α : Type} : ∀ (k : Nat) (vs l : List α), l ∈ sublistsLE k vs → l.length ≤ k
  | _, [], l, h => by simp only [sublistsLE, List.mem_singleton] at h; subst h; simp
  | 0, _ :: _, l, h => by simp only [sublistsLE, List.mem_singleton] at h; subst h; simp
  | k + 1, _ :: xs, l, h => by
    simp only [sublistsLE, List.mem_append, List.mem_map] at h
    exact h.elim (length_mem_sublistsLE (k + 1) xs l)
      fun ⟨t, ht, e⟩ => e ▸ Nat.succ_le_succ (length_mem_sublistsLE k xs t ht)

private theorem mem_sublistsLE_sublist {α : Type} : ∀ (k : Nat) (vs l : List α), l ∈ sublistsLE k vs → l.Sublist vs
  | _, [], l, h => by simp only [sublistsLE, List.mem_singleton] at h; subst h; exact List.Sublist.slnil
  | 0, _ :: _, l, h => by simp only [sublistsLE, List.mem_singleton] at h; subst h; exact List.nil_sublist _
  | k + 1, x :: xs, l, h => by
    simp only [sublistsLE, List.mem_append, List.mem_map] at h
    exact h.elim (fun hl => List.Sublist.cons x (mem_sublistsLE_sublist (k + 1) xs l hl))
      fun ⟨t, ht, e⟩ => e ▸ List.Sublist.cons_cons x (mem_sublistsLE_sublist k xs t ht)

private theorem sublist_mem_sublistsLE {α : Type} :
    ∀ {k : Nat} {vs l : List α}, l.Sublist vs → l.length ≤ k → l ∈ sublistsLE k vs
  | _, [], [], _, _ => by simp [sublistsLE]
  | 0, _ :: _, [], _, _ => by simp [sublistsLE]
  | 0, _ :: _, _ :: _, _, hlen => by simp at hlen
  | k + 1, x :: xs, l, hsub, hlen => by
    cases hsub with
    | cons _ h => exact List.mem_append_left _ (sublist_mem_sublistsLE h hlen)
    | cons_cons _ h => exact List.mem_append_right _ (List.mem_map.mpr
        ⟨_, sublist_mem_sublistsLE h (Nat.le_of_succ_le_succ hlen), rfl⟩)

private theorem binom_mono : ∀ {n m j : Nat}, n ≤ m → binom n j ≤ binom m j
  | _, _, 0, _ => by simp [binom]
  | 0, _, _ + 1, _ => Nat.zero_le _
  | _ + 1, 0, _ + 1, h => False.elim (by omega)
  | n + 1, m + 1, j + 1, h =>
    Nat.add_le_add (binom_mono (Nat.le_of_succ_le_succ h)) (binom_mono (Nat.le_of_succ_le_succ h))

private theorem binomPowSum_mono {d n m k : Nat} (h : n ≤ m) :
    binomPowSum d n k ≤ binomPowSum d m k := by
  unfold binomPowSum
  have hgen : ∀ l : List Nat, (l.map fun j => binom n j * d ^ j).sum ≤ (l.map fun j => binom m j * d ^ j).sum :=
    fun l => List.recOn l (Nat.le_refl 0) fun a as ih => by
      simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (Nat.mul_le_mul_right _ (binom_mono h)) ih
  exact hgen (List.range (k + 1))

private theorem list_sum_map_nat_mul {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum :=
  List.recOn l (by simp) fun a as ih => by simp [List.sum_cons, ih, Nat.mul_add]

private theorem binomPowSum_succ_succ (d n k : Nat) :
    binomPowSum d (n + 1) (k + 1) = binomPowSum d n (k + 1) + d * binomPowSum d n k := by
  unfold binomPowSum
  have hid : ∀ m : Nat,
      ((List.range (m + 1)).map fun j => binom (n + 1) j * d ^ j).sum =
      ((List.range (m + 1)).map fun j => binom n j * d ^ j).sum +
        d * ((List.range m).map fun j => binom n j * d ^ j).sum := fun m => by
    induction m with
    | zero => simp [binom]
    | succ m ih =>
      have hk : ∀ a b, ((List.range (a + 1)).map fun j => binom b j * d ^ j).sum =
          ((List.range a).map fun j => binom b j * d ^ j).sum + binom b a * d ^ a := fun a b => by
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rw [hk (m + 1) (n + 1), ih, hk (m + 1) n, hk m n]
      simp only [binom, Nat.add_mul, Nat.mul_add, Nat.pow_succ]
      rw [show binom n m * (d ^ m * d) = d * (binom n m * d ^ m) by
        rw [Nat.mul_comm (d ^ m) d, ← Nat.mul_assoc, Nat.mul_comm (binom n m) d, Nat.mul_assoc]]; omega
  exact hid (k + 1)

private theorem sum_pow_sublistsLE {α : Type} (d : Nat) :
    ∀ (k : Nat) (vs : List α), ((sublistsLE k vs).map fun l => d ^ l.length).sum = binomPowSum d vs.length k
  | 0, [] => by simp [sublistsLE, binomPowSum, binom]
  | 0, _ :: _ => by simp [sublistsLE, binomPowSum, binom]
  | k + 1, [] => by
    simp only [sublistsLE, List.map_singleton, List.sum_singleton, List.length_nil, Nat.pow_zero, binomPowSum]
    have h0 : ∀ m : Nat, ((List.range m).map fun j => binom 0 (j + 1) * d ^ (j + 1)).sum = 0 :=
      fun m => Nat.recOn m (by simp) fun m ih => by
        rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [binom]
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons]
    simp only [binom, Nat.pow_zero, Nat.mul_one, List.map_map]
    exact (Nat.add_zero 1).symm.trans (congrArg (1 + ·) (h0 (k + 1)).symm)
  | k + 1, x :: xs => by
    simp only [sublistsLE, List.map_append, List.sum_append, List.map_map, List.length_cons]
    have hcomp : ((fun l : List α => d ^ l.length) ∘ (x :: ·)) = fun a => d ^ (a.length + 1) := by funext a; simp
    have hstep : ((sublistsLE k xs).map fun a => d ^ (a.length + 1)).sum =
        d * ((sublistsLE k xs).map fun a => d ^ a.length).sum := by
      rw [← list_sum_map_nat_mul]; congr 1; apply List.map_congr_left; intro a _; rw [Nat.pow_succ, Nat.mul_comm]
    rw [hcomp, hstep, sum_pow_sublistsLE d (k + 1) xs, sum_pow_sublistsLE d k xs, ← binomPowSum_succ_succ]

private theorem sublist_of_pairwise_subset {α : Type} [StrictOrd α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise StrictOrd.lt → l₂.Pairwise StrictOrd.lt →
      (∀ x ∈ l₁, x ∈ l₂) → l₁.Sublist l₂
  | [], _, _, _, _ => List.nil_sublist _
  | a :: _, [], _, _, hsub => False.elim (by have := hsub a List.mem_cons_self; simp at this)
  | a :: as, b :: bs, hp₁, hp₂, hsub => by
    rw [List.pairwise_cons] at hp₁ hp₂
    rcases (by simpa [List.mem_cons] using hsub a List.mem_cons_self : a = b ∨ a ∈ bs) with rfl | ha_bs
    · refine List.Sublist.cons_cons a (sublist_of_pairwise_subset hp₁.2 hp₂.2 fun x hx => ?_)
      rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx)) with rfl | hx_bs
      · exact False.elim (StrictOrd.irrefl x (hp₁.1 x hx))
      · exact hx_bs
    · refine List.Sublist.cons b (sublist_of_pairwise_subset (List.pairwise_cons.mpr hp₁) hp₂.2 fun x hx => ?_)
      rcases List.mem_cons.mp hx with rfl | hx_as
      · exact ha_bs
      · rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx_as)) with rfl | hx_bs
        · exact False.elim (StrictOrd.asymm (hp₁.1 x hx_as) (hp₂.1 a ha_bs))
        · exact hx_bs

/-- Table entry `(i, V, F)` in the `k`-judgement consistency fixed-point table. -/
structure QSlot where
  -- Subformula location index `i`.
  loc : LocIdx
  -- Variable subset `V ⊆ free(φ(i))` with `|V| ≤ k`.
  vars : VarSet
  -- Surviving assignments over `V`.
  tuples : AssignSet
  deriving DecidableEq

/-- All valid 1-based DFS location indices `1, ..., φ.nodeCount`. -/
def validLocs (φ : QCFormula) : List LocIdx :=
  (List.range φ.nodeCount).map (· + 1)

private theorem mem_validLocs_iff {φ : QCFormula} {i : LocIdx} :
    i ∈ validLocs φ ↔ φ.ValidLoc i := by
  simp only [validLocs, List.mem_map, List.mem_range, QCFormula.ValidLoc]
  constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨Nat.succ_pos m, hm⟩
  · rintro ⟨h1, h2⟩; exact ⟨i - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h1 Nat.zero_lt_one) h2, Nat.sub_add_cancel h1⟩

private theorem freeVars_subformulaAt_card_le_width :
    ∀ (φ : QCFormula) (p : TreePath), (φ.subformulaAtPath p).freeVars.card ≤ φ.width :=
  fun φ => QCFormula.rec
    (motive_1 := fun ψ => ∀ p : TreePath, (ψ.subformulaAtPath p).freeVars.card ≤ ψ.width)
    (motive_2 := fun cs => ∀ c ∈ cs, ∀ p : TreePath,
      (c.subformulaAtPath p).freeVars.card ≤ QCFormula.widthList cs)
    (fun r args p => match p with
      | [] => by simp [QCFormula.subformulaAtPath, QCFormula.width, QCFormula.freeVars]
      | _ :: _ => by
        simp only [QCFormula.subformulaAtPath, QCFormula.freeVars, QCFormula.freeVarsList]; exact Nat.zero_le _)
    (fun cs ih p => match p with
      | [] => (QCFormula.conj cs).freeVars_card_le_width
      | m :: rest => by
        simp only [QCFormula.subformulaAtPath, QCFormula.width]; cases hget : cs[m]? with
        | none =>
          simp only [QCFormula.freeVars, QCFormula.freeVarsList]; exact Nat.zero_le _
        | some c => exact Nat.le_trans (ih c (List.mem_of_getElem? hget) rest) (Nat.le_max_right _ _))
    (fun x body ih p => match p with
      | [] => (QCFormula.ex x body).freeVars_card_le_width
      | 0 :: rest => Nat.le_trans (ih rest) (Nat.le_max_right _ _)
      | (_ + 1) :: _ => by
        simp only [QCFormula.subformulaAtPath, QCFormula.freeVars, QCFormula.freeVarsList]; exact Nat.zero_le _)
    (fun y body ih p => match p with
      | [] => (QCFormula.all y body).freeVars_card_le_width
      | 0 :: rest => Nat.le_trans (ih rest) (Nat.le_max_right _ _)
      | (_ + 1) :: _ => by
        simp only [QCFormula.subformulaAtPath, QCFormula.freeVars, QCFormula.freeVarsList]; exact Nat.zero_le _)
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun c cs ihc ihcs d hd p => (List.mem_cons.mp hd).elim
      (fun h => by subst h; exact Nat.le_trans (ihc p) (Nat.le_max_left _ _))
      (fun hds => Nat.le_trans (ihcs d hds p) (Nat.le_max_right _ _))) φ

private theorem freeVars_subformulaAt_loc_card_le_width {φ : QCFormula} {i : LocIdx} :
    (φ.subformulaAt i).freeVars.card ≤ φ.width := by
  unfold QCFormula.subformulaAt; cases φ.locToPath? i with
  | none => simp only [QCFormula.freeVars, QCFormula.freeVarsList]; exact Nat.zero_le _
  | some p => exact freeVars_subformulaAt_card_le_width φ p

/-- Initial constraint table populating every valid index `(i, V)` (`|V| ≤ k`) with `allAssigns sig B V`. -/
def initQTable (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) (k : Nat) : List QSlot :=
  (validLocs φ).flatMap fun i => (sublistsLE k (φ.subformulaAt i).freeVars.elems).map fun l =>
    ⟨i, SortedSet.ofList l, allAssigns sig B (SortedSet.ofList l)⟩

/-- Single local consistency check determining whether assignment `f` survives at `(i, V)`. -/
def slotKeepBool (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig)
    (Q : List QSlot) (i : LocIdx) (V : VarSet) (f : Assign) : Bool :=
  let hAtom := match φ.subformulaAt i with
    | .atom r args => if V == SortedSet.ofList args then B.relInterp r (args.map f.eval) else true | _ => true
  let hSlots := Q.all fun s =>
    (if s.loc == i && s.vars.subsetBool V then decide (f.restrict s.vars ∈ s.tuples) else true) &&
    (if s.loc == i && V.subsetBool s.vars then s.tuples.elems.any (fun g => decide (g.restrict V = f)) else true) &&
    (if (φ.isParent i s.loc || φ.isParent s.loc i) && (s.vars == V) then decide (f ∈ s.tuples) else true) &&
    (match φ.subformulaAt i with
     | .all y _ => if φ.isParent i s.loc && (s.vars == V.insert y) then
         (List.range (B.domSize (sig.varSort y))).all fun b => decide (f.insert y b ∈ s.tuples) else true
     | _ => true)
  hAtom && hSlots

/-- One pruning sweep filtering every slot in `Q` with `slotKeepBool`. -/
def pruneQTable (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) (Q : List QSlot) : List QSlot :=
  Q.map fun s => ⟨s.loc, s.vars, s.tuples.filter (slotKeepBool φ sig B Q s.loc s.vars)⟩

/-- Total number of surviving tuples across all slots in `Q`. -/
def totalQTuples (Q : List QSlot) : Nat := (Q.map fun s => s.tuples.card).sum

/-- Fixed-point test: `true` iff no tuple in `Q` violates `slotKeepBool`. -/
def isQFixpoint (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) (Q : List QSlot) : Bool :=
  Q.all fun s => s.tuples.elems.all (slotKeepBool φ sig B Q s.loc s.vars)

/-- Iteratively prunes `Q` up to `fuel` steps, returning `(finalTable, stepsExecuted)`. -/
def fixedPointRun (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) :
    List QSlot → Nat → (List QSlot × Nat)
  | Q, 0 => (Q, 0)
  | Q, fuel + 1 => if isQFixpoint φ sig B Q then (Q, 0) else
      let res := fixedPointRun φ sig B (pruneQTable φ sig B Q) fuel; (res.1, res.2 + 1)

/-- Constructive polynomial-time-in-`|B|` fixed-point decider for `k`-judgement consistency. -/
def kJudgeConsistentDecide (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) (k : Nat) : Bool :=
  let Q₀ := initQTable φ sig B k; (fixedPointRun φ sig B Q₀ (totalQTuples Q₀)).1.all fun s => !s.tuples.isEmpty

/-- Number of pruning iterations executed by `kJudgeConsistentDecide`. -/
def kJudgeConsistentSteps (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) (k : Nat) : Nat :=
  let Q₀ := initQTable φ sig B k; (fixedPointRun φ sig B Q₀ (totalQTuples Q₀)).2

private theorem totalQTuples_init_le (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) (k : Nat) :
    totalQTuples (initQTable φ sig B k) ≤ φ.nodeCount * binomPowSum B.domBound φ.width k := by
  have hd_pos : 1 ≤ B.domBound := Nat.le_trans (B.domSize_pos (sig.varSort 0)) (B.domSize_le (sig.varSort 0))
  unfold totalQTuples initQTable
  have hflat : ∀ (α β : Type) (xs : List α) (f : α → List β) (g : β → Nat) (bound : Nat),
      (∀ x ∈ xs, ((f x).map g).sum ≤ bound) → ((xs.flatMap f).map g).sum ≤ xs.length * bound := by
    intro α β xs f g bound hb; induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (xs.length * bound)]
      exact Nat.add_le_add (hb x List.mem_cons_self) (ih fun y hy => hb y (List.mem_cons_of_mem x hy))
  have hloc_le : ∀ i ∈ validLocs φ, (((sublistsLE k (φ.subformulaAt i).freeVars.elems).map fun l =>
      (allAssigns sig B (SortedSet.ofList l)).card).sum) ≤ binomPowSum B.domBound φ.width k := fun i _ => by
    have hsum_le : ∀ ls : List (List Nat), (ls.map fun l => (allAssigns sig B (SortedSet.ofList l)).card).sum ≤
        (ls.map fun l => B.domBound ^ l.length).sum := fun ls =>
      List.recOn ls (by simp) fun l ls ih => by
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (Nat.le_trans (card_allAssigns_le sig B _)
          (Nat.pow_le_pow_right hd_pos (SortedSet.card_ofList_le l))) ih
    refine Nat.le_trans (hsum_le _) ?_; rw [sum_pow_sublistsLE]
    exact binomPowSum_mono (freeVars_subformulaAt_loc_card_le_width (φ := φ) (i := i))
  have hres := hflat LocIdx QSlot (validLocs φ)
    (fun i => (sublistsLE k (φ.subformulaAt i).freeVars.elems).map fun l =>
      ⟨i, SortedSet.ofList l, allAssigns sig B (SortedSet.ofList l)⟩)
    (fun s => s.tuples.card) (binomPowSum B.domBound φ.width k) (fun i hi => by
      have hmap : ((sublistsLE k (φ.subformulaAt i).freeVars.elems).map
          fun l => (allAssigns sig B (SortedSet.ofList l)).card) =
          (((sublistsLE k (φ.subformulaAt i).freeVars.elems).map fun l =>
            QSlot.mk i (SortedSet.ofList l) (allAssigns sig B (SortedSet.ofList l))).map fun s => s.tuples.card) := by
        rw [List.map_map]; rfl
      rw [← hmap]; exact hloc_le i hi)
  have hlen : (validLocs φ).length = φ.nodeCount := by simp [validLocs]
  rw [hlen] at hres; exact hres

private theorem card_filter_lt_of_false {α : Type} [StrictOrd α] [DecidableEq α] {s : SortedSet α}
    {p : α → Bool} {x : α} (hx : x ∈ s) (hpf : p x = false) : (s.filter p).card < s.card := by
  have hsub : (s.filter p).subset s := fun y hy => by rw [SortedSet.mem_filter] at hy; exact hy.1
  have hn : ¬ (x ∈ s.filter p) := fun h => by
    rw [SortedSet.mem_filter] at h; rw [hpf] at h; exact Bool.false_ne_true h.2
  exact SortedSet.card_lt_of_ssubset hsub fun heq => by rw [← heq] at hx; exact hn hx

private theorem sum_map_le_of_forall {α : Type} {f g : α → Nat} :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (sum_map_le_of_forall xs fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem totalQTuples_prune_lt_of_not_fixpoint {φ : QCFormula} {sig : QCSignature}
    {B : QCStructure sig} {Q : List QSlot} (hnf : isQFixpoint φ sig B Q = false) :
    totalQTuples (pruneQTable φ sig B Q) < totalQTuples Q := by
  unfold isQFixpoint at hnf
  obtain ⟨s₀, hs₀, hns₀⟩ : ∃ s ∈ Q, ¬ (s.tuples.elems.all (slotKeepBool φ sig B Q s.loc s.vars) = true) :=
    Classical.byContradiction fun h => absurd
      (List.all_eq_true.mpr fun s hs => Classical.byContradiction fun hn => h ⟨s, hs, hn⟩)
      (by rw [hnf]; exact Bool.false_ne_true)
  obtain ⟨f₀, hf₀, hkf⟩ : ∃ f ∈ s₀.tuples, slotKeepBool φ sig B Q s₀.loc s₀.vars f = false :=
    Classical.byContradiction fun h => hns₀ <| List.all_eq_true.mpr fun f hf =>
      Classical.byContradiction fun hn => h ⟨f, hf, Bool.eq_false_iff.mpr hn⟩
  have hlt_map : ∀ (L : List QSlot),
      (∀ s ∈ L, (s.tuples.filter (slotKeepBool φ sig B Q s.loc s.vars)).card ≤ s.tuples.card) →
      s₀ ∈ L → (s₀.tuples.filter (slotKeepBool φ sig B Q s₀.loc s₀.vars)).card < s₀.tuples.card →
      (L.map fun s => (s.tuples.filter (slotKeepBool φ sig B Q s.loc s.vars)).card).sum <
        (L.map fun s => s.tuples.card).sum := fun L => by
    induction L with
    | nil => intro _ h; simp at h
    | cons s L ih =>
      intro hle hs_L hlt₀; simp only [List.map_cons, List.sum_cons]; by_cases hs_mem : s₀ ∈ L
      · exact Nat.add_lt_add_of_le_of_lt (hle s List.mem_cons_self)
          (ih (fun t ht => hle t (List.mem_cons_of_mem s ht)) hs_mem hlt₀)
      · have hs_eq := ((List.mem_cons.mp hs_L).resolve_right hs_mem).symm; subst hs_eq
        exact Nat.add_lt_add_of_lt_of_le hlt₀
          (sum_map_le_of_forall L fun t ht => hle t (List.mem_cons_of_mem s ht))
  have hlt := hlt_map Q (fun s _ => SortedSet.card_filter_le _ _) hs₀ (card_filter_lt_of_false hf₀ hkf)
  have heq_l : (Q.map fun s => (s.tuples.filter (slotKeepBool φ sig B Q s.loc s.vars)).card) =
      ((pruneQTable φ sig B Q).map fun s => s.tuples.card) := by unfold pruneQTable; rw [List.map_map]; rfl
  unfold totalQTuples; rw [← heq_l]; exact hlt

private theorem fixedPointRun_spec (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) :
    ∀ (fuel : Nat) (Q : List QSlot), totalQTuples Q ≤ fuel →
      isQFixpoint φ sig B (fixedPointRun φ sig B Q fuel).1 = true ∧ (fixedPointRun φ sig B Q fuel).2 ≤ totalQTuples Q
  | 0, Q, hle => by
    have hz : totalQTuples Q = 0 := Nat.eq_zero_of_le_zero hle
    have hfix : isQFixpoint φ sig B Q = true := Classical.byContradiction fun hnf => by
      have hlt := totalQTuples_prune_lt_of_not_fixpoint (Bool.eq_false_iff.mpr hnf); omega
    simp [fixedPointRun, hfix]
  | fuel + 1, Q, hle => by
    cases hfix : isQFixpoint φ sig B Q with
    | true => simp [fixedPointRun, hfix]
    | false =>
      have hlt := totalQTuples_prune_lt_of_not_fixpoint hfix
      have hrec := fixedPointRun_spec φ sig B fuel (pruneQTable φ sig B Q) (by omega)
      simp only [fixedPointRun, hfix, Bool.false_eq_true, ↓reduceIte]; exact ⟨hrec.1, by omega⟩

private theorem fixedPointRun_preserves_inv {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    (Pinv : List QSlot → Prop) (hstep : ∀ Q, Pinv Q → Pinv (pruneQTable φ sig B Q)) :
    ∀ (fuel : Nat) (Q : List QSlot), Pinv Q → Pinv (fixedPointRun φ sig B Q fuel).1
  | 0, _, h => h
  | fuel + 1, Q, h => by
    dsimp only [fixedPointRun]
    split
    · exact h
    · exact fixedPointRun_preserves_inv Pinv hstep fuel (pruneQTable φ sig B Q) (hstep Q h)

private theorem mem_initQTable_iff {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {k : Nat} {i : LocIdx} {V : VarSet} (hidx : QCIndex φ k i V) :
    ∃ s ∈ initQTable φ sig B k, s.loc = i ∧ s.vars = V := by
  have hsub : V.elems.Sublist (φ.subformulaAt i).freeVars.elems :=
    sublist_of_pairwise_subset V.sorted (φ.subformulaAt i).freeVars.sorted hidx.2.1
  have hl_mem : V.elems ∈ sublistsLE k (φ.subformulaAt i).freeVars.elems :=
    sublist_mem_sublistsLE hsub hidx.2.2
  have hof : SortedSet.ofList V.elems = V :=
    SortedSet.ext fun v => by rw [SortedSet.mem_ofList]; rfl
  refine ⟨⟨i, SortedSet.ofList V.elems, allAssigns sig B (SortedSet.ofList V.elems)⟩, ?_, rfl, hof⟩
  unfold initQTable
  exact List.mem_flatMap.mpr ⟨i, mem_validLocs_iff.mpr hidx.1, List.mem_map.mpr ⟨V.elems, hl_mem, rfl⟩⟩

/-- **Theorem 5.4 (Correctness of Constructive Fixed-Point Decider)**:
`kJudgeConsistentDecide` returns `true` iff `(φ, B)` is `k`-judgement consistent. -/
theorem thm54_decider_iff (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) (k : Nat) :
    kJudgeConsistentDecide φ sig B k = true ↔ JudgeConsistent φ sig B k := by
  let Q₀ := initQTable φ sig B k
  obtain ⟨hfix, _⟩ := fixedPointRun_spec φ sig B (totalQTuples Q₀) Q₀ (Nat.le_refl _)
  let Q_fin := (fixedPointRun φ sig B Q₀ (totalQTuples Q₀)).1
  have hlift_pres : ∀ (P : QSlot → Prop),
      (∀ Q s, P s → P ⟨s.loc, s.vars, s.tuples.filter (slotKeepBool φ sig B Q s.loc s.vars)⟩) →
      (∀ s ∈ Q₀, P s) → ∀ s ∈ Q_fin, P s := fun P hstep h0 =>
    fixedPointRun_preserves_inv (fun Q => ∀ s ∈ Q, P s)
      (fun Q hQ s hs => by rw [pruneQTable, List.mem_map] at hs; obtain ⟨t, ht, rfl⟩ := hs; exact hstep Q t (hQ t ht))
      _ Q₀ h0
  have hinit_idx : ∀ s ∈ Q₀, QCIndex φ k s.loc s.vars ∧ ∀ f ∈ s.tuples, Assign.Valid sig B s.vars f := fun s hs => by
    dsimp only [Q₀] at hs; unfold initQTable at hs
    rw [List.mem_flatMap] at hs; obtain ⟨i, hi, hs'⟩ := hs; rw [List.mem_map] at hs'; obtain ⟨l, hl, rfl⟩ := hs'
    exact ⟨⟨mem_validLocs_iff.mp hi,
      fun v hv => by rw [SortedSet.mem_ofList] at hv; exact (mem_sublistsLE_sublist k _ l hl).mem hv,
      Nat.le_trans (SortedSet.card_ofList_le l) (length_mem_sublistsLE k _ l hl)⟩, fun f hf => mem_allAssigns.mp hf⟩
  have hspine := hlift_pres (fun s => QCIndex φ k s.loc s.vars ∧ ∀ f ∈ s.tuples, Assign.Valid sig B s.vars f)
    (fun Q t ht => ⟨ht.1, fun f hf => ht.2 f (by rw [SortedSet.mem_filter] at hf; exact hf.1)⟩) hinit_idx
  have hcov : ∀ i V, QCIndex φ k i V → ∃ s ∈ Q_fin, s.loc = i ∧ s.vars = V := fun i V hidx =>
    fixedPointRun_preserves_inv (fun Q => ∃ s ∈ Q, s.loc = i ∧ s.vars = V)
      (fun Q ⟨s, hs, h1, h2⟩ => ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, h1, h2⟩) _ Q₀ (mem_initQTable_iff hidx)
  constructor
  · intro hdec
    have hne_slots : ∀ s ∈ Q_fin, s.tuples ≠ SortedSet.empty := by
      unfold kJudgeConsistentDecide at hdec; dsimp only at hdec; rw [List.all_eq_true] at hdec
      intro s hs hemp; have h1 := hdec s hs; rw [hemp] at h1; simp [SortedSet.isEmpty, SortedSet.empty] at h1
    let F : LocIdx → VarSet → AssignSet := fun i V =>
      match Q_fin.find? (fun s => s.loc == i && decide (s.vars = V)) with | some s => s.tuples | none => SortedSet.empty
    have hfind : ∀ {i V}, QCIndex φ k i V → ∃ s ∈ Q_fin, s.loc = i ∧ s.vars = V ∧ F i V = s.tuples := by
      intro i V hidx; obtain ⟨s₀, hs₀, hl0, hv0⟩ := hcov i V hidx
      cases hf : Q_fin.find? (fun s => s.loc == i && decide (s.vars = V)) with
      | none => exact absurd (hf ▸ List.find?_isSome.mpr ⟨s₀, hs₀, by simp [hl0, hv0]⟩) (by simp)
      | some s =>
        have hsp := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsp
        exact ⟨s, List.mem_of_find?_eq_some hf, hsp.1, hsp.2, by simp [F, hf]⟩
    have hkeep_all : ∀ s ∈ Q_fin, ∀ f ∈ s.tuples, slotKeepBool φ sig B Q_fin s.loc s.vars f = true :=
      fun s hs f hf => by rw [isQFixpoint, List.all_eq_true] at hfix; exact (List.all_eq_true.mp (hfix s hs)) f hf
    have hslot_ok := fun {s₁ s₂ f} (hs₁ : s₁ ∈ Q_fin) (hs₂ : s₂ ∈ Q_fin) (hf : f ∈ s₁.tuples) => by
      have hk := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (hkeep_all s₁ hs₁ f hf)).2 s₂ hs₂
      have h1 := (Bool.and_eq_true _ _).mp hk; have h11 := (Bool.and_eq_true _ _).mp h1.1
      exact And.intro ((Bool.and_eq_true _ _).mp h11.1).1
        (And.intro ((Bool.and_eq_true _ _).mp h11.1).2 (And.intro h11.2 h1.2))
    refine lemmaC1_kSystem_implies_kConsistent ⟨F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i V f hidx hf; obtain ⟨s, hs, _, rfl, heq⟩ := hfind hidx; exact (hspine s hs).2 f (heq ▸ hf)
    · intro i V hidx; obtain ⟨s, hs, _, _, heq⟩ := hfind hidx; exact heq ▸ hne_slots s hs
    · intro i r args hi hsub hcard f hf
      obtain ⟨s, hs, hl, hv, heq⟩ := hfind ⟨hi, hsub ▸ SortedSet.subset_refl _, hcard⟩
      have hat := ((Bool.and_eq_true _ _).mp (hkeep_all s hs f (heq ▸ hf))).1; rw [hl, hsub, hv] at hat; simpa using hat
    · intro i V U hidx hUV f hf; obtain ⟨s₁, hs₁, hl1, hv1, heq1⟩ := hfind hidx
      obtain ⟨s₂, hs₂, hl2, hv2, heq2⟩ := hfind (qcIndex_subset hidx hUV)
      have hp := (hslot_ok hs₁ hs₂ (heq1 ▸ hf)).1
      rw [hl1, hv1, hl2, hv2, beq_self_eq_true, SortedSet.subsetBool_eq_true.mpr hUV] at hp; simpa [heq2] using hp
    · intro i V U hidx hUV g hg; obtain ⟨s₁, hs₁, hl1, hv1, heq1⟩ := hfind (qcIndex_subset hidx hUV)
      obtain ⟨s₂, hs₂, hl2, hv2, heq2⟩ := hfind hidx; have hp := (hslot_ok hs₁ hs₂ (heq1 ▸ hg)).2.1
      rw [hl1, hv1, hl2, hv2, beq_self_eq_true, SortedSet.subsetBool_eq_true.mpr hUV] at hp; simpa [heq2] using hp
    · intro i j V hpar hVi hVj hcard; have hv := qc_validLoc_of_isParent hpar
      obtain ⟨s₁, hs₁, hl1, hv1, heq1⟩ := hfind ⟨hv.1, hVi, hcard⟩
      obtain ⟨s₂, hs₂, hl2, hv2, heq2⟩ := hfind ⟨hv.2, hVj, hcard⟩; rw [heq1, heq2]; apply SortedSet.ext; intro f
      exact ⟨fun hf => by have hp := (hslot_ok hs₁ hs₂ hf).2.2.1; rw [hl1, hv1, hl2, hv2, hpar] at hp; simpa using hp,
        fun hf => by have hp := (hslot_ok hs₂ hs₁ hf).2.2.1; rw [hl1, hv1, hl2, hv2, hpar] at hp; simpa using hp⟩
    · intro i j y body V hpar hall hy hidx_j g hg b hb; have hv_i := (qc_validLoc_of_isParent hpar).1
      have hfree_i : (V.erase y).subset (φ.subformulaAt i).freeVars := by
        rw [show (φ.subformulaAt i).freeVars = (φ.subformulaAt j).freeVars.erase y by
          rw [subformulaAt_all_child hpar hall, hall]; rfl]
        intro w hw; rw [SortedSet.mem_erase] at hw ⊢; exact ⟨hw.1, hidx_j.2.1 w hw.2⟩
      obtain ⟨s₁, hs₁, hl1, hv1, heq1⟩ :=
        hfind ⟨hv_i, hfree_i, Nat.le_trans (SortedSet.card_le_of_subset (SortedSet.erase_subset y V)) hidx_j.2.2⟩
      obtain ⟨s₂, hs₂, hl2, hv2, heq2⟩ := hfind hidx_j; have hp := (hslot_ok hs₁ hs₂ (heq1 ▸ hg)).2.2.2
      rw [hl1, hl2, hall, hpar, hv1, hv2] at hp; dsimp only at hp; rw [SortedSet.insert_erase_of_mem hy] at hp
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, List.all_eq_true, List.mem_range,
        decide_eq_true_eq] at hp; exact heq2 ▸ hp b hb
  · intro hcon; obtain ⟨S⟩ := lemmaC3_kConsistent_implies_kSystem hcon
    have hsub0 : ∀ s ∈ Q₀, QCIndex φ k s.loc s.vars ∧ ∀ f ∈ S.F s.loc s.vars, f ∈ s.tuples := fun s hs => by
      have h0 := hinit_idx s hs; dsimp only [Q₀] at hs; unfold initQTable at hs; rw [List.mem_flatMap] at hs
      obtain ⟨i, _, hs'⟩ := hs; rw [List.mem_map] at hs'; obtain ⟨l, _, rfl⟩ := hs'
      exact ⟨h0.1, fun f hf => mem_allAssigns.mpr (S.valid_mem h0.1 hf)⟩
    have hpresS : ∀ Q, (∀ s ∈ Q, QCIndex φ k s.loc s.vars ∧ ∀ f ∈ S.F s.loc s.vars, f ∈ s.tuples) →
        ∀ s ∈ pruneQTable φ sig B Q, QCIndex φ k s.loc s.vars ∧ ∀ f ∈ S.F s.loc s.vars, f ∈ s.tuples := by
      intro Q hQ s hs; rw [pruneQTable, List.mem_map] at hs; obtain ⟨t, ht, rfl⟩ := hs; have hidx_t := (hQ t ht).1
      refine ⟨hidx_t, fun f hf => ?_⟩; rw [SortedSet.mem_filter]; refine ⟨(hQ t ht).2 f hf, ?_⟩
      simp only [slotKeepBool, Bool.and_eq_true]; refine ⟨?_, List.all_eq_true.mpr fun s' hs' => ?_⟩
      · cases hsub_t : φ.subformulaAt t.loc with
        | atom r args =>
          by_cases heq : t.vars = SortedSet.ofList args
          · simp only [beq_iff_eq, heq, ↓reduceIte]; exact S.atom_sat hidx_t.1 hsub_t (heq ▸ hidx_t.2.2) f (heq ▸ hf)
          · simp [heq]
        | conj _ => rfl | ex _ _ => rfl | all _ _ => rfl
      · have hidx_s' := (hQ s' hs').1; have hsup_s' := (hQ s' hs').2
        simp only [Bool.and_eq_true]; refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · split
          · next hif =>
            simp only [beq_iff_eq, SortedSet.subsetBool_eq_true, decide_eq_true_eq] at hif ⊢
            exact hsup_s' _ (hif.1 ▸ S.proj_closed hidx_t hif.2 f hf)
          · rfl
        · split
          · next hif =>
            simp only [beq_iff_eq, SortedSet.subsetBool_eq_true, List.any_eq_true, decide_eq_true_eq] at hif ⊢
            obtain ⟨g, hg_S, hg_eq⟩ := S.proj_surj hidx_s' hif.2 f (hif.1 ▸ hf); exact ⟨g, hsup_s' g hg_S, hg_eq⟩
          · rfl
        · split
          · next hif =>
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hif ⊢; apply hsup_s'
            rcases hif.1 with hpar | hpar
            · have heq := S.edge_eq hpar hidx_t.2.1 (hif.2 ▸ hidx_s'.2.1) hidx_t.2.2; rw [hif.2, ← heq]; exact hf
            · have heq := S.edge_eq hpar (hif.2 ▸ hidx_s'.2.1) hidx_t.2.1 hidx_t.2.2; rw [hif.2, heq]; exact hf
          · rfl
        · cases hsub_t : φ.subformulaAt t.loc with
          | all y body =>
            dsimp only; split
            · next hif =>
              simp only [beq_iff_eq] at hif
              have hy_nmem : ¬ (y ∈ t.vars) := fun hy => by
                have hfv : y ∈ (φ.subformulaAt t.loc).freeVars := hidx_t.2.1 y hy
                rw [hsub_t] at hfv; exact (SortedSet.mem_erase y y body.freeVars).mp hfv |>.1 rfl
              simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]; intro b hb
              exact hsup_s' _ (S.univ_closed hif.1 hsub_t (hif.2 ▸ (SortedSet.mem_insert y y t.vars).mpr (Or.inl rfl))
                hidx_s' f ((hif.2 ▸ SortedSet.erase_insert_of_not_mem hy_nmem) ▸ hf) b hb)
            · rfl
          | atom _ _ => rfl | conj _ => rfl | ex _ _ => rfl
    have hfin := fixedPointRun_preserves_inv _ hpresS (totalQTuples Q₀) Q₀ hsub0
    unfold kJudgeConsistentDecide; dsimp only; rw [List.all_eq_true]; intro s hs; obtain ⟨hidx_s, hsup_s⟩ := hfin s hs
    obtain ⟨f, hf⟩ : ∃ f, f ∈ S.F s.loc s.vars := Classical.byContradiction fun hnone => S.nonempty hidx_s
      (SortedSet.ext fun f => ⟨fun hf => False.elim (hnone ⟨f, hf⟩), fun hf => False.elim (SortedSet.mem_empty f hf)⟩)
    simp [SortedSet.isEmpty_eq_false_iff.mpr ⟨f, hsup_s f hf⟩]

/-- **Theorem 5.4 (Polynomial Iteration Bound in Fixed `k`)**:
the fixed-point decider executes at most `|I_φ| · ∑_{j=0}^k C(|V|, j) · |B|^j` iterations. -/
theorem thm54_iteration_bound (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) (k : Nat) :
    kJudgeConsistentSteps φ sig B k ≤ φ.nodeCount * binomPowSum B.domBound φ.width k := by
  unfold kJudgeConsistentSteps; dsimp only
  exact Nat.le_trans (fixedPointRun_spec φ sig B _ _ (Nat.le_refl _)).2 (totalQTuples_init_le φ sig B k)

/-! ## Section 4: Syntactic Quantifier Pushing (`Lemma 5.6`) & Elimination-Width Completeness (`Theorem 5.5`) -/

/-- Semantic satisfiability `B ⊨ φ`: there exists a valid environment making `φ` evaluate to `true`. -/
def ModelsQC (sig : QCSignature) (B : QCStructure sig) (φ : QCFormula) : Prop :=
  ∃ env, ValidEnv sig B env ∧ QCFormula.evalQC sig B env φ = true

/-- Semantic equivalence across all valid environments on `(sig, B)`. -/
def SemEquivQC (θ₁ θ₂ : QCFormula) : Prop :=
  ∀ (sig : QCSignature) (B : QCStructure sig) env,
    ValidEnv sig B env → QCFormula.evalQC sig B env θ₁ = QCFormula.evalQC sig B env θ₂

/-- Root tuple family `G : VarSet → AssignSet` realizes a `k`-constraint system on `φ`. -/
def RootProfile (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) (k : Nat)
    (G : VarSet → AssignSet) : Prop :=
  ∃ S : KConstraintSystem φ sig B k,
    ∀ V, V.subset φ.freeVars → V.card ≤ k → S.F 1 V = G V

/-- Root-profile inclusion: every root family realizing `θ₁` at width `k` also realizes `θ₂`. -/
def RootSubsumesKSystem (θ₁ θ₂ : QCFormula) : Prop :=
  θ₁.freeVars = θ₂.freeVars ∧
    ∀ sig B k G, RootProfile θ₁ sig B k G → RootProfile θ₂ sig B k G

/-- Mutual root-profile equivalence preserving exact `k`-constraint-system realizability. -/
def RootEquivKSystem (θ₁ θ₂ : QCFormula) : Prop :=
  RootSubsumesKSystem θ₁ θ₂ ∧ RootSubsumesKSystem θ₂ θ₁

private theorem rootSubsumes_refl (φ : QCFormula) : RootSubsumesKSystem φ φ :=
  ⟨rfl, fun _ _ _ _ h => h⟩

private theorem rootSubsumes_trans {a b c : QCFormula}
    (h1 : RootSubsumesKSystem a b) (h2 : RootSubsumesKSystem b c) : RootSubsumesKSystem a c :=
  ⟨h1.1.trans h2.1, fun sig B k G h => h2.2 sig B k G (h1.2 sig B k G h)⟩

private theorem rootEquiv_symm {a b : QCFormula} (h : RootEquivKSystem a b) : RootEquivKSystem b a :=
  ⟨h.2, h.1⟩

private theorem rootEquiv_trans {a b c : QCFormula}
    (h1 : RootEquivKSystem a b) (h2 : RootEquivKSystem b c) : RootEquivKSystem a c :=
  ⟨rootSubsumes_trans h1.1 h2.1, rootSubsumes_trans h2.2 h1.2⟩

private structure RootProps (sig : QCSignature) (B : QCStructure sig) (k : Nat)
    (FVs : VarSet) (G : VarSet → AssignSet) : Prop where
  valid : ∀ {V f}, V.subset FVs → V.card ≤ k → f ∈ G V → Assign.Valid sig B V f
  ne : ∀ {V}, V.subset FVs → V.card ≤ k → G V ≠ SortedSet.empty
  pc : ∀ {V U}, V.subset FVs → V.card ≤ k → U.subset V → ∀ f ∈ G V, f.restrict U ∈ G U
  ps : ∀ {V U}, V.subset FVs → V.card ≤ k → U.subset V → ∀ g ∈ G U, ∃ f ∈ G V, f.restrict U = g

private theorem qc_subformulaAt_one (φ : QCFormula) : φ.subformulaAt 1 = φ := by
  simp [QCFormula.subformulaAt, QCFormula.locToPath?_one, QCFormula.subformulaAtPath]

private theorem kSystem_to_rootProps {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    {k : Nat} (S : KConstraintSystem φ sig B k) : RootProps sig B k φ.freeVars (S.F 1) :=
  let h1 := qc_validLoc_one φ
  have hs1 := qc_subformulaAt_one φ
  ⟨fun hV hk => S.valid_mem ⟨h1, hs1.symm ▸ hV, hk⟩,
   fun hV hk => S.nonempty ⟨h1, hs1.symm ▸ hV, hk⟩,
   fun hV hk => S.proj_closed ⟨h1, hs1.symm ▸ hV, hk⟩,
   fun hV hk => S.proj_surj ⟨h1, hs1.symm ▸ hV, hk⟩⟩

private theorem loc_eq_one_of_locToPath?_nil {φ : QCFormula} {i : LocIdx}
    (h : φ.locToPath? i = some []) : i = 1 := by
  have hk := QCFormula.pathToLoc?_of_locToPath? h
  rw [QCFormula.pathToLoc?_nil] at hk; injection hk with h'; exact h'.symm

private theorem childSub_spec {φ : QCFormula} {i : LocIdx} {m : Nat} {rest : TreePath}
    (hv : φ.ValidLoc i) (hi : φ.locToPath? i = some (m :: rest)) :
    let c := φ.subformulaAtPath [m]
    φ.validPath [m] = true ∧ c.validPath rest = true ∧
      ∃ i_c, c.ValidLoc i_c ∧ c.locToPath? i_c = some rest ∧ c.pathToLoc? rest = some i_c ∧
        φ.subformulaAt i = c.subformulaAt i_c := by
  have hv_mr : φ.validPath (m :: rest) = true := by
    obtain ⟨p', hp', hvp⟩ := QCFormula.locToPath?_eq_some_of_valid hv
    rw [hi] at hp'; injection hp' with e; subst e; exact hvp
  have hv_m : φ.validPath [m] = true := by
    have ht := qcValidPath_take 1 φ (m :: rest) hv_mr; simpa using ht
  obtain ⟨hc_v, hc_sub⟩ := QCFormula.validPath_cons_of_child hv_m rfl rest
  have hc_rest : (φ.subformulaAtPath [m]).validPath rest = true := hc_v ▸ hv_mr
  obtain ⟨i_c, hvc, hpt, hlt⟩ := QCFormula.pathToLoc?_eq_some_of_valid hc_rest
  refine ⟨hv_m, hc_rest, i_c, hvc, hlt, hpt, ?_⟩
  simp only [QCFormula.subformulaAt, hi, hlt]; exact hc_sub

private theorem childParent_spec {φ : QCFormula} {i j : LocIdx} (hpar : φ.isParent i j = true) :
    (i = 1 ∧ ∃ m, φ.locToPath? j = some [m]) ∨
      (∃ m ri d, φ.locToPath? i = some (m :: ri) ∧ φ.locToPath? j = some (m :: (ri ++ [d]))) := by
  obtain ⟨pi, pj, d, hpi, hpj, hcat⟩ := QCFormula.isParent_eq_true_iff.mp hpar
  cases pi with
  | nil => exact Or.inl ⟨loc_eq_one_of_locToPath?_nil hpi, d, by rw [hpj, hcat]; rfl⟩
  | cons m ri => exact Or.inr ⟨m, ri, d, hpi, by rw [hpj, hcat]; rfl⟩

private def restrictKSystem {φ c : QCFormula} {m : Nat} (hv : φ.validPath [m] = true)
    (hsub : φ.subformulaAtPath [m] = c) {sig : QCSignature} {B : QCStructure sig} {k : Nat}
    (S : KConstraintSystem φ sig B k) : KConstraintSystem c sig B k where
  F i V := S.F (liftLoc φ m c i) V
  valid_mem hidx hf := by
    obtain ⟨_, _, hv_l, _, hsub_l⟩ := liftLoc_spec hv hsub hidx.1
    exact S.valid_mem ⟨hv_l, hsub_l.symm ▸ hidx.2.1, hidx.2.2⟩ hf
  nonempty hidx := by
    obtain ⟨_, _, hv_l, _, hsub_l⟩ := liftLoc_spec hv hsub hidx.1
    exact S.nonempty ⟨hv_l, hsub_l.symm ▸ hidx.2.1, hidx.2.2⟩
  atom_sat hi hsub_c hcard f hf := by
    obtain ⟨_, _, hv_l, _, hsub_l⟩ := liftLoc_spec hv hsub hi
    exact S.atom_sat hv_l (hsub_l.trans hsub_c) hcard f hf
  proj_closed hidx hUV f hf := by
    obtain ⟨_, _, hv_l, _, hsub_l⟩ := liftLoc_spec hv hsub hidx.1
    exact S.proj_closed ⟨hv_l, hsub_l.symm ▸ hidx.2.1, hidx.2.2⟩ hUV f hf
  proj_surj hidx hUV g hg := by
    obtain ⟨_, _, hv_l, _, hsub_l⟩ := liftLoc_spec hv hsub hidx.1
    exact S.proj_surj ⟨hv_l, hsub_l.symm ▸ hidx.2.1, hidx.2.2⟩ hUV g hg
  edge_eq hpar hVi hVj hcard := by
    have hv_ij := qc_validLoc_of_isParent hpar
    obtain ⟨_, _, _, _, hsub_i⟩ := liftLoc_spec hv hsub hv_ij.1
    obtain ⟨_, _, _, _, hsub_j⟩ := liftLoc_spec hv hsub hv_ij.2
    exact S.edge_eq (isParent_liftLoc hv hsub hpar) (hsub_i.symm ▸ hVi) (hsub_j.symm ▸ hVj) hcard
  univ_closed hpar hall hy hidx_j g hg b hb := by
    have hv_ij := qc_validLoc_of_isParent hpar
    obtain ⟨_, _, _, _, hsub_i⟩ := liftLoc_spec hv hsub hv_ij.1
    obtain ⟨_, _, hv_lj, _, hsub_j⟩ := liftLoc_spec hv hsub hv_ij.2
    exact S.univ_closed (isParent_liftLoc hv hsub hpar) (hsub_i.trans hall) hy
      ⟨hv_lj, hsub_j.symm ▸ hidx_j.2.1, hidx_j.2.2⟩ g hg b hb

private def glueRootKSystem (φ : QCFormula) {sig : QCSignature} {B : QCStructure sig} {k : Nat}
    (hnot_atom : ∀ r args, φ ≠ .atom r args)
    (G : VarSet → AssignSet) (hG : RootProps sig B k φ.freeVars G)
    (S_child : ∀ m, φ.validPath [m] = true → KConstraintSystem (φ.subformulaAtPath [m]) sig B k)
    (hmatch : ∀ m (hm : φ.validPath [m] = true) V,
      V.subset (φ.subformulaAtPath [m]).freeVars → V.subset φ.freeVars → V.card ≤ k →
      (S_child m hm).F 1 V = G V)
    (huniv_root : ∀ y body, φ = .all y body → ∀ V, y ∈ V → V.subset body.freeVars → V.card ≤ k →
      ∀ g ∈ G (V.erase y), ∀ b < B.domSize (sig.varSort y),
        (hm0 : φ.validPath [0] = true) → g.insert y b ∈ (S_child 0 hm0).F 1 V) :
    KConstraintSystem φ sig B k :=
  let F : LocIdx → VarSet → AssignSet := fun i V =>
    match φ.locToPath? i with
    | some (m :: rest) =>
      if hm : φ.validPath [m] = true then (S_child m hm).F (((φ.subformulaAtPath [m]).pathToLoc? rest).getD 1) V
      else G V
    | _ => G V
  have hsub_at_loc : ∀ {i m rest}, φ.ValidLoc i → φ.locToPath? i = some (m :: rest) →
      ∃ hm : φ.validPath [m] = true, ∃ i_c, (φ.subformulaAtPath [m]).ValidLoc i_c ∧
        (φ.subformulaAtPath [m]).locToPath? i_c = some rest ∧
        φ.subformulaAt i = (φ.subformulaAtPath [m]).subformulaAt i_c ∧ F i = (S_child m hm).F i_c := by
    intro i m rest hvi hi; obtain ⟨hv_m, _, i_c, hvc, hlt, hpt, hsub_eq⟩ := childSub_spec hvi hi
    refine ⟨hv_m, i_c, hvc, hlt, hsub_eq, funext fun V => ?_⟩; simp only [F, hi]; split
    · rw [hpt]; rfl
    · contradiction
  have h1_F : ∀ V, F 1 V = G V := fun V => by simp [F, QCFormula.locToPath?_one]
  have hstep_loc : ∀ {i} (hvi : φ.ValidLoc i), (i = 1 ∧ F i = G) ∨ (∃ m, ∃ hm : φ.validPath [m] = true,
      ∃ i_c, (φ.subformulaAtPath [m]).ValidLoc i_c ∧
        φ.subformulaAt i = (φ.subformulaAtPath [m]).subformulaAt i_c ∧ F i = (S_child m hm).F i_c) := fun {i} hvi => by
    obtain ⟨p, hp, _⟩ := QCFormula.locToPath?_eq_some_of_valid hvi; cases p with
    | nil => obtain rfl : i = 1 := loc_eq_one_of_locToPath?_nil hp; exact Or.inl ⟨rfl, funext h1_F⟩
    | cons m rest => obtain ⟨hm, i_c, hvc, _, hsub_eq, hF⟩ := hsub_at_loc hvi hp
                     exact Or.inr ⟨m, hm, i_c, hvc, hsub_eq, hF⟩
  { F := F
    valid_mem := fun {i V f} hidx hf => (hstep_loc hidx.1).elim
      (fun ⟨heq, hF⟩ => by subst heq; exact hG.valid (qc_subformulaAt_one φ ▸ hidx.2.1) hidx.2.2 (hF ▸ hf))
      (fun ⟨m, hm, i_c, hvc, hsub_eq, hF⟩ => (S_child m hm).valid_mem ⟨hvc, hsub_eq ▸ hidx.2.1, hidx.2.2⟩ (hF ▸ hf))
    nonempty := fun {i V} hidx => (hstep_loc hidx.1).elim
      (fun ⟨heq, hF⟩ => by subst heq; exact hF ▸ hG.ne (qc_subformulaAt_one φ ▸ hidx.2.1) hidx.2.2)
      (fun ⟨m, hm, i_c, hvc, hsub_eq, hF⟩ => hF ▸ (S_child m hm).nonempty ⟨hvc, hsub_eq ▸ hidx.2.1, hidx.2.2⟩)
    atom_sat := fun {i r args} hi hsub_a hcard f hf => (hstep_loc hi).elim
      (fun ⟨heq, _⟩ => by subst heq; exact False.elim (hnot_atom r args (qc_subformulaAt_one φ ▸ hsub_a)))
      (fun ⟨m, hm, i_c, hvc, hsub_eq, hF⟩ =>
        (S_child m hm).atom_sat hvc (hsub_eq.symm.trans hsub_a) hcard f (hF ▸ hf))
    proj_closed := fun {i V U} hidx hUV f hf => (hstep_loc hidx.1).elim
      (fun ⟨heq, hF⟩ => by subst heq; exact hF ▸ hG.pc (qc_subformulaAt_one φ ▸ hidx.2.1) hidx.2.2 hUV f (hF ▸ hf))
      (fun ⟨m, hm, i_c, hvc, hsub_eq, hF⟩ =>
        hF ▸ (S_child m hm).proj_closed ⟨hvc, hsub_eq ▸ hidx.2.1, hidx.2.2⟩ hUV f (hF ▸ hf))
    proj_surj := fun {i V U} hidx hUV g hg => (hstep_loc hidx.1).elim
      (fun ⟨heq, hF⟩ => by subst heq; obtain ⟨f, hf, heq⟩ := hG.ps (qc_subformulaAt_one φ ▸ hidx.2.1) hidx.2.2
                                       hUV g (hF ▸ hg); exact ⟨f, hF ▸ hf, heq⟩)
      (fun ⟨m, hm, i_c, hvc, hsub_eq, hF⟩ => by
        obtain ⟨f, hf, heq⟩ := (S_child m hm).proj_surj ⟨hvc, hsub_eq ▸ hidx.2.1, hidx.2.2⟩ hUV g (hF ▸ hg)
        exact ⟨f, hF ▸ hf, heq⟩)
    edge_eq := fun {i j V} hpar hVi hVj hcard => by
      have hv := qc_validLoc_of_isParent hpar
      rcases childParent_spec hpar with ⟨rfl, m, hpj⟩ | ⟨m, ri, d, hpi, hpj⟩
      · obtain ⟨hm, _, _, hj_loc, hsub_j, hFj⟩ := hsub_at_loc hv.2 hpj
        have hjc1 := loc_eq_one_of_locToPath?_nil hj_loc; subst hjc1; rw [h1_F, congrFun hFj V]
        have hV_m : V.subset (φ.subformulaAtPath [m]).freeVars := by
          rw [← qc_subformulaAt_one (φ.subformulaAtPath [m]), ← hsub_j]; exact hVj
        exact (hmatch m hm V hV_m (qc_subformulaAt_one φ ▸ hVi) hcard).symm
      · obtain ⟨hm1, _, _, hi_loc, hsub_i, hFi⟩ := hsub_at_loc hv.1 hpi
        obtain ⟨_, _, _, hj_loc, hsub_j, hFj⟩ := hsub_at_loc hv.2 hpj
        rw [congrFun hFi V, congrFun hFj V]
        exact (S_child m hm1).edge_eq (QCFormula.isParent_eq_true_iff.mpr ⟨ri, ri ++ [d], d, hi_loc, hj_loc, rfl⟩)
          (hsub_i ▸ hVi) (hsub_j ▸ hVj) hcard
    univ_closed := fun {i j y' b0 V} hpar hall hy hidx_j g hg b hb => by
      have hv := qc_validLoc_of_isParent hpar
      rcases childParent_spec hpar with ⟨rfl, m, hpj⟩ | ⟨m, ri, d, hpi, hpj⟩
      · obtain ⟨hm, _, _, hj_loc, hsub_j, hFj⟩ := hsub_at_loc hv.2 hpj
        have hjc1 := loc_eq_one_of_locToPath?_nil hj_loc; subst hjc1; rw [qc_subformulaAt_one] at hall
        have hm0 : m = 0 := by cases m with | zero => rfl | succ _ => rw [hall] at hm; simp [QCFormula.validPath] at hm
        subst hm0; rw [h1_F] at hg; rw [congrFun hFj V]
        have hV_bd : V.subset b0.freeVars := by
          have := hsub_j ▸ hidx_j.2.1
          rw [qc_subformulaAt_one, show φ.subformulaAtPath [0] = b0 by rw [hall]; rfl] at this; exact this
        exact huniv_root y' b0 hall V hy hV_bd hidx_j.2.2 g hg b hb hm
      · obtain ⟨hm1, _, _, hi_loc, hsub_i, hFi⟩ := hsub_at_loc hv.1 hpi
        obtain ⟨_, _, hj_c, hj_loc, hsub_j, hFj⟩ := hsub_at_loc hv.2 hpj
        rw [congrFun hFj V]; rw [congrFun hFi (V.erase y')] at hg
        exact (S_child m hm1).univ_closed (QCFormula.isParent_eq_true_iff.mpr ⟨ri, ri ++ [d], d, hi_loc, hj_loc, rfl⟩)
          (hsub_i.symm.trans hall) hy ⟨hj_c, hsub_j ▸ hidx_j.2.1, hidx_j.2.2⟩ g hg b hb }

/-- Exact bilateral syntactic quantifier-pushing steps preserving `RootEquivKSystem` at fixed `k`:
Rule `(1)` conjunction flattening/singleton/permutation, Rule `(2) ∀` pushout (`y ∉ free(cs)`),
Rule `(3)` universal distribution over conjunction, vacuous quantifier removal, and congruences. -/
inductive ExactPushStep : QCFormula → QCFormula → Prop where
  | conjFlatten (cs₁ cs₂ : List QCFormula) : ExactPushStep (.conj (.conj cs₁ :: cs₂)) (.conj (cs₁ ++ cs₂))
  | conjSingleton (c : QCFormula) : ExactPushStep (.conj [c]) c
  | conjPerm {cs₁ cs₂ : List QCFormula} (h : cs₁.Perm cs₂) : ExactPushStep (.conj cs₁) (.conj cs₂)
  | allPush (y : Nat) (c : QCFormula) (cs : List QCFormula) (hy : ¬ (y ∈ QCFormula.freeVarsList cs)) :
      ExactPushStep (.all y (.conj (c :: cs))) (.conj (.all y c :: cs))
  | allDist (y : Nat) (cs : List QCFormula) : ExactPushStep (.all y (.conj cs)) (.conj (cs.map (.all y ·)))
  | exVacuous (x : Nat) (body : QCFormula) (hx : ¬ (x ∈ body.freeVars)) : ExactPushStep (.ex x body) body
  | allVacuous (y : Nat) (body : QCFormula) (hy : ¬ (y ∈ body.freeVars)) : ExactPushStep (.all y body) body
  | exCong (x : Nat) {a b : QCFormula} : ExactPushStep a b → ExactPushStep (.ex x a) (.ex x b)
  | allCong (y : Nat) {a b : QCFormula} : ExactPushStep a b → ExactPushStep (.all y a) (.all y b)
  | conjCong (pre : List QCFormula) {a b : QCFormula} (post : List QCFormula) :
      ExactPushStep a b → ExactPushStep (.conj (pre ++ a :: post)) (.conj (pre ++ b :: post))

/-- Forward syntactic quantifier-pushing steps (`ExactPushStep` and its converse plus Rule `(2) ∃`
inward pushing `∃ x (c ∧ cs) → (∃ x c) ∧ cs` when `x ∉ free(cs)`, strictly one-directional at fixed `k`). -/
inductive SyntacticPushStep : QCFormula → QCFormula → Prop where
  | exact {a b : QCFormula} : ExactPushStep a b → SyntacticPushStep a b
  | exactSymm {a b : QCFormula} : ExactPushStep b a → SyntacticPushStep a b
  | exPush (x : Nat) (c : QCFormula) (cs : List QCFormula) (hx : ¬ (x ∈ QCFormula.freeVarsList cs)) :
      SyntacticPushStep (.ex x (.conj (c :: cs))) (.conj (.ex x c :: cs))
  | exCong (x : Nat) {a b : QCFormula} : SyntacticPushStep a b → SyntacticPushStep (.ex x a) (.ex x b)
  | allCong (y : Nat) {a b : QCFormula} : SyntacticPushStep a b → SyntacticPushStep (.all y a) (.all y b)
  | conjCong (pre : List QCFormula) {a b : QCFormula} (post : List QCFormula) :
      SyntacticPushStep a b → SyntacticPushStep (.conj (pre ++ a :: post)) (.conj (pre ++ b :: post))

/-- Reflexive-symmetric-transitive closure of `ExactPushStep`. -/
inductive ExactPushReachable : QCFormula → QCFormula → Prop where
  | refl (φ : QCFormula) : ExactPushReachable φ φ
  | step {a b c : QCFormula} : ExactPushStep a b → ExactPushReachable b c → ExactPushReachable a c
  | symm {a b : QCFormula} : ExactPushReachable a b → ExactPushReachable b a
  | trans {a b c : QCFormula} : ExactPushReachable a b → ExactPushReachable b c → ExactPushReachable a c

/-- Multi-step reflexive-transitive closure of `SyntacticPushStep`. -/
inductive SyntacticPushReachable : QCFormula → QCFormula → Prop where
  | refl (φ : QCFormula) : SyntacticPushReachable φ φ
  | step {a b c : QCFormula} : SyntacticPushStep a b → SyntacticPushReachable b c → SyntacticPushReachable a c
private theorem freeVarsList_append (cs₁ cs₂ : List QCFormula) :
    QCFormula.freeVarsList (cs₁ ++ cs₂) = (QCFormula.freeVarsList cs₁).union (QCFormula.freeVarsList cs₂) := by
  induction cs₁ with
  | nil => apply SortedSet.ext; intro v; rw [QCFormula.freeVarsList, SortedSet.mem_union]
           exact ⟨Or.inr, fun h => h.elim (fun h1 => False.elim (SortedSet.mem_empty v h1)) id⟩
  | cons c cs₁ ih =>
    simp only [List.cons_append, QCFormula.freeVarsList]; rw [ih]; apply SortedSet.ext; intro v
    simp only [SortedSet.mem_union]; exact ⟨fun h => h.elim (fun h1 => Or.inl (Or.inl h1))
      (fun h2 => h2.elim (fun ha => Or.inl (Or.inr ha)) Or.inr),
      fun h => h.elim (fun h1 => h1.elim Or.inl (fun ha => Or.inr (Or.inl ha))) (fun hb => Or.inr (Or.inr hb))⟩

private theorem freeVarsList_perm {cs₁ cs₂ : List QCFormula} (h : cs₁.Perm cs₂) :
    QCFormula.freeVarsList cs₁ = QCFormula.freeVarsList cs₂ := by
  induction h with
  | nil => rfl
  | cons c _ ih => simp only [QCFormula.freeVarsList, ih]
  | swap c₁ c₂ cs =>
    simp only [QCFormula.freeVarsList]; apply SortedSet.ext; intro v; simp only [SortedSet.mem_union]
    exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun hr => Or.inr (Or.inr hr))),
      fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun hr => Or.inr (Or.inr hr)))⟩
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem freeVarsList_map_all (y : Nat) (cs : List QCFormula) :
    QCFormula.freeVarsList (cs.map (.all y ·)) = (QCFormula.freeVarsList cs).erase y := by
  induction cs with
  | nil =>
    simp only [List.map_nil, QCFormula.freeVarsList]; apply SortedSet.ext; intro v
    rw [SortedSet.mem_erase]
    exact ⟨fun h => False.elim (SortedSet.mem_empty v h), fun h => False.elim (SortedSet.mem_empty v h.2)⟩
  | cons c cs ih =>
    simp only [List.map_cons, QCFormula.freeVarsList, ih, QCFormula.freeVars]
    apply SortedSet.ext; intro v; simp only [SortedSet.mem_union, SortedSet.mem_erase]
    exact ⟨fun h => h.elim (fun ⟨hn, hc⟩ => ⟨hn, Or.inl hc⟩) (fun ⟨hn, hs⟩ => ⟨hn, Or.inr hs⟩),
      fun ⟨hn, h⟩ => h.elim (fun hc => Or.inl ⟨hn, hc⟩) (fun hs => Or.inr ⟨hn, hs⟩)⟩

private theorem evalQCList_append {sig : QCSignature} {B : QCStructure sig} {env : Nat → Nat}
    (cs₁ cs₂ : List QCFormula) :
    QCFormula.evalQCList sig B env (cs₁ ++ cs₂) =
      (QCFormula.evalQCList sig B env cs₁ && QCFormula.evalQCList sig B env cs₂) := by
  induction cs₁ with | nil => rfl | cons c cs₁ ih => simp [QCFormula.evalQCList, ih, Bool.and_assoc]

private theorem evalQCList_perm {sig : QCSignature} {B : QCStructure sig} {env : Nat → Nat}
    {cs₁ cs₂ : List QCFormula} (h : cs₁.Perm cs₂) :
    QCFormula.evalQCList sig B env cs₁ = QCFormula.evalQCList sig B env cs₂ := by
  induction h with
  | nil => rfl | cons c _ ih => simp [QCFormula.evalQCList, ih]
  | swap _ _ _ => simp [QCFormula.evalQCList, Bool.and_left_comm] | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem evalQCList_congr {sig : QCSignature} {B : QCStructure sig} {env₁ env₂ : Nat → Nat}
    (cs : List QCFormula) (h : ∀ v ∈ QCFormula.freeVarsList cs, env₁ v = env₂ v) :
    QCFormula.evalQCList sig B env₁ cs = QCFormula.evalQCList sig B env₂ cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [QCFormula.evalQCList]
    rw [QCFormula.evalQC_congr c env₁ env₂ (fun v hv => h v ((SortedSet.mem_union _ _ v).mpr (Or.inl hv))),
      ih (fun v hv => h v ((SortedSet.mem_union _ _ v).mpr (Or.inr hv)))]

private theorem list_all_range_and_const {d : Nat} (hd : 0 < d) (p : Nat → Bool) (q : Bool) :
    ((List.range d).all fun b => p b && q) = ((List.range d).all p && q) := by
  cases q with
  | true => simp
  | false =>
    simp only [Bool.and_false]
    exact Bool.eq_false_iff.mpr fun h => by have h0 := List.all_eq_true.mp h 0 (List.mem_range.mpr hd); simp at h0

private theorem list_any_range_and_const (xs : List Nat) (p : Nat → Bool) (q : Bool) :
    (xs.any fun b => p b && q) = (xs.any p && q) := by
  cases q with
  | true => simp
  | false =>
    simp only [Bool.and_false]
    exact Bool.eq_false_iff.mpr fun h => by obtain ⟨_, _, hb⟩ := List.any_eq_true.mp h; simp at hb

private theorem list_all_comm {α β : Type} (xs : List α) (ys : List β) (p : β → α → Bool) :
    (xs.all fun x => ys.all fun y => p y x) = (ys.all fun y => xs.all fun x => p y x) := by
  have hiff : (xs.all fun x => ys.all fun y => p y x) = true ↔ (ys.all fun y => xs.all fun x => p y x) = true := by
    simp only [List.all_eq_true]; exact ⟨fun h y hy x hx => h x hx y hy, fun h x hx y hy => h y hy x hx⟩
  cases h1 : xs.all (fun x => ys.all fun y => p y x) <;>
    cases h2 : ys.all (fun y => xs.all fun x => p y x) <;> simp_all

private theorem conj_validPath_singleton (cs : List QCFormula) (m : Nat) :
    (QCFormula.conj cs).validPath [m] = true ↔ m < cs.length := by
  dsimp only [QCFormula.validPath]; cases h : cs[m]? with
  | none => simp only [Bool.false_eq_true, false_iff, Nat.not_lt]; exact List.getElem?_eq_none_iff.mp h
  | some c => simp only [true_iff]; exact (List.getElem?_eq_some_iff.mp h).1

private theorem conj_subformulaAtPath_singleton {cs : List QCFormula} {m : Nat} (hm : m < cs.length) :
    (QCFormula.conj cs).subformulaAtPath [m] = cs[m] := by
  simp [QCFormula.subformulaAtPath, List.getElem?_eq_getElem hm]

private theorem rootProps_cast {sig : QCSignature} {B : QCStructure sig} {k : Nat}
    {FVs₁ FVs₂ : VarSet} (h : FVs₁ = FVs₂) {G : VarSet → AssignSet}
    (hG : RootProps sig B k FVs₁ G) : RootProps sig B k FVs₂ G := h ▸ hG

private theorem rootProps_restrict {sig : QCSignature} {B : QCStructure sig} {k : Nat}
    {FVs₁ FVs₂ : VarSet} (hsub : FVs₁.subset FVs₂) {G : VarSet → AssignSet}
    (hG : RootProps sig B k FVs₂ G) : RootProps sig B k FVs₁ G :=
  ⟨fun hV => hG.valid (SortedSet.subset_trans hV hsub), fun hV => hG.ne (SortedSet.subset_trans hV hsub),
   fun hV => hG.pc (SortedSet.subset_trans hV hsub), fun hV => hG.ps (SortedSet.subset_trans hV hsub)⟩

private theorem eval_lt_of_valid {sig : QCSignature} {B : QCStructure sig} {V : VarSet} {g : Assign}
    (hg : Assign.Valid sig B V g) {y : Nat} (hy : y ∈ V) : g.eval y < B.domSize (sig.varSort y) := by
  cases hfind : g.pairs.find? (fun p => p.1 == y) with
  | none =>
    have hlk := (g.isSome_lookup_iff_mem_dom y).mpr (hg.1.symm ▸ hy)
    simp [SortedMap.lookup?, hfind] at hlk
  | some p =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpk : p.1 = y := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Nat => p.1 == y) hfind)
    have hlt := hpk ▸ hg.2 p hmem
    simp only [Assign.eval, SortedMap.evalNat, SortedMap.lookup?, hfind, Option.map_some, Option.getD_some]; exact hlt

private noncomputable def castKSystem {a b : QCFormula} {sig : QCSignature} {B : QCStructure sig} {k : Nat}
    (h : a = b) (S : KConstraintSystem a sig B k) : KConstraintSystem b sig B k := h ▸ S

private theorem castKSystem_F {a b : QCFormula} {sig : QCSignature} {B : QCStructure sig} {k : Nat}
    (h : a = b) (S : KConstraintSystem a sig B k) (i : LocIdx) (V : VarSet) :
    (castKSystem h S).F i V = S.F i V := by subst h; rfl

private noncomputable def conjBuildOfChildren (cs : List QCFormula) {sig : QCSignature}
    {B : QCStructure sig} {k : Nat} (G : VarSet → AssignSet)
    (hG : RootProps sig B k (QCFormula.freeVarsList cs) G)
    (hch : ∀ (m : Nat) (hm : m < cs.length), ∃ S_m : KConstraintSystem cs[m] sig B k,
      ∀ V, V.subset cs[m].freeVars → V.card ≤ k → S_m.F 1 V = G V) :
    KConstraintSystem (.conj cs) sig B k :=
  let _ := Classical.propDecidable
  glueRootKSystem (.conj cs) (by intro r args h; cases h) G hG
    (fun m hm => castKSystem (conj_subformulaAtPath_singleton ((conj_validPath_singleton cs m).mp hm)).symm
      (Classical.choose (hch m ((conj_validPath_singleton cs m).mp hm))))
    (fun m hm V hV_m _ hk => by
      have hm_lt : m < cs.length := (conj_validPath_singleton cs m).mp hm
      have hsub_m : (QCFormula.conj cs).subformulaAtPath [m] = cs[m] := conj_subformulaAtPath_singleton hm_lt
      rw [castKSystem_F]; exact Classical.choose_spec (hch m hm_lt) V (hsub_m ▸ hV_m) hk)
    (fun _ _ h => by cases h)

private def allLiftF (sig : QCSignature) (B : QCStructure sig) (y : Nat) (G : VarSet → AssignSet)
    (V : VarSet) : AssignSet :=
  (allAssigns sig B V).filter fun f => decide (f.restrict (V.erase y) ∈ G (V.erase y))

private theorem allLiftF_eq_self {sig : QCSignature} {B : QCStructure sig} (y : Nat) {G : VarSet → AssignSet}
    {V : VarSet} (hvalid : ∀ f ∈ G V, Assign.Valid sig B V f) (hy : ¬ (y ∈ V)) :
    allLiftF sig B y G V = G V := by
  have hVe : V.erase y = V := SortedSet.erase_of_not_mem hy
  apply SortedSet.ext; intro f; unfold allLiftF; rw [SortedSet.mem_filter, decide_eq_true_eq, mem_allAssigns, hVe]
  exact ⟨fun ⟨hf, h⟩ => by have hrr : f.restrict V = f := hf.1 ▸ SortedMap.restrict_self f; rwa [hrr] at h,
    fun h => ⟨hvalid f h, by have hrr : f.restrict V = f := (hvalid f h).1 ▸ SortedMap.restrict_self f; rwa [hrr]⟩⟩

private theorem not_mem_erase_self (y : Nat) (V : VarSet) : ¬ (y ∈ V.erase y) :=
  fun h => (SortedSet.mem_erase y y V).mp h |>.1 rfl

private theorem restrict_insert_erase_self {sig : QCSignature} {B : QCStructure sig} {V : VarSet} {f : Assign}
    (hf : Assign.Valid sig B V f) {y : Nat} (hy : y ∈ V) : (f.restrict (V.erase y)).insert y (f.eval y) = f := by
  apply Assign.eval_ext
  · rw [SortedMap.dom_insert, SortedMap.dom_restrict, hf.1]; apply SortedSet.ext; intro v
    rw [SortedSet.mem_insert, SortedSet.mem_inter, SortedSet.mem_erase]
    exact ⟨fun h => h.elim (· ▸ hy) (·.1), fun hv => if hvy : v = y then Or.inl hvy else Or.inr ⟨hv, hvy, hv⟩⟩
  · intro v hv; have hvV : v ∈ V := by
      rw [SortedMap.dom_insert, SortedMap.dom_restrict, hf.1, SortedSet.mem_insert,
        SortedSet.mem_inter, SortedSet.mem_erase] at hv; exact hv.elim (· ▸ hy) (·.1)
    by_cases hvy : v = y
    · subst hvy; simp
    · simp [hvy, (SortedSet.mem_erase y v V).mpr ⟨hvy, hvV⟩]

private theorem allLiftF_rootProps {sig : QCSignature} {B : QCStructure sig} {k : Nat} {FVs : VarSet}
    {y : Nat} {G : VarSet → AssignSet} (hG : RootProps sig B k (FVs.erase y) G) :
    RootProps sig B k FVs (allLiftF sig B y G) := by
  have hsub_er : ∀ {U V : VarSet}, U.subset V → (U.erase y).subset (V.erase y) := fun hUV v hv => by
    rw [SortedSet.mem_erase] at hv ⊢; exact ⟨hv.1, hUV v hv.2⟩
  have hk_er : ∀ {V : VarSet}, V.card ≤ k → (V.erase y).card ≤ k := fun hk =>
    Nat.le_trans (SortedSet.card_le_of_subset (SortedSet.erase_subset y _)) hk
  refine ⟨fun hV hk hf => ?_, fun {V} hV hk hemp => ?_, fun {V U} hV hk hUV f hf => ?_,
    fun {V U} hV hk hUV g hg => ?_⟩
  · unfold allLiftF at hf; rw [SortedSet.mem_filter] at hf; exact mem_allAssigns.mp hf.1
  · obtain ⟨hVe, hke⟩ := And.intro (hsub_er hV) (hk_er hk)
    obtain ⟨g, hg⟩ : ∃ g, g ∈ G (V.erase y) := Classical.byContradiction fun hn => hG.ne hVe hke
      (SortedSet.ext fun x => ⟨fun hx => False.elim (hn ⟨x, hx⟩), fun hx => False.elim (SortedSet.mem_empty x hx)⟩)
    by_cases hyV : y ∈ V
    · have hvg := hG.valid hVe hke hg
      have hvf : Assign.Valid sig B V (g.insert y 0) :=
        SortedSet.insert_erase_of_mem hyV ▸ Assign.valid_insert hvg (B.domSize_pos (sig.varSort y))
      have hres : (g.insert y 0).restrict (V.erase y) = g := by
        rw [SortedMap.restrict_insert_of_not_mem (not_mem_erase_self y V), ← hvg.1, SortedMap.restrict_self]
      have hfin : g.insert y 0 ∈ allLiftF sig B y G V := by
        unfold allLiftF; rw [SortedSet.mem_filter, decide_eq_true_eq, mem_allAssigns, hres]; exact ⟨hvf, hg⟩
      exact SortedSet.mem_empty _ (hemp ▸ hfin)
    · have hVe_eq := SortedSet.erase_of_not_mem hyV
      rw [allLiftF_eq_self y (hVe_eq ▸ fun f hf => hG.valid hVe hke hf) hyV] at hemp
      exact SortedSet.mem_empty _ (hemp ▸ (hVe_eq ▸ hg))
  · unfold allLiftF at hf ⊢; rw [SortedSet.mem_filter, decide_eq_true_eq, mem_allAssigns] at hf ⊢
    refine ⟨Assign.valid_restrict hf.1 hUV, ?_⟩
    rw [SortedMap.restrict_restrict (SortedSet.erase_subset y U), ← SortedMap.restrict_restrict (hsub_er hUV) (f := f)]
    exact hG.pc (hsub_er hV) (hk_er hk) (hsub_er hUV) _ hf.2
  · unfold allLiftF at hg; rw [SortedSet.mem_filter, decide_eq_true_eq, mem_allAssigns] at hg
    obtain ⟨hVe, hke⟩ := And.intro (hsub_er hV) (hk_er hk)
    obtain ⟨g', hg', hgeq⟩ := hG.ps hVe hke (hsub_er hUV) _ hg.2; have hvg' := hG.valid hVe hke hg'
    by_cases hyV : y ∈ V
    · let b : Nat := if hyU : y ∈ U then g.eval y else 0
      have hb : b < B.domSize (sig.varSort y) := by
        dsimp only [b]; split; exact eval_lt_of_valid hg.1 ‹_›; exact B.domSize_pos (sig.varSort y)
      let f := g'.insert y b
      have hvf : Assign.Valid sig B V f := SortedSet.insert_erase_of_mem hyV ▸ Assign.valid_insert hvg' hb
      have hres_V : f.restrict (V.erase y) = g' := by
        rw [SortedMap.restrict_insert_of_not_mem (not_mem_erase_self y V), ← hvg'.1, SortedMap.restrict_self]
      have hres_U : f.restrict U = g := by
        apply Assign.eval_ext
        · rw [SortedMap.dom_restrict, hvf.1, hg.1.1]
          exact SortedSet.ext fun v => by rw [SortedSet.mem_inter]; exact ⟨(·.2), fun h => ⟨hUV v h, h⟩⟩
        · intro v hv; have hvU : v ∈ U := by rw [SortedMap.dom_restrict, hvf.1, SortedSet.mem_inter] at hv; exact hv.2
          dsimp only [Assign.eval]; rw [SortedMap.evalNat_restrict_of_mem hvU]; by_cases hvy : v = y
          · subst hvy; simp [f, b, hvU]
          · simp only [f, SortedMap.evalNat_insert, hvy, ↓reduceIte]
            simpa [SortedMap.evalNat_restrict_of_mem ((SortedSet.mem_erase y v U).mpr ⟨hvy, hvU⟩)]
              using congrArg (fun m : Assign => m.evalNat v) hgeq
      exact ⟨f, (by
        unfold allLiftF; rw [SortedSet.mem_filter, decide_eq_true_eq, mem_allAssigns]
        exact ⟨hvf, hres_V ▸ hg'⟩), hres_U⟩
    · have hUe_eq := SortedSet.erase_of_not_mem (fun h => hyV (hUV y h)); have hVe_eq := SortedSet.erase_of_not_mem hyV
      exact ⟨g', by rw [allLiftF_eq_self y (hVe_eq ▸ fun f hf => hG.valid hVe hke hf) hyV]; exact hVe_eq ▸ hg',
        by rw [← hUe_eq, hgeq, hUe_eq, ← hg.1.1, SortedMap.restrict_self]⟩

private theorem allChild_matches_allLiftF {sig : QCSignature} {B : QCStructure sig} {k : Nat}
    {y : Nat} {c : QCFormula} (S : KConstraintSystem (.all y c) sig B k)
    {G : VarSet → AssignSet} (hG_eq : ∀ V, V.subset (c.freeVars.erase y) → V.card ≤ k → S.F 1 V = G V)
    (hG : RootProps sig B k (c.freeVars.erase y) G) :
    ∃ S_c : KConstraintSystem c sig B k,
      ∀ V, V.subset c.freeVars → V.card ≤ k → S_c.F 1 V = allLiftF sig B y G V := by
  have hv0 : (QCFormula.all y c).validPath [0] = true := by simp [QCFormula.validPath]
  refine ⟨restrictKSystem hv0 (show (QCFormula.all y c).subformulaAtPath [0] = c from rfl) S, fun V hVc hk => ?_⟩
  let c1 := liftLoc (.all y c) 0 c 1
  have hpar : (QCFormula.all y c).isParent 1 c1 = true := isParent_one_liftLoc_one hv0 rfl
  obtain ⟨_, _, hv_l, _, hsub_1⟩ := liftLoc_spec hv0 rfl (qc_validLoc_one c); rw [qc_subformulaAt_one] at hsub_1
  have hidx_c : QCIndex (.all y c) k c1 V := ⟨hv_l, hsub_1.symm ▸ hVc, hk⟩
  by_cases hyV : y ∈ V
  · have hVe : (V.erase y).subset (c.freeVars.erase y) := fun v hv => by
      rw [SortedSet.mem_erase] at hv ⊢; exact ⟨hv.1, hVc v hv.2⟩
    have hke := Nat.le_trans (SortedSet.card_le_of_subset (SortedSet.erase_subset y V)) hk
    have hedge := S.edge_eq hpar (qc_subformulaAt_one (.all y c) ▸ hVe)
      (hsub_1.symm ▸ SortedSet.subset_trans (SortedSet.erase_subset y V) hVc) hke
    apply SortedSet.ext; intro f; change f ∈ S.F c1 V ↔ _; unfold allLiftF
    rw [SortedSet.mem_filter, decide_eq_true_eq, mem_allAssigns]; constructor
    · intro hf; refine ⟨S.valid_mem hidx_c hf, ?_⟩
      have hpr := S.proj_closed hidx_c (SortedSet.erase_subset y V) f hf
      rwa [← hedge, hG_eq (V.erase y) hVe hke] at hpr
    · rintro ⟨hvf, hfg⟩
      have hins := S.univ_closed hpar (qc_subformulaAt_one (.all y c)) hyV hidx_c
        (f.restrict (V.erase y)) (by rw [hG_eq (V.erase y) hVe hke]; exact hfg) (f.eval y) (eval_lt_of_valid hvf hyV)
      rwa [restrict_insert_erase_self hvf hyV] at hins
  · have hVe : V.subset (c.freeVars.erase y) := fun v hv =>
      (SortedSet.mem_erase y v c.freeVars).mpr ⟨fun h => hyV (h ▸ hv), hVc v hv⟩
    have hedge := S.edge_eq hpar (qc_subformulaAt_one (.all y c) ▸ hVe) (hsub_1.symm ▸ hVc) hk
    change S.F c1 V = _; rw [← hedge, hG_eq V hVe hk]
    exact (allLiftF_eq_self y (fun f hf => hG.valid hVe hk hf) hyV).symm

private theorem glueRootKSystem_root (φ : QCFormula) {sig : QCSignature} {B : QCStructure sig} {k : Nat}
    (hnot_atom : ∀ r args, φ ≠ .atom r args) (G : VarSet → AssignSet) (hG : RootProps sig B k φ.freeVars G)
    (S_child : ∀ m, φ.validPath [m] = true → KConstraintSystem (φ.subformulaAtPath [m]) sig B k)
    (hmatch : ∀ m (hm : φ.validPath [m] = true) V,
      V.subset (φ.subformulaAtPath [m]).freeVars → V.subset φ.freeVars → V.card ≤ k →
      (S_child m hm).F 1 V = G V)
    (huniv_root : ∀ y body, φ = .all y body → ∀ V, y ∈ V → V.subset body.freeVars → V.card ≤ k →
      ∀ g ∈ G (V.erase y), ∀ b < B.domSize (sig.varSort y),
        (hm0 : φ.validPath [0] = true) → g.insert y b ∈ (S_child 0 hm0).F 1 V) (V : VarSet) :
    (glueRootKSystem φ hnot_atom G hG S_child hmatch huniv_root).F 1 V = G V := by
  simp [glueRootKSystem, QCFormula.locToPath?_one]

private theorem list_all_and (xs : List Nat) (p q : Nat → Bool) :
    (xs.all fun b => p b && q b) = (xs.all p && xs.all q) := by
  have hiff : (xs.all fun b => p b && q b) = true ↔ (xs.all p && xs.all q) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun ⟨h1, h2⟩ x hx => ⟨h1 x hx, h2 x hx⟩⟩
  cases h1 : xs.all (fun b => p b && q b) <;> cases h2 : (xs.all p && xs.all q) <;> simp_all

private theorem qc_list_all_congr {xs : List Nat} {p q : Nat → Bool} (h : ∀ x ∈ xs, p x = q x) :
    xs.all p = xs.all q := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.all_cons, h x List.mem_cons_self,
    ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem qc_list_any_congr {xs : List Nat} {p q : Nat → Bool} (h : ∀ x ∈ xs, p x = q x) :
    xs.any p = xs.any q := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.any_cons, h x List.mem_cons_self,
    ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem mem_freeVarsList_iff {cs : List QCFormula} {v : Nat} :
    v ∈ QCFormula.freeVarsList cs ↔ ∃ c ∈ cs, v ∈ c.freeVars := by
  induction cs with
  | nil => simp [QCFormula.freeVarsList]; exact SortedSet.mem_empty v
  | cons c cs ih =>
    simp only [QCFormula.freeVarsList, SortedSet.mem_union, List.mem_cons, ih]
    exact ⟨fun h => h.elim (fun h1 => ⟨c, Or.inl rfl, h1⟩) (fun ⟨d, hd, h2⟩ => ⟨d, Or.inr hd, h2⟩),
      fun ⟨d, hd, h⟩ => hd.elim (fun he => Or.inl (he ▸ h)) (fun hm => Or.inr ⟨d, hm, h⟩)⟩

private theorem erase_union_eq_of_not_mem {s₁ s₂ : VarSet} {x : Nat} (hx : ¬ (x ∈ s₂)) :
    (s₁.union s₂).erase x = (s₁.erase x).union s₂ := SortedSet.ext fun v => by
  simp only [SortedSet.mem_erase, SortedSet.mem_union]
  exact ⟨fun ⟨hvx, h⟩ => h.elim (fun h1 => Or.inl ⟨hvx, h1⟩) Or.inr,
    fun h => h.elim (fun ⟨hvx, h1⟩ => ⟨hvx, Or.inl h1⟩) (fun h2 => ⟨fun he => hx (he ▸ h2), Or.inr h2⟩)⟩

private noncomputable def conjChildKSystem {cs : List QCFormula} {sig : QCSignature}
    {B : QCStructure sig} {k : Nat} (S : KConstraintSystem (.conj cs) sig B k)
    {m : Nat} (hm : m < cs.length) : KConstraintSystem cs[m] sig B k :=
  restrictKSystem ((conj_validPath_singleton cs m).mpr hm) (conj_subformulaAtPath_singleton hm) S

private theorem conjChildKSystem_F {cs : List QCFormula} {sig : QCSignature}
    {B : QCStructure sig} {k : Nat} (S : KConstraintSystem (.conj cs) sig B k)
    {m : Nat} (hm : m < cs.length) {V : VarSet} (hVm : V.subset cs[m].freeVars) (hk : V.card ≤ k) :
    (conjChildKSystem S hm).F 1 V = S.F 1 V := by
  have hvp := (conj_validPath_singleton cs m).mpr hm; have hsub := conj_subformulaAtPath_singleton hm
  obtain ⟨_, _, _, _, hsub_l⟩ := liftLoc_spec hvp hsub (qc_validLoc_one cs[m]); rw [qc_subformulaAt_one] at hsub_l
  have hVc : V.subset (QCFormula.conj cs).freeVars := fun v hv =>
    mem_freeVarsList_iff.mpr ⟨cs[m], List.getElem_mem hm, hVm v hv⟩
  exact (S.edge_eq (isParent_one_liftLoc_one hvp hsub) (qc_subformulaAt_one _ ▸ hVc) (hsub_l.symm ▸ hVm) hk).symm

private noncomputable def exChildKSystem {x : Nat} {c : QCFormula} {sig : QCSignature}
    {B : QCStructure sig} {k : Nat} (S : KConstraintSystem (.ex x c) sig B k) : KConstraintSystem c sig B k :=
  restrictKSystem (by simp [QCFormula.validPath] : (QCFormula.ex x c).validPath [0] = true)
    (show (QCFormula.ex x c).subformulaAtPath [0] = c from rfl) S

private theorem exChildKSystem_F {x : Nat} {c : QCFormula} {sig : QCSignature}
    {B : QCStructure sig} {k : Nat} (S : KConstraintSystem (.ex x c) sig B k) {V : VarSet}
    (hVe : V.subset (c.freeVars.erase x)) (hk : V.card ≤ k) : (exChildKSystem S).F 1 V = S.F 1 V := by
  have hvp : (QCFormula.ex x c).validPath [0] = true := by simp [QCFormula.validPath]
  obtain ⟨_, _, _, _, hsub_l⟩ := liftLoc_spec hvp rfl (qc_validLoc_one c); rw [qc_subformulaAt_one] at hsub_l
  have hVc := SortedSet.subset_trans hVe (SortedSet.erase_subset x c.freeVars)
  exact (S.edge_eq (isParent_one_liftLoc_one hvp rfl) (qc_subformulaAt_one _ ▸ hVe) (hsub_l.symm ▸ hVc) hk).symm

private noncomputable def wrapExChild (x : Nat) (c : QCFormula) {sig : QCSignature}
    {B : QCStructure sig} {k : Nat} (S_c : KConstraintSystem c sig B k) (G : VarSet → AssignSet)
    (hG : RootProps sig B k (c.freeVars.erase x) G)
    (hmatch : ∀ V, V.subset (c.freeVars.erase x) → V.card ≤ k → S_c.F 1 V = G V) :
    KConstraintSystem (.ex x c) sig B k :=
  glueRootKSystem (.ex x c) (fun _ _ h => by cases h) G hG
    (fun m hm => castKSystem (by
      have hm0 : m = 0 := by cases m with | zero => rfl | succ _ => simp [QCFormula.validPath] at hm
      subst hm0; rfl) S_c)
    (fun m hm V _ hV hk => by
      have hm0 : m = 0 := by cases m with | zero => rfl | succ _ => simp [QCFormula.validPath] at hm
      subst hm0; rw [castKSystem_F]; exact hmatch V hV hk)
    (fun _ _ h => by cases h)

private noncomputable def wrapAllChild (y : Nat) (c : QCFormula) {sig : QCSignature}
    {B : QCStructure sig} {k : Nat} (S_c : KConstraintSystem c sig B k) (G : VarSet → AssignSet)
    (hG : RootProps sig B k (c.freeVars.erase y) G)
    (hmatch : ∀ V, V.subset c.freeVars → V.card ≤ k → S_c.F 1 V = allLiftF sig B y G V) :
    KConstraintSystem (.all y c) sig B k :=
  glueRootKSystem (.all y c) (fun _ _ h => by cases h) G hG
    (fun m hm => castKSystem (by
      have hm0 : m = 0 := by cases m with | zero => rfl | succ _ => simp [QCFormula.validPath] at hm
      subst hm0; rfl) S_c)
    (fun m hm V hVc hV hk => by
      have hm0 : m = 0 := by cases m with | zero => rfl | succ _ => simp [QCFormula.validPath] at hm
      subst hm0; rw [castKSystem_F, hmatch V hVc hk]
      exact allLiftF_eq_self y (fun f hf => hG.valid hV hk hf)
        (fun hy => ((SortedSet.mem_erase y y c.freeVars).mp (hV y hy)).1 rfl))
    (fun _ _ hall V hy hVc hk g hg b hb _ => by
      injection hall with hy' hb'; subst hy' hb'
      change g.insert y b ∈ (castKSystem _ S_c).F 1 V; rw [castKSystem_F, hmatch V hVc hk]
      have hVe : (V.erase y).subset (c.freeVars.erase y) := fun v hv => by
        rw [SortedSet.mem_erase] at hv ⊢; exact ⟨hv.1, hVc v hv.2⟩
      have hvg := hG.valid hVe (Nat.le_trans (SortedSet.card_le_of_subset (SortedSet.erase_subset y V)) hk) hg
      unfold allLiftF; rw [SortedSet.mem_filter, decide_eq_true_eq, mem_allAssigns]
      refine ⟨SortedSet.insert_erase_of_mem hy ▸ Assign.valid_insert hvg hb, ?_⟩
      rw [SortedMap.restrict_insert_of_not_mem (not_mem_erase_self y V)]
      have hself : g.restrict (V.erase y) = g := hvg.1 ▸ SortedMap.restrict_self g
      rwa [hself])

private theorem conjBuildOfChildren_root (cs : List QCFormula) {sig : QCSignature} {B : QCStructure sig} {k : Nat}
    (G : VarSet → AssignSet) (hG : RootProps sig B k (QCFormula.freeVarsList cs) G)
    (hch : ∀ (m : Nat) (hm : m < cs.length), ∃ S_m : KConstraintSystem cs[m] sig B k,
      ∀ V, V.subset cs[m].freeVars → V.card ≤ k → S_m.F 1 V = G V) (V : VarSet) :
    (conjBuildOfChildren cs G hG hch).F 1 V = G V := by
  simp only [conjBuildOfChildren, glueRootKSystem, QCFormula.locToPath?_one]

private theorem wrapExChild_root (x : Nat) (c : QCFormula) {sig : QCSignature} {B : QCStructure sig} {k : Nat}
    (S_c : KConstraintSystem c sig B k) (G : VarSet → AssignSet) (hG : RootProps sig B k (c.freeVars.erase x) G)
    (hm : ∀ V, V.subset (c.freeVars.erase x) → V.card ≤ k → S_c.F 1 V = G V)
    (V : VarSet) : (wrapExChild x c S_c G hG hm).F 1 V = G V := by
  simp only [wrapExChild, glueRootKSystem, QCFormula.locToPath?_one]

private theorem wrapAllChild_root (y : Nat) (c : QCFormula) {sig : QCSignature} {B : QCStructure sig} {k : Nat}
    (S_c : KConstraintSystem c sig B k) (G : VarSet → AssignSet) (hG : RootProps sig B k (c.freeVars.erase y) G)
    (hm : ∀ V, V.subset c.freeVars → V.card ≤ k → S_c.F 1 V = allLiftF sig B y G V) (V : VarSet) :
    (wrapAllChild y c S_c G hG hm).F 1 V = G V := by
  simp only [wrapAllChild, glueRootKSystem, QCFormula.locToPath?_one]

private theorem conjFlatten_subsumes (cs₁ cs₂ : List QCFormula) :
    RootEquivKSystem (.conj (.conj cs₁ :: cs₂)) (.conj (cs₁ ++ cs₂)) := by
  have hfv : (QCFormula.conj (.conj cs₁ :: cs₂)).freeVars = (QCFormula.conj (cs₁ ++ cs₂)).freeVars := by
    simp only [QCFormula.freeVars, QCFormula.freeVarsList, freeVarsList_append]
  refine ⟨⟨hfv, fun sig B k G ⟨S, hG_eq⟩ => ?_⟩, ⟨hfv.symm, fun sig B k G ⟨S, hG_eq⟩ => ?_⟩⟩
  · let S₁ := conjChildKSystem S (by simp : 0 < (QCFormula.conj cs₁ :: cs₂).length)
    refine ⟨conjBuildOfChildren (cs₁ ++ cs₂) (S.F 1) (rootProps_cast hfv (kSystem_to_rootProps S)) (fun m hm => ?_),
      fun V hV hk => (conjBuildOfChildren_root _ _ _ _ V).trans (hG_eq V (hfv ▸ hV) hk)⟩
    by_cases hm1 : m < cs₁.length
    · refine ⟨castKSystem (by simp [List.getElem_append_left hm1]) (conjChildKSystem S₁ hm1), fun V hVm hk => ?_⟩
      rw [castKSystem_F, conjChildKSystem_F S₁ hm1 (by simpa [List.getElem_append_left hm1] using hVm) hk]
      exact conjChildKSystem_F S (by simp : 0 < (QCFormula.conj cs₁ :: cs₂).length) (fun v hv =>
        mem_freeVarsList_iff.mpr ⟨cs₁[m], List.getElem_mem hm1,
          by simpa [List.getElem_append_left hm1] using hVm v hv⟩) hk
    · have hm2 : m - cs₁.length < cs₂.length := by rw [List.length_append] at hm; omega
      exact ⟨castKSystem (by simp [List.getElem_append_right (Nat.not_lt.mp hm1)])
        (conjChildKSystem S (Nat.succ_lt_succ hm2)), fun V hVm hk => by
          rw [castKSystem_F]; exact conjChildKSystem_F S (Nat.succ_lt_succ hm2)
            (by simpa [List.getElem_append_right (Nat.not_lt.mp hm1)] using hVm) hk⟩
  · have hsub1 : (QCFormula.freeVarsList cs₁).subset (QCFormula.freeVarsList (cs₁ ++ cs₂)) := fun v hv => by
      rw [freeVarsList_append, SortedSet.mem_union]; exact Or.inl hv
    let S₁ := conjBuildOfChildren cs₁ (S.F 1) (rootProps_restrict hsub1 (kSystem_to_rootProps S)) fun j hj =>
      ⟨castKSystem (by simp [List.getElem_append_left hj]) (conjChildKSystem S (Nat.lt_of_lt_of_le hj (by simp))),
        fun V hV hk => by
          rw [castKSystem_F]
          exact conjChildKSystem_F S (Nat.lt_of_lt_of_le hj (by simp))
            (by simpa [List.getElem_append_left hj] using hV) hk⟩
    refine ⟨conjBuildOfChildren (.conj cs₁ :: cs₂) (S.F 1)
        (rootProps_cast hfv.symm (kSystem_to_rootProps S)) (fun m hm => ?_),
      fun V hV hk => (conjBuildOfChildren_root _ _ _ _ V).trans (hG_eq V (hfv.symm ▸ hV) hk)⟩
    cases m with
    | zero => exact ⟨S₁, fun V _ _ => conjBuildOfChildren_root _ _ _ _ V⟩
    | succ j =>
      have hj : j < cs₂.length := Nat.lt_of_succ_lt_succ hm
      have hmk : cs₁.length + j < (cs₁ ++ cs₂).length := by rw [List.length_append]; omega
      have h_eq : (cs₁ ++ cs₂)[cs₁.length + j] = cs₂[j] := by simp
      exact ⟨castKSystem h_eq (conjChildKSystem S hmk), fun V hV hk => by
        rw [castKSystem_F]; exact conjChildKSystem_F S hmk (h_eq ▸ hV) hk⟩

private theorem conjSingleton_subsumes (c : QCFormula) : RootEquivKSystem (.conj [c]) c := by
  have hfv : (QCFormula.conj [c]).freeVars = c.freeVars := SortedSet.ext fun v => by
    simp only [QCFormula.freeVars, QCFormula.freeVarsList, SortedSet.mem_union]
    exact ⟨fun h => h.elim id (fun h => False.elim (SortedSet.mem_empty v h)), Or.inl⟩
  refine ⟨⟨hfv, fun sig B k G ⟨S, hG_eq⟩ => ⟨conjChildKSystem S (Nat.zero_lt_succ 0), fun V hV hk => by
    rw [conjChildKSystem_F S (Nat.zero_lt_succ 0) hV hk, hG_eq V (hfv ▸ hV) hk]⟩⟩,
    ⟨hfv.symm, fun sig B k G ⟨S, hG_eq⟩ =>
      ⟨conjBuildOfChildren [c] (S.F 1) (rootProps_cast hfv.symm (kSystem_to_rootProps S)) (fun m hm => by
        have hm0 : m = 0 := Nat.lt_one_iff.mp hm; subst hm0; exact ⟨S, fun V _ _ => rfl⟩),
       fun V hV hk => (conjBuildOfChildren_root _ _ _ _ V).trans (hG_eq V (hfv.symm ▸ hV) hk)⟩⟩⟩

private theorem conjPerm_subsumes {cs₁ cs₂ : List QCFormula} (h : cs₁.Perm cs₂) :
    RootSubsumesKSystem (.conj cs₁) (.conj cs₂) := by
  have hfv : (QCFormula.conj cs₁).freeVars = (QCFormula.conj cs₂).freeVars := freeVarsList_perm h
  refine ⟨hfv, fun sig B k G ⟨S, hG_eq⟩ =>
    ⟨conjBuildOfChildren cs₂ (S.F 1) (rootProps_cast hfv (kSystem_to_rootProps S)) (fun m hm => by
      have hex : ∃ idx : Fin cs₁.length, cs₁[idx.1]'idx.2 = cs₂[m] := by
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp (h.symm.subset (List.getElem_mem hm))
        exact ⟨⟨idx, hidx⟩, heq⟩
      let idx := Classical.choose hex; have hidx_eq : cs₁[idx.1]'idx.2 = cs₂[m] := Classical.choose_spec hex
      exact ⟨castKSystem hidx_eq (conjChildKSystem S idx.2), fun V hV hk => by
        rw [castKSystem_F]; exact conjChildKSystem_F S idx.2 (hidx_eq ▸ hV) hk⟩),
     fun V hV hk => (conjBuildOfChildren_root _ _ _ _ V).trans (hG_eq V (hfv ▸ hV) hk)⟩⟩

private theorem allPush_subsumes (y : Nat) (c : QCFormula) (cs : List QCFormula)
    (hy : ¬ (y ∈ QCFormula.freeVarsList cs)) :
    RootEquivKSystem (.all y (.conj (c :: cs))) (.conj (.all y c :: cs)) := by
  have hfv : (QCFormula.all y (.conj (c :: cs))).freeVars = (QCFormula.conj (.all y c :: cs)).freeVars := by
    simp only [QCFormula.freeVars, QCFormula.freeVarsList]; exact erase_union_eq_of_not_mem hy
  refine ⟨⟨hfv, fun sig B k G ⟨S, hG_eq⟩ => ?_⟩, ⟨hfv.symm, fun sig B k G ⟨S, hG_eq⟩ => ?_⟩⟩
  · have hG := kSystem_to_rootProps S
    obtain ⟨S_conj, hS_conj⟩ := allChild_matches_allLiftF S (fun _ _ _ => rfl) (by simpa [QCFormula.freeVars] using hG)
    refine ⟨conjBuildOfChildren (.all y c :: cs) (S.F 1) (rootProps_cast hfv hG) (fun m hm => ?_),
      fun V hV hk => (conjBuildOfChildren_root _ _ _ _ V).trans (hG_eq V (hfv ▸ hV) hk)⟩
    cases m with
    | zero => exact ⟨wrapAllChild y c (conjChildKSystem S_conj (by simp : 0 < (c :: cs).length)) (S.F 1)
        (rootProps_restrict (fun v hv => by
          simp only [QCFormula.freeVars, QCFormula.freeVarsList, erase_union_eq_of_not_mem hy, SortedSet.mem_union]
          exact Or.inl hv) hG)
        (fun V hVc hk => by
          rw [conjChildKSystem_F S_conj (by simp : 0 < (c :: cs).length) hVc hk]
          exact hS_conj V (fun v hv => mem_freeVarsList_iff.mpr ⟨c, List.mem_cons_self, hVc v hv⟩) hk),
        fun V _ _ => wrapAllChild_root y c _ _ _ _ V⟩
    | succ j =>
      have hj : j < cs.length := Nat.lt_of_succ_lt_succ hm
      refine ⟨conjChildKSystem S_conj hm, fun V hVj hk => ?_⟩
      have hVc : V.subset (QCFormula.conj (c :: cs)).freeVars := fun v hv =>
        mem_freeVarsList_iff.mpr ⟨cs[j], List.mem_cons_of_mem c (List.getElem_mem hj), hVj v hv⟩
      have hV_er : V.subset ((QCFormula.conj (c :: cs)).freeVars.erase y) := fun v hv =>
        (SortedSet.mem_erase y v _).mpr ⟨fun he => hy (he ▸ mem_freeVarsList_iff.mpr
          ⟨cs[j], List.getElem_mem hj, hVj v hv⟩), hVc v hv⟩
      rw [conjChildKSystem_F S_conj hm hVj hk, hS_conj V hVc hk]
      exact allLiftF_eq_self y (fun f hf => hG.valid hV_er hk hf)
        (fun hyV => hy (mem_freeVarsList_iff.mpr ⟨cs[j], List.getElem_mem hj, hVj y hyV⟩))
  · have hG : RootProps sig B k ((QCFormula.conj (c :: cs)).freeVars.erase y) (S.F 1) :=
      rootProps_cast hfv.symm (kSystem_to_rootProps S)
    have h0 : 0 < (QCFormula.all y c :: cs).length := by simp
    obtain ⟨S_c, hS_c⟩ := allChild_matches_allLiftF (conjChildKSystem S h0)
      (fun V hV hk => conjChildKSystem_F S h0 hV hk) (rootProps_restrict (fun v hv => by
        simp only [QCFormula.freeVars, QCFormula.freeVarsList, SortedSet.mem_union]; exact Or.inl hv)
        (kSystem_to_rootProps S))
    let S_conj : KConstraintSystem (.conj (c :: cs)) sig B k :=
      conjBuildOfChildren (c :: cs) (allLiftF sig B y (S.F 1)) (allLiftF_rootProps hG) (fun m hm => by
        cases m with
        | zero => exact ⟨S_c, hS_c⟩
        | succ j =>
          have hj : j < cs.length := Nat.lt_of_succ_lt_succ hm
          refine ⟨conjChildKSystem S hm, fun V hVj hk => ?_⟩; rw [conjChildKSystem_F S hm hVj hk]
          have hV_e : V.subset ((QCFormula.conj (c :: cs)).freeVars.erase y) := fun v hv => by
            change v ∈ (QCFormula.all y (QCFormula.conj (c :: cs))).freeVars; rw [hfv]
            exact mem_freeVarsList_iff.mpr ⟨cs[j], List.mem_cons_of_mem _ (List.getElem_mem hj), hVj v hv⟩
          exact (allLiftF_eq_self y (fun f hf => hG.valid hV_e hk hf)
            (fun hyV => hy (mem_freeVarsList_iff.mpr ⟨cs[j], List.getElem_mem hj, hVj y hyV⟩))).symm)
    exact ⟨wrapAllChild y (.conj (c :: cs)) S_conj (S.F 1) hG (fun V _ _ => conjBuildOfChildren_root _ _ _ _ V),
      fun V hV hk => by rw [wrapAllChild_root, hG_eq V (hfv.symm ▸ hV) hk]⟩

private theorem allDist_subsumes (y : Nat) (cs : List QCFormula) :
    RootEquivKSystem (.all y (.conj cs)) (.conj (cs.map (.all y ·))) := by
  have hfv : (QCFormula.all y (.conj cs)).freeVars = (QCFormula.conj (cs.map (.all y ·))).freeVars :=
    (freeVarsList_map_all y cs).symm
  refine ⟨⟨hfv, fun sig B k G ⟨S, hG_eq⟩ => ?_⟩, ⟨hfv.symm, fun sig B k G ⟨S, hG_eq⟩ => ?_⟩⟩
  · have hG := kSystem_to_rootProps S
    obtain ⟨S_conj, hS_conj⟩ := allChild_matches_allLiftF S (fun _ _ _ => rfl) hG
    refine ⟨conjBuildOfChildren (cs.map (.all y ·)) (S.F 1) (rootProps_cast hfv hG) (fun m hm => by
      have hm_lt : m < cs.length := by simpa using hm
      exact ⟨castKSystem (by simp [List.getElem_map]) (wrapAllChild y cs[m] (conjChildKSystem S_conj hm_lt)
        (S.F 1) (rootProps_restrict (fun v hv => by
          simp only [QCFormula.freeVars, ← freeVarsList_map_all y cs]
          exact mem_freeVarsList_iff.mpr ⟨.all y cs[m], List.mem_map.mpr ⟨cs[m], List.getElem_mem hm_lt, rfl⟩, hv⟩)
          hG) (fun V hVm hk => by
          rw [conjChildKSystem_F S_conj hm_lt hVm hk]
          exact hS_conj V (fun v hv => mem_freeVarsList_iff.mpr ⟨cs[m], List.getElem_mem hm_lt, hVm v hv⟩) hk)),
        fun V _ _ => by rw [castKSystem_F, wrapAllChild_root]⟩),
      fun V hV hk => (conjBuildOfChildren_root _ _ _ _ V).trans (hG_eq V (hfv ▸ hV) hk)⟩
  · have hG : RootProps sig B k ((QCFormula.conj cs).freeVars.erase y) (S.F 1) :=
      rootProps_cast hfv.symm (kSystem_to_rootProps S)
    let S_conj := conjBuildOfChildren cs (allLiftF sig B y (S.F 1)) (allLiftF_rootProps hG) fun m hm => by
      have hmm : m < (cs.map (QCFormula.all y ·)).length := by simpa using hm
      exact allChild_matches_allLiftF (castKSystem (by simp [List.getElem_map]) (conjChildKSystem S hmm))
        (fun V hV hk => by
          rw [castKSystem_F]
          exact conjChildKSystem_F S hmm (by simpa [List.getElem_map, QCFormula.freeVars] using hV) hk)
        (rootProps_restrict (fun v hv => by
          change v ∈ QCFormula.freeVarsList (cs.map (QCFormula.all y ·))
          exact mem_freeVarsList_iff.mpr ⟨.all y cs[m], List.mem_map.mpr ⟨cs[m], List.getElem_mem hm, rfl⟩, hv⟩)
          (kSystem_to_rootProps S))
    exact ⟨wrapAllChild y (.conj cs) S_conj (S.F 1) hG (fun V _ _ => conjBuildOfChildren_root _ _ _ _ V),
      fun V hV hk => (wrapAllChild_root _ _ _ _ _ _ V).trans (hG_eq V (hfv.symm ▸ hV) hk)⟩

private theorem exVacuous_subsumes (x : Nat) (body : QCFormula) (hx : ¬ (x ∈ body.freeVars)) :
    RootEquivKSystem (.ex x body) body := by
  have hfv : (QCFormula.ex x body).freeVars = body.freeVars := SortedSet.erase_of_not_mem hx
  refine ⟨⟨hfv, fun sig B k G ⟨S, hG_eq⟩ => ⟨exChildKSystem S, fun V hV hk => by
    have hVe : V.subset (body.freeVars.erase x) := (SortedSet.erase_of_not_mem hx).symm ▸ hV
    rw [exChildKSystem_F S hVe hk, hG_eq V (hfv ▸ hV) hk]⟩⟩,
    ⟨hfv.symm, fun sig B k G ⟨S, hG_eq⟩ => ⟨wrapExChild x body S (S.F 1)
      (rootProps_cast hfv.symm (kSystem_to_rootProps S))
      (fun _ _ _ => rfl), fun V hV hk => (wrapExChild_root _ _ _ _ _ _ V).trans (hG_eq V (hfv.symm ▸ hV) hk)⟩⟩⟩

private theorem allVacuous_subsumes (y : Nat) (body : QCFormula) (hy : ¬ (y ∈ body.freeVars)) :
    RootEquivKSystem (.all y body) body := by
  have hfv : (QCFormula.all y body).freeVars = body.freeVars := SortedSet.erase_of_not_mem hy
  refine ⟨⟨hfv, fun sig B k G ⟨S, hG_eq⟩ => ?_⟩, ⟨hfv.symm, fun sig B k G ⟨S, hG_eq⟩ => ?_⟩⟩
  · have hG := kSystem_to_rootProps S
    obtain ⟨S_b, hS_b⟩ := allChild_matches_allLiftF S (fun _ _ _ => rfl)
      (rootProps_cast (show (QCFormula.all y body).freeVars = body.freeVars.erase y from rfl) hG)
    exact ⟨S_b, fun V hV hk => by
      rw [hS_b V hV hk, allLiftF_eq_self y (fun f hf => hG.valid (hfv ▸ hV) hk hf) (fun hyV => hy (hV y hyV)),
        hG_eq V (hfv ▸ hV) hk]⟩
  · have hG := kSystem_to_rootProps S
    exact ⟨wrapAllChild y body S (S.F 1) (rootProps_cast hfv.symm hG)
        (fun V hV hk => (allLiftF_eq_self y (fun f hf => hG.valid hV hk hf) (fun hyV => hy (hV y hyV))).symm),
      fun V hV hk => (wrapAllChild_root _ _ _ _ _ _ V).trans (hG_eq V (hfv.symm ▸ hV) hk)⟩

private theorem exCong_subsumes (x : Nat) {a b : QCFormula} (hab : RootSubsumesKSystem a b) :
    RootSubsumesKSystem (.ex x a) (.ex x b) := by
  have hfv : (QCFormula.ex x a).freeVars = (QCFormula.ex x b).freeVars := by simp [QCFormula.freeVars, hab.1]
  refine ⟨hfv, fun sig B k G ⟨S, hG_eq⟩ => ?_⟩
  obtain ⟨S_b, hS_b⟩ := hab.2 sig B k ((exChildKSystem S).F 1) ⟨exChildKSystem S, fun _ _ _ => rfl⟩
  exact ⟨wrapExChild x b S_b (S.F 1) (rootProps_cast hfv (kSystem_to_rootProps S))
      (fun V hV hk => by
        have hVa : V.subset (a.freeVars.erase x) := fun v hv => by
          change v ∈ (QCFormula.ex x a).freeVars; rw [hfv]; exact hV v hv
        rw [hS_b V (SortedSet.subset_trans hV (SortedSet.erase_subset x b.freeVars)) hk,
          exChildKSystem_F S hVa hk]),
    fun V hV hk => (wrapExChild_root _ _ _ _ _ _ V).trans (hG_eq V (hfv ▸ hV) hk)⟩

private theorem allCong_subsumes (y : Nat) {a b : QCFormula} (hab : RootSubsumesKSystem a b) :
    RootSubsumesKSystem (.all y a) (.all y b) := by
  have hfv : (QCFormula.all y a).freeVars = (QCFormula.all y b).freeVars := by simp [QCFormula.freeVars, hab.1]
  refine ⟨hfv, fun sig B k G ⟨S, hG_eq⟩ => ?_⟩
  have hG := kSystem_to_rootProps S
  obtain ⟨S_a, hS_a⟩ := allChild_matches_allLiftF S (fun _ _ _ => rfl) hG
  obtain ⟨S_b, hS_b⟩ := hab.2 sig B k (allLiftF sig B y (S.F 1)) ⟨S_a, hS_a⟩
  exact ⟨wrapAllChild y b S_b (S.F 1) (rootProps_cast hfv hG) (fun V hV hk => hS_b V hV hk),
    fun V hV hk => (wrapAllChild_root _ _ _ _ _ _ V).trans (hG_eq V (hfv ▸ hV) hk)⟩

private theorem conjCong_subsumes (pre : List QCFormula) {a b : QCFormula} (post : List QCFormula)
    (hab : RootSubsumesKSystem a b) : RootSubsumesKSystem (.conj (pre ++ a :: post)) (.conj (pre ++ b :: post)) := by
  have hfv : (QCFormula.conj (pre ++ a :: post)).freeVars = (QCFormula.conj (pre ++ b :: post)).freeVars := by
    simp only [QCFormula.freeVars, freeVarsList_append, QCFormula.freeVarsList, hab.1]
  refine ⟨hfv, fun sig B k G ⟨S, hG_eq⟩ => ?_⟩
  have hG2 : RootProps sig B k (QCFormula.freeVarsList (pre ++ b :: post)) (S.F 1) :=
    rootProps_cast hfv (kSystem_to_rootProps S)
  refine ⟨conjBuildOfChildren (pre ++ b :: post) (S.F 1) hG2 (fun m hm => ?_),
    fun V hV hk => (conjBuildOfChildren_root _ _ _ _ V).trans (hG_eq V (hfv ▸ hV) hk)⟩
  have hm1 : m < (pre ++ a :: post).length := by simpa [List.length_append] using hm
  by_cases hme : m = pre.length
  · subst hme
    have ha : (pre ++ a :: post)[pre.length] = a := by simp
    have hb : (pre ++ b :: post)[pre.length] = b := by simp
    let S_a : KConstraintSystem a sig B k := castKSystem ha (conjChildKSystem S hm1)
    obtain ⟨S_b, hS_b⟩ := hab.2 sig B k (S.F 1) ⟨S_a, fun V hV hk => by
      rw [castKSystem_F]; exact conjChildKSystem_F S hm1 (by rw [ha]; exact hV) hk⟩
    exact ⟨castKSystem hb.symm S_b, fun V hV hk => by rw [castKSystem_F]; exact hS_b V (by rw [← hb]; exact hV) hk⟩
  · have hmeq : (pre ++ a :: post)[m] = (pre ++ b :: post)[m] := by
      rcases Nat.lt_or_gt_of_ne hme with hlt | hgt
      · simp [List.getElem_append_left hlt]
      · obtain ⟨k', hk_eq⟩ : ∃ k', m = pre.length + (k' + 1) := ⟨m - pre.length - 1, by omega⟩
        subst hk_eq; simp
    exact ⟨castKSystem hmeq (conjChildKSystem S hm1), fun V hV hk => by
      rw [castKSystem_F]; exact conjChildKSystem_F S hm1 (hmeq ▸ hV) hk⟩

private theorem exPush_subsumes (x : Nat) (c : QCFormula) (cs : List QCFormula)
    (hx : ¬ (x ∈ QCFormula.freeVarsList cs)) :
    RootSubsumesKSystem (.ex x (.conj (c :: cs))) (.conj (.ex x c :: cs)) := by
  have hfv : (QCFormula.ex x (.conj (c :: cs))).freeVars = (QCFormula.conj (.ex x c :: cs)).freeVars := by
    simp only [QCFormula.freeVars, QCFormula.freeVarsList]; exact erase_union_eq_of_not_mem hx
  refine ⟨hfv, fun sig B k G ⟨S, hG_eq⟩ => ?_⟩
  have hG := kSystem_to_rootProps S; let S_conj := exChildKSystem S
  have hG2 : RootProps sig B k (QCFormula.freeVarsList (.ex x c :: cs)) (S.F 1) := rootProps_cast hfv hG
  refine ⟨conjBuildOfChildren (.ex x c :: cs) (S.F 1) hG2 (fun m hm => ?_),
    fun V hV hk => (conjBuildOfChildren_root _ _ _ _ V).trans (hG_eq V (hfv ▸ hV) hk)⟩
  cases m with
  | zero =>
    have hGc : RootProps sig B k (c.freeVars.erase x) (S.F 1) := rootProps_restrict (fun v hv => by
      simp only [QCFormula.freeVars, QCFormula.freeVarsList, erase_union_eq_of_not_mem hx, SortedSet.mem_union]
      exact Or.inl hv) hG
    let S_c : KConstraintSystem c sig B k := conjChildKSystem S_conj (by simp : 0 < (c :: cs).length)
    exact ⟨wrapExChild x c S_c (S.F 1) hGc (fun V hVc hk => by
        have hV1 : V.subset ((QCFormula.conj (c :: cs)).freeVars.erase x) := fun v hv => by
          simp only [QCFormula.freeVars, QCFormula.freeVarsList, erase_union_eq_of_not_mem hx, SortedSet.mem_union]
          exact Or.inl (hVc v hv)
        have hV0 : V.subset (c :: cs)[0].freeVars := SortedSet.subset_trans hVc (SortedSet.erase_subset x c.freeVars)
        exact (conjChildKSystem_F S_conj (by simp : 0 < (c :: cs).length) hV0 hk).trans (exChildKSystem_F S hV1 hk)),
      fun V _ _ => wrapExChild_root x c _ _ _ _ V⟩
  | succ j =>
    have hj : j < cs.length := Nat.lt_of_succ_lt_succ hm
    refine ⟨conjChildKSystem S_conj hm, fun V hVj hk => ?_⟩
    have hV1 : V.subset ((QCFormula.conj (c :: cs)).freeVars.erase x) := fun v hv => by
      simp only [QCFormula.freeVars, QCFormula.freeVarsList, erase_union_eq_of_not_mem hx, SortedSet.mem_union]
      exact Or.inr (mem_freeVarsList_iff.mpr ⟨cs[j], List.getElem_mem hj, hVj v hv⟩)
    rw [conjChildKSystem_F S_conj hm hVj hk, exChildKSystem_F S hV1 hk]

private theorem exactPushStep_sound {a b : QCFormula} (h : ExactPushStep a b) :
    RootEquivKSystem a b ∧ SemEquivQC a b := by
  induction h with
  | conjFlatten cs₁ cs₂ =>
    exact ⟨conjFlatten_subsumes cs₁ cs₂, fun sig B env _ => by
      simp [QCFormula.evalQC, QCFormula.evalQCList, evalQCList_append]⟩
  | conjSingleton c =>
    exact ⟨conjSingleton_subsumes c, fun sig B env _ => by simp [QCFormula.evalQC, QCFormula.evalQCList]⟩
  | conjPerm hperm =>
    exact ⟨⟨conjPerm_subsumes hperm, conjPerm_subsumes hperm.symm⟩, fun _ _ _ _ => evalQCList_perm hperm⟩
  | allPush y c cs hy =>
    refine ⟨allPush_subsumes y c cs hy, fun sig B env _ => ?_⟩
    have hcongr : ∀ b, QCFormula.evalQCList sig B (fun v => if v == y then b else env v) cs =
        QCFormula.evalQCList sig B env cs := fun b => evalQCList_congr cs fun v hv => by
      have hvy : v ≠ y := fun h => hy (h ▸ hv); simp [beq_false_of_ne hvy]
    simp only [QCFormula.evalQC, QCFormula.evalQCList]
    have hfn : (fun b => QCFormula.evalQC sig B (fun v => if v == y then b else env v) c &&
        QCFormula.evalQCList sig B (fun v => if v == y then b else env v) cs) =
        fun b => QCFormula.evalQC sig B (fun v => if v == y then b else env v) c &&
          QCFormula.evalQCList sig B env cs := funext fun b => congrArg _ (hcongr b)
    rw [hfn, list_all_range_and_const (B.domSize_pos (sig.varSort y))]
  | allDist y cs =>
    refine ⟨allDist_subsumes y cs, fun sig B env _ => ?_⟩
    simp only [QCFormula.evalQC]; induction cs with
    | nil => simp [QCFormula.evalQCList]
    | cons c cs ih =>
      simp only [List.map_cons, QCFormula.evalQCList, ← ih, QCFormula.evalQC]; rw [list_all_and]
  | exVacuous x body hx =>
    exact ⟨exVacuous_subsumes x body hx, fun _ _ _ _ => QCFormula.evalQC_ex_of_not_mem hx⟩
  | allVacuous y body hy =>
    exact ⟨allVacuous_subsumes y body hy, fun _ _ _ _ => QCFormula.evalQC_all_of_not_mem hy⟩
  | exCong x _ ih =>
    refine ⟨⟨exCong_subsumes x ih.1.1, exCong_subsumes x ih.1.2⟩, fun sig B env henv => ?_⟩
    simp only [QCFormula.evalQC]
    exact qc_list_any_congr fun b hb => ih.2 sig B _ (validEnv_update henv (List.mem_range.mp hb))
  | allCong y _ ih =>
    refine ⟨⟨allCong_subsumes y ih.1.1, allCong_subsumes y ih.1.2⟩, fun sig B env henv => ?_⟩
    simp only [QCFormula.evalQC]
    exact qc_list_all_congr fun b hb => ih.2 sig B _ (validEnv_update henv (List.mem_range.mp hb))
  | conjCong pre post _ ih =>
    exact ⟨⟨conjCong_subsumes pre post ih.1.1, conjCong_subsumes pre post ih.1.2⟩, fun sig B env henv => by
      simp only [QCFormula.evalQC, evalQCList_append, QCFormula.evalQCList, ih.2 sig B env henv]⟩

private theorem syntacticPushStep_sound {a b : QCFormula} (h : SyntacticPushStep a b) :
    RootSubsumesKSystem a b ∧ SemEquivQC a b := by
  induction h with
  | exact hs => have he := exactPushStep_sound hs; exact ⟨he.1.1, he.2⟩
  | exactSymm hs =>
    have he := exactPushStep_sound hs; exact ⟨he.1.2, fun sig B env henv => (he.2 sig B env henv).symm⟩
  | exPush x c cs hx =>
    refine ⟨exPush_subsumes x c cs hx, fun sig B env _ => ?_⟩
    have hcongr : ∀ b, QCFormula.evalQCList sig B (fun v => if v == x then b else env v) cs =
        QCFormula.evalQCList sig B env cs := fun b => evalQCList_congr cs fun v hv => by
      have hvx : v ≠ x := fun h => hx (h ▸ hv); simp [beq_false_of_ne hvx]
    simp only [QCFormula.evalQC, QCFormula.evalQCList]
    have hfn : (fun b => QCFormula.evalQC sig B (fun v => if v == x then b else env v) c &&
        QCFormula.evalQCList sig B (fun v => if v == x then b else env v) cs) =
        fun b => QCFormula.evalQC sig B (fun v => if v == x then b else env v) c &&
          QCFormula.evalQCList sig B env cs := funext fun b => congrArg _ (hcongr b)
    rw [hfn, list_any_range_and_const]
  | exCong x _ ih =>
    refine ⟨exCong_subsumes x ih.1, fun sig B env henv => ?_⟩
    simp only [QCFormula.evalQC]
    exact qc_list_any_congr fun b hb => ih.2 sig B _ (validEnv_update henv (List.mem_range.mp hb))
  | allCong y _ ih =>
    refine ⟨allCong_subsumes y ih.1, fun sig B env henv => ?_⟩
    simp only [QCFormula.evalQC]
    exact qc_list_all_congr fun b hb => ih.2 sig B _ (validEnv_update henv (List.mem_range.mp hb))
  | conjCong pre post _ ih =>
    exact ⟨conjCong_subsumes pre post ih.1, fun sig B env henv => by
      simp only [QCFormula.evalQC, evalQCList_append, QCFormula.evalQCList, ih.2 sig B env henv]⟩

private theorem exactPushReachable_sound {a b : QCFormula} (h : ExactPushReachable a b) :
    RootEquivKSystem a b ∧ SemEquivQC a b := by
  induction h with
  | refl _ => exact ⟨⟨rootSubsumes_refl _, rootSubsumes_refl _⟩, fun _ _ _ _ => rfl⟩
  | step hs _ ih =>
    have he := exactPushStep_sound hs
    exact ⟨rootEquiv_trans he.1 ih.1, fun sig B env henv => (he.2 sig B env henv).trans (ih.2 sig B env henv)⟩
  | symm _ ih => exact ⟨rootEquiv_symm ih.1, fun sig B env henv => (ih.2 sig B env henv).symm⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨rootEquiv_trans ih1.1 ih2.1, fun sig B env henv => (ih1.2 sig B env henv).trans (ih2.2 sig B env henv)⟩

private theorem syntacticPushReachable_sound {a b : QCFormula} (h : SyntacticPushReachable a b) :
    RootSubsumesKSystem a b ∧ SemEquivQC a b := by
  induction h with
  | refl _ => exact ⟨rootSubsumes_refl _, fun _ _ _ _ => rfl⟩
  | step hs _ ih =>
    have he := syntacticPushStep_sound hs
    exact ⟨rootSubsumes_trans he.1 ih.1, fun sig B env henv => (he.2 sig B env henv).trans (ih.2 sig B env henv)⟩

/-- **Lemma 5.6 (Bilateral Invariance Under Rules `(1)`, `(2) ∀`, `(3)`, and Vacuous Quantifier Removal)**:
every `ExactPushReachable` transformation preserves both semantic satisfiability and `k`-judgement consistency in
both directions (`↔`) for all `k`. -/
theorem lemma56_exact_pushing_invariant {θ₁ θ₂ : QCFormula} (hreach : ExactPushReachable θ₁ θ₂)
    (sig : QCSignature) (B : QCStructure sig) (k : Nat) :
    (JudgeConsistent θ₁ sig B k ↔ JudgeConsistent θ₂ sig B k) ∧ (ModelsQC sig B θ₁ ↔ ModelsQC sig B θ₂) := by
  obtain ⟨⟨hsub12, hsub21⟩, hsem⟩ := exactPushReachable_sound hreach
  refine ⟨⟨fun h1 => ?_, fun h2 => ?_⟩, ⟨fun ⟨env, henv, h⟩ => ⟨env, henv, hsem sig B env henv ▸ h⟩,
    fun ⟨env, henv, h⟩ => ⟨env, henv, (hsem sig B env henv).symm ▸ h⟩⟩⟩
  · obtain ⟨S₁⟩ := lemmaC3_kConsistent_implies_kSystem h1
    obtain ⟨S₂, _⟩ := hsub12.2 sig B k (S₁.F 1) ⟨S₁, fun _ _ _ => rfl⟩
    exact lemmaC1_kSystem_implies_kConsistent S₂
  · obtain ⟨S₂⟩ := lemmaC3_kConsistent_implies_kSystem h2
    obtain ⟨S₁, _⟩ := hsub21.2 sig B k (S₂.F 1) ⟨S₂, fun _ _ _ => rfl⟩
    exact lemmaC1_kSystem_implies_kConsistent S₁

/-- **Lemma 5.6 (Monotonicity Under General Syntactic Quantifier Pushing, Including One-Directional Rule `(2) ∃`)**:
every `SyntacticPushReachable` chain preserves semantic satisfiability (`↔`) and preserves `k`-judgement consistency
forward (`→`). -/
theorem lemma56_quantifier_pushing_monotone {θ₁ θ₂ : QCFormula} (hreach : SyntacticPushReachable θ₁ θ₂)
    (sig : QCSignature) (B : QCStructure sig) (k : Nat) :
    (JudgeConsistent θ₁ sig B k → JudgeConsistent θ₂ sig B k) ∧ (ModelsQC sig B θ₁ ↔ ModelsQC sig B θ₂) := by
  obtain ⟨hsub, hsem⟩ := syntacticPushReachable_sound hreach
  refine ⟨fun h1 => ?_, ⟨fun ⟨env, henv, h⟩ => ⟨env, henv, hsem sig B env henv ▸ h⟩,
    fun ⟨env, henv, h⟩ => ⟨env, henv, (hsem sig B env henv).symm ▸ h⟩⟩⟩
  obtain ⟨S₁⟩ := lemmaC3_kConsistent_implies_kSystem h1
  obtain ⟨S₂, _⟩ := hsub.2 sig B k (S₁.F 1) ⟨S₁, fun _ _ _ => rfl⟩
  exact lemmaC1_kSystem_implies_kConsistent S₂

private theorem list_perm_filter {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Perm (l.filter p ++ l.filter fun x => !(p x))
  | [] => List.Perm.refl []
  | x :: xs => by
    by_cases hx : p x
    · simp only [List.filter_cons, hx, Bool.not_true]; exact (list_perm_filter p xs).cons x
    · simp only [List.filter_cons, hx, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      exact ((list_perm_filter p xs).cons x).trans List.perm_middle.symm

private theorem syntactic_trans {a b c : QCFormula}
    (h1 : SyntacticPushReachable a b) (h2 : SyntacticPushReachable b c) : SyntacticPushReachable a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

private theorem exact_both_of_exactReachable {a b : QCFormula} (h : ExactPushReachable a b) :
    SyntacticPushReachable a b ∧ SyntacticPushReachable b a := by
  induction h with
  | refl _ => exact ⟨.refl _, .refl _⟩
  | step hs _ ih => exact ⟨.step (.exact hs) ih.1, syntactic_trans ih.2 (.step (.exactSymm hs) (.refl _))⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨syntactic_trans ih1.1 ih2.1, syntactic_trans ih2.2 ih1.2⟩

private theorem exact_exCong (x : Nat) {a b : QCFormula} (h : ExactPushReachable a b) :
    ExactPushReachable (.ex x a) (.ex x b) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.exCong x hs) ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem exact_allCong (y : Nat) {a b : QCFormula} (h : ExactPushReachable a b) :
    ExactPushReachable (.all y a) (.all y b) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.allCong y hs) ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem exact_conjCong (pre : List QCFormula) {a b : QCFormula} (post : List QCFormula)
    (h : ExactPushReachable a b) : ExactPushReachable (.conj (pre ++ a :: post)) (.conj (pre ++ b :: post)) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.conjCong pre post hs) ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem syntactic_exCong (x : Nat) {a b : QCFormula} (h : SyntacticPushReachable a b) :
    SyntacticPushReachable (.ex x a) (.ex x b) := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.exCong x hs) ih

private theorem syntactic_allCong (y : Nat) {a b : QCFormula} (h : SyntacticPushReachable a b) :
    SyntacticPushReachable (.all y a) (.all y b) := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.allCong y hs) ih

private theorem syntactic_conjCong (pre : List QCFormula) {a b : QCFormula} (post : List QCFormula)
    (h : SyntacticPushReachable a b) :
    SyntacticPushReachable (.conj (pre ++ a :: post)) (.conj (pre ++ b :: post)) := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.conjCong pre post hs) ih

private theorem exact_conj_prefix (pre : List QCFormula) {cs₁ cs₂ : List QCFormula}
    (h : ExactPushReachable (.conj cs₁) (.conj cs₂)) :
    ExactPushReachable (.conj (pre ++ cs₁)) (.conj (pre ++ cs₂)) :=
  .trans (.step (.conjPerm List.perm_append_comm) (.refl _))
    (.trans (.symm (.step (.conjFlatten cs₁ pre) (.refl _)))
      (.trans (exact_conjCong [] pre h)
        (.trans (.step (.conjFlatten cs₂ pre) (.refl _))
          (.step (.conjPerm List.perm_append_comm) (.refl _)))))

private def flattenConj : List QCFormula → List QCFormula
  | [] => []
  | .conj inner :: rest => inner ++ flattenConj rest
  | c :: rest => c :: flattenConj rest

private theorem flattenConj_reachable :
    ∀ cs : List QCFormula, ExactPushReachable (.conj cs) (.conj (flattenConj cs))
  | [] => .refl _
  | .conj inner :: rest => .trans (.step (.conjFlatten inner rest) (.refl _))
      (exact_conj_prefix inner (flattenConj_reachable rest))
  | .atom r args :: rest => exact_conj_prefix [.atom r args] (flattenConj_reachable rest)
  | .ex x b :: rest => exact_conj_prefix [.ex x b] (flattenConj_reachable rest)
  | .all y b :: rest => exact_conj_prefix [.all y b] (flattenConj_reachable rest)

private theorem exact_conj_map {f g : QCFormula → QCFormula} (hf : ∀ c, ExactPushReachable (f c) (g c)) :
    ∀ cs : List QCFormula, ExactPushReachable (.conj (cs.map f)) (.conj (cs.map g))
  | [] => .refl _
  | c :: cs => .trans (exact_conjCong [] (cs.map f) (hf c)) (exact_conj_prefix [g c] (exact_conj_map hf cs))

private def pushAll (y : Nat) : QCFormula → QCFormula
  | .conj cs =>
    if !(y ∈ QCFormula.freeVarsList cs) then .conj cs
    else .conj ((flattenConj cs).map fun c => if y ∈ c.freeVars then .all y c else c)
  | body => if y ∈ body.freeVars then .all y body else body

private theorem pushAll_reachable (y : Nat) (body : QCFormula) : ExactPushReachable (.all y body) (pushAll y body) := by
  cases body with
  | conj cs =>
    dsimp only [pushAll]; by_cases hy : y ∈ QCFormula.freeVarsList cs
    · simp only [decide_eq_true hy, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine .trans (exact_allCong y (flattenConj_reachable cs))
        (.trans (.step (.allDist y (flattenConj cs)) (.refl _)) (exact_conj_map (fun c => by
          by_cases hyc : y ∈ c.freeVars
          · simp only [hyc, ↓reduceIte]; exact .refl _
          · simp only [hyc, ↓reduceIte]; exact .step (.allVacuous y c hyc) (.refl _)) (flattenConj cs)))
    · simp only [decide_eq_false hy, Bool.not_false, ↓reduceIte]
      exact .step (.allVacuous y (.conj cs) hy) (.refl _)
  | atom r args =>
    dsimp only [pushAll]; by_cases hy : y ∈ (QCFormula.atom r args).freeVars
    · simp only [hy, ↓reduceIte]; exact .refl _
    · simp only [hy, ↓reduceIte]; exact .step (.allVacuous y _ hy) (.refl _)
  | ex x b =>
    dsimp only [pushAll]; by_cases hy : y ∈ (QCFormula.ex x b).freeVars
    · simp only [hy, ↓reduceIte]; exact .refl _
    · simp only [hy, ↓reduceIte]; exact .step (.allVacuous y _ hy) (.refl _)
  | all z b =>
    dsimp only [pushAll]; by_cases hy : y ∈ (QCFormula.all z b).freeVars
    · simp only [hy, ↓reduceIte]; exact .refl _
    · simp only [hy, ↓reduceIte]; exact .step (.allVacuous y _ hy) (.refl _)

private def pushExAux (x : Nat) (cs : List QCFormula) : List QCFormula → List QCFormula → QCFormula
  | [], _ => .conj cs
  | [d], [] => .ex x d
  | [d], w :: ws => .conj (.ex x d :: w :: ws)
  | d :: d2 :: ds2, [] => .ex x (.conj (d :: d2 :: ds2))
  | d :: d2 :: ds2, w :: ws => .conj (.ex x (.conj (d :: d2 :: ds2)) :: w :: ws)

private def pushEx (x : Nat) : QCFormula → QCFormula
  | .conj cs =>
    if !(x ∈ QCFormula.freeVarsList cs) then .conj cs
    else
      let flat := flattenConj cs
      pushExAux x cs (flat.filter fun c => decide (x ∈ c.freeVars)) (flat.filter fun c => !(decide (x ∈ c.freeVars)))
  | body => if x ∈ body.freeVars then .ex x body else body

private theorem pushExAux_reachable (x : Nat) (cs flat : List QCFormula)
    (hbase0 : ExactPushReachable (.conj cs) (.conj flat)) :
    ∀ (withX withoutX : List QCFormula), flat.Perm (withX ++ withoutX) →
      x ∈ QCFormula.freeVarsList flat → ¬ (x ∈ QCFormula.freeVarsList withoutX) →
      SyntacticPushReachable (.ex x (.conj cs)) (pushExAux x cs withX withoutX)
  | [], withoutX, hperm, hx_flat, hx_wo => by
    exfalso; have hx' : x ∈ QCFormula.freeVarsList ([] ++ withoutX) := by
      change x ∈ (QCFormula.conj flat).freeVars at hx_flat
      rw [← freeVarsList_perm hperm]; exact hx_flat
    exact hx_wo (by simpa using hx')
  | [d], [], hperm, _, _ => by
    have heq : flat.Perm [d] := by simpa using hperm
    have hbase := exact_exCong x (.trans hbase0 (.step (.conjPerm heq) (.refl _)))
    exact syntactic_trans (exact_both_of_exactReachable hbase).1
      (.step (.exact (.exCong x (.conjSingleton d))) (.refl _))
  | [d], w :: ws, hperm, _, hx_wo => by
    have hbase := exact_exCong x (.trans hbase0 (.step (.conjPerm hperm) (.refl _)))
    exact syntactic_trans (exact_both_of_exactReachable hbase).1 (.step (.exPush x d (w :: ws) hx_wo) (.refl _))
  | d :: d2 :: ds2, [], hperm, _, _ => by
    have heq : flat.Perm (d :: d2 :: ds2) := by simpa using hperm
    exact (exact_both_of_exactReachable (exact_exCong x (.trans hbase0 (.step (.conjPerm heq) (.refl _))))).1
  | d :: d2 :: ds2, w :: ws, hperm, _, hx_wo => by
    have hbase := exact_exCong x (.trans hbase0 (.step (.conjPerm hperm) (.refl _)))
    have hgrp : ExactPushReachable (.ex x (.conj ((d :: d2 :: ds2) ++ (w :: ws))))
        (.ex x (.conj (.conj (d :: d2 :: ds2) :: (w :: ws)))) :=
      .symm (.step (.exCong x (.conjFlatten (d :: d2 :: ds2) (w :: ws))) (.refl _))
    exact syntactic_trans (exact_both_of_exactReachable hbase).1
      (syntactic_trans (exact_both_of_exactReachable hgrp).1
        (.step (.exPush x (.conj (d :: d2 :: ds2)) (w :: ws) hx_wo) (.refl _)))

private theorem pushEx_reachable (x : Nat) (body : QCFormula) :
    SyntacticPushReachable (.ex x body) (pushEx x body) := by
  cases body with
  | conj cs =>
    dsimp only [pushEx]; by_cases hx : x ∈ QCFormula.freeVarsList cs
    · simp only [decide_eq_true hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hx_flat : x ∈ QCFormula.freeVarsList (flattenConj cs) := by
        have hfv := (exactPushReachable_sound (flattenConj_reachable cs)).1.1.1
        change x ∈ (QCFormula.conj cs).freeVars at hx; rwa [hfv] at hx
      have hx_wo : ¬ (x ∈ QCFormula.freeVarsList ((flattenConj cs).filter fun c => !(decide (x ∈ c.freeVars)))) := by
        intro hm; obtain ⟨c, hc, hxc⟩ := mem_freeVarsList_iff.mp hm
        have hpc := (List.mem_filter.mp hc).2; simp [hxc] at hpc
      exact pushExAux_reachable x cs (flattenConj cs) (flattenConj_reachable cs) _ _
        (list_perm_filter _ (flattenConj cs)) hx_flat hx_wo
    · simp only [decide_eq_false hx, Bool.not_false, ↓reduceIte]
      exact .step (.exact (.exVacuous x (.conj cs) hx)) (.refl _)
  | atom r args =>
    dsimp only [pushEx]; by_cases hx : x ∈ (QCFormula.atom r args).freeVars
    · simp only [hx, ↓reduceIte]; exact .refl _
    · simp only [hx, ↓reduceIte]; exact .step (.exact (.exVacuous x _ hx)) (.refl _)
  | ex z b =>
    dsimp only [pushEx]; by_cases hx : x ∈ (QCFormula.ex z b).freeVars
    · simp only [hx, ↓reduceIte]; exact .refl _
    · simp only [hx, ↓reduceIte]; exact .step (.exact (.exVacuous x _ hx)) (.refl _)
  | all y b =>
    dsimp only [pushEx]; by_cases hx : x ∈ (QCFormula.all y b).freeVars
    · simp only [hx, ↓reduceIte]; exact .refl _
    · simp only [hx, ↓reduceIte]; exact .step (.exact (.exVacuous x _ hx)) (.refl _)

mutual
/-- Canonical quantifier-pushing normalizer (`Rules (1)`, `(2)`, `(3)`, and vacuous removal). -/
def pushQuantifiers : QCFormula → QCFormula
  | .atom r args => .atom r args
  | .conj cs => .conj (flattenConj (pushQuantifiersList cs))
  | .ex x body => pushEx x (pushQuantifiers body)
  | .all y body => pushAll y (pushQuantifiers body)

/-- Elementwise quantifier-pushing normalizer on a list of conjuncts. -/
def pushQuantifiersList : List QCFormula → List QCFormula
  | [] => []
  | c :: cs => pushQuantifiers c :: pushQuantifiersList cs
end

private theorem pushQuantifiers_reachable (φ : QCFormula) : SyntacticPushReachable φ (pushQuantifiers φ) := by
  refine QCFormula.rec
    (motive_1 := fun φ => SyntacticPushReachable φ (pushQuantifiers φ))
    (motive_2 := fun cs => SyntacticPushReachable (.conj cs) (.conj (pushQuantifiersList cs)))
    (fun _ _ => .refl _)
    (fun cs ih => syntactic_trans ih (exact_both_of_exactReachable (flattenConj_reachable (pushQuantifiersList cs))).1)
    (fun x _ ih => syntactic_trans (syntactic_exCong x ih) (pushEx_reachable x _))
    (fun y _ ih => syntactic_trans (syntactic_allCong y ih) (exact_both_of_exactReachable (pushAll_reachable y _)).1)
    (.refl _)
    (fun c cs ihc ihcs => by
      have h1 : SyntacticPushReachable (.conj (c :: cs)) (.conj (pushQuantifiers c :: cs)) :=
        syntactic_conjCong [] cs ihc
      have h2 : SyntacticPushReachable (.conj (pushQuantifiers c :: cs))
          (.conj (pushQuantifiers c :: pushQuantifiersList cs)) := by
        -- Use exact_conj_prefix idea via syntactic_conjCong + exact_both_of_exactReachable:
        exact syntactic_trans (exact_both_of_exactReachable
          (.step (.conjPerm List.perm_append_comm) (.symm (.step (.conjFlatten cs [pushQuantifiers c]) (.refl _))))).1
          (syntactic_trans (syntactic_conjCong [] [pushQuantifiers c] ihcs) (exact_both_of_exactReachable
            (.trans (.step (.conjFlatten (pushQuantifiersList cs) [pushQuantifiers c]) (.refl _))
              (.step (.conjPerm List.perm_append_comm) (.refl _)))).1)
      exact syntactic_trans h1 h2)
    φ

/-- Elimination width of a `QCFormula`: width achieved after pushing quantifiers via `pushQuantifiers`. -/
def elimWidth (φ : QCFormula) : Nat := (pushQuantifiers φ).width

/-- **Q-width** of a `QCFormula`: `max (elimWidth φ) φ.maxArity` (Chen 2014, Section 5 / Theorem 5.5). -/
def qWidth (φ : QCFormula) : Nat := max (elimWidth φ) φ.maxArity

/-- **Theorem 5.5 (Completeness for Arbitrary Quantifier-Pushed Forms)**: if `φ'` is reachable from `φ` via
`SyntacticPushReachable` and has `φ'.width ≤ k`, then `JudgeConsistent φ sig B k ↔ ModelsQC sig B φ`. -/
theorem thm55_pushed_completeness {φ φ' : QCFormula} {k : Nat} (hreach : SyntacticPushReachable φ φ')
    (hw : φ'.width ≤ k) (sig : QCSignature) (B : QCStructure sig) :
    JudgeConsistent φ sig B k ↔ ModelsQC sig B φ := by
  constructor
  · intro hcon
    exact Classical.byContradiction fun hnot => by
      have hfalse : ∀ env, ValidEnv sig B env → QCFormula.evalQC sig B env φ = false := fun env henv =>
        Bool.eq_false_iff.mpr fun h => hnot ⟨env, henv, h⟩
      have hmon := lemma56_quantifier_pushing_monotone hreach sig B k
      have hfalse' : ∀ env, ValidEnv sig B env → QCFormula.evalQC sig B env φ' = false := fun env henv =>
        Classical.byContradiction fun h => by
          have ht : QCFormula.evalQC sig B env φ' = true := by cases hv : QCFormula.evalQC sig B env φ' <;> simp_all
          obtain ⟨env', henv', hφ⟩ := hmon.2.mpr ⟨env, henv, ht⟩
          rw [hfalse env' henv'] at hφ; contradiction
      obtain ⟨P, hP, hPw, hmem⟩ := theorem36_completeness φ' sig B hfalse'
      exact hmon.1 hcon ⟨P, hP, Nat.le_trans hPw hw, hmem⟩
  · rintro ⟨env, henv, heval⟩ ⟨P, hP, _, hmem⟩
    have hf := theorem36_soundness hP hmem rfl env henv
    rw [heval] at hf; contradiction

/-- **Theorem 5.5 (`JudgeConsistent` Decides Bounded Q-Width QCSP Instances)**: whenever `qWidth φ ≤ k`,
`(φ, B)` is `k`-judgement consistent if and only if `B ⊨ φ`. -/
theorem thm55_qwidth_completeness (φ : QCFormula) (sig : QCSignature) (B : QCStructure sig) {k : Nat}
    (hk : qWidth φ ≤ k) : JudgeConsistent φ sig B k ↔ ModelsQC sig B φ :=
  thm55_pushed_completeness (pushQuantifiers_reachable φ)
    (Nat.le_trans (Nat.le_max_left (elimWidth φ) φ.maxArity) hk) sig B

end PNP.Chen14JudgeConsistencyAndTracesTheorem

